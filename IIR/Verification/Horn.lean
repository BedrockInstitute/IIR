module

public import IIR.Verification.Axioms

@[expose] public section

set_option autoImplicit false

/-! Put the original well-foundedness sentence for each externally given program into
a common form. Use numerical descriptions only in the presence of the corresponding
numerical domain. -/
namespace SetLogic.Uniform
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open Test PR PR.Arith Horn
variable {N : Type} {h w : D}

def reject : {n : Nat} → Nat → F (n+1)
  | _, 0 => neg (Empty 0)
  | _, j+1 => .all (.or (neg (Next 0 v₁)) (reject j))

def claim (j : Nat) : F 0 := .all (.or (reject j) Action.L)

theorem pure_reject (j : Nat) : Pure (reject (n := n) j) := by
  induction j generalizing n with
  | zero => exact mEmpty.pure.dual
  | succ j ih => exact .each (.join mNext.pure.dual ih)

theorem pure_claim (j : Nat) : Pure (claim j) := .each (.join (pure_reject j) Action.pure_L)

theorem read_reject (f : Frame M w) (j : Nat) (ρ : Fin (n+1) → D) (u : M.mem (ρ 0) w)
    (h : ¬ Sat M ρ (reject j)) : (⟨ρ 0,u⟩ : Digits M w) = f.numeral j := by
  induction j generalizing n with
  | zero =>
    rw [reject,sat_neg,satEmpty] at h
    exact f.eq_zero (Classical.byContradiction h)
  | succ j ih =>
    rw [reject,Sat] at h
    have p : ∃ x, Follows M x (ρ 0) ∧ ¬Sat M (cons x ρ) (reject j) := by
      apply Classical.byContradiction
      intro no
      apply h
      intro x
      rw [Sat,sat_neg,satNext f.ext]
      by_cases v : Follows M x (ρ 0)
      · exact .inr (Classical.byContradiction fun bad => no ⟨_,v,bad⟩)
      · exact .inl v
    obtain ⟨x,step,d⟩ := p
    have e := ih (cons x ρ) (f.nat.trans u step.1) d
    rw [Frame.numeral, ← e]
    exact f.eq_succ step

theorem from_wf {b : Basis} {q : PR 2} (v : Provable (S₀ b) (PR.WF q)) :
    Provable (S₀ b) (claim (Action.compile q)) := by
  apply complete_extensional (.base .extAx) (fun _ a => a.pure) (pure_claim _)
  intro D M e t
  letI : Nonempty D := t.kpS.nonempty
  rw [TrueIn, claim, Sat]
  intro x
  rw [Sat]
  by_cases h : Sat M (cons x Fin.elim0) (reject (Action.compile q))
  · exact .inl h
  · exact .inr (Action.wf_L t.kpS e q (sound t v) _ fun _ f m => read_reject f _ _ m h)

end SetLogic.Uniform

/-! Translate empty and pair patterns to numerical terms one by one. Each production
retains its arity, conclusion and premise order. -/
namespace SetLogic.Test
variable {n : Nat}

def ofPat : Horn.Pat n → Tm n
  | .var i => .var i
  | .nil => .zero
  | .join x y => .join (ofPat x) (ofPat y)

def ofClause (c : Horn.Clause) : Rule :=
  ⟨c.arity, ofPat c.out, c.args.map ofPat⟩

def ofHorn (P : Horn.Program) : Program := P.map ofClause

def encode : Horn.Word → Nat
  | .var i => Fin.elim0 i
  | .nil => 0
  | .join x y => joinNat (encode x) (encode y)

theorem encode_eval (v : Fin n → Horn.Word) (t : Horn.Pat n) :
    encode (Horn.eval v t) = (ofPat t).eval usual (fun i => encode (v i)) := by
  induction t with
  | var => rfl
  | nil => rfl
  | join x y dx dy => rw [Horn.eval,encode,dx,dy]; rfl

theorem encoded {P : Horn.Program} {w : Horn.Word} (h : Horn.Generated P w) :
    Produces (ofHorn P) (encode w) := by
  induction h with
  | byRule c m v _ ih =>
    rw [encode_eval]
    refine Produces.step (ofClause c) (List.mem_map_of_mem m) (fun i => encode (v i)) ?_
    intro t h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact (encode_eval v s) ▸ ih s hs

theorem closed_ofHorn {N : Type} {P : Horn.Program} {a : Ops N} {Q : N → Prop} :
    Closed a (ofHorn P) Q ↔ ∀ c ∈ P, ∀ v : Fin c.arity → N,
      (∀ t ∈ c.args, Q ((ofPat t).eval a v)) → Q ((ofPat c.out).eval a v) := by
  constructor
  · intro h c m v g
    apply h (ofClause c) (List.mem_map_of_mem m) v
    intro t mt
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp mt
    exact g s h
  · intro h c m v g
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    exact h d md v fun t mt => g (ofPat t) (List.mem_map_of_mem mt)

end SetLogic.Test

/-! Simultaneous substitution in bounded numerical formulas. Under a quantifier retain
the fresh variable and lift the outer terms individually. -/
namespace SetLogic.Test
variable {N : Type} {n m : Nat}

def Tm.sub (σ : Fin n → Tm m) : Tm n → Tm m
  | .zero => .zero
  | .var i => σ i
  | .succ t => .succ (t.sub σ)
  | .join t u => .join (t.sub σ) (u.sub σ)

def Tm.wk (x : Tm n) : Tm (n+1) := x.sub (fun i => .var i.succ)

def liftSub (σ : Fin n → Tm m) : Fin (n+1) → Tm (m+1) :=
  cons (.var 0) (fun i => (σ i).wk)

def B.sub : {n m : Nat} → (Fin n → Tm m) → B n → B m
  | _,_,σ,.eq x y => .eq (x.sub σ) (y.sub σ)
  | _,_,σ,.lt x y => .lt (x.sub σ) (y.sub σ)
  | _,_,σ,.bit x y => .bit (x.sub σ) (y.sub σ)
  | _,_,σ,.both p q => .both (p.sub σ) (q.sub σ)
  | _,_,σ,.disj p q => .disj (p.sub σ) (q.sub σ)
  | _,_,σ,.neg p => .neg (p.sub σ)
  | _,_,σ,.some x p => .some (x.sub σ) (p.sub (liftSub σ))

variable (a : Ops N) (v : Fin m → N) (σ : Fin n → Tm m)

@[simp] theorem Tm.eval_sub (t : Tm n) :
    (t.sub σ).eval a v = t.eval a (fun i => (σ i).eval a v) := by
  induction t <;> simp_all only [sub,eval]

@[simp] theorem Tm.eval_wk (x : N) (t : Tm m) : t.wk.eval a (cons x v) = t.eval a v := by
  rw [wk,eval_sub]
  rfl

theorem eval_liftSub (x : N) :
    (fun i => (liftSub σ i).eval a (cons x v)) = cons x (fun i => (σ i).eval a v) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact Tm.eval_wk a v x (σ j)

@[simp] theorem B.eval_sub (p : B n) :
    (p.sub σ).eval a v ↔ p.eval a (fun i => (σ i).eval a v) := by
  induction p generalizing m <;>
    simp_all only [sub,eval,Tm.eval_sub,eval_liftSub]

end SetLogic.Test

/-! Compile finite conjunctions, disjunctions and blocks of bounded variables whose
lengths are fixed by the external rule. -/
namespace SetLogic.Test
variable {N α : Type} {n r : Nat}

def B.allList (f : α → B n) : List α → B n
  | [] => .eq .zero .zero
  | x :: xs => .both (f x) (allList f xs)

def B.anyList (f : α → B n) : List α → B n
  | [] => .neg (.eq .zero .zero)
  | x :: xs => .disj (f x) (anyList f xs)

def B.every (x : Tm n) (p : B (n+1)) : B n := .neg (.some x (.neg p))
def B.imply (p q : B n) : B n := .neg (.both p (.neg q))

variable (a : Ops N) (v : Fin n → N)

theorem B.eval_allList (f : α → B n) (L : List α) :
    (allList f L).eval a v ↔ ∀ x ∈ L, (f x).eval a v := by
  induction L <;> simp_all [allList,eval]

theorem B.eval_anyList (f : α → B n) (L : List α) :
    (anyList f L).eval a v ↔ ∃ x ∈ L, (f x).eval a v := by
  induction L <;> simp_all [anyList,eval]

theorem B.eval_every (x : Tm n) (p : B (n+1)) :
    (every x p).eval a v ↔ ∀ i, a.less i (x.eval a v) → p.eval a (cons i v) := by
  simp [every,eval]

theorem B.eval_imply (p q : B n) :
    (imply p q).eval a v ↔ (p.eval a v → q.eval a v) := by
  simp [imply,eval]

abbrev Body (n r : Nat) := {m : Nat} → (Fin n → Tm m) → (Fin r → Tm m) → B m

def choices : (r : Nat) → {n : Nat} → Tm n → Body n r → B n
  | 0, _, _, f => f Tm.var Fin.elim0
  | r+1, _, k, f =>
      .some k (choices r k.wk (fun σ u => f (fun i => σ i.succ) (cons (σ 0) u)))

def Reads (a : Ops N) (f : Body n r) (s : (Fin n → N) → (Fin r → N) → Prop) :=
  ∀ {m : Nat} (w : Fin m → N) (σ : Fin n → Tm m) (u : Fin r → Tm m),
    (f σ u).eval a w ↔ s (fun i => (σ i).eval a w) (fun i => (u i).eval a w)

theorem eval_choices (k : Tm n) (f : Body n r)
    (s : (Fin n → N) → (Fin r → N) → Prop) (h : Reads a f s) :
    (choices r k f).eval a v ↔ ∃ u, (∀ i, a.less (u i) (k.eval a v)) ∧ s v u := by
  induction r generalizing n with
  | zero =>
    rw [choices,h v Tm.var Fin.elim0]
    refine ⟨fun d => ⟨_,fun i => Fin.elim0 i,d⟩,?_⟩
    rintro ⟨u,_,d⟩
    have e : (fun i : Fin 0 => (Fin.elim0 i : Tm n).eval a v) = u := funext fun i => Fin.elim0 i
    rw [e]
    exact d
  | succ r ih =>
    let g : Body (n+1) r := fun σ u => f (fun i => σ i.succ) (cons (σ 0) u)
    let t := fun (w : Fin (n+1) → N) (u : Fin r → N) =>
      s (fun i => w i.succ) (cons (w 0) u)
    have d : Reads a g t := by
      intro m w σ u
      unfold g t
      rw [h]
      have eq : (fun i => (cons (σ 0) u i).eval a w) =
          cons ((σ 0).eval a w) (fun i => (u i).eval a w) := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [eq]
    change (∃ x, a.less x (k.eval a v) ∧ (choices r k.wk g).eval a (cons x v)) ↔ _
    have branch (x : N) := ih (cons x v) k.wk g t d
    simp only [branch,Tm.eval_wk,t,cons_zero,cons_succ]
    constructor
    · rintro ⟨x,hx,u,hu,d⟩
      refine ⟨cons x u,?_,d⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hx
      | succ j => exact hu j
    · rintro ⟨u,hu,d⟩
      refine ⟨u 0,hu 0,fun i => u i.succ,fun i => hu i.succ,?_⟩
      have eq : cons (u 0) (fun i : Fin r => u i.succ) = u := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [eq]
      exact d

end SetLogic.Test

/-! Row conditions for the bitmap. The converse needs strong induction only for the
fixed motive Row. No standard arithmetic laws for bitmaps, pairing or successor are
assumed on a nonstandard numerical domain. -/
namespace SetLogic.Test
variable {N : Type}

def Earlier (a : Ops N) (V k i z : N) : Prop :=
  a.less z k ∧ ∃ j, a.less j k ∧ a.less j i ∧ a.mark V (a.join j z)

def AtRule (a : Ops N) (V k i z : N) (c : Rule) : Prop :=
  ∃ v : Fin c.arity → N, (∀ l, a.less (v l) k) ∧ c.out.eval a v = z ∧
    ∀ t ∈ c.args, Earlier a V k i (t.eval a v)

def Verified (a : Ops N) (P : Program) (V k : N) : Prop :=
  ∀ i, a.less i k → ∀ z, a.less z k → a.mark V (a.join i z) → ∃ c ∈ P, AtRule a V k i z c

def Found (a : Ops N) (P : Program) (b t : N) : Prop :=
  ∃ k, a.less k b ∧ ∃ V, a.less V b ∧ Verified a P V k ∧
    a.less t k ∧ ∃ i, a.less i k ∧ a.mark V (a.join i t)

def Row (a : Ops N) (Q : N → Prop) (V k i : N) : Prop :=
  a.less i k → ∀ z, a.less z k → a.mark V (a.join i z) → Q z

def RowInduction (a : Ops N) (Q : N → Prop) : Prop :=
  ∀ V k, (∀ i, (∀ j, a.less j i → Row a Q V k j) → Row a Q V k i) → ∀ i, Row a Q V k i

variable {P : Program} {a : Ops N} {Q : N → Prop} {V k i b t : N}

theorem row_step (cl : Closed a P Q) (h : Verified a P V k)
    (ih : ∀ j, a.less j i → Row a Q V k j) : Row a Q V k i := by
  intro ik z zk m
  obtain ⟨c,hc,v,_,rfl,q⟩ := h i ik z zk m
  apply cl c hc v
  intro t ht
  obtain ⟨tk,j,jk,ji,r⟩ := q t ht
  exact ih j ji jk _ tk r

theorem found_sound (cl : Closed a P Q) (ind : RowInduction a Q) (u : Found a P b t) :
    Q t := by
  obtain ⟨k,_,V,_,h,tk,i,ik,m⟩ := u
  exact ind V k (fun _ ih => row_step cl h ih) i ik t tk m

theorem standard_sound {b t : Nat} (u : Found usual P b t) : Produces P t :=
  found_sound (fun c h v => Produces.step c h v)
    (fun _ _ f i => Nat.strongRecOn i f) u

end SetLogic.Test

/-! The bounded verifier chooses a cutoff k and bitmap V below b, then checks
individual cells. Each premise must occur in a strictly earlier row. Other bits of V
are irrelevant. -/
namespace SetLogic.Test
variable {n : Nat} {N : Type}

def earlier (V k i z : Tm n) : B n :=
  .both (.lt z k) (.some k (.both (.lt (.var 0) i.wk) (.bit V.wk (.join (.var 0) z.wk))))

def body (V k i z : Tm n) (c : Rule) : Body n c.arity := fun σ u =>
  .both (.eq (c.out.sub u) (z.sub σ))
    (.allList (fun t => earlier (V.sub σ) (k.sub σ) (i.sub σ) (t.sub u)) c.args)

def atRule (V k i z : Tm n) (c : Rule) : B n := choices c.arity k (body V k i z c)

def validate (P : Program) (V k : Tm n) : B n :=
  .every k (.every k.wk (.imply
    (.bit V.wk.wk (.join (.var (Fin.succ 0)) (.var 0)))
    (.anyList (atRule V.wk.wk k.wk.wk (.var (Fin.succ 0)) (.var 0)) P)))

def requested (V k t : Tm n) : B n :=
  .both (.lt t k) (.some k (.bit V.wk (.join (.var 0) t.wk)))

def check (P : Program) (b t : Tm n) : B n :=
  .some b (.some b.wk
    (.both (validate P (.var 0) (.var (Fin.succ 0)))
      (requested (.var 0) (.var (Fin.succ 0)) t.wk.wk)))

def hit (P : Program) : B 2 := check P (.var 0) (.var 1)

variable (a : Ops N) (v : Fin n → N) (P : Program)

theorem eval_earlier (V k i z : Tm n) :
    (earlier V k i z).eval a v ↔ Earlier a (V.eval a v) (k.eval a v) (i.eval a v) (z.eval a v) := by
  simp only [earlier,B.eval,Tm.eval,cons_zero,Tm.eval_wk,Earlier]

theorem eval_atRule (V k i z : Tm n) (c : Rule) :
    (atRule V k i z c).eval a v ↔
    AtRule a (V.eval a v) (k.eval a v) (i.eval a v) (z.eval a v) c := by
  let s := fun (w : Fin n → N) (u : Fin c.arity → N) =>
    c.out.eval a u = z.eval a w ∧
    ∀ t ∈ c.args, Earlier a (V.eval a w) (k.eval a w) (i.eval a w) (t.eval a u)
  apply eval_choices a v k (body V k i z c) s
  intro m w σ u
  simp only [body,s,B.eval,B.eval_allList,Tm.eval_sub,eval_earlier]

theorem eval_validate (V k : Tm n) :
    (validate P V k).eval a v ↔ Verified a P (V.eval a v) (k.eval a v) := by
  simp only [validate,B.eval_every,B.eval_imply,B.eval_anyList,eval_atRule,Verified,B.eval,
    Tm.eval,Tm.eval_wk,cons_zero,cons_succ]

theorem eval_requested (V k t : Tm n) :
    (requested V k t).eval a v ↔ a.less (t.eval a v) (k.eval a v) ∧
    ∃ i, a.less i (k.eval a v) ∧ a.mark (V.eval a v) (a.join i (t.eval a v)) := by
  simp only [requested,B.eval,Tm.eval,Tm.eval_wk,cons_zero]

theorem eval_check (b t : Tm n) :
    (check P b t).eval a v ↔ Found a P (b.eval a v) (t.eval a v) := by
  simp only [check,B.eval,eval_validate,eval_requested,Found,Tm.eval,Tm.eval_wk,
    cons_zero,cons_succ]

theorem eval_hit (b t : N) : (hit P).eval a (PR.args b t) ↔ Found a P b t :=
  eval_check a (PR.args b t) P (.var 0) (.var 1)

theorem hit_sound {a : Ops N} {P : Program} {Q : N → Prop} {b t : N}
    (cl : Closed a P Q) (ind : RowInduction a Q) (h : (hit P).eval a (PR.args b t)) :
    Q t :=
  found_sound cl ind ((eval_hit a P b t).mp h)

theorem of_hit {P : Program} {b t : Nat} (h : (hit P).eval usual (PR.args b t)) :
    Produces P t :=
  standard_sound ((eval_hit usual P b t).mp h)

end SetLogic.Test

/-! Encode any finite grid on standard numbers with an explicit bound on the bits.
This is used only to construct certificates in the standard direction. -/
namespace SetLogic.Test

theorem finite_bits (n : Nat) (R : Nat → Prop) :
    ∃ V, V < 2^n ∧ ∀ i < n, ((V.testBit i = true) ↔ R i) := by
  induction n generalizing R with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨V,h,q⟩ := ih (fun i => R (i+1))
    by_cases r : R 0
    · refine ⟨2*V+1,by rw [Nat.pow_succ]; omega,?_⟩
      intro i hi
      cases i with
      | zero => simp [r,Nat.testBit_zero,show (2*V+1)%2 = 1 by omega]
      | succ j =>
        rw [Nat.testBit_succ,show (2*V+1)/2 = V by omega]
        exact q j (by omega)
    · refine ⟨2*V,by rw [Nat.pow_succ]; omega,?_⟩
      intro i hi
      cases i with
      | zero => simp [r,Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_succ,show 2*V/2 = V by omega]
        exact q j (by omega)

theorem square_bits (k : Nat) (R : Nat → Nat → Prop) :
    ∃ V, V < 2^(joinNat k k) ∧
      ∀ i < k, ∀ z < k, ((V.testBit (joinNat i z) = true) ↔ R i z) := by
  obtain ⟨V,h,q⟩ := finite_bits (joinNat k k)
    (fun n => ∃ i z, joinNat i z = n ∧ R i z)
  refine ⟨V,h,?_⟩
  intro i hi z hz
  rw [q _ (join_lt (by omega))]
  refine ⟨?_,fun r => ⟨i,z,rfl,r⟩⟩
  rintro ⟨x,y,e,r⟩
  obtain ⟨rfl,rfl⟩ := join_inj e
  exact r

end SetLogic.Test

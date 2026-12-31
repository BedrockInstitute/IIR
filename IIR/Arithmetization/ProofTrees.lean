module

public import IIR.Arithmetization.Histories

@[expose] public section

set_option autoImplicit false

/-! Encode each proof node by its full conclusion, rule number, vector of variables
and vector of complete child trees. Prefix both vectors with their lengths. The
conclusion and remaining fields of a child recover that child. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

def chain (z : N) (j : N → N → N) : {n : Nat} → (Fin n → N) → N
  | 0,_ => z
  | _+1,u => j (u 0) (chain z j (fun i => u i.succ))

def count (z : N) (s : N → N) : Nat → N
  | 0 => z
  | k+1 => s (count z s k)

def array (z : N) (s : N → N) (j : N → N → N) (u : Fin n → N) : N :=
  j (count z s n) (chain z j u)

def recordOf (z : N) (s : N → N) (j : N → N → N)
    (tag : Nat) (v : Fin n → N) (children : Fin m → N) : N :=
  j (count z s tag) (j (array z s j v) (array z s j children))

def kids (a : Ops N) (r : Rule) (v : Fin r.arity → N) (t : Fin r.args.length → N)
    (i : Fin r.args.length) : N :=
  a.join ((r.args.get i).eval a v) (t i)

def payload (a : Ops N) (tag : Nat) (r : Rule)
    (v : Fin r.arity → N) (t : Fin r.args.length → N) : N :=
  recordOf a.zero a.succ a.join tag v (kids a r v t)

def node (a : Ops N) (tag : Nat) (r : Rule)
    (v : Fin r.arity → N) (t : Fin r.args.length → N) : N :=
  a.join (r.out.eval a v) (payload a tag r v t)

variable (u : Tools a lt)
include u

theorem chainBound (v : Fin n → N) (i) : lt (v i) (chain a.zero a.pair v) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [chain]
    cases i using Fin.cases with
    | zero => exact u.pair_left _ _
    | succ j => exact u.trans (ih (fun k => v k.succ) j) (u.pair_right _ _)

theorem arrayBound (v : Fin n → N) (i) : lt (v i) (array a.zero a.succ a.pair v) :=
  u.trans (chainBound u v i) (u.pair_right _ _)

theorem recordBound (tag : Nat) (v : Fin n → N) (l : Fin m → N) :
    (∀ i, lt (v i) (recordOf a.zero a.succ a.pair tag v l)) ∧
    (∀ i, lt (l i) (recordOf a.zero a.succ a.pair tag v l)) :=
  ⟨fun i => u.trans (arrayBound u v i) (u.trans (u.pair_left _ _) (u.pair_right _ _)),
   fun i => u.trans (arrayBound u l i) (u.trans (u.pair_right _ _) (u.pair_right _ _))⟩

theorem bounds (tag : Nat) (r : Rule) (v : Fin r.arity → N) (t : Fin r.args.length → N) :
    (∀ i, lt (v i) (node (ops a lt) tag r v t)) ∧
    (∀ i, lt (t i) (node (ops a lt) tag r v t)) ∧
    (∀ i, lt (kids (ops a lt) r v t i) (node (ops a lt) tag r v t)) := by
  obtain ⟨p,q⟩ := recordBound u tag v (kids (ops a lt) r v t)
  exact ⟨fun i => u.trans (p i) (u.pair_right _ _),
    fun i => u.trans (u.pair_right _ _) (u.trans (q i) (u.pair_right _ _)),
    fun i => u.trans (q i) (u.pair_right _ _)⟩

end SetLogic.Cert

/-! The rule fixes the number of fields of each kind. Two bounded searches check
assignments and subproofs, both bounded by the number under examination. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

variable {k : Nat}
abbrev V2 (n m k : Nat) := {l : Nat} →
  (Fin n → Tm l) → (Fin m → Tm l) → (Fin k → Tm l) → B l

def chooseBoth (b : Tm n) (f : V2 n m k) : B n :=
  choices m b fun σ v =>
    choices k (b.sub σ) fun τ t => f (fun i => (σ i).sub τ) (fun i => (v i).sub τ) t

variable (o : Ops N) (x : Fin n → N)

theorem readBoth (b : Tm n) (f : V2 n m k)
    (s : (Fin n → N) → (Fin m → N) → (Fin k → N) → Prop)
    (h : ∀ {l : Nat} (w : Fin l → N) (σ : Fin n → Tm l) (v : Fin m → Tm l)
        (t : Fin k → Tm l), (f σ v t).eval o w ↔
          s (fun i => (σ i).eval o w) (fun i => (v i).eval o w) (fun i => (t i).eval o w)) :
    (chooseBoth b f).eval o x ↔
      ∃ v, (∀ i, o.less (v i) (b.eval o x)) ∧
      ∃ t, (∀ i, o.less (t i) (b.eval o x)) ∧ s x v t := by
  unfold chooseBoth
  apply eval_choices o x b _ (fun y v => ∃ t, (∀ i, o.less (t i) (b.eval o y)) ∧ s y v t)
  intro l w σ v
  dsimp only
  rw [← Tm.eval_sub o w σ b]
  apply eval_choices o w (b.sub σ) _ (fun z => s (fun i => (σ i).eval o z)
    (fun i => (v i).eval o z))
  intro j y τ t
  rw [h]
  simp only [Tm.eval_sub]

theorem read_count (i : Nat) :
    (count (.zero : Tm n) Tm.succ i).eval o x = count o.zero o.succ i := by
  induction i <;> simp only [count,Tm.eval, *]

theorem read_chain (v : Fin m → Tm n) :
    (chain .zero Tm.join v).eval o x = chain o.zero o.join (fun i => (v i).eval o x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,chain,Tm.eval,ih]

theorem read_record (tag : Nat) (v : Fin m → Tm n) (t : Fin k → Tm n) :
    (recordOf .zero .succ .join tag v t).eval o x =
      recordOf o.zero o.succ o.join tag (fun i => (v i).eval o x)
        (fun i => (t i).eval o x) := by
  simp only [recordOf,array,Tm.eval,read_count,read_chain]

end SetLogic.Cert

/-! Match the full conclusion of this row against the required one. Reconstruct each
child's header from all the parent arguments and use its strictly smaller tree code
for lookup. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

def test (tag : Nat) (r : Rule) : V2 2 r.arity r.args.length := fun σ v t =>
  let cs := fun i => Tm.join ((r.args.get i).sub v) (t i)
  .both (.eq (σ 0) (.join (r.out.sub v) (recordOf .zero .succ .join tag v cs)))
    (.allList (fun i => .bit (.join (σ 0) (σ 1)) (cs i)) (List.finRange r.args.length))

def atClause (tag : Nat) (r : Rule) : B 2 := chooseBoth (.var 0) (test tag r)

def Matches (o : Ops N) (tag : Nat) (r : Rule) (x : Fin 2 → N)
    (v : Fin r.arity → N) (t : Fin r.args.length → N) :=
  x 0 = node o tag r v t ∧ ∀ i, o.mark (o.join (x 0) (x 1)) (kids o r v t i)

variable (o : Ops N)

theorem match_fields (x : Fin n → N) (tag : Nat) (r : Rule)
    (σ : Fin 2 → Tm n) (v : Fin r.arity → Tm n) (t : Fin r.args.length → Tm n) :
    (test tag r σ v t).eval o x ↔
      Matches o tag r (fun i => (σ i).eval o x)
        (fun i => (v i).eval o x) (fun i => (t i).eval o x) := by
  simp only [test,B.eval,B.eval_allList,List.mem_finRange,true_implies,Tm.eval,read_record,
    Tm.eval_sub,Matches,node,payload,kids]
  rfl

theorem match_clause (x : Fin 2 → N) (tag : Nat) (r : Rule) :
    (atClause tag r).eval o x ↔
       ∃ v, (∀ i, o.less (v i) (x 0)) ∧ ∃ t, (∀ i, o.less (t i) (x 0)) ∧
       Matches o tag r x v t :=
  readBoth o x (.var 0) (test tag r) (Matches o tag r) fun w σ v t =>
    match_fields o w tag r σ v t

def step (P : Program) : PR 2 :=
  check (.anyList (fun i => atClause i.val (P.get i)) (List.finRange P.length))

def valid (P : Program) : PR 1 :=
  binary (step P) (.var 0) (History.history (step P))

def Pass (a : Algebra N) (P : Program) (x : N) := a.app (valid P) x = a.zero
def Has (a : Algebra N) (P : Program) (p : N) := ∃ b, Pass a P (a.pair p b)

theorem valid_eq (a : Algebra N) (P : Program) (x : N) :
    a.app (valid P) x = a.apply₂ (step P) x (a.app (History.history (step P)) x) := by
  rw [app,valid,a.run_binary,a.var]
  rfl

end SetLogic.Cert

/-! Characterise successful verification tree by tree in any internal arithmetic
satisfying the hypotheses. Each rule fixes the lengths of its argument and child index
vectors. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

variable (u : Tools a lt) (P : Program)
include u

theorem earlier (x d : N) :
    (ops a lt).mark (a.pair x (a.app (History.history (step P)) x)) d ↔
       lt d x ∧ Pass a P d := by
  rw [Pass,valid_eq]
  exact History.correct u (step P) x d

theorem view (x : N) :
    Pass a P x ↔ ∃ i : Fin P.length, ∃ v t,
      x = node (ops a lt) i.val (P.get i) v t ∧
        ∀ j, Pass a P (kids (ops a lt) (P.get i) v t j) := by
  rw [Pass,valid_eq,apply₂,step,read_check u,B.eval_anyList]
  constructor
  · rintro ⟨i,_,p⟩
    obtain ⟨v,_,t,_,g,m⟩ := (match_clause _ _ _ _).mp p
    exact ⟨i,v,t,g,fun j => ((earlier u P x _).mp (m j)).2⟩
  · rintro ⟨i,v,t,rfl,p⟩
    obtain ⟨l,h,k⟩ := bounds u i.val (P.get i) v t
    refine ⟨i,List.mem_finRange _,(match_clause _ _ _ _).mpr ⟨v,l,t,h,rfl,?_⟩⟩
    exact fun j => (earlier u P _ _).mpr ⟨k j,p j⟩

theorem intro_rule (i : Fin P.length)
    (v : Fin (P.get i).arity → N) (t : Fin (P.get i).args.length → N)
    (h : ∀ j, Pass a P (kids (ops a lt) (P.get i) v t j)) :
    Pass a P (node (ops a lt) i.val (P.get i) v t) :=
  (view u P _).mpr ⟨i,v,t,rfl,h⟩

theorem has_closed : Closed (inputs a lt) P (Has a P) := by
  intro r hr v p
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  let z := P.get i
  have h (j : Fin z.args.length) :
      Has a P ((z.args.get j).eval (ops a lt) v) := by
    rw [same_term]
    exact p _ (z.args.get_mem _)
  rw [← same_term]
  let t := fun j => (h j).choose
  exact ⟨payload (ops a lt) i.val z v t,intro_rule u P i v t (fun j => (h j).choose_spec)⟩

variable {Q : N → Prop}

def ReadsAt (a : Algebra N) (P : Program) (Q : N → Prop) (x : N) :=
  Pass a P x → Q (a.app History.left x)

theorem reads_step (c : Closed (inputs a lt) P Q) (x : N)
    (ih : ∀ d, lt d x → ReadsAt a P Q d) : ReadsAt a P Q x := by
  intro p
  obtain ⟨i,v,t,rfl,k⟩ := (view u P x).mp p
  let z := P.get i
  change Q (a.app History.left (a.pair (z.out.eval (ops a lt) v) _))
  rw [History.left_pair u,same_term]
  apply c z (P.get_mem i) v
  intro b h
  obtain ⟨j,rfl⟩ := List.get_of_mem h
  have w := ih _ ((bounds u i.val (P.get i) v t).2.2 j) (k j)
  change Q (a.app History.left (a.pair ((z.args.get j).eval (ops a lt) v) (t j))) at w
  rwa [History.left_pair u,same_term] at w

theorem read (h : ∀ x, ReadsAt a P Q x) {y} (q : Has a P y) : Q y := by
  obtain ⟨b,u'⟩ := q
  have v := h _ u'
  rwa [History.left_pair u] at v

end SetLogic.Cert

/-! The three numeric pairing equations and definable induction on numbers decompose
every nonzero element of the number domain as a pair. -/
namespace SetLogic.PR.Frame
open Seven.Graph Formula
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)
include f

theorem join_successor (i : Digits M w) : ∃ j k, f.ops.join j k = f.succ i := by
  have p : Express M .bounded (Scope.one Subtype.val)
      (fun i : Digits M w => ∃ j k, f.ops.join j k = i) := by
    apply Express.bex
    apply Express.bex
    apply f.join_def
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Scope.extend_last _ _
  have all (r : Digits M w) : r = f.zero ∨ ∃ j k, f.ops.join j k = r := by
    have z : Express M .bounded (Scope.one Subtype.val)
        (fun i : Digits M w => i = f.zero) := f.zero_expr (Scope.only _)
    refine f.induction (z.or p) (.inl rfl) ?_ r
    rintro l (rfl | ⟨x,y,rfl⟩)
    · exact .inr ⟨f.zero,f.zero,f.pair_law.start⟩
    rcases f.cases x with e | ⟨m,e⟩
    · subst x
      exact .inr ⟨f.succ y,f.zero,f.pair_law.left y⟩
    · subst x
      exact .inr ⟨m,f.succ y,f.pair_law.right m y⟩
  exact (all (f.succ i)).resolve_left (f.succ_ne_zero i)

theorem number_cases (i : Digits M w) : i = f.zero ∨ ∃ j k, f.ops.join j k = i := by
  rcases f.cases i with e | ⟨n,rfl⟩
  · exact .inl e
  · exact .inr (f.join_successor n)

theorem pair_nonempty (x y : D) : f.pair x y ≠ f.zero.val := by
  intro h
  obtain ⟨v,m,_⟩ := f.left_part x y
  exact f.emp v (h ▸ m)

end SetLogic.PR.Frame

/-! Use bounded definability of decoding to collect values and then remove the excess.
The exact image is itself an internal data table in which every internal number has a
value. -/
namespace SetLogic.PR.Frame
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X} (f : Frame M w)
include f

theorem numbered_def {v : X → D} (e : s.available v) :
    Express M .bounded s (fun x => ∃ i, f.expand i = v x) := by
  apply Express.bex
  apply f.expand_bounded
  · exact Scope.extend_last _ _
  · exact Scope.extend_prev _ e

theorem expand_range : ∃ A, ∀ x, M.mem x A ↔ ∃ i, f.expand i = x := by
  have d : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun t : Digits M w × D => f.expand t.1 = t.2) :=
    f.expand_bounded (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
  obtain ⟨B,h⟩ := Express.collect (p := fun i x => f.expand i = x) d f.kp (fun _ => ⟨_,rfl⟩)
  have e : Express M .bounded (Scope.one Subtype.val)
      (fun x : Digits M B => ∃ i, f.expand i = x.val) := f.numbered_def (Scope.only _)
  obtain ⟨A,sub,u⟩ := e.sep f.kp
  refine ⟨A, fun x => ⟨fun p => (u ⟨x,sub x p⟩).mp p, ?_⟩⟩
  rintro ⟨i,rfl⟩
  obtain ⟨_,m,rfl⟩ := h i
  exact (u ⟨f.expand i,m⟩).mpr ⟨i,rfl⟩

theorem expand_data : ∃ A, Horn.Rel.data M.mem A ∧ ∀ x, M.mem x A ↔ ∃ i, f.expand i = x := by
  obtain ⟨A,e⟩ := f.expand_range
  refine ⟨A,?_,e⟩
  intro x h
  obtain ⟨i,rfl⟩ := (e x).mp h
  rcases f.number_cases i with rfl | ⟨j,k,rfl⟩
  · rw [f.expand_zero]
    exact .inl f.emp
  · rw [f.expand_join]
    exact .inr ⟨_,(e _).mpr ⟨j,rfl⟩,_,(e _).mpr ⟨k,rfl⟩,f.paired _ _⟩

theorem expand_located (i : Digits M w) : Horn.Located M.mem (f.expand i) := by
  obtain ⟨A,d,e⟩ := f.expand_data
  exact ⟨A,d,(e _).mpr ⟨i,rfl⟩⟩

end SetLogic.PR.Frame

/-! Internal induction on numbers distinguishes different codes. Each component code
is strictly smaller than the pair code, even in a nonstandard number domain. -/
namespace SetLogic.PR.Frame
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X} (f : Frame M w)
include f

theorem same_expand_def {i j : X → Digits M w}
    (p : s.available (fun x => (i x).val)) (q : s.available (fun x => (j x).val)) :
    Express M .bounded s (fun x => f.expand (i x) = f.expand (j x)) := by
  obtain ⟨A,e⟩ := f.expand_range
  have z : Express M .bounded s (fun x => ∃ v : Digits M A,
      f.expand (i x) = v.val ∧ f.expand (j x) = v.val) := by
    apply Express.bex
    apply Express.and
    · apply f.expand_bounded
      · exact Scope.extend_prev _ p
      · exact Scope.extend_last _ _
    · apply f.expand_bounded
      · exact Scope.extend_prev _ q
      · exact Scope.extend_last _ _
  exact z.transport (fun x => ⟨fun ⟨_,m,n⟩ => m.trans n.symm,
    fun h => ⟨⟨_,(e _).mpr ⟨j x,rfl⟩⟩,h,rfl⟩⟩)

theorem expand_injective : Function.Injective f.expand := by
  let P (i : Digits M w) := ∀ j, f.expand i = f.expand j → i = j
  have d : Express M .bounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.ball
    apply Express.imp
    · apply f.same_expand_def
      · exact Scope.extend_prev _ (Scope.only _)
      · exact Scope.extend_last _ _
    · exact (Express.eq f.ext (Scope.extend_prev _ (Scope.only _))
        (Scope.extend_last _ _)).transport fun _ => Subtype.ext_iff.symm
  have all : ∀ i, P i := by
    apply d.on_digits f.kp
    intro i ih j e
    rcases f.number_cases i with rfl | ⟨m,n,rfl⟩
    · rcases f.number_cases j with rfl | ⟨u,v,rfl⟩
      · rfl
      rw [f.expand_zero,f.expand_join] at e
      exact (f.pair_nonempty _ _ e.symm).elim
    rcases f.number_cases j with rfl | ⟨u,v,rfl⟩
    · rw [f.expand_zero,f.expand_join] at e
      exact (f.pair_nonempty _ _ e).elim
    rw [f.expand_join,f.expand_join] at e
    obtain ⟨p,q⟩ := f.inject e
    exact congr (congrArg f.ops.join (ih m (f.pair_left_lt m n) u p))
      (ih n (f.pair_right_lt m n) v q)
  exact fun {i j} => all i j

end SetLogic.PR.Frame

module

public import IIR.Bounds.Examples

@[expose] public section

/-!
# Rebuilding the earlier chart in the next admissible domain

The chart that supplies the two successive rows can be arbitrarily high.
Using internal induction at all the reachable indices, we only pass earlier
exhibits to the domain where the new certificate is needed.
-/
namespace Stratification.Charts
open SetLogic SetLogic.PR Seven.Graph Seven.Recode Formula IIR.Numeric
variable {D : Type} {M : Model D} {S d x w : D} {A : F 1}

theorem assemble (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (p : Sat M (two d x) (entry A))
    (h : ∀ z, M.mem z x → ∃ y, M.mem y d ∧ Exhibit A M z y) :
    ∃ y, Exhibit A M x y := by
  obtain ⟨S,c,j⟩ := gather a k e d
  apply append k e c (d := d)
  refine ⟨p,?_⟩
  intro z m
  obtain ⟨y,v,u,r,U,l,b,o,q,s⟩ := h z m
  have t := ((readEntry ..).mp p).1.trans
  exact ⟨u,t v r,o,j U (t v l) b o q,s⟩

theorem inside (a : Matrix A) (k : KPRules M) (e : Extensional M)
    {z : D} (p : Interior M d Seven.table) (m : M.mem z d) (i : M.mem x d)
    (q : Sat M (two z x) (entry A))
    (h : ∀ y, M.mem y x → ∃ u, M.mem u z ∧ Exhibit A M y u) :
    ∃ y, M.mem y d ∧ Exhibit A M x y := by
  let x' : Digits M d := ⟨x,i⟩
  let z' : Digits M d := ⟨z,m⟩
  have q' : Sat (onDomain M d) (two z' x') (entry A) := by
    apply (matrix_same (valid a) p.trans _).mpr
    have u : Subtype.val ∘ (Fin.elim0 : Fin 0 → Digits M d) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [two,one,Horn.cons_map,Horn.cons_map,u]
    exact q
  have h' (y : Digits M d) (r : (onDomain M d).mem y x') :
      ∃ u, M.mem u.val z ∧ Exhibit A (onDomain M d) y u := by
    obtain ⟨u,v,l⟩ := h y.val r
    let u' : Digits M d := ⟨u,p.trans m v⟩
    exact ⟨u',v,(absolute (dExhibit a) e p.trans (two u' y)).mpr l⟩
  obtain ⟨y,g⟩ := assemble a ((kp_rules _).mp (Seven.all_KP k e p))
    (ext_domain e p.trans) q' h'
  exact ⟨y.val,y.property,(absolute (dExhibit a) e p.trans (two y x')).mp g⟩

def Prepared (A : F 1) (M : Model D) (w x : D) :=
  M.mem x w → ∀ S d, Chart A M S → row M.mem S d x →
    ∀ z, M.mem z x → ∃ y, M.mem y d ∧ Exhibit A M z y

def dPrepared (a : Matrix A) : Defines .unbounded (n := 2)
    (fun _ M ρ => Prepared A M (ρ 1) (ρ 0)) := by
  unfold Prepared
  formula_step
  · repeat' formula_step
  apply Defines.all
  apply Defines.all
  apply Defines.weaken
  unfold Exhibit
  repeat' first | apply atChart a | apply dRow | formula_step

theorem prepare (a : Matrix A) (f : Frame M w) : ∀ x, Prepared A M w x := by
  apply (dPrepared a).induction f.kp f.ext (one w)
  intro x ih i S d c r z m
  obtain ⟨u,v⟩ := get c f.ext r
  have p := ((readEntry ..).mp u).1
  obtain ⟨l,j,g⟩ := v z m
  obtain ⟨b,_⟩ := holdsDigits f p.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext p))
  have zw := f.nat.trans i m
  exact inside a f.kp f.ext p j (p.trans b zw) (get c f.ext g).1
    (ih z m zw S l c g)

theorem uniform (a : Matrix A) (f : Frame M w) (p : TrueIn M (sentence a))
    (i : Digits M w) :
    ∃ d, Interior M d Seven.table ∧
      (∃ z, M.mem z d ∧ Interior M z Seven.table) ∧
      ∃ y, M.mem y d ∧ Exhibit A M i.val y := by
  obtain ⟨v,b,o,s⟩ := (meaning a f.ext).mp p
  obtain rfl := Origin.omega_unique f.kp f.ext o ((Origin.natural_iff f.kp f.ext).mp f.nat)
  obtain ⟨_,_,d,_,S,_,c,r⟩ := s _ (f.succ i).property
  obtain ⟨u,t⟩ := get c f.ext r
  have m := (f.correct.next i).1
  obtain ⟨z,l,h⟩ := t _ m
  exact ⟨d,((readEntry ..).mp u).1,⟨z,l,((readEntry ..).mp (get c f.ext h).1).1⟩,
    prepare a f _ (f.succ i).property S d c r _ m⟩

end Stratification.Charts

/-!
# Externally finite tails as an increasing union

The first domain must pass a bounded formula. Later domains only need
the fixed admissibility test. Every derivation, with all its cuts, is
contained in one of the external stages.
-/
namespace Stratification.Tails
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n i j : Nat} {A : F 1} {Γ : Seq n}

def formula (A : F 1) : Nat → F 1
  | 0 => A
  | i+1 => .and (inside 0 Seven.table) (bex 0 (ren (fun _ => 0) (formula A i)))

def demand (A : F 1) (i : Nat) : F 0 := .ex (formula A i)
def stage (A : F 1) (i : Nat) := Increment.theory (demand A i)
def theory (A : F 1) : AxSet := fun C => ∃ i, stage A i C

theorem valid (a : Matrix A) (i : Nat) : Matrix (formula A i) := by
  induction i with
  | zero => exact a
  | succ _ h => exact .both (matrix_inside ..) (.some (h.rename _))

theorem pure (a : Matrix A) {C : F 0} (p : theory A C) : Pure C := by
  obtain ⟨i,h⟩ := p
  exact Increment.pure (.some (valid a i).pure) h

theorem read (A : F 1) (i : Nat) (x : D) :
    Sat M (one x) (formula A i) ↔
      Finite.Tower M (fun y => Sat M (one y) A) (fun y => Interior M y Seven.table) i x := by
  induction i generalizing x with
  | zero => exact Iff.rfl
  | succ j ih =>
    rw [formula,Sat,sat_inside,sat_bex,Finite.Tower]
    refine and_congr_right' (exists_congr fun y => and_congr_right' ?_)
    rw [sat_ren]
    have e : cons y (one x) ∘ (fun _ : Fin 1 => 0) = one y :=
      funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [e,ih]

theorem meaning (A : F 1) (i : Nat) :
    TrueIn M (demand A i) ↔ ∃ d, Finite.Tower M (fun y => Sat M (one y) A)
        (fun y => Interior M y Seven.table) i d :=
  exists_congr (read A i)

theorem advance (h : i ≤ j) (p : Deriv (stage A i) Γ) : Deriv (stage A j) Γ := by
  apply p.replace
  intro C c
  cases c with
  | base a => exact ax_theorem (.base a)
  | step =>
    apply complete
    intro M t
    obtain ⟨_,d⟩ := (meaning ..).mp (t .step)
    exact (meaning ..).mpr (Finite.Tower.shorten d h)

theorem finite (p : Deriv (theory A) Γ) : ∃ i, Deriv (stage A i) Γ := by
  induction p with
  | init C => exact ⟨0,.init C⟩
  | ax c =>
    obtain ⟨i,b⟩ := c
    exact ⟨i,.ax b⟩
  | sub l _ h =>
    obtain ⟨i,b⟩ := h
    exact ⟨i,.sub l b⟩
  | cut C _ _ h g =>
    obtain ⟨i,b⟩ := h
    obtain ⟨j,c⟩ := g
    exact ⟨max i j,.cut C (advance (Nat.le_max_left ..) b) (advance (Nat.le_max_right ..) c)⟩
  | and _ _ h g =>
    obtain ⟨i,b⟩ := h
    obtain ⟨j,c⟩ := g
    exact ⟨max i j,.and (advance (Nat.le_max_left ..) b) (advance (Nat.le_max_right ..) c)⟩
  | or _ h =>
    obtain ⟨i,b⟩ := h
    exact ⟨i,.or b⟩
  | all _ h =>
    obtain ⟨i,b⟩ := h
    exact ⟨i,.all b⟩
  | ex B x _ h =>
    obtain ⟨i,b⟩ := h
    exact ⟨i,.ex B x b⟩
  | fresh _ h =>
    obtain ⟨i,b⟩ := h
    exact ⟨i,.fresh b⟩

theorem upper (a : Matrix A) (p : Deriv (theory A) Γ) :
    Deriv (Increment.theory (Charts.sentence a)) Γ := by
  apply p.replace
  rintro _ ⟨i,g⟩
  cases g with
  | base b => exact ax_theorem (.base b)
  | step =>
    apply complete_extensional (.base .extAx) (Increment.pure (Charts.pure _))
      (.some (valid a i).pure)
    intro D M e t
    have k := Increment.base_kp t
    obtain ⟨w,o⟩ := Origin.has_natural k e
    exact (meaning ..).mpr (Charts.layers a ⟨k,e,o⟩ (t .step) i)

end Stratification.Tails

/-!
# A single bounded bottom condition for all the external heights

Adapted from IIR.FiniteTargetGuard, IIR.FiniteTargetGuard, IIR.FiniteTargetBack.
-/
namespace Stratification.Tails
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D : Type} {M : Model D} {d w : D} {A : F 1} (cert : Matrix A)

open Uniform PR.Arith IIR.FiniteTarget

def gate : F 1 := .ex (Charts.dExhibit cert).form
def rule : F 2 := imp (wk (gate cert)) (ren (fun _ => 0) Action.L)
def framed (n k : Nat) : F 0 := .all (.or (reject n) (.all (.or (reject k) (rule cert))))

theorem pure_gate : SetLogic.Pure (gate cert) := .some (Charts.dExhibit cert).valid.pure
theorem pure_rule : SetLogic.Pure (rule cert) := .imp ((pure_gate cert).rename _) (Action.pure_L.rename _)

theorem pure_framed (n k : Nat) : SetLogic.Pure (framed cert n k) :=
  .each (.join (pure_reject _) (.each (.join (pure_reject _) (pure_rule cert))))

theorem gate_read (e : Extensional M) (ρ : Fin 1 → D) :
    Sat M ρ (gate cert) ↔ ∃ y, Charts.Exhibit A M (ρ 0) y :=
  exists_congr fun y => (Charts.dExhibit cert).spec M e (cons y ρ)

theorem from_gate (f : Frame M w) (i : Nat) (ρ : Fin 1 → D)
    (h : ¬ Sat M ρ (reject i)) (p : Sat M ρ (gate cert)) : TrueIn M (demand A i) := by
  obtain ⟨_,d,_,_,_,c,r⟩ := (gate_read cert f.ext ρ).mp p
  rw [IIR.FiniteTarget.digits f i ρ h] at r
  exact (meaning ..).mpr ⟨d,Charts.down f c i r⟩

theorem front (i : Nat) {q : PR 2} (u : Provable (stage A i) (PR.WF q)) :
    Provable KP (framed cert i (Action.compile q)) := by
  apply complete_extensional .extAx (fun _ => KP.pure) (pure_framed cert ..)
  intro D M e t
  have k := (kp_rules M).mp t
  letI : Nonempty D := k.nonempty
  obtain ⟨w,v⟩ := Origin.has_natural k e
  let f : Frame M w := ⟨k,e,v⟩
  intro z
  by_cases h : Sat M (cons z Fin.elim0) (reject i)
  · exact .inl h
  right
  intro x
  rw [Sat]
  by_cases a : Sat M (cons x (cons z Fin.elim0)) (reject (Action.compile q))
  · exact .inl a
  right
  rw [rule,sat_imp,sat_wk,sat_ren]
  intro j
  have p : Models M (stage A i) := by
    intro A r
    cases r with
    | base g => exact t g
    | step => exact from_gate cert f i _ h j
  exact Action.wf_L k e q (sound p u) _ (fun _ g m => read_reject g _ (cons x (cons z Fin.elim0)) m a)

open Horn Uniform Truth

theorem back (r : World M d) {i k : D} (m : M.mem i d) (b : M.mem k d)
    (g : ∃ y, M.mem y d ∧ Charts.Exhibit A M i y)
    (v : Eval M.mem d (r.code (rule cert)) (r.pair k (r.pair i r.zero))) :
    Scoped M d (Algebra.single k) Action.L := by
  rw [push_scope r (pure_rule cert) b (r.pair_mem m r.zero_mem),rule,
    scoped_imp,scoped_wk,scoped_ren] at v
  have u : cons k (Subtype.val ∘ r.projectEnv (n := 1) (r.pair i r.zero)) ∘
      (fun _ : Fin 1 => 0) = Algebra.single k := by
    funext j
    have : j = 0 := by omega
    subst j
    rfl
  rw [u] at v
  apply v
  obtain ⟨y,p,q⟩ := g
  refine ⟨y,p,?_⟩
  let ρ := Subtype.val ∘ r.projectEnv (n := 1) (r.pair i r.zero)
  have t : Members M d ρ := fun a => (r.projectEnv _ a).property
  rw [(Charts.dExhibit cert).valid.absolute r.part.trans (t.extend p),
    (Charts.dExhibit cert).spec M r.ext]
  change Charts.Exhibit A M (ρ 0) y
  have a : ρ 0 = i := r.get_zero m r.zero_mem
  exact a.symm ▸ q

end
end Stratification.Tails

/-!
# A primitive recursive header for any outer admissible tail

Adapted from IIR.FiniteTargetPattern, IIR.FiniteTargetHeader.
-/
namespace Stratification.Tails
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D : Type} {M : Model D} {d w : D} {A : F 1} (cert : Matrix A)

open Uniform Horn Test PR.Arith IIR.FiniteTarget
variable {N : Type} {m : Nat}

def pattern (n k : Pat m) := Raw.derive Raw.z
  (Raw.one (Raw.every (Raw.either n (Raw.every (Raw.either k (Raw.form (rule cert)))))))

def stamp (a : Ops N) (n k : N) :=
  (ofPat (pattern cert (.var 0) (.var 1))).eval a (args n k)

def packStamp (n k : Tm m) :=
  (ofPat (pattern cert (.var (0 : Fin 2)) (.var 1))).sub (args n k)

theorem pack (a : Ops N) (v : Fin m → N) (i j : Tm m) :
    (packStamp cert i j).eval a v = stamp cert a (i.eval a v) (j.eval a v) := by
  rw [packStamp,Tm.eval_sub,Algebra.args_eq (fun q => (args i j q).eval a v)]
  rfl

theorem stamp_nat (i k : Nat) :
    stamp cert usual (numCode i) (numCode k) = encode (Raw.target [framed cert i k]) := by
  let v := args (Raw.form (k := 0) (reject (n := 0) i))
    (Raw.form (k := 0) (reject (n := 0) k))
  have e : Horn.eval v (pattern cert (.var 0) (.var 1)) = Raw.target [framed cert i k] := by
    simp only [pattern,Raw.target,Raw.derive,Raw.fact,Raw.z,Raw.one,Raw.every,Raw.either,
      Raw.tag,Horn.eval,Rules.eval_lit,Rules.eval_form]
    change pattern cert (Raw.form (reject (n := 0) i)) (Raw.form (reject (n := 0) k)) =
      pattern cert (Raw.form (reject (n := 0) i)) (Raw.form (reject (n := 1) k))
    rw [reject_shape 1 k]
  have q := encode_eval v (pattern cert (.var 0) (.var 1))
  rw [e, Algebra.args_eq (fun j => encode (v j))] at q
  exact q.symm

theorem read_stamp (f : Frame M w) (r : World M d) (i k : Digits M w) :
    f.expand (stamp cert f.ops i k) = r.fact 15 (r.pair r.zero
      (r.pair (r.tag 6 (r.tag 3 (f.expand i) (r.tag 6
        (r.tag 3 (f.expand k) (r.code (rule cert))) r.zero)) r.zero) r.zero)) := by
  rw [stamp,expanded f r]
  simp only [pattern,Raw.derive,Raw.one,Raw.fact,Raw.every,Raw.either,
    Raw.tag,Raw.z,World.put,World.put_lit,World.put_form]
  rfl

def pass : Test.B 2 :=
  .some (.var 1) (.some (.var 2) (.some (.var 3)
    (.both (checkpoint quoted (.var 4) (.join (.var 2) (.var 1)))
      (.both (checkpoint quoted (.var 4) (.join (.var 3) (.var 0)))
        (checkpoint ledger (.var 4) (packStamp cert (.var 1) (.var 0)))))))

theorem read_pass (a : Ops N) (k t : N) :
    Line.header (pass cert) a k t ↔
    ∃ i, a.less i t ∧ ∃ u, a.less u t ∧ ∃ v, a.less v t ∧
      (hit quoted).eval a (args t (a.join i u)) ∧
      (hit quoted).eval a (args t (a.join k v)) ∧
      (hit ledger).eval a (args t (stamp cert a u v)) := by
  rw [Line.header,pass]
  rw [B.eval]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rw [B.eval]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  rw [B.eval]
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  rw [B.eval,B.eval,read_checkpoint,read_checkpoint,read_checkpoint,pack]
  rfl

theorem eventual {i k : Nat} (p : Provable KP (framed cert i k)) :
    ∃ u, ∀ t ≥ u, Line.header (pass cert) usual k t := by
  have h : Provable (Increment.theory SetLogic.infAx) (framed cert i k) :=
    p.replace fun _ j => ax_theorem (.base j)
  obtain ⟨s,a⟩ := eventually_hit (quote_success i)
  obtain ⟨r,b⟩ := eventually_hit (quote_success k)
  obtain ⟨j,d⟩ := eventually_hit (encoded ((Increment.checker _ [framed cert i k]).mpr h))
  refine ⟨s+r+j+i+numCode i+numCode k+1, ?_⟩
  intro t l
  apply (read_pass cert usual k t).mpr
  refine ⟨i, show i < t by omega, numCode i, show numCode i < t by omega,
    numCode k, show numCode k < t by omega, a t (by omega), b t (by omega), ?_⟩
  rw [stamp_nat]
  exact d t (by omega)

end
end Stratification.Tails

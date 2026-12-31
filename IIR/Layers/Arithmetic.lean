module

public import IIR.Beth.Substitution

@[expose] public section

set_option autoImplicit false

/-! At a limit discard the initial entries and the ordinary types. Each remaining
valid code at this level must have passed a validity test at an earlier stage. No
separate proof of a partial equivalence relation is required there. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

variable {f : Frame M w} {r₀ : Run M w (machine f)}
variable {A : Type} {μ : Machine A} {x y k : A} {U : Predicate A}

private theorem old (y : Closed μ U) (p : Rules A) (v : (base μ p).valid U k)
    (h : ¬ Has μ U k) : Additional μ k := by
  rcases v with rfl|rfl|⟨a,b,rfl,e⟩|⟨a,b,rfl,e⟩|⟨a,x,y',rfl,s,t,u⟩|⟨d,_⟩
  · exact False.elim (h y.unit)
  · exact False.elim (h y.bit)
  · exact False.elim (h (y.product e))
  · exact False.elim (h (y.sum e))
  · exact False.elim (h (y.path s t u))
  exact d

theorem keyRelease (g : r.rules = base m (rules m))
    (o : Origin.Ordinal M a) (i : M.mem b a) {p : Key (Digits M w)}
    (u : Sealed m (r.state b) p) (z : Digits M w) :
    Has m (r.state a) (p.type m z) := by
  have k : Additional m (p.type m z) := Or.inr ⟨_,rfl⟩
  apply r.accept o i
  rw [g,Grants,moreYes _ _ _ k,moreRel _ _ _ k,keyValid,keyRelation]
  exact ⟨u,u.2.per z⟩

section
variable (g : r₀.rules = base (machine f) (rules (machine f)))
variable (t : Basic (actual f) r₀.seed)
variable (l : Limit r₀ a)
include g t l

end

end
end IIR.Reduce

/-! In any model a closed table contains the graph of every standard program at all
internal numerical inputs. Induction on the internal first argument uses a bounded
value test with the table, tail vector, fixed program and number domain as parameters. -/
namespace SetLogic.Action
open PR Test
variable {N D : Type} {M : Model D} {w G B : D} {f : Frame M w} {n m : Nat}
    {a : Ops (Digits M w)} {b : Ops N} {Q : N → Prop}

theorem in_position (h : Closed b action Q) (v : Fin n → N) (i : Fin n) :
    Q (cell b (position b i) (pack b v) (v i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact discharge h (.left _ _)
    | succ i => exact discharge h (.apply (discharge h (.right _ _)) (ih (fun j => v j.succ) i))

theorem in_vector (h : Closed b action Q) (x : N) (g y : Fin m → N)
    (r : ∀ i, Q (cell b (g i) x (y i))) : Q (cell b (vectorOp b g) x (pack b y)) := by
  induction m with
  | zero => exact discharge h (.nil _)
  | succ m ih => exact discharge h (.pair (r 0)
      (ih (fun i => g i.succ) (fun i => y i.succ) (fun i => r i.succ)))

theorem contains_digit {r : Vec M w (n+1) → Digits M w} (h : Frame.Numeric M w r)
    (B : D) (v : Vec M w n) : Small M w (fun i => M.mem (r (cons i v)).val B) := by
  let c : Scope D (Digits M w) := Scope.one Subtype.val
  have u (j : Fin (n+1)) : c.available (fun i => (cons i v j).val) := by
    cases j using Fin.cases with
    | zero => exact .inl rfl
    | succ k => exact c.const (v k).val
  have e : Small M w (fun i => ∃ y : Digits M w, r (cons i v) = y ∧ M.mem y.val B) := by
    apply Express.bex
    apply Express.and
    · exact h (fun x => cons x.1 v) Prod.snd (fun i => Scope.extend_prev _ (u i))
        (Scope.extend_last _ _)
    · exact Express.mem (Scope.extend_last _ _) (Scope.const _ B)
  exact e.transport fun _ => by simp

theorem entry_numeric (d : Given f a G) (q : PR n) :
    Frame.Numeric M w (fun v => cell a (emit a q) (pack a v) (f.arithmetic.run q v)) := by
  have u : Frame.Numeric M w (fun v => a.join (pack a v) (f.arithmetic.run q v)) :=
    numJoin d (r := pack a) (t := f.arithmetic.run q) (numPack d) (f.calculate q).spec
  intro X s v b p h
  exact numJoin d (s := s) (r := fun _ => emit a q) (t := fun v => a.join (pack a v) (f.arithmetic.run q v))
    (numConst f _) u v b p h

theorem includes_emit (d : Given f a G) (h : Closed a action (fun x => M.mem x.val B))
    (q : PR n) (v : Vec M w n) :
    M.mem (cell a (emit a q) (pack a v) (f.arithmetic.run q v)).val B := by
  let H := fun z : Digits M w => M.mem z.val B
  change H (cell a (emit a q) (pack a v) (f.arithmetic.run q v))
  change Closed a action H at h
  induction q with
  | null =>
    rw [f.arithmetic.null, show f.arithmetic.zero = a.zero from d.zero.symm]
    exact discharge h (.nil _)
  | next =>
    rw [f.arithmetic.next, show f.arithmetic.succ = a.succ from d.succ.symm]
    exact discharge h (.apply (discharge h (.left _ _)) (discharge h (.next _)))
  | var i =>
    rw [f.arithmetic.var]
    exact in_position h v i
  | comp p gs hp hg =>
    rw [f.arithmetic.comp]
    exact discharge h (.apply
      (in_vector h (pack a v) (fun i => emit a (gs i)) (fun i => f.arithmetic.run (gs i) v)
        (fun i => hg i v)) (hp _))
  | @prec k z s hz hs =>
    let x : Vec M w k := fun i => v i.succ
    let r (v : Vec M w (k+1)) := cell a (emit a (.prec z s)) (pack a v)
      (f.arithmetic.run (.prec z s) v)
    have all (i : Digits M w) : H (r (cons i x)) := by
      refine f.induction (contains_digit (r := r) (entry_numeric d _) B x) ?_ ?_ i
      · unfold r
        rw [show f.zero = f.arithmetic.zero from rfl, f.arithmetic.base, pack_cons,
          show f.arithmetic.zero = a.zero from d.zero.symm]
        exact discharge (Q := H) h (.base (q := emit a s) (hz x))
      · intro l ih
        unfold r at ih ⊢
        rw [show f.succ = f.arithmetic.succ from rfl, f.arithmetic.step, pack_cons,
          show f.arithmetic.succ = a.succ from d.succ.symm]
        exact discharge (Q := H) h (.step (p := emit a z) (q := emit a s) (i := l) (x := pack a x)
          (y := f.arithmetic.run (.prec z s) (cons l x)) ih
          (hs (cons l (cons (f.arithmetic.run (.prec z s) (cons l x)) x))))
    have k0 := all (v 0)
    rw [show cons (v 0) x = v from PR.Arith.uncons v] at k0
    exact k0

theorem read_induction (d : Given f a G) (j : Law a) (q : PR 2)
    (h : Serves a (f.numeral (compile q))) : SetInduction M w (f.arithmetic.rel q) := by
  obtain ⟨B, c, ind⟩ := h
  intro X sub prog
  apply ind X sub
  intro x ih
  apply prog x
  intro y r
  have e : f.arithmetic.run q (args y x) = a.zero := r.trans d.zero.symm
  have m := includes_emit d c q (args y x)
  rw [emit_numeral d j, e] at m
  exact ih y m

end SetLogic.Action

/-! Lift the well-foundedness sentence for the same primitive recursive relation out
of a transitive recursively Mahlo set. A rank table in the subdomain allows the
ambient domain to have more subsets. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

open PR Numeric
variable {w : D} {h : M.mem w d}

theorem rel_down (f : Frame M w) (u : Frame (onDomain M d) ⟨w,h⟩)
    (t : Transitive M d) (q : PR 2) (x y : Digits M w) :
    u.arithmetic.rel q (down t h y) (down t h x) ↔ f.arithmetic.rel q y x := by
  have a := sameRun f u t q (args y x)
  have z := sameRun f u t (.null (n := 2)) (args y x)
  rw [u.arithmetic.null,f.arithmetic.null] at z
  rw [args_down] at a
  rw [Algebra.rel, a, z, (down_inj t).eq_iff]
  rfl

theorem transfer_set (f : Frame M w) (t : Transitive M d)
    (u : Frame (onDomain M d) ⟨w,h⟩) (q : PR 2)
    (g : TrueIn (onDomain M d) (WF q)) :
    ∀ Y, M.mem Y d → Frame.ForSet (f.arithmetic.rel q) Y := by
  intro Y b s p x
  have z := use_wf u.correct g
  refine z ⟨Y,b⟩ (fun x i => s x.val i) ?_ (down t h x)
  intro a e
  exact p (forget a) (fun y j => e (down t h y) ((rel_down f u t q (forget a) y).mpr j))

theorem upward (k : KPRules M) (e : Extensional M) (i : mahlo M d)
    {q : PR 2} (b : TrueIn (onDomain M d) (WF q)) : TrueIn M (WF q) := by
  have s := (domain_iff k e).mpr i
  apply (wf_arithmetic k e q).mpr
  intro w f
  obtain ⟨m,u⟩ := holdsDigits f i.1 (s.kp k e)
  obtain ⟨a,g,t,j⟩ := FiniteTarget.cover_once f w s m
  obtain ⟨l,v⟩ := holdsDigits f t.trans ((kp_rules _).mp (Seven.all_KP k e t))
  exact FiniteTarget.ascend f i.1 m u g t.trans l v (Access.real f q)
    (Access.inside f i.1 m q u) (Access.inside f t.trans l q v)
    (transfer_set f i.1 u q b)

end RecursiveMahlo

end IIR

/-! Use KP, KPl or KPM as the ambient theory. The number i counts recursively Mahlo
sets inside that universe and can be zero. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

def cover (L : Fragment) : F 0 :=
  .all (.ex (.and (.mem 1 0) (inside 0 L)))

inductive KPl : AxSet where
  | base {a : F 0} : KP a → KPl a
  | limit (L : Fragment) : KPl (cover L)

inductive add (B : AxSet) (i : Nat) : AxSet where
  | base {a : F 0} : B a → add B i a
  | layers {k : Nat} (e : i = k+1) (L : Part) : add B i (demand k L)

def union (B : AxSet) : AxSet := fun a => ∃ i, add B i a

theorem KPl.pure {a : F 0} (h : KPl a) : Pure a := by
  cases h with
  | base k => exact k.pure
  | limit L => exact .each (.some (.both .pos (matrix_inside ..).pure))

theorem add.pure {B : AxSet} (b : ∀ c, B c → Pure c) (i : Nat) :
    ∀ c, add B i c → Pure c := by
  intro c a
  cases a with
  | base t => exact b c t
  | layers _ L => exact pure_demand _ _

theorem coverage (L : Fragment) :
    TrueIn M (cover L) ↔ ∀ x, ∃ d, M.mem x d ∧ Interior M d L := by
  simp only [cover,TrueIn,Sat,sat_inside,cons_zero]
  rfl

theorem limit (e : Extensional M) :
    Models M KPl ↔ Models M KP ∧ ∀ x, ∃ d, M.mem x d ∧ admissible M d := by
  constructor
  · intro a
    have b : Models M KP := fun _ v => a (.base v)
    refine ⟨b,fun x => ?_⟩
    obtain ⟨d,p,t⟩ := (coverage _).mp (a (.limit Seven.table)) x
    exact ⟨d,p,t.trans,Seven.all_KP ((kp_rules _).mp b) e t⟩
  · rintro ⟨b,t⟩ c h
    cases h with
    | base k => exact b k
    | limit L =>
      refine (coverage _).mpr fun x => ?_
      obtain ⟨d,p,i⟩ := t x
      exact ⟨d,p,i.interior L⟩

theorem weaker {a : F 0} (g : KPl a) : Provable KPM a := by
  cases g with
  | base b => exact ax_theorem (.base b)
  | limit L =>
    apply complete_extensional (.base .extAx) (fun _ h => h.pure) (KPl.pure (.limit L))
    intro D M e q
    apply (coverage _).mpr
    intro x
    have u := unary ((models e).mp q).2 FiniteTarget.emptyQuery
    obtain ⟨d,h⟩ := (Seven.sat_action _).mp u x (fun y => ⟨y,Classical.em _⟩)
    obtain ⟨p,i,_⟩ := (Seven.sat_conclusion _).mp h
    exact ⟨d,p,Seven.all_fragments ((kp_rules _).mp ((models e).mp q).1) e i L⟩

variable {B C : AxSet} {i k : Nat} {Γ : Seq n}

theorem mono (v : ∀ {a}, B a → Provable C a) (t : SetLogic.Deriv (add B i) Γ) :
    SetLogic.Deriv (add C i) Γ := by
  apply t.replace
  intro a g
  cases g with
  | base z => exact (v z).replace fun _ r => ax_theorem (.base r)
  | layers h L => exact ax_theorem (.layers h L)

theorem atZero :
    SetLogic.Deriv (add B 0) Γ ↔ SetLogic.Deriv B Γ := by
  refine ⟨fun t => t.replace ?_,fun t => t.replace fun _ h => ax_theorem (.base h)⟩
  intro _ a
  cases a with
  | base u => exact ax_theorem u
  | layers e _ => cases e

theorem atSucc :
    SetLogic.Deriv (add KP (k+1)) Γ ↔ SetLogic.Deriv (stage k) Γ := by
  constructor
  · intro t
    apply t.replace
    intro a h
    cases h with
    | base b => exact ax_theorem (.base b)
    | layers h L =>
      cases h
      exact ax_theorem (.levels L)
  · intro t
    apply t.replace
    intro a h
    cases h with
    | base b => exact ax_theorem (.base b)
    | levels L => exact ax_theorem (.layers rfl L)

end RecursiveMahlo

end IIR

/-! When the ambient universe also satisfies KPM, a single pure axiom suffices for all
the proofs at this level. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

def capped : Nat → F 0
  | 0 => Triple.universal.rule
  | k+1 => .and Triple.universal.rule (FiniteTarget.sentence k)

def compact (k : Nat) := Increment.theory (capped k)

theorem pureCap (k : Nat) : Pure (capped k) := by
  cases k with
  | zero => exact Triple.universal.pure_rule
  | succ i => exact .both Triple.universal.pure_rule (FiniteTarget.pure i)

theorem cap_valid (i : Nat) (e : Extensional M) :
    Models M (add KPM i) ↔ Models M (compact i) := by
  constructor
  · intro t
    have y : Models M KPM := fun _ a => t (.base a)
    have p : Models M KP := fun _ a => y (.base a)
    have h := (single ((kp_rules _).mp p) e).mpr y
    intro a r
    cases r with
    | base b => exact p b
    | step =>
      cases i with
      | zero => exact h
      | succ i => exact ⟨h,to_old i (t (.layers rfl fixedPart))⟩
  · intro t
    have k := Increment.base_kp t
    intro a p
    cases p with
    | base b =>
      apply (single k e).mp _ b
      cases i with
      | zero => exact t .step
      | succ i => exact (t .step).1
    | layers r l =>
      subst i
      exact to_list _ k e (t .step).2 l

theorem equivalent (i : Nat) {Γ : Seq n} :
    SetLogic.Deriv (add KPM i) Γ ↔ SetLogic.Deriv (compact i) Γ := by
  constructor
  · intro t
    apply t.replace
    intro a p
    apply complete_extensional (.base .extAx) (Increment.pure (pureCap i))
      (add.pure (fun _ h => KPM.pure h) _ _ p)
    exact fun _ e m => (cap_valid i e).mpr m p
  · intro t
    apply t.replace
    intro a p
    apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ h => KPM.pure h) _)
      (Increment.pure (pureCap i) p)
    exact fun _ e m => (cap_valid i e).mp m p

theorem capped_inside {i : Nat} (t : Heights.Nested M i d) :
    Heights.Domain M d ∧ Within M d (capped i) := by
  cases i with
  | zero => exact ⟨t,t.2⟩
  | succ i =>
    obtain ⟨a,b⟩ := FiniteTarget.inside_previous t
    exact ⟨a,a.2,b⟩

open PR
theorem proof_up {i : Nat} {q : PR 2}
    (p : Provable (add KPM i) (WF q)) : Provable (stage i) (WF q) := by
  apply (same_stage ..).mpr
  apply complete_extensional (.base .extAx) (Increment.pure (FiniteTarget.pure i)) (pure_wf q)
  intro D M e t
  have k := Increment.base_kp t
  obtain ⟨d,v⟩ := (FiniteTarget.meaning ..).mp (t .step)
  obtain ⟨m,l⟩ := capped_inside v
  have r : Models (onDomain M d) (compact i) := by
    intro a b
    cases b with
    | base f => exact Seven.all_KP k e m.1 f
    | step => exact (true_domain ..).mpr l
  letI := (m.kp k e).nonempty
  exact upward k e ((domain_iff k e).mp m) (sound r ((equivalent i).mp p))

end RecursiveMahlo

end IIR

/-! At fixed length i, the variants with ambient KPl and KPM lie strictly between KP
with i recursively Mahlo sets and KP with i+1 such sets. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

open Ordinal PR
variable {k : Nat}

theorem capOrder (k : Nat) :
    L (FiniteTarget.theory k) (Increment.order (capped k)) := by
  refine ⟨Increment.ordered _,Increment.paid (FiniteTarget.pure k) _ _ ?_⟩
  intro D M w f a q b r
  obtain ⟨d,h⟩ := (FiniteTarget.meaning ..).mp a
  obtain ⟨i,c⟩ := capped_inside h
  obtain ⟨m,_⟩ := Numeric.holdsDigits f i.1.trans (i.kp f.kp f.ext)
  exact FiniteTarget.funded f i (Increment.pay f ⟨f.kp,f.ext,i.1⟩ (pureCap k) c m r)

theorem stage_value (k : Nat) : o (stage k) = o (FiniteTarget.theory k) :=
  compare (same_stage k)

theorem cap_strict (k : Nat) : o (add KPM k) < o (stage k) := by
  rw [stage_value,compare (fun _ => equivalent k)]
  have p := capOrder k
  have w := HC.small_reliable Origin.original _ ⟨p.1,Heights.move (FiniteTarget.into p.2)⟩
  exact gap _ p (Increment.top _) (Increment.includes (pureCap k)) w

theorem first : o KPM < o (stage 0) := by
  rw [← compare (fun _ => atZero (B := KPM))]
  exact cap_strict 0

end RecursiveMahlo

end IIR

/-! Every choice of ambient theory between KP and KPM gives the same primitive
recursive well-foundedness sentences on taking the union over all standard finite
heights. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

open PR Ordinal
variable {B C : AxSet} {i j : Nat} {Γ : Seq n}

def leProof (B C : AxSet) := ∀ {a : F 0}, B a → Provable C a

theorem addProof (a : leProof B C) (p : SetLogic.Deriv (union B) Γ) : SetLogic.Deriv (union C) Γ := by
  apply p.replace
  rintro _ ⟨k,h⟩
  exact (mono a (ax_theorem h)).replace fun _ v => ax_theorem (show union C _ from ⟨k,v⟩)

theorem advance (up : leProof KP B) (e : i ≤ j) (p : SetLogic.Deriv (add B i) Γ) :
    SetLogic.Deriv (add B j) Γ := by
  apply p.replace
  intro a h
  cases h with
  | base v => exact ax_theorem (.base v)
  | @layers k e' L =>
    subst i
    cases j with
    | zero => cases e
    | succ j =>
      have b := Nat.le_of_succ_le_succ e
      have v := (same_stage k _).mp (ax_theorem (stage.levels L))
      exact mono up (atSucc.mpr ((same_stage ..).mpr (FiniteTarget.step b v)))

theorem bounded_use (up : leProof KP B) (p : SetLogic.Deriv (union B) Γ) :
    ∃ i, SetLogic.Deriv (add B i) Γ := by
  induction p with
  | init A => exact ⟨0,.init A⟩
  | ax r =>
    obtain ⟨i,a⟩ := r
    exact ⟨i,.ax a⟩
  | sub e _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.sub e a⟩
  | cut A _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.cut A (advance up (Nat.le_max_left ..) a) (advance up (Nat.le_max_right ..) b)⟩
  | and _ _ h j =>
    obtain ⟨i,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max i l,.and (advance up (Nat.le_max_left ..) a) (advance up (Nat.le_max_right ..) b)⟩
  | or _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.or a⟩
  | all _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.all a⟩
  | ex A x _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.ex A x a⟩
  | fresh _ h =>
    obtain ⟨i,a⟩ := h
    exact ⟨i,.fresh a⟩

theorem at_union (Γ : Seq n) : SetLogic.Deriv (union KP) Γ ↔ SetLogic.Deriv external Γ := by
  constructor
  · intro p
    obtain ⟨i,h⟩ := bounded_use (fun a => ax_theorem a) p
    cases i with
    | zero => exact (atZero.mp h).replace fun _ a => ax_theorem (show external _ from ⟨0,.base a⟩)
    | succ i => exact lift_stage (atSucc.mp h)
  · intro p
    obtain ⟨i,h⟩ := (finite _).mp p
    exact (atSucc.mpr h).replace fun _ a => ax_theorem (show union KP _ from ⟨i+1,a⟩)

theorem rise : leProof KP KPM := fun a => ax_theorem (.base a)

theorem all_codes (a : leProof KP B) (b : leProof B KPM) (q : PR 2) :
    Provable (union B) (WF q) ↔ Provable external (WF q) := by
  constructor
  · intro p
    obtain ⟨i,w⟩ := bounded_use rise (addProof b p)
    exact lift_stage (proof_up w)
  · exact fun p => addProof a ((at_union _).mpr p)

end RecursiveMahlo

end IIR

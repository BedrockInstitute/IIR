module

public import IIR.Layers.Arithmetic

@[expose] public section

set_option autoImplicit false

/-! Express by one sentence that the ambient domain is a limit of admissible sets, and
reflect it with each parameter in a recursively Mahlo domain. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

def covered : Nat → F 0
  | 0 => cover Seven.table
  | i+1 => .and (cover Seven.table) (FiniteTarget.sentence i)

theorem pureCovered (i : Nat) : Pure (covered i) := by
  have p := KPl.pure (.limit Seven.table)
  cases i with
  | zero => exact p
  | succ i => exact .both p (FiniteTarget.pure i)

theorem hasCover (i : Nat) (e : Extensional M) :
    Models M (add KPl i) ↔ Models M (Increment.theory (covered i)) := by
  constructor
  · intro t a b
    cases b with
    | base h => exact t (.base (.base h))
    | step =>
      have v := t (.base (.limit Seven.table))
      cases i with
      | zero => exact v
      | succ i => exact ⟨v,to_old _ (t (.layers rfl fixedPart))⟩
  · intro t a b
    have k := Increment.base_kp t
    cases b with
    | base h =>
      cases h with
      | base g => exact t (.base g)
      | limit L =>
        have v : TrueIn M (cover Seven.table) := by
          cases i with
          | zero => exact t .step
          | succ i => exact (t .step).1
        apply (coverage L).mpr
        intro x
        obtain ⟨d,p,z⟩ := (coverage _).mp v x
        exact ⟨d,p,Seven.all_fragments k e z L⟩
    | layers r l =>
      subst i
      exact to_list _ k e (t .step).2 l

theorem covered_iff (i : Nat) {Γ : Seq n} :
    SetLogic.Deriv (add KPl i) Γ ↔ SetLogic.Deriv (Increment.theory (covered i)) Γ := by
  constructor
  · intro t
    apply t.replace
    intro a p
    apply complete_extensional (.base .extAx) (Increment.pure (pureCovered i))
      (add.pure (fun _ h => KPl.pure h) _ _ p)
    exact fun _ e m => (hasCover i e).mpr m p
  · intro t
    apply t.replace
    intro a p
    apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ h => KPl.pure h) _)
      (Increment.pure (pureCovered i) p)
    exact fun _ e m => (hasCover i e).mp m p

def coverQuestion : F 3 := .and (.mem 1 0) (inside 0 Seven.table)

theorem ask_cover (ρ : Fin 1 → D) :
    Move.ForAll coverQuestion M ρ ↔ TrueIn M (cover Seven.table) := by
  rw [coverage]
  simp only [Move.ForAll,coverQuestion,Sat,sat_inside,cons_zero]
  rfl

theorem reflects_cover (e : Extensional M) (p : Models M KPM) (x : D) :
    ∃ d, M.mem x d ∧ Interior M d Seven.table ∧ TrueIn (onDomain M d) (cover Seven.table) := by
  letI := ((kp_rules _).mp ((models e).mp p).1).nonempty
  have v := sound p (weaker (.limit Seven.table))
  obtain ⟨d,t,m,h⟩ := ((models e).mp p).2 coverQuestion
    (.both .pos (matrix_inside ..)) (fun _ => x) ((ask_cover _).mpr v)
  exact ⟨d,m 0,t.interior _,(ask_cover _).mp h⟩

end RecursiveMahlo

end IIR

/-! At each standard height there is a strict increase from an ambient limit of
admissibles to an ambient recursively Mahlo domain. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

open Ordinal PR

theorem supply_covered (i : Nat) : Provable (add KPM i) (Increment.next (covered i)) := by
  apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ a => KPM.pure a) _)
    (Increment.pure_next (pureCovered i))
  intro D M e t
  have p : Models M KPM := fun _ h => t (.base h)
  have k := (kp_rules _).mp ((models e).mp p).1
  apply (Increment.read ..).mpr
  intro x
  cases i with
  | zero =>
    obtain ⟨d,h,v,c⟩ := reflects_cover e p x
    exact ⟨d,h,v,(true_domain ..).mp c⟩
  | succ i =>
    obtain ⟨d,q⟩ := (FiniteTarget.meaning ..).mp (to_old i (t (.layers rfl fixedPart)))
    obtain ⟨z,u,v⟩ := k.pair x d
    obtain ⟨a,l,s,h⟩ := reflects_cover e p z
    have j := s.trans l v
    exact ⟨a,s.trans l u,s,(true_domain ..).mp
      (show TrueIn (onDomain M a) (.and (cover Seven.table) (FiniteTarget.sentence i)) from
      ⟨h,(FiniteTarget.meaning ..).mpr ⟨⟨d,j⟩,(FiniteTarget.subdomain s.trans j).mpr q⟩⟩)⟩

theorem middle_order (i : Nat) : L (add KPM i) (Increment.order (covered i)) := by
  refine ⟨Increment.ordered _,(Increment.from_next (pureCovered i)).replace ?_⟩
  intro a r
  cases r with
  | base h => exact ax_theorem (.base (.base h))
  | step => exact supply_covered i

theorem middle_strict (i : Nat) : o (add KPl i) < o (add KPM i) := by
  rw [compare (fun _ => covered_iff i)]
  have p := middle_order i
  have w := HC.small_reliable Origin.original _
    ⟨p.1,Heights.move (FiniteTarget.into ((same_stage ..).mp (proof_up p.2)))⟩
  exact gap _ p (Increment.top _) (Increment.includes (pureCovered i)) w

theorem base_strict : o KPl < o KPM := by
  simpa only [compare (fun _ => atZero (B := KPl)),compare (fun _ => atZero (B := KPM))]
    using middle_strict 0

end RecursiveMahlo

end IIR

/-! Compile evaluation of a primitive recursive term of any arity into a pure formula
of the membership language. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

namespace Numbers
open PR PR.Arith
variable {k m : Nat} {w : D}

def bind : (k : Nat) → F (n+k) → F n
  | 0, A => A
  | k+1, A => bind k (.all A)

theorem read_bind (ρ : Fin n → D) (A : F (n+k)) :
    Sat M ρ (bind k A) ↔ ∀ v : Fin k → D, Sat M (push v ρ) A := by
  induction k with
  | zero => exact ⟨fun h _ => h,fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [bind,ih]
    exact ⟨fun h v => h (fun i => v i.succ) (v 0),fun h v x => h (cons x v)⟩

theorem bind_pure {A : F (n+k)} (p : Pure A) : Pure (bind k A) := by
  induction k with
  | zero => exact p
  | succ k ih => exact ih (.each p)

def eval (q : PR k) (z : Fin n) (xs : Args k n) (y : Fin n) : F n :=
  let m := count q + 2
  let addr := front m n
  bind m (imp (.and (ren addr (Good q)) (eqv (addr 0) (skip m z)))
    (At (addr v₁) (skip m ∘ xs) (skip m y)))

theorem pure_eval (q : PR k) (z : Fin n) (xs : Args k n) (y : Fin n) :
    Pure (eval q z xs y) :=
  bind_pure (mImp (.both ((matrix_good q).rename _) mEq) mAt).pure

theorem read_eval (f : Frame M w) (q : PR k) (ρ : Fin n → D)
    {z y : Fin n} {xs : Args k n} {x : Fin k → Digits M w} {u : Digits M w}
    (wz : ρ z = w) (vx : ∀ i, ρ (xs i) = (x i).val) (yu : ρ y = u.val) :
    Sat M ρ (eval q z xs y) ↔ f.arithmetic.run q x = u := by
  unfold eval
  rw [read_bind]
  have r (v : Fin (count q + 2) → D) :
      push v ρ ∘ front (count q+2) n = v := funext (push_front v ρ)
  simp only [sat_imp,Sat,sat_ren,r,satEq f.ext,push_front,push_skip,wz,satAt f,
    Function.comp_apply,vx,yu]
  constructor
  · intro a
    obtain ⟨v,h,g⟩ := good_realized f.correct q
    exact (good_root f.correct h g x u).mp (a v ⟨g,h⟩)
  · intro p v a
    exact (good_root f.correct a.2 a.1 x u).mpr p

end Numbers

end RecursiveMahlo

end IIR

/-! First-order arithmetic with primitive recursive terms and arbitrary nesting of
negations and quantifiers over the number domain. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

namespace Numbers
open PR PR.Arith
variable {k m : Nat} {w : D}

inductive Formula : Nat → Type where
  | eq {k : Nat} (p q : PR k) : Formula k
  | both {k : Nat} : Formula k → Formula k → Formula k
  | not {k : Nat} : Formula k → Formula k
  | all {k : Nat} : Formula (k+1) → Formula k

def interpret {X : Type} (a : Algebra X) :
    {k : Nat} → Formula k → (Fin k → X) → Prop
  | _, .eq p q, v => a.run p v = a.run q v
  | _, .both A B, v => interpret a A v ∧ interpret a B v
  | _, .not A, v => ¬interpret a A v
  | _, .all A, v => ∀ z, interpret a A (cons z v)

def formula : {k n : Nat} → Formula k → Fin n → Args k n → F n
  | _, _, .eq p q, w, v => bex w
    (.and (eval p w.succ (Fin.succ ∘ v) 0) (eval q w.succ (Fin.succ ∘ v) 0))
  | _, _, .both A B, w, v => .and (formula A w v) (formula B w v)
  | _, _, .not A, w, v => neg (formula A w v)
  | _, _, .all A, w, v => ball w (formula A w.succ (cons 0 (Fin.succ ∘ v)))

def sentence (a : Formula 0) := close (imp (NatSet 0 : F 1) (formula a 0 Fin.elim0))

theorem pure_formula (A : Formula k) (w : Fin n) (v : Args k n) :
    Pure (formula A w v) := by
  induction A generalizing n with
  | eq p q => exact .some (.both .pos (.both (pure_eval ..) (pure_eval ..)))
  | both _ _ ih jh => exact .both (ih ..) (jh ..)
  | not _ ih => exact (ih ..).dual
  | all _ ih => exact .each (.join .negative (ih ..))

theorem pure_sentence (a : Formula 0) : Pure (sentence a) :=
  (mNatSet.pure.imp (pure_formula ..)).closed

theorem read_formula (f : Frame M w) (A : Formula k) (ρ : Fin n → D)
    {z : Fin n} {xs : Args k n} {x : Fin k → Digits M w} (wz : ρ z = w)
    (vx : ∀ i, ρ (xs i) = (x i).val) :
    Sat M ρ (formula A z xs) ↔ interpret f.arithmetic A x := by
  induction A generalizing n with
  | eq p q =>
    rw [formula,sat_bex,wz,someDigits f,interpret]
    have r (p : PR _) (d : Digits M w) : Sat M (cons d.val ρ)
        (eval p z.succ (Fin.succ ∘ xs) 0) ↔ f.arithmetic.run p x = d :=
      read_eval f p _ wz vx rfl
    simp only [Sat,r]
    exact ⟨fun ⟨_,a,b⟩ => a.trans b.symm,fun a => ⟨_,a,rfl⟩⟩
  | both _ _ ih jh => exact and_congr (ih _ wz vx) (jh _ wz vx)
  | not A ih =>
    rw [formula,sat_neg,interpret]
    exact not_congr (ih _ wz vx)
  | all A ih =>
    rw [formula,sat_ball,wz,allDigits f,interpret]
    apply forall_congr'
    intro d
    refine ih _ wz ?_
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact vx j

theorem read_sentence (p : KPRules M) (e : Extensional M) (a : Formula 0) :
    TrueIn M (sentence a) ↔ ∀ w, ∀ f : Frame M w, interpret f.arithmetic a Fin.elim0 := by
  rw [sentence,sat_close]
  constructor
  · intro h w f
    let ρ : Fin 1 → D := fun _ => w
    exact (read_formula f a ρ (z := 0) (xs := Fin.elim0) rfl (fun i => Fin.elim0 i)).mp
      ((sat_imp ..).mp (h ρ) ((satNatSet e _ _).mpr f.nat))
  · intro h ρ
    apply (sat_imp ..).mpr
    intro hw
    let f : Frame M (ρ 0) := ⟨p,e,(satNatSet e _ _).mp hw⟩
    exact (read_formula f a ρ (z := 0) (x := Fin.elim0) rfl (fun i => Fin.elim0 i)).mpr (h _ f)

end Numbers

end RecursiveMahlo

end IIR

/-! Every first-order arithmetic sentence on the number domain is absolute between a
transitive admissible subdomain and the ambient domain. This includes models with
nonstandard numbers. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

namespace Numbers
open PR PR.Arith Numeric
variable {k : Nat} {w : D} {h : M.mem w d}

theorem same_truth (f : Frame M w) (u : Frame (onDomain M d) ⟨w,h⟩)
    (t : Transitive M d) (A : Formula k) (x : Fin k → Digits M w) :
    interpret u.arithmetic A (down t h ∘ x) ↔ interpret f.arithmetic A x := by
  induction A with
  | eq p q =>
    rw [interpret,interpret,sameRun f u t,sameRun f u t]
    exact (down_inj t).eq_iff
  | both _ _ ih jh => exact and_congr (ih _) (jh _)
  | not A ih => exact not_congr (ih _)
  | all A ih =>
    have aux (z : Digits M w) :
        down t h ∘ cons z x = cons (down t h z) (down t h ∘ x) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [interpret,interpret]
    constructor
    · intro g z
      apply (ih _).mp
      rw [aux]
      exact g _
    · intro g a
      have r := (ih _).mpr (g (forget a))
      rw [aux] at r
      exact r

theorem same_sentence (p : KPRules M) (e : Extensional M) (i : admissible M d) (A : Formula 0) :
    TrueIn (onDomain M d) (sentence A) ↔ TrueIn M (sentence A) := by
  have k := (kp_rules _).mp i.2
  have a := ext_domain e i.1
  rw [read_sentence k a,read_sentence p e]
  have r {w : D} {h : M.mem w d} (f : Frame M w) (u : Frame (onDomain M d) ⟨w,h⟩) :
      interpret u.arithmetic A Fin.elim0 ↔ interpret f.arithmetic A Fin.elim0 := by
    have b : down i.1 h ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Inner M h) :=
      funext fun j => Fin.elim0 j
    rw [← b]
    exact same_truth f u i.1 A Fin.elim0
  constructor
  · intro y w f
    obtain ⟨h,u⟩ := holdsDigits f i.1 k
    exact (r f u).mp (y _ u)
  · rintro y ⟨w,h⟩ u
    let ρ := cons (⟨w,h⟩ : {x // M.mem x d}) Fin.elim0
    have z : Natural M w := (satNatSet e _ _).mp
      ((matrix_same (A := NatSet 0) mNatSet i.1 ρ).mp ((satNatSet a _ _).mpr u.nat))
    exact (r ⟨p,e,z⟩ u).mpr (y w _)

end Numbers

end RecursiveMahlo

end IIR

/-! Arithmetic conservation and equivalence of consistency for the external unions.
The upward transfer uses one additional recursively Mahlo set. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

variable {B C : AxSet} {A : F 0}

def Ascends (A : F 0) :=
  ∀ {D : Type} {M : Model D} {d : D}, KPRules M → Extensional M → mahlo M d →
    TrueIn (onDomain M d) A → TrueIn M A

def Absolute (A : F 0) :=
  ∀ {D : Type} {M : Model D} {d : D}, KPRules M → Extensional M → admissible M d →
    (TrueIn (onDomain M d) A ↔ TrueIn M A)

theorem Absolute.ascend (h : Absolute A) : Ascends A :=
  fun k e m => (h k e ⟨m.1,fun _ c => m.2 (.base c)⟩).mp

theorem ascend {i : Nat} (a : Pure A) (v : Ascends A) (p : Provable (add KPM i) A) :
    Provable (stage i) A := by
  apply (same_stage ..).mpr
  apply complete_extensional (.base .extAx) (Increment.pure (FiniteTarget.pure i)) a
  intro D M e t
  have k := Increment.base_kp t
  obtain ⟨d,b⟩ := (FiniteTarget.meaning ..).mp (t .step)
  obtain ⟨m,l⟩ := capped_inside b
  have r : Models (onDomain M d) (compact i) := by
    intro x h
    cases h with
    | base f => exact Seven.all_KP k e m.1 f
    | step => exact (true_domain ..).mpr l
  letI := (m.kp k e).nonempty
  exact v k e ((domain_iff k e).mp m) (sound r ((equivalent i).mp p))

theorem conserve (a : leProof KP B) (b : leProof B KPM)
    (p : Pure A) (h : Ascends A) : Provable (union B) A ↔ Provable external A := by
  constructor
  · intro d
    obtain ⟨i,q⟩ := bounded_use rise (addProof b d)
    exact lift_stage (ascend p h q)
  · exact fun d => addProof a ((at_union _).mpr d)

theorem arithmetic (a : leProof KP B) (b : leProof B KPM) (t : Numbers.Formula 0) :
    Provable (union B) (Numbers.sentence t) ↔ Provable external (Numbers.sentence t) :=
  conserve a b (Numbers.pure_sentence t)
    (Absolute.ascend fun k e r => Numbers.same_sentence k e r t)

end RecursiveMahlo

end IIR

/-! The three ambient theories are strictly separated at every fixed height, including
zero. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

open Ordinal PR

theorem at_limit (i : Nat) :
    o (add KPM i) < o external := by
  apply lt_of_le (cap_strict i)
  rw [stages]
  exact le_sup (fun k => o (stage k)) i

end RecursiveMahlo

end IIR

/-! Transfer the witness extraction sentence in the original set language directly
between levels. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

open PR Numeric
variable {B : AxSet}

theorem search_ascends (q : PR 2) : Ascends («Π₂» q) := by
  intro D M d k e i v
  apply (search_arithmetic k e _).mpr
  intro w f x
  have inner := (kp_rules _).mp (show Models (onDomain M d) KP from fun _ c => i.2 (.base c))
  obtain ⟨h,u⟩ := holdsDigits f i.1 inner
  obtain ⟨y,r⟩ := (search_arithmetic inner u.ext q).mp v _ u (down i.1 h x)
  exact ⟨forget y,(rel_down f u i.1 _ _ _).mp r⟩

theorem same_search (a : leProof KP B) (b : leProof B KPM) (q : PR 2) :
    Provable (union B) («Π₂» q) ↔ Provable external («Π₂» q) :=
  conserve a b (pure_search q) (search_ascends q)

end RecursiveMahlo

end IIR

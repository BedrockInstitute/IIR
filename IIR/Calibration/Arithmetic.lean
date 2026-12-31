module

public import IIR.Calibration.Tails

@[expose] public section

set_option autoImplicit false

/-!
# Complementary universal evaluation tests

A second universal test checks that no good graph has the specified value.
In an admissible set it is the exact complement of the usual test.  The
forthcoming transfer to weak models does not presuppose collection there.
-/
namespace MahloDomains.Arithmetic
open SetLogic IIR.RecursiveMahlo PR PR.Arith
variable {D : Type} {M : Model D} {n k : Nat} {w : D}

def miss (q : PR k) (z : Fin n) (xs : Args k n) (y : Fin n) : F n :=
  let m := count q + 2
  let addr := front m n
  Numbers.bind m (imp (.and (ren addr (Good q)) (eqv (addr 0) (skip m z)))
    (neg (At (addr v₁) (skip m ∘ xs) (skip m y))))

theorem read_miss (f : Frame M w) (q : PR k) (ρ : Fin n → D)
    {z y : Fin n} {xs : Args k n} {x : Fin k → Digits M w} {u : Digits M w}
    (wz : ρ z = w) (vx : ∀ i, ρ (xs i) = (x i).val) (yu : ρ y = u.val) :
    Sat M ρ (miss q z xs y) ↔ f.arithmetic.run q x ≠ u := by
  unfold miss
  rw [Numbers.read_bind]
  have r (v : Fin (count q + 2) → D) :
      push v ρ ∘ front (count q+2) n = v := funext (push_front v ρ)
  simp only [sat_imp,Sat,sat_ren,r,satEq f.ext,push_front,push_skip,wz,sat_neg,
    satAt f,Function.comp_apply,vx,yu]
  constructor
  · intro a b
    obtain ⟨v,h,g⟩ := good_realized f.correct q
    exact a v ⟨g,h⟩ ((good_root f.correct h g x u).mpr b)
  · intro p v a j
    exact p ((good_root f.correct a.2 a.1 x u).mp j)

def input (M : Model D) (ρ : Fin n → D) (z : Fin n) (xs : Args k n) (y : Fin n) :=
  Sat M ρ (NatSet z) ∧ (∀ j, M.mem (ρ (xs j)) (ρ z)) ∧ M.mem (ρ y) (ρ z)

theorem complement (p : KPRules M) (e : Extensional M) (q : PR k) (ρ : Fin n → D)
    {z y : Fin n} {xs : Args k n} (v : input M ρ z xs y) :
    Sat M ρ (Numbers.eval q z xs y) ↔ ¬ Sat M ρ (miss q z xs y) := by
  let f : Frame M (ρ z) := ⟨p,e,(satNatSet e _ _).mp v.1⟩
  let x : Fin k → Digits M (ρ z) := fun j => ⟨_,v.2.1 j⟩
  let u : Digits M (ρ z) := ⟨_,v.2.2⟩
  rw [Numbers.read_eval f q ρ (x := x) (u := u) rfl (fun _ => rfl) rfl,
    read_miss f q ρ (x := x) (u := u) rfl (fun _ => rfl) rfl]
  exact Classical.not_not.symm

open Section (Universal)

theorem block {A : F (n+k)} (b : Matrix A) : Universal (Numbers.bind k A) := by
  suffices h : ∀ {l : Nat} {A : F (n+l)}, Universal A → Universal (Numbers.bind l A) from
    h (l := k) (.matrix b)
  intro l
  induction l with
  | zero => exact fun s => s
  | succ j ih => exact fun s => ih (.each s)

theorem positive (q : PR k) (z : Fin n) (xs : Args k n) (y : Fin n) :
    Universal (Numbers.eval q z xs y) :=
  block (mImp (.both ((matrix_good q).rename _) mEq) mAt)

theorem negative (q : PR k) (z : Fin n) (xs : Args k n) (y : Fin n) :
    Universal (miss q z xs y) :=
  block (mImp (.both ((matrix_good q).rename _) mEq) mAt.dual)

theorem inward {A : F n} {X : D → Prop} (t : Section.closed M X)
    (ρ : Fin n → Subtype X) (m : Universal A) :
    Sat M (Subtype.val ∘ ρ) A → Sat (Section.model M X) ρ A := by
  induction m with
  | matrix b => exact (Section.same t b ρ).mpr
  | either _ _ ih jh => exact Or.imp (ih ρ) (jh ρ)
  | both _ _ ih jh => exact fun h => ⟨ih ρ h.1,jh ρ h.2⟩
  | each _ ih =>
    intro h x
    apply ih
    rw [Horn.cons_map]
    exact h _

theorem test {A : F n} (m : Universal A) : Three.Test A := by
  induction m with
  | matrix b => exact .up (.mat b)
  | either _ _ ih jh => exact .either ih jh
  | both _ _ ih jh => exact .both ih jh
  | each _ ih => exact .each ih

end MahloDomains.Arithmetic

/-!
# Arithmetic in joint admissible covers

The two tests cannot both fail.  Otherwise the finite counterparameters
for the failures and the original environment fit in one admissible set.
Nor can both tests succeed, by downward persistence into such a set.
-/
namespace MahloDomains.Arithmetic
open SetLogic IIR.RecursiveMahlo PR PR.Arith
variable {D : Type} {M : Model D} {X : D → Prop} {n k : Nat}

theorem inputs (t : Section.closed M X) (ρ : Fin n → Subtype X)
    (z y : Fin n) (xs : Args k n) :
    input M (Subtype.val ∘ ρ) z xs y ↔ input (Section.model M X) ρ z xs y :=
  and_congr_left' (Section.same t mNatSet ρ).symm

theorem dual (k₀ : Models M Three.Theory) (e : Extensional M)
    (q : PR k) (ρ : Fin n → D) {z y : Fin n} {xs : Args k n} (v : input M ρ z xs y) :
    Sat M ρ (Numbers.eval q z xs y) ↔ ¬ Sat M ρ (miss q z xs y) := by
  letI : Nonempty D := ⟨ρ z⟩
  have choice (u : D) : ∃ h, admissible M h ∧ M.mem u h ∧ Members M h ρ := by
    obtain ⟨h,g,m,s⟩ := Three.gather k₀ u ρ
    exact ⟨h,(Floor.admits (Three.floor k₀)).mp g,m,s⟩
  have check {h : D} (a : admissible M h) (m : Members M h ρ) :=
    complement ((kp_rules _).mp a.2) (ext_domain e a.1) q (Slice.down m)
      ((inputs (M := M) (X := fun x => M.mem x h) (fun _ _ r s => a.1 r s)
        (Slice.down m) z y xs).mp v)
  constructor
  · intro p b
    obtain ⟨h,a,_,m⟩ := choice (ρ z)
    have f : Section.closed M (fun x => M.mem x h) := fun _ _ r s => a.1 r s
    exact (check a m).mp (inward f (Slice.down m) (positive q z xs y) p)
      (inward f (Slice.down m) (negative q z xs y) b)
  · intro b
    apply Classical.byContradiction
    intro p
    obtain ⟨r,c⟩ := (test (positive q z xs y)).fail k₀ p
    obtain ⟨s,l⟩ := (test (negative q z xs y)).fail k₀ b
    obtain ⟨u,_,i,j⟩ := Three.cover k₀ r s
    obtain ⟨h,a,g,m⟩ := choice u
    have t : ¬ Sat (onDomain M h) (Slice.down m) (miss q z xs y) :=
      fun v => l h a.1 (a.1 g j) m ((sat_domain ..).mp v)
    exact c h a.1 (a.1 g i) m ((sat_domain ..).mp ((check a m).mpr t))

def Ready (M : Model D) :=
  ∀ {n k : Nat} (q : PR k) (ρ : Fin n → D) {z y : Fin n} {xs : Args k n},
    input M ρ z xs y → (Sat M ρ (Numbers.eval q z xs y) ↔ ¬ Sat M ρ (miss q z xs y))

theorem full (p : KPRules M) (e : Extensional M) : Ready M :=
  by
    intro _ _ q ρ _ _ _ v
    exact complement p e q ρ v

theorem weak (k₀ : Models M Three.Theory) (e : Extensional M) : Ready M :=
  by
    intro _ _ q ρ _ _ _ v
    exact dual k₀ e q ρ v

theorem subext (t : Section.closed M X) (e : Extensional M) :
    Extensional (Section.model M X) := by
  intro x y h
  apply Subtype.ext
  apply e
  intro z
  exact ⟨fun hx => (h ⟨z, t x.property hx⟩).mp hx,
         fun hy => (h ⟨z, t y.property hy⟩).mpr hy⟩

theorem absolute (t : Section.closed M X)
    (k₀ : Ready M) (k₁ : Ready (Section.model M X))
    (q : PR k) (ρ : Fin n → Subtype X) {z y : Fin n} {xs : Args k n}
    (v : input (Section.model M X) ρ z xs y) :
    Sat M (Subtype.val ∘ ρ) (Numbers.eval q z xs y) ↔
    Sat (Section.model M X) ρ (Numbers.eval q z xs y) := by
  refine ⟨inward t ρ (positive ..),fun h => ?_⟩
  apply (k₀ q _ ((inputs t ρ ..).mpr v)).mpr
  exact fun s => (k₁ q ρ v).mp h (inward t ρ (negative ..) s)

end MahloDomains.Arithmetic

/-!
# All arithmetic formulas in a transitive section

Numbers, inputs and quantifier ranges include the nonstandard numbers of
the surrounding model.  Both structures need complementary graph tests.
-/
namespace MahloDomains.Arithmetic
open SetLogic IIR.RecursiveMahlo PR PR.Arith
variable {D : Type} {M : Model D} {X : D → Prop} {n k : Nat}

theorem carry {w : Fin n} {ρ : Fin n → D} (e : Extensional M) (x : D)
    (p : Sat M ρ (NatSet w)) : Sat M (cons x ρ) (NatSet w.succ) :=
  (satNatSet e _ _).mpr ((satNatSet e _ _).mp p)

theorem formula (t : Section.closed M X)
    (k₀ : Ready M) (k₁ : Ready (Section.model M X)) (e : Extensional (Section.model M X))
    (a : Numbers.Formula k) (ρ : Fin n → Subtype X) (z : Fin n) (xs : Args k n)
    (w : Sat (Section.model M X) ρ (NatSet z))
    (v : ∀ i, M.mem (ρ (xs i)).val (ρ z).val) :
    Sat M (Subtype.val ∘ ρ) (Numbers.formula a z xs) ↔
    Sat (Section.model M X) ρ (Numbers.formula a z xs) := by
  induction a generalizing n with
  | eq p q =>
    rw [Numbers.formula,sat_bex,sat_bex]
    have sub (x : Subtype X) (m : M.mem x.val (ρ z).val) :
        input (Section.model M X) (cons x ρ) z.succ (Fin.succ ∘ xs) 0 :=
      ⟨carry e _ w, v, m⟩
    constructor
    · rintro ⟨x,h,r,s⟩
      let y : Subtype X := ⟨x,t (ρ z).property h⟩
      have d := absolute t k₀ k₁ p _ (sub y h)
      have g := absolute t k₀ k₁ q _ (sub y h)
      rw [Horn.cons_map] at d g
      exact ⟨y,h,d.mp r,g.mp s⟩
    · rintro ⟨x,h,r,s⟩
      have d := absolute t k₀ k₁ p _ (sub x h)
      have g := absolute t k₀ k₁ q _ (sub x h)
      rw [Horn.cons_map] at d g
      exact ⟨x.val,h,d.mpr r,g.mpr s⟩
  | both _ _ ih jh =>
    rw [Numbers.formula,Sat,Sat]
    exact and_congr (ih ρ z xs w v) (jh ρ z xs w v)
  | not _ ih =>
    rw [Numbers.formula,sat_neg,sat_neg]
    exact not_congr (ih ρ z xs w v)

  | all _ ih =>
    rw [Numbers.formula,sat_ball,sat_ball]
    have step (x : Subtype X) (m : M.mem x.val (ρ z).val) :=
      ih (cons x ρ) z.succ (cons 0 (Fin.succ ∘ xs)) (carry e x w) (by
        intro i
        cases i using Fin.cases with
        | zero => exact m
        | succ j => exact v j)
    constructor
    · intro f x m
      have r := step x m
      rw [Horn.cons_map] at r
      exact r.mp (f x.val m)
    · intro f x m
      let y : Subtype X := ⟨x,t (ρ z).property m⟩
      have r := step y m
      rw [Horn.cons_map] at r
      exact r.mpr (f y m)

theorem up (t : Section.closed M X)
    (k₀ : Ready M) (k₁ : Ready (Section.model M X)) (e : Extensional (Section.model M X))
    (a : Numbers.Formula 0) (p : TrueIn (Section.model M X) (Numbers.sentence a))
    (ρ : Fin 1 → D) (v : X (ρ 0)) (w : Sat M ρ (NatSet 0)) :
    Sat M ρ (Numbers.formula a 0 Fin.elim0) := by
  let σ : Fin 1 → Subtype X := one ⟨ρ 0,v⟩
  have eq : Subtype.val ∘ σ = ρ :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  have y : Sat (Section.model M X) σ (NatSet 0) :=
    (Section.same t mNatSet σ).mpr (eq.symm ▸ w)
  rw [Numbers.sentence,sat_close] at p
  have d := formula t k₀ k₁ e a σ 0 Fin.elim0 y (fun i => Fin.elim0 i)
  rw [eq] at d
  exact d.mpr ((sat_imp ..).mp (p σ) y)

end MahloDomains.Arithmetic

/-!
# Fixed-height arithmetic conservation

The first direction uses only one available admissible member of the cut
to fix all number parameters.  The other direction chooses a cover after
the number domain and the finite support of the proof have been given.
-/
namespace MahloDomains.Arithmetic
open SetLogic IIR IIR.RecursiveMahlo PR PR.Arith
variable {D : Type} {M : Model D} {X : D → Prop} {i : Nat} {A : F 0}

theorem pure (v : Three.Four i A) : SetLogic.Pure A := by
  cases v with
  | base b => exact Three.pure b
  | demand => exact pure_demand ..

theorem toAmbient (t : Section.closed M X) (p : KPRules M) (e : Extensional M)
    (s : Models (Section.model M X) Three.Theory)
    {h : D} (a : admissible M h) (v : X h)
    (c : Numbers.Formula 0) (g : TrueIn (Section.model M X) (Numbers.sentence c)) :
    TrueIn M (Numbers.sentence c) := by
  rw [Numbers.sentence,sat_close]
  intro ρ
  rw [sat_imp]
  intro m
  let f : Frame M (ρ 0) := ⟨p,e,(satNatSet e _ _).mp m⟩
  obtain ⟨r,_⟩ := Numeric.holdsDigits f a.1 ((kp_rules _).mp a.2)
  have j := subext t e
  exact up t (full p e) (weak s j) j c g ρ (t v r) m

theorem toWeak (k : Models M Three.Theory) (e : Extensional M) (c : Numbers.Formula 0)
    (u : ∀ z, ∃ h, admissible M h ∧ M.mem z h ∧ TrueIn (onDomain M h) (Numbers.sentence c)) :
    TrueIn M (Numbers.sentence c) := by
  rw [Numbers.sentence,sat_close]
  intro ρ
  rw [sat_imp]
  intro m
  obtain ⟨h,a,v,r⟩ := u (ρ 0)
  have t : Section.closed M (fun x => M.mem x h) := fun _ _ x y => a.1 x y
  have j := ext_domain e a.1
  exact up t (weak k e) (full ((kp_rules _).mp a.2) j) j c r ρ v m

theorem forward (c : Numbers.Formula 0) (p : Provable (Three.Four i) (Numbers.sentence c)) :
    Provable (Tails.Theory i) (Numbers.sentence c) := by
  apply complete_extensional (.base .extAx) (fun _ h => Tails.pure h) (Numbers.pure_sentence c)
  intro D M e m
  obtain ⟨k,g⟩ := (Tails.meaning i).mp m
  have kp := (kp_rules _).mp k
  obtain ⟨h,b,r⟩ := Section.rich kp e (i := i) g
  have v := Section.enters kp e b
  have f := Section.four k Section.down (Section.joins kp e) v r
  letI : Nonempty {x // Section.segment M x} := ⟨⟨h,v⟩⟩
  have t := Section.initial ((atChain k i).mp ((read_many ..).mp r))
  exact toAmbient Section.down kp e (fun _ z => f (.base z)) t v c (sound f p)

theorem backward (c : Numbers.Formula 0) (p : Provable (Tails.Theory i) (Numbers.sentence c)) :
    Provable (Three.Four i) (Numbers.sentence c) := by
  obtain ⟨n,v⟩ := Tails.bound p
  apply complete_extensional (.base .extensional) (fun _ h => pure h) (Numbers.pure_sentence c)
  intro D M e m
  exact toWeak (fun _ b => m (.base b)) e c fun z => by
    obtain ⟨h,a,r,s⟩ := Tails.host m n z
    letI := ((kp_rules _).mp a.2).nonempty
    exact ⟨h,a,r,sound s v⟩

theorem conservation (i : Nat) (c : Numbers.Formula 0) :
    Provable (Three.Four i) (Numbers.sentence c) ↔
      Provable (Tails.Theory i) (Numbers.sentence c) :=
  ⟨forward c,backward c⟩

theorem plus (c : Numbers.Formula 0) :
    Provable (Three.Four 0) (Numbers.sentence c) ↔
      Provable Stratification.Finite.Theory (Numbers.sentence c) :=
  (conservation 0 c).trans Tails.zeroProof

end MahloDomains.Arithmetic

/-!
# Arithmetic for the whole external union

The lower bound on the outer theory is reduced to the same three sentences
as in the well-foundedness transfer. The language contains arbitrary
primitive recursive operations under arbitrary first-order quantification.
-/
namespace MahloDomains.Arithmetic
open SetLogic IIR IIR.RecursiveMahlo
variable {B : AxSet} {i : Nat}

theorem fromStage (c : Numbers.Formula 0) (p : Provable (stage i) (Numbers.sentence c)) :
    Provable (Three.Four i) (Numbers.sentence c) := by
  apply complete_extensional (.base .extensional) (fun _ h => pure h) (Numbers.pure_sentence c)
  intro D M e m
  exact toWeak (fun _ b => m (.base b)) e c fun z => by
    obtain ⟨h,a,r,s⟩ := Three.master m z
    letI := ((kp_rules _).mp a.2).nonempty
    exact ⟨h,a,r,sound s p⟩

theorem layers (lo : leProof Three.Theory B) (hi : leProof B KPM) (c : Numbers.Formula 0) :
    Provable (union B) (Numbers.sentence c) ↔ Provable external (Numbers.sentence c) := by
  constructor
  · intro p
    exact (arithmetic rise (fun r => ax_theorem r) c).mp (addProof hi p)
  intro p
  obtain ⟨j,r⟩ := (finite _).mp p
  have s := mono lo (Three.finitePart.mp (fromStage c r))
  exact s.replace fun _ h => ax_theorem (show union B _ from ⟨j+1,h⟩)

theorem four (c : Numbers.Formula 0) :
    Provable Three.all (Numbers.sentence c) ↔ Provable external (Numbers.sentence c) :=
  Three.limitPart.trans (layers (fun h => ax_theorem h) Three.intoKPM c)

theorem atFinite (c : Numbers.Formula 0) :
    Provable external (Numbers.sentence c) ↔
      ∃ i, Provable (Three.Four i) (Numbers.sentence c) := by
  constructor
  · intro p
    obtain ⟨i,r⟩ := (finite _).mp p
    exact ⟨i,fromStage c r⟩
  · rintro ⟨i,p⟩
    exact (four c).mp (p.replace fun _ h => ax_theorem (show Three.all _ from ⟨i,h⟩))

theorem atTail (c : Numbers.Formula 0) :
    Provable external (Numbers.sentence c) ↔
      ∃ i, Provable (Tails.Theory i) (Numbers.sentence c) :=
  (atFinite c).trans (exists_congr fun i => conservation i c)

theorem limits (b : Bool) (c : Numbers.Formula 0) :
    Provable (union (Limits.Base b)) (Numbers.sentence c) ↔
      Provable external (Numbers.sentence c) :=
  layers (Limits.smaller b) (Limits.below b) c

theorem indexed (i : Nat) (c : Numbers.Formula 0) :
    Provable (add (Limits.Base false) (i+1)) (Numbers.sentence c) ↔
      Provable (Tails.Theory i) (Numbers.sentence c) :=
  (Limits.four i _).trans (conservation i c)

end MahloDomains.Arithmetic

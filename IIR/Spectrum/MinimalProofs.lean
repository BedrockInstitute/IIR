module

public import IIR.Spectrum.FiniteCosts

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4500
set_option maxHeartbeats 560000
namespace UniverseLevels.Spectrum
open SetLogic SetLogic.Ordinal IIR Stratification.FiniteBounds
open Annotated.Layered.StableTest.HeightTransfer
open UniverseLevels.Mixed
variable {k b j c n : Nat} {q : PR 2}

section
variable {s h : Nat}

theorem Least.heightOnly (p : Least q b s) (h : Nat) :
    limited h q ↔ min s (b+2) ≤ h := by
  constructor
  · intro t
    have d := (p.region _ _).mp (full t)
    omega
  · intro u
    by_cases d : s ≤ h
    · exact (p.pays.relax d (Nat.le_refl _)).project.1
    exact ((exchange p.pays.project.2).relax (by omega) (Nat.le_refl _)).project.1

theorem Least.budgetOnly (p : Least q b s) (c : Nat) : budget c q ↔ b ≤ c :=
  ⟨p.layers _, fun u => (p.pays.relax (Nat.le_refl _) u).project.2⟩

theorem Least.unique (p : Least q b s) (r : Least q c h) :
    b = c ∧ s = h := by
  have z := Nat.le_antisymm (p.layers _ r.pays.project.2) (r.layers _ p.pays.project.2)
  cases z
  exact ⟨rfl,Nat.le_antisymm (p.height _ r.pays) (r.height _ p.pays)⟩

theorem classification (h : Annotated.Wrap.Intrinsic q) :
    ∃ b s, Least q b s ∧ 2 ≤ s ∧ b+1 ≤ s ∧
      ∀ j c, joint j c q ↔ b ≤ c ∧ (s ≤ j ∨ b < c ∧ b+2 ≤ j) := by
  obtain ⟨b,s,p⟩ := hasLeast h
  have g := p.limits p.pays.project.1
  exact ⟨b,s,p,g.1,g.2,p.region⟩

end

section
variable {s h : Nat}

theorem realizes (p : 0 < b) (l : b+1 ≤ s) :
    Least (key (s-2) b) b s := by
  refine ⟨(accepts _ p _ b).mpr ⟨by omega,reflexive _ _⟩,?_,?_⟩
  · intro c t
    obtain ⟨k,h⟩ := Resources.forgetHeight.mp t
    have g := (noEarlier h).2
    unfold reaches marks at g
    omega
  · intro k t
    obtain ⟨a,g⟩ := noEarlier t
    unfold reaches marks at g
    omega

theorem allShapes (p : 0 < b) (l : b+1 ≤ s) :
    ∃ q : PR 2, Line.Strict q.holds ∧ WellFounded q.holds ∧ Least q b s ∧
      ∀ j c, joint j c q ↔ b ≤ c ∧ (s ≤ j ∨ b < c ∧ b+2 ≤ j) :=
  ⟨key (s-2) b,linear _ _,sound _ _,realizes p l,(realizes p l).region⟩

theorem arbitrarySaving (p : 0 < b) (n : Nat) :
    ∃ q : PR 2, Line.Strict q.holds ∧ WellFounded q.holds ∧
      (∀ h, joint h b q ↔ b+2+n ≤ h) ∧
      (∀ h, joint h (b+1) q ↔ b+2 ≤ h) := by
  obtain ⟨q,x,y,_,t⟩ := allShapes p (show b+1 ≤ b+2+n by omega)
  refine ⟨q,x,y,?_,?_⟩ <;> intro h <;> rw [t] <;> omega

end

section
open IIR.RecursiveMahlo (stage)

section
theorem rowLimit (p : 0 < b) :
    measured (budget b) = sup (fun n => measured (joint (b+n+2) b)) := by
  rw [budgetValue p,supremum]
  exact congrArg sup (funext fun n => (jointValue (b+n) p).symm)

theorem growsWithin (p : 0 < b) (l : k < j) :
    measured (joint (k+2) b) < measured (joint (j+2) b) := by
  rw [strict k j p p]
  unfold earlier marks
  omega

theorem finiteGap (p : 0 < b) (k : Nat) :
    measured (joint (k+2) b) < measured (budget b) := by
  rw [rowLimit p]
  exact lt_of_le (growsWithin p (show k < b+k by omega))
    (le_sup (fun n => measured (joint (b+n+2) b)) k)

end

section
theorem firstActive (k : Nat) :
    o (stage k) < measured (joint (k+2) (k+1)) ∧
    measured (joint (k+2) (k+1)) < measured (joint (k+3) (k+1)) ∧
    measured (joint (k+3) (k+1)) < measured (budget (k+1)) ∧
    measured (budget (k+1)) < o (IIR.Thin.theory (k+1)) ∧
    o (IIR.Thin.theory (k+1)) < o (stage (k+1)) := by
  have p := Nat.succ_pos k
  refine ⟨?_,growsWithin p (Nat.lt_succ_self k),finiteGap p (k+1),
    improves _,(tower (k+1)).2⟩
  rw [jointValue k p,atFull (Nat.lt_succ_self k)]
  exact (Above.location k).1

end

end

section
open GeneralIIR.Measure

section
variable {s h : Nat} {t : GeneralIIR.Term} {d : Goal q t} {L : List Nat}

/-- Minimal in the product order, allowing a trade between the two
resources. Here h is the actual height, not the offset k. -/
structure Optimal (q : PR 2) (b h : Nat) : Prop where
  paid : joint h b q
  count : ∀ c, joint h c q → b ≤ c
  size : ∀ j, joint j b q → h ≤ j

theorem Least.first (p : Least q b s) : Optimal q b s :=
  ⟨p.pays,fun c r => p.layers c r.project.2,p.height⟩

theorem Least.second (p : Least q b s) (l : b+2 < s) : Optimal q (b+1) (b+2) := by
  refine ⟨exchange p.pays.project.2,?_,?_⟩
  · intro c j
    have u := (p.region _ _).mp j
    omega
  · intro k j
    have u := (p.region _ _).mp j
    omega

theorem Least.optimal (p : Least q b s) (c h : Nat) :
    Optimal q c h ↔ (c = b ∧ h = s) ∨ (b+2 < s ∧ c = b+1 ∧ h = b+2) := by
  constructor
  · intro d
    obtain ⟨w,u⟩ := (p.region _ _).mp d.paid
    rcases u with t|⟨r,t⟩
    · have i := d.count b (p.pays.relax t (Nat.le_refl _))
      have l := d.size s (p.pays.relax (Nat.le_refl _) w)
      omega
    · have e := exchange p.pays.project.2
      have i := d.count _ (e.relax t (Nat.le_refl _))
      have l := d.size _ (e.relax (Nat.le_refl _) r)
      have j : h < s := Nat.lt_of_not_ge fun a =>
        Nat.not_le.mpr r (d.count b (p.pays.relax a (Nat.le_refl _)))
      omega
  rintro (⟨rfl,rfl⟩|⟨l,rfl,rfl⟩)
  · exact p.first
  · exact p.second l

theorem Optimal.clearance (p : Optimal q b s) (h₀ : Stratification.FiniteBounds.height d ≤ h)
    (l : L.length ≤ b) (v : ∀ i, Uses d i → i ∈ L)
    {i : Nat} (used : Uses d i) : i + s < b + h := by
  have a := pay d used
  have g : 0 < b := Nat.lt_of_lt_of_le (List.length_pos_of_mem (v _ used)) l
  have r : Resources.has (h-2) (fun j => j ∈ L) q :=
    ⟨t,d,by omega,fun x m y z => v y ⟨x,m,z⟩⟩
  have u := (Resources.atList.mpr r).relax
  have j := MahloDomains.Positions.heightBound u (v _ used) (by omega) l
  have w := p.size _ ((same _ g _).mpr j)
  omega

theorem Optimal.forces (p : Optimal q b s) (h₀ : Stratification.FiniteBounds.height d ≤ s)
    (l : L.length ≤ b) (v : ∀ i, Uses d i → i ∈ L) (i : Nat) :
    Uses d i ↔ i < b := by
  have low : ∀ m, Uses d m → m < b := by
    intro m u
    have e := p.clearance h₀ l v u
    omega
  refine ⟨low i,?_⟩
  intro a
  apply Classical.byContradiction
  intro f
  have j : joint s (b-1) q := by
    apply (sameBudget _ _ _).mpr
    refine ⟨t,d,(heightIff GeneralIIR.Builder.faithful _ d).mp h₀,(List.range b).erase i,?_,?_⟩

    · rw [List.length_erase_of_mem (List.mem_range.mpr a),List.length_range]
      exact Nat.le_refl _
    intro m u
    have ne : m ≠ i := fun e => f (e ▸ u)
    exact (List.mem_erase_of_ne ne).mpr (List.mem_range.mpr (low m u))
  have y := p.count _ j
  omega

end

section
variable {s h : Nat} {t : GeneralIIR.Term}

/-- Every optimal pair is actually attained on a term tree. Conversely
every term tree meeting both bounds realizes the same active prefix. -/
theorem Optimal.pattern (p : Optimal q b s) :
    (∃ t, ∃ d : Goal q t, Stratification.FiniteBounds.height d = s ∧ (∀ i, Uses d i ↔ i < b)) ∧
    (∀ {t} (d : Goal q t) (L : List Nat), Stratification.FiniteBounds.height d ≤ s →
        L.length ≤ b → (∀ i, Uses d i → i ∈ L) →
        Stratification.FiniteBounds.height d = s ∧ (∀ i, Uses d i ↔ i < b)) := by
  suffices a : ∀ {t} (d : Goal q t) (L : List Nat), Stratification.FiniteBounds.height d ≤ s →
      L.length ≤ b → (∀ i, Uses d i → i ∈ L) →
      Stratification.FiniteBounds.height d = s ∧ (∀ i, Uses d i ↔ i < b) by
    obtain ⟨t,d,r,L,l,u⟩ := (sameBudget ..).mp p.paid
    exact ⟨⟨t,d,a d L ((heightIff GeneralIIR.Builder.faithful _ d).mpr r) l u⟩,a⟩
  intro t d L e l u
  refine ⟨Nat.le_antisymm e (p.size _ ((sameBudget _ _ _).mpr ?_)),p.forces e l u⟩
  exact ⟨t,d,(heightIff GeneralIIR.Builder.faithful _ d).mp (Nat.le_refl _),L,l,u⟩

end

end

end UniverseLevels.Spectrum

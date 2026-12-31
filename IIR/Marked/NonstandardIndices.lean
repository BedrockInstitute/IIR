module

public import IIR.Results.Theorems

@[expose] public section

set_option autoImplicit false

/-! The internal chart for a nonstandard digit is more than enough
to realize every standard axiom over one fixed transitive cut.
All model comparisons retain the same membership relation. -/
namespace MahloDomains.MatrixBounds.Range
open SetLogic PR IIR Heights RecursiveMahlo
variable {D : Type} {M : Model D} {w S d : D} {i : Digits M w}

def Above (f : Frame M w) (i : Digits M w) :=
  ∀ n : Nat, M.mem (f.numeral n).val i.val

def Window (M : Model D) (d : D) :=
  mahlo M d ∧ Models (onDomain M d) external

/-- All external lengths use exactly the same parent domain d.
There is no induction through the full internal set of digits. -/
theorem window (f : Frame M w) (s : Above f i) (c : Chart M S)
    (r : Seven.Recode.row M.mem S d i.val) : Window M d := by
  obtain ⟨p,h⟩ := c.get f.ext r
  have u : Heights.Domain M d := ((Rank.cell_read ..).mp p).2
  have k := u.kp f.kp f.ext
  have t := u.1.trans
  refine ⟨(domain_iff f.kp f.ext).mp u,?_⟩
  rintro A ⟨n,v⟩
  cases v with
  | base a => exact (kp_rules _).mpr k a
  | levels L =>
    obtain ⟨b,m,j⟩ := h _ (s n)
    apply to_list n k (ext_domain f.ext t) _ L
    exact (FiniteTarget.meaning ..).mpr
      ⟨⟨b,m⟩,(FiniteTarget.subdomain t m).mpr (c.down f n j)⟩

theorem downOne (f : Frame M w) (s : Above f i) :
    ∃ j, Above f j ∧ i = f.succ j := by
  rcases f.cases i with a|⟨j,rfl⟩
  · subst i
    exact (f.no_self _ (s 0)).elim
  refine ⟨j,fun n => ?_,rfl⟩
  have q : M.mem (f.succ (f.numeral n)).val (f.succ j).val := s (n+1)
  rcases f.below.mp (s n) with u|u
  · exact u
  · subst j
    exact (f.no_self _ q).elim

def Visible (f : Frame M w) (S : D) (r : Digits M w × D) :=
  Above f r.1 ∧ Seven.Recode.row M.mem S r.2 r.1.val

theorem next (f : Frame M w) (c : Chart M S)
    {r : Digits M w × D} (h : Visible f S r) :
    ∃ t, Visible f S t ∧ M.mem t.2 r.2 ∧ r.1 = f.succ t.1 := by
  obtain ⟨j,q,b⟩ := downOne f h.1
  have j' : M.mem j.val r.1.val := b.symm ▸ (f.follows j).1
  obtain ⟨d,m,p⟩ := (c.get f.ext h.2).2 _ j'
  exact ⟨(j,d),⟨q,p⟩,m,b⟩

/-- This sequence is external and witnesses ill-foundedness of the
membership relation of the model in the metatheory. -/
theorem descent (f : Frame M w) (s : Above f i) (c : Chart M S)
    (r : Seven.Recode.row M.mem S d i.val) :
    ∃ (b : Nat → D) (q : Nat → Digits M w), b 0 = d ∧ q 0 = i ∧ ∀ n,
      (Window M (b n) ∧ M.mem (b (n+1)) (b n)) ∧
      (Above f (q n) ∧ q n = f.succ (q (n+1)) ∧
        Seven.Recode.row M.mem S (b n) (q n).val) := by
  let R := {v // Visible f S v}
  have move (x : R) : ∃ y : R, M.mem y.val.2 x.val.2 ∧ x.val.1 = f.succ y.val.1 := by
    obtain ⟨v,p,m,q⟩ := next f c x.property
    exact ⟨⟨v,p⟩,m,q⟩
  let l : Nat → R := Nat.rec (motive := fun _ => R)
    ⟨(i,d),s,r⟩ (fun _ x => Classical.choose (move x))
  refine ⟨fun n => (l n).val.2,fun n => (l n).val.1,rfl,rfl,?_⟩
  intro n
  obtain ⟨a,p⟩ := (l n).property
  obtain ⟨u,b⟩ := Classical.choose_spec (move (l n))
  exact ⟨⟨window f a c p,u⟩,a,b,p⟩

end MahloDomains.MatrixBounds.Range

/-! Count the exact number of *further* recursively Mahlo edges
possible above a given cut. There may be many choices of edges. -/
namespace MahloDomains.MatrixBounds.Range
open SetLogic PR IIR Heights RecursiveMahlo
variable {D : Type} {M : Model D} {w d b S : D} {i : Digits M w} {n j : Nat}

def Slot (M : Model D) (d a : D) :=
  Heights.Domain M d ∧ M.mem a d ∧
    ∀ x, M.mem x a → ∃ y, M.mem y d ∧ Exhibit M x y

def Climb (M : Model D) (d : D) : Nat → Prop
  | 0 => True
  | k+1 => ∃ b, M.mem d b ∧ mahlo M b ∧ Climb M b k

theorem rowSlot (f : Frame M w) (c : Chart M S)
    (r : Seven.Recode.row M.mem S d i.val) : Slot M d i.val :=
  let p := (Rank.cell_read ..).mp (c.get f.ext r).1
  ⟨p.2,p.1,FiniteTarget.prepare f.kp f.ext _ _ _ c r⟩

theorem upOne (f : Frame M w) (s : Slot M d i.val) (t : M.mem d b)
    (m : mahlo M b) : Slot M b (f.succ i).val := by
  have h := (domain_iff f.kp f.ext).mpr m
  have u := (Numeric.holdsDigits f h.1.trans (h.kp f.kp f.ext)).1
  refine ⟨h,h.1.trans u (f.succ i).property,?_⟩
  intro x v
  rcases (f.follows i).2.2 x v with a|rfl
  · obtain ⟨y,l,p⟩ := s.2.2 x a
    exact ⟨y,h.1.trans t l,p⟩
  exact FiniteTarget.makeInside f.kp f.ext h t s.1 s.2.1 s.2.2

theorem noMore (f : Frame M w) (p : FiniteTarget.Ends f i)
    (s : Slot M d i.val) : ¬ Climb M d 1 := by
  rintro ⟨b,t,m,_⟩
  have v := upOne f s t m
  exact f.no_self _ ((p.1 (f.succ i)).mp (FiniteTarget.assemble f.kp f.ext v.1 v.2.1 v.2.2))

theorem short (h : Climb M d n) (p : j ≤ n) : Climb M d j := by
  induction n generalizing d j with
  | zero => rw [Nat.eq_zero_of_le_zero p]; exact True.intro
  | succ n ih =>
    cases j with
    | zero => exact True.intro
    | succ j =>
      obtain ⟨b,t,m,u⟩ := h
      exact ⟨b,t,m,ih u (Nat.le_of_succ_le_succ p)⟩

theorem height (f : Frame M w) (q : Nat → Digits M w)
    (p : FiniteTarget.Ends f (q 0))
    (u : ∀ n, q n = f.succ (q (n+1)))
    (a : Nat → D) (l : ∀ n, Slot M (a n) (q n).val)
    (t : ∀ n, M.mem (a (n+1)) (a n)) :
    ∀ n j, Climb M (a n) j ↔ j ≤ n := by
  have low (n : Nat) : Climb M (a n) n := by
    induction n with
    | zero => exact True.intro
    | succ n ih => exact ⟨a n,t n,(domain_iff f.kp f.ext).mp (l n).1,ih⟩
  have high (n : Nat) {d} (s : Slot M d (q n).val) : ¬ Climb M d (n+1) := by
    induction n generalizing d with
    | zero => exact noMore f p s
    | succ n ih =>
      rintro ⟨b,t,m,r⟩
      apply ih _ r
      rw [u n]
      exact upOne f s t m
  intro n j
  exact ⟨fun h => Nat.le_of_not_gt fun v => high n (l n) (short h v),short (low n)⟩

end MahloDomains.MatrixBounds.Range

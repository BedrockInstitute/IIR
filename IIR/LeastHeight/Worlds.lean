module

public import IIR.LeastHeight.Products
public import IIR.LeastHeight.Weakening

@[expose] public section

set_option autoImplicit false

section
set_option maxHeartbeats 750000
set_option maxRecDepth 3600
namespace Annotated.Layered.Ground.Primer
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo (Able line)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width
open Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Ground.Width.SameLevel.Citation
open GeneralIIR.Tight.Section (Arrow)
open SetLogic (PR)
open Annotated.Counting (ℕᵢ)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {J : Base Z}
  {m : Y → X} {n : Z → Y} {q : PR 2} {A B C I T f g a b x y z w v : Obj X}
  {G H D : Grid X} {M N : Room X} {P S F : Family X} {s : Ops X}
open SmallPath
variable {p : Sheet E (room q) 0}
variable [Recipes] [WithTrees]

omit [Recipes] [WithTrees] in
theorem enroll (x₀ : Num E x) (c : Form E C 0)
    (b : Citation.Extension E 0 C (room q) p.A p.G)
    (a : TermAt (nat E).bind F (p.A ∘ Prod.fst))
    (v : Coincide E (room q) (Atom p.G (fill F x)) (Atom (rows q) x))
    (u : p.Contains (Sheet.negative (site q E) (baseSheet E q)))
    (e : Repeats E q C (room q) (read p.G F)) :
    ∃ w K, Here E b.room w ∧ TermAt (nat E).bind K (b.T ∘ Prod.fst) ∧
      Repeats E q C b.room (read b.deck K) ∧
      (Has E (Atom b.deck (fill K x)) w → Halt E (room q) x) := by
  let z := (nat E).drop
  let t := use (p.size.wk z) (b.logic.syntaxAt.syntaxTy.wk z) (b.typed.pull z) a
  let h := (Extension.payment (p:=p) b).new
  let i := specialize (nat E) a x₀
  obtain ⟨w,w₀,r,k⟩ := b.entry.start x₀
  refine ⟨w,_,w₀,t,push p.batch h (relay c b.laws) a e,?_⟩
  obtain ⟨l,l₀,n⟩ := u.here (x := x) x₀
  have m : Coincide E (room q) (Atom p.G l)
      (Mahlo.Place.no (room q) (Atom p.G (fill F x))) := by
    intro Y L m y f y₀
    exact (n f y₀).trans
      (coincideNeg (site q E) (p.batch.part i) (stable q x₀) v f y₀).symm
  have y := k l₀ ((coincideHere n x₀).mpr (rejects q x₀))
  let o := (b.laws.deny (.refl E) l₀ i m (.refl E) w₀).mp y
  intro j
  exact r (b.logic.site.against (h.part i).typed w₀ o j)

theorem first (x₀ : Num E x) (q : PR 2) (b : Tableau.BaseWidth E 0 C)
    (u : Split (bin b.carrier) (nat E) P S) :
    ∃ (N : Room X) (T : Obj X) (s : Ops X) (D : Grid X) (w : Obj X) (K : Family X),
    Logic E 0 C T s N D ∧ Here E N w ∧ TermAt (nat E).bind K (T ∘ Prod.fst) ∧
    Repeats E q C N (read D K) ∧
    (Has E (Atom D (fill K x)) w → Halt E (room q) x) := by
  obtain ⟨p,l,i,v⟩ := oldPage q E
  obtain ⟨d⟩ := Tableau.provide b l
  obtain ⟨F,a,h⟩ := oldCodes i
  have e : Repeats E q C (room q) (read p.G F) := recode (listed q E) (numbers p.batch a) h (oldRows b.carrier u q)
  obtain ⟨w,K,w₀,t,y,o⟩ := enroll x₀ b.carrier d a (h (.refl E) x₀) v e
  exact ⟨d.room,d.T,d.ops,d.deck,w,K,d.logic,w₀,t,y,o⟩

end Annotated.Layered.Ground.Primer

end

namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}

namespace Mixed
open GeneralIIR GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open GeneralIIR.LevelSemantics (preciseAt chargeLower billPoint inspect)

section
/-! The number of ordinary levels remains visible in the ordinal.
One recursively inaccessible domain over a fixed mixed prefix dominates
every fixed number of merely admissible domains over that prefix. -/
open MahloDomains Stratification.Finite
variable {l : Nat} {Γ : SetLogic.Seq l}

def tail (b n : Nat) := Scheme (column b n)
def limit (b n : Nat) : F 0 := .and (ax 1) (request b n)
def cover (b n : Nat) := Increment.theory (limit b n)

theorem pureLimit (b n : Nat) : SetLogic.Pure (limit b n) :=
  .both (pureAx 1) (pureRequest b n)

theorem asTail (b n : Nat) : theory (b+n) b = tail b n := by
  simp only [theory,base,tail,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right b n)),
    Nat.add_sub_cancel_left]

theorem below (p : SetLogic.Deriv (UniverseLevels.finite b n) Γ) : SetLogic.Deriv (tail b n) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | base k => exact ax_theorem (.kp k)
  | step => exact ax_theorem (.tail 0)

theorem room (p : SetLogic.Deriv (tail b n) Γ) : SetLogic.Deriv (cover b n) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | kp k => exact ax_theorem (.base k)
  | tail j =>
    apply complete_extensional (.base .extAx) (Increment.pure (pureLimit b n))
      (.some (bounded (boundedColumn b n) j).pure)
    intro D M e h
    have v : TrueIn M (ax 1) ∧ TrueIn M (request b n) := h .step
    have k : Models M KP := fun _ c => h (.base c)
    induction j with
    | zero => exact v.2
    | succ j ih =>
      obtain ⟨d,s⟩ := ih
      obtain ⟨y,z,a,_⟩ := (Increment.read ..).mp v.1 d
      exact ⟨y,(read k _ _ y).mpr ⟨(admits k).mp a,d,z,(read k _ _ d).mp s⟩⟩

theorem overTail (b n : Nat) :
    Provable (UniverseLevels.finite b (n+1)) (PR.WF (Scale.schedule (limit b n))) := by
  apply Increment.in_theory (pureRequest b (n+1)) _
  intro D M w f c
  obtain ⟨d,u,a,z,h⟩ := (meaning ..).mp c
  have v : Within M d (limit b n) :=
    ⟨u.2,a,z,(boundedColumn b n).absolute u.1.trans (members_one z) |>.mpr
      ((readColumn ..).mpr h)⟩
  exact Browse.realize f (Ribbon.certify f
    (Above.paid f z h.ordinary.1 u.1 (pureLimit b n) v))

theorem above (b n : Nat) : o (tail b n) < o (UniverseLevels.finite b (n+1)) := by
  apply le_lt (Increment.relation fun _ => room)
  have v : L (UniverseLevels.finite b (n+1)) (Scale.schedule (limit b n)) :=
    ⟨Scale.law _,overTail b n⟩
  unfold cover
  rw [← Scale.exactly (pureLimit b n) (trusted b (n+1) _ v)]
  exact Scale.below (pureRequest b (n+1)) (trusted b (n+1)) v

theorem high (p : SetLogic.Deriv (tail b n) Γ) : SetLogic.Deriv (UniverseLevels.finite b (n+1)) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | kp k => exact ax_theorem (.base k)
  | tail j =>
    apply complete_extensional (.base .extAx) (Increment.pure (pureRequest b (n+1)))
      (.some (bounded (boundedColumn b n) j).pure)
    intro D M e t
    obtain ⟨d,h,a,z,u⟩ := (meaning ..).mp (t .step)
    have v : Within M d (limit b n) :=
      ⟨h.2,a,z,(boundedColumn b n).absolute h.1.trans (members_one z) |>.mpr
        ((readColumn ..).mpr u)⟩
    have m : Models (onDomain M d) (cover b n) := by
      intro _ p
      cases p with
      | base x => exact Seven.all_KP (Increment.base_kp t) e h.1 x
      | step => exact (true_domain ..).mpr v
    letI : Nonempty {x // M.mem x d} := ⟨⟨a,z⟩⟩
    obtain ⟨⟨x,y⟩,r⟩ := SetLogic.sound m (room (ax_theorem (.tail j)))
    have q : Section.closed M (fun x => M.mem x d) := fun _ _ r g => h.1.trans r g
    exact ⟨x,(Section.sameOne q ⟨x,y⟩ (bounded (boundedColumn b n) j)).mp r⟩

def nextAd (b n : Nat) := Increment.theory (asks (column b n) 1)

theorem oneMore (b n : Nat) :
    Provable (nextAd b n) (PR.WF (test b n)) := by
    apply Increment.in_theory (.some (bounded (boundedColumn b n) 1).pure) _
    intro D M w f c
    obtain ⟨d,r⟩ := c
    have k := (kp_rules M).mpr f.kp
    obtain ⟨u,x,z,h⟩ := (read k _ _ d).mp r
    have p := (readColumn ..).mp h
    have j : Within M d (request b n) :=
      ⟨x,z,(boundedColumn b n).absolute u.1 (members_one z) |>.mpr h⟩
    exact Browse.realize f (Ribbon.certify f
      (Above.paid f z p.ordinary.1 (u.interior _) (pureRequest b n) j))

theorem includeAd (v : SetLogic.Deriv (nextAd b n) Γ) : SetLogic.Deriv (tail b n) Γ := by
  apply v.replace
  intro _ c
  cases c with
  | base k => exact ax_theorem (.kp k)
  | step => exact ax_theorem (.tail 1)

theorem firstExtra (b n : Nat) :
    Provable (tail b n) (PR.WF (test b n)) := includeAd (oneMore b n)

theorem valid (b n : Nat) : Reliable (tail b n) :=
  fun _ p => trusted b (n+1) _ ⟨p.1,high p.2⟩

theorem lowerGap (b n : Nat) : o (UniverseLevels.finite b n) < o (tail b n) := by
  have r : Reliable (nextAd b n) := fun _ p => valid b n _ ⟨p.1,includeAd p.2⟩
  rw [← exactLine b n]
  exact lt_of_le (Scale.below (.some (bounded (boundedColumn b n) 1).pure) r
    (q := test b n) ⟨Scale.law _,oneMore b n⟩) (Increment.relation fun _ => includeAd)

theorem ascend (b n : Nat) : o (tail b n) < o (tail b (n+1)) :=
  lt_trans (above b n) (lowerGap b (n+1))

theorem supremum (b : Nat) :
    o (External b) = sup (fun n => o (theory (b+n) b)) := by
  apply le_antisymm
  · rw [value]
    apply sup_le
    intro n
    have h := le_sup (fun r => o (theory (b+r) b)) n
    rw [asTail] at h
    exact lt_le (lt_of_le (lowerGap b n) h)
  · apply sup_le
    intro n
    rw [asTail]
    exact lt_le (lt_trans (above b n) (proper b (n+1)))

end

section
open MahloDomains IIR.RecursiveMahlo

section
/-! A proof in the scheme uses only finitely many applications of the
admissible cover of a single larger domain. -/
variable {l i c : Nat} {Γ : SetLogic.Seq l}

theorem allTails (u : Ordinary M d) (h : Within M d (mahloRequest (i+1)))
    (p : Models M KP) (e : Extensional M) (n : Nat) :
    TrueIn M (Tails.request i n) := by
  have v : Stack M (i+1) 0 d := ⟨u,h⟩
  obtain ⟨a,z,t⟩ := v.supply
  have r : ∃ x, M.mem x d ∧ Tails.tall M i n x := by
    induction n with
    | zero => exact ⟨a,z,chain.map (fun _ => (domain_iff ((kp_rules _).mp p) e).mp)
        ((nested i).mpr t)⟩
    | succ j ih =>
      obtain ⟨x,o,g⟩ := ih
      have q : Within M d (Increment.next SetLogic.ext) := u.2
      obtain ⟨y,k,y'⟩ := (show ∀ b, M.mem b d →
        ∃ m, M.mem m d ∧ Scoped M d (cons m (one b)) (Increment.cell SetLogic.ext) from q) x o
      have b := (Increment.valid (Thin.pureAx 0)).absolute u.1.trans ((members_one o).extend k)
      have m : Sat M (cons y (one x)) (Increment.cell SetLogic.ext) := b.mp y'
      simp only [Increment.cell,Sat,sat_inside,sat_restrict,scoped_embed] at m
      exact ⟨y,k,(admits p).mp m.2.1,x,m.1,g⟩
  obtain ⟨x,_,s⟩ := r
  exact (Tails.read p _ _).mpr ⟨x,s⟩

theorem fromAd (p : SetLogic.Deriv (Tails.Theory i) Γ) :
    SetLogic.Deriv (UniverseLevels.finite (i+1) 0) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | base k => exact ax_theorem (.base k)
  | top n =>
    apply complete_extensional (.base .extAx) (Increment.pure (pureRequest _ _))
      (Tails.pure (.top n))
    intro D M e t
    obtain ⟨d,r⟩ := (meaning ..).mp (t .step)
    exact allTails r.1 r.2 (fun _ b => t (.base b)) e n

theorem gapAd (i : Nat) : o (Tails.Theory i) < o (UniverseLevels.finite (i+1) 0) :=
  lt_of_le ((Above.location i).2.1) (le_trans
    (Increment.relation (fun _ => (Scale.asLimit (i+1)).mp)) (lt_le (aboveOneCover (i+1))))

def marks (k b : Nat) := min b (k+1)

theorem split (k b : Nat) :
    k < b ∧ theory k b = Tails.Theory k ∨ b ≤ k ∧ theory k b = tail b (k-b) := by
  by_cases e : k < b
  · exact .inl ⟨e,atFull e⟩
  · exact .inr ⟨Nat.le_of_not_lt e,by unfold theory base;rw [ite_eq_right e];rfl⟩

theorem horizontal (v : Provable (tail b n) (PR.WF q)) (h : n ≤ i) :
    Provable (tail b i) (PR.WF q) := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact v
  exact below (extend l (high v))

theorem forward (v : Provable (theory k c) (PR.WF q)) :
    Provable (External (marks k c)) (PR.WF q) := by
  rcases split k c with ⟨h,e⟩|⟨h,e⟩ <;> rw [e] at v
  · rw [marks,Nat.min_eq_right h]
    exact includeFinite (fromAd v)
  · rw [marks,Nat.min_eq_left (by omega)]
    exact includeFinite (high v)

theorem upperRow (k b : Nat) : o (theory k b) < o (External (marks k b)) := by
  rcases split k b with ⟨h,e⟩|⟨h,e⟩ <;> rw [e]
  · rw [marks,Nat.min_eq_right h]
    exact lt_trans (gapAd k) (proper _ _)
  · rw [marks,Nat.min_eq_left (by omega)]
    exact lt_trans (above _ _) (proper _ _)

theorem higher {j : Nat} (p : Provable (External b) (PR.WF q)) (h : b < marks j c) :
    Provable (theory j c) (PR.WF q) := by
  have v := (steps b _).2.1 (toCover p)
  have t (i : Nat) (a : b ≤ i) : Provable (Tails.Theory i) (PR.WF q) :=
    (steps i _).2.2.1 ((same_stage i _).mpr (FiniteTarget.step a ((same_stage b _).mp v)))
  unfold marks at h
  rcases split j c with ⟨l,e⟩|⟨l,e⟩ <;> rw [e]
  · exact t j (by omega)
  · cases c with
    | zero => omega
    | succ c => exact below (extend (Nat.zero_le _) (fromAd (t c (by omega))))

end

section
/-! Ordinal order and exact acceptance thresholds of the mixed reference
theories. The pair compared here is (number of active places, total height).
The latter equivalently counts ordinary places once the first is fixed. -/
variable {l i j c : Nat} {Γ : SetLogic.Seq l}

def earlier (k b j c : Nat) :=
  marks k b < marks j c ∨ marks k b = marks j c ∧ k < j

theorem rowStrict (h : i < n) : o (tail b i) < o (tail b n) :=
  lt_of_le (ascend _ _) (Increment.relation fun _ u => horizontal u h)

theorem ordered (h : earlier k b j c) : o (theory k b) < o (theory j c) := by
  rcases h with l|⟨e,l⟩
  · exact lt_of_le (upperRow k b) (Increment.relation fun _ u => higher u l)
  unfold marks at e
  rcases split k b with ⟨a,p⟩|⟨a,p⟩ <;> rcases split j c with ⟨d,u⟩|⟨d,u⟩ <;> rw [p,u]
  · omega
  · obtain rfl : c = k+1 := by omega
    exact lt_trans (gapAd k) (le_lt
      (Increment.relation fun _ t => extend (Nat.zero_le _) t) (lowerGap _ _))
  · omega
  · obtain rfl : c = b := by omega
    exact rowStrict (by omega)

theorem lex (k b j c : Nat) :
    o (theory k b) < o (theory j c) ↔ earlier k b j c := by
  refine ⟨fun h => ?_,ordered⟩
  by_cases l : earlier j c k b
  · exact (lt_not_ge.mp h (lt_le (ordered l))).elim
  apply Classical.byContradiction
  intro m
  unfold earlier marks at l m
  have equal : j = k := by omega
  subst j
  have u : theory k b = theory k c := by
    by_cases a : k < b
    · rw [atFull a,atFull (show k < c by omega)]
    have e : b = c := by omega
    rw [e]
  rw [u] at h
  exact irrefl _ h

theorem previous (u : i < b) : o (External i) < o (UniverseLevels.finite b n) := by
  cases b with
  | zero => omega
  | succ b =>
    have r : o (External i) ≤ o (theory b (b+1)) :=
      Increment.relation fun _ p => higher p (by unfold marks;omega)
    rw [atFull (Nat.lt_succ_self b)] at r
    exact lt_of_le (le_lt r (gapAd b)) (Increment.relation fun _ t => extend (Nat.zero_le _) t)

theorem testAccepted (b n k c : Nat) :
    Provable (theory k c) (PR.WF (test b n)) ↔
      b < marks k c ∨ b = marks k c ∧ b+n ≤ k := by
  rcases Nat.lt_trichotomy b (marks k c) with h|e|h
  · exact iff_of_true (higher (includeFinite (atSuccessor b n)) h) (.inl h)
  · subst b
    rw [marks]
    rcases split k c with ⟨a,r⟩|⟨a,r⟩ <;> rw [r]
    · rw [Nat.min_eq_right a]
      refine iff_of_false (fun t => ?_) (by omega)
      have z := (cutoff _ _ _).mp (fromAd t)
      omega
    · rw [Nat.min_eq_left (by omega)]
      refine ⟨fun p => ?_,fun h => ?_⟩
      · have z := (cutoff _ _ _).mp (high p)
        omega
      · exact horizontal (firstExtra _ _) (by omega)
  · refine iff_of_false (fun t => ?_) (by omega)
    have z := line_le (q := test b n) (S := theory k c)
      ⟨Scale.law _,t⟩ (Scale.soundLine (pureRequest b n) (trusted b n))
    rw [exactLine] at z
    exact lt_not_ge.mp (lt_trans (upperRow k c) (previous h)) z

theorem entry (k b i : Nat) :
    Provable (theory k b) (PR.WF (Scale.mesh 0 i)) ↔ i ≤ marks k b := by
  rcases split k b with ⟨l,e⟩|⟨l,e⟩ <;> rw [e,marks]
  · rw [Above.atTail];omega
  rw [Nat.min_eq_left (by omega)]
  constructor
  · intro p
    have v := (steps b _).2.1 (toCover (includeFinite (high p)))
    exact (Scale.atStage 0 i b).mp v
  intro r
  cases b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero r
    apply below
    apply extend (Nat.zero_le _)
    apply Increment.in_theory (pureRequest _ _) _
    intro D M w f h
    obtain ⟨d,s⟩ := (meaning ..).mp h
    obtain ⟨x,m,t⟩ := (show ∃ x, M.mem x d ∧ Interior M x Seven.table by
      have p : Within M d (Increment.next SetLogic.ext) := s.1.2
      have o := (Table.inside f s.1.1).owner
      obtain ⟨x,m,t⟩ := (show ∀ y, M.mem y d →
        ∃ x, M.mem x d ∧ Scoped M d (cons x (one y)) (Increment.cell SetLogic.ext) from p) w o
      have v := (Increment.valid (Thin.pureAx 0)).absolute s.1.1.trans ((members_one o).extend m)
      have u : Sat M (cons x (one w)) (Increment.cell SetLogic.ext) := v.mp t
      simp only [Increment.cell,Sat,sat_inside,sat_restrict,scoped_embed] at u
      exact ⟨x,m,u.2.1⟩)
    have v : Within M d (Intervals.condition 0 0) := s.2
    exact Browse.realize f (Ribbon.certify f (Above.paid f m t s.1.1 (Intervals.pure 0 0) v))
  | succ b => exact below (extend (Nat.zero_le _)
      (fromAd ((Above.atTail ..).mpr (by omega))))

end

end

end Mixed

/-! A separate external union for the first height without active data.
Every instance asks for a finite chain of admissible domains only.
In particular there is no fixed recursively inaccessible domain. -/
namespace Bottom
open GeneralIIR GeneralIIR.LevelSemantics GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open MahloDomains Stratification.Finite IIR.RecursiveMahlo

def cell : F 1 := SetLogic.inside 0 Seven.table
def theory := Mixed.Scheme cell

theorem valid : Matrix cell := matrix_inside ..

theorem read (v : Models M KP) (d : D) :
    Sat M (one d) cell ↔ admissible M d := by
  rw [cell,sat_inside]
  exact admits v

variable {l : Nat} {Γ : SetLogic.Seq l}
theorem room (p : SetLogic.Deriv theory Γ) : SetLogic.Deriv (Increment.theory (ax 1)) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | kp k => exact ax_theorem (.base k)
  | tail j =>
    apply complete_extensional (.base .extAx) (Increment.pure (pureAx 1))
      (.some (Mixed.bounded valid j).pure)
    intro D M e h
    have v := (Increment.read ..).mp (show TrueIn M (ax 1) from h .step)
    have t : Models M KP := fun _ c => h (.base c)
    induction j with
    | zero =>
      obtain ⟨a,_⟩ := Origin.has_natural ((kp_rules M).mp t) e
      obtain ⟨x,_,s,_⟩ := v a
      exact ⟨x,(read t x).mpr ((admits t).mp s)⟩
    | succ j ih =>
      obtain ⟨d,s⟩ := ih
      obtain ⟨y,z,a,_⟩ := v d
      exact ⟨y,(Mixed.read t _ _ y).mpr
        ⟨(admits t).mp a,d,z,(Mixed.read t _ _ d).mp s⟩⟩

theorem inDomain :
    Provable (UniverseLevels.finite 0 0) (PR.WF (Scale.schedule (ax 1))) := by
    apply Increment.in_theory (pureRequest 0 0) _
    intro D M w f h
    obtain ⟨d,s⟩ := (meaning ..).mp h
    obtain ⟨x,m,t⟩ := (show ∃ x, M.mem x d ∧ Interior M x Seven.table by
      have p : Within M d (Increment.next SetLogic.ext) := s.1.2
      have o := (Table.inside f s.1.1).owner
      obtain ⟨x,m,t⟩ := (show ∀ y, M.mem y d →
        ∃ x, M.mem x d ∧ Scoped M d (cons x (one y)) (Increment.cell SetLogic.ext) from p) w o
      have v := (Increment.valid (Thin.pureAx 0)).absolute s.1.1.trans ((members_one o).extend m)
      have u : Sat M (cons x (one w)) (Increment.cell SetLogic.ext) := v.mp t
      simp only [Increment.cell,Sat,sat_inside,sat_restrict,scoped_embed] at u
      exact ⟨x,m,u.2.1⟩)
    exact Browse.realize f (Ribbon.certify f (Above.paid f m t s.1.1 (pureAx 1) s.1.2))

theorem smaller : o theory < o (UniverseLevels.finite 0 0) := by
  apply le_lt (Increment.relation fun _ => room)
  have v : L (UniverseLevels.finite 0 0) (Scale.schedule (ax 1)) := ⟨Scale.law _,inDomain⟩
  rw [← Scale.exactly (pureAx 1) (trusted 0 0 _ v)]
  exact Scale.below (pureRequest 0 0) (trusted 0 0) v

theorem strict : o theory < o (Mixed.theory 0 0) := by
  rw [← Nat.zero_add 0, Mixed.asTail]
  exact lt_trans smaller (Mixed.lowerGap 0 0)

structure Chain (M : Model D) (d : Nat → D) : Prop where
  adm (i : Nat) : admissible M (d i)
  mem (i : Nat) : M.mem (d i) (d (i+1))

theorem chain (s : Saturated M) (t : Models M theory) : ∃ d, Chain M d := by
  have k : Models M KP := fun _ c => t (.kp c)
  obtain ⟨d,u⟩ := Mixed.common s t valid
  refine ⟨d,?_,fun i => (u (i+1)).2⟩
  rintro (_|j)
  · exact (read k _).mp (u 0)
  · exact (u (j+1)).1

theorem atChain {C : F 0} (p : SetLogic.Pure C)
    (h : ∀ {D : Type} {M : Model D} {w : D} (_ : Frame M w) {d},
      Chain M d → Saturated M → TrueIn M C) : Provable theory C := by
  apply complete
  intro M r
  obtain ⟨D,N,_,u,s,e⟩ := saturate M ((true_ext M).mp (r (.kp .extAx)))
  have v : Models N theory := fun C c => (e C (Mixed.pure valid c)).mpr (r c)
  have q := (kp_rules N).mp (show Models N KP from fun _ c => v (.kp c))
  obtain ⟨w,o⟩ := Origin.has_natural q u
  obtain ⟨d,g⟩ := chain s v
  exact (e _ p).mp (h ⟨q,u,o⟩ g s)

end Bottom

end UniverseLevels

namespace Annotated.Layered.SmallTrial
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (PR F cons neg ren)
open SetLogic.PR.Arith (TI v₁ count up₂ Progress)
open GeneralIIR.Subgraph (Test Goal)
open GeneralIIR.Subgraph.Open (Engine Image Change Pairs Catalogue actualEdge installed)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
variable {q : PR 2} {K : Engine d} {P : Pairs d} {y : M.D w} {l : Nat}

/- It suffices to carry a bounded clash into the accepting diagram.
   The current diagram need not have KP, or contain any future model. -/
def Stage (d : Diagram M) (w : M.World) (q : PR 2) : Prop :=
  ∀ (J : StableTest.Sheet SetLogic.KP) (n : Nat),
    StableTest.Closed (StableTest.clash q) J (UniverseLevels.Mixed.layers UniverseLevels.Bottom.cell n) →
    ∀ {v : M.World} (_a : M.Map w v) (e : M.Env (count q + 3) v),
      d.Holds e (StableTest.clash q) → M.stop v

def Trial (d : Diagram M) (w : M.World) (q : PR 2) (y : M.D w) : Prop :=
  ∀ ρ : M.Env (count q + 2) w, d.Holds ρ (Test q) →
    d.Holds (cons y ρ) (TI (Fin.succ 0) (Fin.succ v₁) 0)

theorem forceTI (h : ∀ {v} (_a : M.Map w v) (e : M.Env (count q + 3) v),
    d.Holds e (StableTest.clash q) → M.stop v) (y : M.D w) : Trial d w q y := by
  let b := TI (Fin.succ (0 : Fin (count q + 2))) (Fin.succ v₁) 0
  intro ρ t
  apply (d.val b).stable (ρ := cons y ρ)
  intro v a n
  let e := M.move a (cons y ρ)
  have z : d.Holds e (ren Fin.succ (Test q)) := by
    unfold Diagram.Holds
    rw [renamed]
    exact stronger (d := d) (ρ := ρ) (A := Test q) a t
  have u : d.Holds e (neg b) := by
    unfold Diagram.Holds
    rwa [opposite]
  exact h a e ⟨z,u⟩

theorem Stage.trial (h : Stage d w q)
    (p : SetLogic.Provable UniverseLevels.Bottom.theory (PR.WF q)) (y : M.D w) : Trial d w q y := by
  obtain ⟨L,v⟩ := StableTest.usedOnce (GeneralIIR.Subgraph.convert
    (T := UniverseLevels.Mixed.Scheme UniverseLevels.Bottom.cell) (fun _ t => .kp t) p)
  obtain ⟨J,n,a⟩ := StableTest.compact L v
  exact forceTI (h J n a) y

end Annotated.Layered.SmallTrial

set_option maxRecDepth 3000
set_option maxHeartbeats 640000
namespace Annotated.Layered.Ground.Width
open Annotated.Write hiding U
open Annotated.Layered.StableTest.Width (Bin bin join half halfAt joinAt sectionEq constCase constCaseAt constCaseEq)
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (Able)
open Annotated.Layered.Tableau (Coin)
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T s t a b c u v z f g n F I J x y : Obj X} {i j k l : Nat}

/-! The two projections return a single dependent pair. Its path to
the original pair suffices for every predicate on the sum. -/
variable {D : Family X} {R : Row X}
variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀

def fibres (i : Nat) (C I : Obj X) (D : Family X) :=
  Tall.carrier i i (Slots i C I) (sizes i C D)
def tuple (i : Nat) (C I : Obj X) (D : Family X) (a b : Obj X) :=
  Tall.pair i i (Slots i C I) (sizes i C D) a b
def reportAll (i : Nat) (C I : Obj X) (D : Family X) : Row X :=
  fun q => tuple i C I D (K q.1.2) (K q.2) q.1.1

theorem checkRows : Tall.Cell E i i (Slots i C I) (sizes i C D) :=
  ⟨slotsAt c₀ i₀,sizesAt c₀ i₀ d₀⟩

theorem fibresAt : Form E (fibres i C I D) i :=
  (checkRows c₀ i₀ d₀).form.level (Nat.max_self i)

theorem reportAt : TermAt (sizesAt c₀ i₀ d₀).bind (reportAll i C I D)
    (valueType (fibres i C I D)) := by
  let l := slotsAt c₀ i₀
  let h := sizesAt c₀ i₀ d₀
  exact ((checkRows c₀ i₀ d₀).pull (l.drop.comp h.drop)).packAt (l.var.pull h.drop) h.var

variable (a₀ : Form E A j)
  (r₀ : TermAt (sizesAt c₀ i₀ d₀).bind R (valueType A))
include a₀ r₀
variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q
variable (z₀ : TermAt E z (Slots i C (batch i C I D)))
  (e : EqAt E (root i C (batch i C I D) z) (address i C I D a b) (Bin C))
include z₀ e

theorem unloadEq [Fits j] :
    Coin E j A (unload i C I D R z) (useAt R a b) := by
  let s := slotsAt c₀ (batchAt c₀ i₀ d₀)
  let r := takeAt c₀ i₀ d₀ r₀ s.drop s.var
  let v := (beta s (a₀.wk s.drop) r z₀).rev
  let y := r₀.pull (insertOver (p.insert (slotsAt c₀ i₀)) (sizesAt c₀ i₀ d₀) q)
  exact (Coin.ofEq a₀ v.first v).trans (heapEq c₀ i₀ d₀ a₀ r₀ p q z₀ e) a₀ v.first v.second y

omit a₀ r₀ in
theorem sectionCoin :
    Coin E i (fibres i C I D) (tuple i C I D (id1 i C I D z) (id2 i C I D z))
      (tuple i C I D a b) :=
  unloadEq c₀ i₀ d₀ (fibresAt c₀ i₀ d₀) (reportAt c₀ i₀ d₀) p q z₀ e

omit a₀ r₀ in
theorem restore [Fits j] {P : Family X} (h : Form (fibresAt c₀ i₀ d₀).bind P j)
    (s : Able E (fill P (tuple i C I D (id1 i C I D z) (id2 i C I D z)))) :
    Able E (fill P (tuple i C I D a b)) := by
  let l := checkRows c₀ i₀ d₀
  exact (sectionCoin c₀ i₀ d₀ p q z₀ e).lift (fibresAt c₀ i₀ d₀)
    (l.packAt (id1At c₀ i₀ d₀ z₀) (id2At c₀ i₀ d₀ z₀)) (l.packAt p q) h s

end Annotated.Layered.Ground.Width

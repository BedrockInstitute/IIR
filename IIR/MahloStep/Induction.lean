module

public import IIR.MahloStep.Instances

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U

section
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}

section
/-! Register a name with an always true guard in the same table and use it to package
the given parameters and lists. -/
def sunrise (i : Nat) (M : Room X) := Annotated.Layered.Mahlo.VTree.Guard.vacant i (family i M.pt)

def day (i : Nat) (M : Room X) : Supplement X :=
  fun L m W _ _ C => Hull.Has L (localNames i (M.to m)) W C (sunrise i (M.to m))

omit [WithTrees] [WithComputation] in
theorem sunriseMove (i : Nat) (M : Room X) (m : Y → X) :
    sunrise i M ∘ m = sunrise i (M.to m) := Guard.emptyMove i (family i M.pt) m

theorem green [Charged 0] [Deep i] (s : Site E i M) : Supply E i M (day i M) := by
  intro O T B A C D t
  obtain ⟨_,b⟩ := t.entry
  refine (Code.birth b (Annotated.Layered.Mahlo.VTree.Guard.vacantAt (famTy s.points))).deduce ?_
  intro Y L m W d _ _ h
  have e := h (.refl L)
  change Hull.Has L (localNames i (M.to m)) W (chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) d) (sunrise i (M.to m))
  rw [← sunriseMove]
  exact e

def addSupply (p q : Supplement X) : Supplement X :=
  fun L m W B A C => p L m W B A C ∧ q L m W B A C

omit [WithTrees] in
theorem Supply.add [Deep i] {p q : Supplement X} (a : Supply E i M p) (b : Supply E i M q) :
    Supply E i M (addSupply p q) :=
  fun r => Code.both r.output (a r) (b r)

end

section
/-! Add the chosen collection matrix and the constantly true guard to the same table. -/
variable {k : Nat} {ρ : Fin k → Obj X}
variable {a : Field X} {R : Rate X}

theorem makeAtlasCol [Charged 0] [Charged i] [Deep i] (s : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (j : Inputs E i M f g u y) (P : Bounded.Code (k+2)) :
    ∃ T b o W B A C D, Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      Lamps E i M W C ∧ Hull.Has E (localNames i M) W C (sunrise i M) ∧ CanAsk E i M W A C P :=
  makeAtlasWith s v p₀ r j _ (Supply.add (green v.source) (prepare v.source P))

end

end Place.AddressClosure.LocalFields

end

section
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Imprint

section
/-! Fix a small operation of finite arity. Its result needs an address only when all
its arguments already have addresses. -/
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}

abbrev Act (k : Nat) := ∀ {X : Type}, Nat → Room X → (Fin k → Obj X) → Obj X

structure Method {k : Nat} (u : Act k) : Prop where
  checked : ∀ {X : Type} {i : Nat} [Deep i] {E : Base X} {M : Room X} {ρ : Fin k → Obj X},
    Site E i M → Env E i (localNames i M) ρ → TermAt E (u i M ρ) (sky i M)
  maps : ∀ {X Y : Type} (i : Nat) (M : Room X) (ρ : Fin k → Obj X) (m : Y → X),
    u i M ρ ∘ m = u i (M.to m) (change ρ m)

def Closed (E : Base X) (i : Nat) (M : Room X) (W A : Obj X) (u : Act k) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Env L i (localNames i (M.to m)) ρ →
    AtCode L (sky i (M.to m)) (W ∘ m) (A ∘ m) ρ →
    Hull.Has L (sky i (M.to m)) (W ∘ m) (A ∘ m) (u i (M.to m) ρ)

variable {u : Act k}

def extra (i : Nat) (M : Room X) (u : Act k) : Supplement X :=
  fun L m W _ A _ => Closed L i (M.to m) W A u

def localBatch (i : Nat) (M : Room X) (O A : Obj X) (u : Act k) : Batches X k :=
  fun L m W D ρ => Hull.Has L (sky i (M.to m)) W (Canopy.chain W (O ∘ m) (sky i M ∘ m) (A ∘ m) D) (u i (M.to m) ρ)

variable [WithComputation]

omit [WithTrees] in
theorem Method.supply [Deep i] (h : Method u) (s : Site E i M) : Supply E i M (extra i M u) := by
  intro O T B A C D r
  obtain ⟨_,a⟩ := r.title
  have q : enterEach E i O (sky i M) (localBatch i M O A u) := by
    intro Y L m b ρ t
    let j := h.checked (ρ:=ρ) (s.pull b) t
    refine (LocalFields.Code.birth (a.pull b) j).deduce ?_
    intro Z K n W d _ _ e
    have c := e (.refl K)
    change Hull.Has K (sky i (M.to (m ∘ n))) W (Canopy.chain W (O ∘ m ∘ n) (sky i M ∘ m ∘ n) (A ∘ m ∘ n) d)
      (u i ((M.to m).to n) (change ρ n))
    rw [← h.maps]
    exact c
  refine (LocalFields.Code.multi a q).deduce ?_
  intro Y L m W d _ _ v Z K n ρ p g e
  exact v p g e

end

section
/-! Small operations give a pair of two parameters, a bound for the union and the set
of all natural numbers. -/
open scoped Annotated.Layered.Starting
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}

def formTable (i : Nat) (M : Room X) := values i (family i M.pt) M (words i M)

theorem fullTable [Deep i] (s : Site E i M) :
    Sense E i i (localNames i M) M (formTable i M) :=
  decode (localWords s)

theorem litTable [BottomRoom] [Deep i] (s : Site E i M) :
    Lit E (localNames i M) M (formTable i M) (topGate i M) :=
  ⟨Annotated.Layered.Mahlo.VTree.Guard.vacantAt (localWords s).syntaxTy,trueEverywhere (localWords s)⟩

def pair : Act 2 :=
  fun i M ρ => pairNames i (localNames i M) (topGate i M) (ρ 1) (ρ 0)
def join : Act 1 :=
  fun i M ρ => unionName i (localNames i M) (topGate i M) (ρ 0)
def omega : Act 0 :=
  fun i M _ => Infinite.forever i (localNames i M) (topGate i M)

theorem pairMethod [BottomRoom] : Method pair := by
  refine ⟨fun s e => (fullTable s).pairedAt (litTable s) (e 1) (e 0),?_⟩
  intro X Y i M ρ m
  cases i <;> rfl

theorem joinMethod [BottomRoom] : Method join := by
  refine ⟨fun s e => (fullTable s).unionAt (litTable s) (e 0),?_⟩
  intro X Y i M ρ m
  unfold join
  rw [Sense.unionPull,topMove]
  rfl

theorem omegaMethod [BottomRoom] : Method omega := by
  refine ⟨fun s _ => (Infinite.full (fullTable s) (litTable s)).code,?_⟩
  intro X Y i M ρ m
  cases i <;> rfl

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}

section
/-! Keep the children of the original set and conjoin each original guard with the
bounded formula to be tested. -/
open Bounded (openAt)

def cookie (i : Nat) (F t y : Obj X) (b : Code (k+1)) (ρ : Fin k → Obj X) :=
  assemble (Ix i (Name i F) y) (Name i F) (together i F t (applied (Ix i (Name i F) y) (Name i F) (gate i (Name i F) y))
    (Function.curry (matrixAt i b (next F) (next t) (onBranches i F y ρ))))

def select (i : Nat) (F t y : Obj X) (b : Code (k+1)) (ρ : Fin k → Obj X) :=
  node i (Name i F) (Ix i (Name i F) y) (cookie i F t y b ρ) (child i (Name i F) y)

theorem readCookie [Deep j] [Deep i] (s : Model.Laws E i j F t N D) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Range E i j F N D (Ix i (Name i F) y)
      (cookie i F t y b ρ) (screened i j (Name i F) D y (openAt i j (Name i F) N D b ρ)) := by
  let c := s.target.syntaxTy
  exact ((Model.gatesRead s (size c y₀) (gates c y₀)).conjunction s
    (Model.branchTest (Model.matrixSound i j b) s h y₀)).range s

theorem showSelect [Deep j] [Deep i] (s : Model.Laws E i j F t N D) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Shows E i j (Name i F) N D (Ix i (Name i F) y)
      (screened i j (Name i F) D y (openAt i j (Name i F) N D b ρ))
      (child i (Name i F) y) (select i F t y b ρ) := by
  let q := readCookie s b h y₀
  let u := s.target.showNode q.size q.terms (children s.target.syntaxTy y₀)
  refine u.alternative q.batch ?_
  intro Y L m w a r w₀ a₀
  exact (q.atArg r a₀).atPoint w₀

end

section
/-! At any level, the connective and small quantifier laws suffice to read this
separation instance pointwise. -/
theorem selectLaw [Deep j] [Deep i] (s : Model.Laws E i j F t N D) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F)))
    (x₀ : TermAt E x (Name i (Name i F))) (w₀ : Here E N w) :
    Has E (member i j (Name i F) N D x (select i F t y b ρ)) w ↔
      Has E (member i j (Name i F) N D x y) w ∧
      Has E (Bounded.val i j (Name i F) N D b (SetLogic.cons x ρ)) w := by
  let p := (Bounded.semantics s.target b).scope h
  let q := showSelect s b h y₀
  rw [← Bounded.entry]
  exact ⟨s.target.screenedOnly y₀ p.dataAt p.same q x₀ w₀,
    fun z => s.target.screenedAll y₀ p.dataAt p.same q x₀ w₀ z.1 z.2⟩

omit [Book] [WithTrees] in
theorem cookieMove (i : Nat) (F t y : Obj X) (b : Code (k+1))
    (ρ : Fin k → Obj X) (m : Y → X) :
    cookie i F t y b ρ ∘ m = cookie i (F ∘ m) (t ∘ m) (y ∘ m) b (change ρ m) := by
  let u : Y × Word → X × Word := fun q => (m q.1,q.2)
  have g : change (onBranches i F y ρ) u =
      onBranches i (F ∘ m) (y ∘ m) (change ρ m) :=
    branchChange i F y ρ (m ∘ Prod.fst) Prod.snd
  have z := matrixMove i b (next F) (next t) (onBranches i F y ρ) u
  rw [g] at z
  have e : Function.curry (matrixAt i b (next F) (next t) (onBranches i F y ρ)) ∘ m =
      Function.curry (matrixAt i b (next (F ∘ m)) (next (t ∘ m))
        (onBranches i (F ∘ m) (y ∘ m) (change ρ m))) := congrArg Function.curry z
  change assemble (Ix i (Name i F) y ∘ m) (Name i F ∘ m) (together i (F ∘ m) (t ∘ m)
    (applied (Ix i (Name i F) y) (Name i F) (gate i (Name i F) y) ∘ m)
    (Function.curry (matrixAt i b (next F) (next t) (onBranches i F y ρ)) ∘ m)) = _
  rw [e]
  rfl

end

section
/-! A standard bounded formula code gives a separation rule that remains available
under all subsequent substitutions. -/
omit [Book] [WithTrees] in
theorem selectMove (i : Nat) (F t y : Obj X) (b : Code (k+1))
    (ρ : Fin k → Obj X) (m : Y → X) :
    select i F t y b ρ ∘ m = select i (F ∘ m) (t ∘ m) (y ∘ m) b (change ρ m) := by
  unfold select
  rw [← cookieMove]
  rfl

def slice (b : Code (k+1)) : Act (k+1) :=
  fun i M ρ => select i (family i M.pt) (bright i M) (ρ 0) b (ρ ∘ Fin.succ)

theorem sliceMethod (b : Code (k+1)) : Method (slice b) := by
  constructor
  · intro X i _ E M ρ s h
    exact (showSelect (Model.original (localWords s) (alwaysOn s)) b
      (ρ:=ρ ∘ Fin.succ) (fun l => h l.succ) (h 0)).code
  · intro X Y i M ρ m
    exact selectMove i (family i M.pt) (bright i M) (ρ 0) b (ρ ∘ Fin.succ) m

theorem sliced [Deep i] [Deep j] (s : Model.Laws E i j (family i M.pt) (bright i M) N D)
    (b : Code (k+1)) (h : Env E i (localNames i M) ρ)
    (y₀ : TermAt E y (sky i M)) (x₀ : TermAt E x (sky i M)) (w₀ : Here E N w) :
    Has E (member i j (localNames i M) N D x (slice b i M (SetLogic.cons y ρ))) w ↔
      Has E (member i j (localNames i M) N D x y) w ∧
      Has E (Bounded.val i j (localNames i M) N D b (SetLogic.cons x ρ)) w :=
  selectLaw s b h y₀ x₀ w₀

end

end

end Imprint
end VTree.Guard.Outer

end

end Annotated.Layered.Mahlo

/-! The filter preserves every old branch. Its test is encoded in the
old guard language and read against the new equality. -/
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
open Place.Registry (pad up forget retract)
variable [Book] [Recipes] [WithTrees] {X Y Z : Type}
  {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
  {i j l : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {P Q π : Place.Row X}

namespace Sense
variable (s : Sense E i j F M D) {H : Grid X}
include s
theorem screenedOnly [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (c : Respects E i j F M D H)
    (m₀ : Shows E i j F M (marks D) (Ix i F x) (screened i j F (marks D) x H) (child i F x) z)
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D y z) w) :
    Has E (member i j F M D y x) w ∧ Has E (Place.right H y) w := by
  let q := s.memberAt y₀ x₀
  let k := p.part y₀
  refine (paired q k w₀).mp (s.casesAt m₀ y₀ w₀ (s.core.site.meetAt q k) h ?_)
  intro Y L m v a r v₀ _ a₀ g₀ e₀
  let u := s.pull r
  let y' := y₀.pull r
  let x' := x₀.pull r
  let d := u.core.sub x' a₀
  let z' := (u.core.refineAt x' (p.pull r) a₀ v₀).mp g₀
  exact (paired (q.pull r) (k.pull r) v₀).mpr
    ⟨u.insert y' x' v₀ a₀ z'.1 e₀,c r d y' v₀ (u.sym y' d v₀ e₀) z'.2⟩

theorem screenedAll [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (p : Batch E M (i+1) j (Name i F) H)
    (c : Respects E i j F M D H)
    (m₀ : Shows E i j F M (marks D) (Ix i F x) (screened i j F (marks D) x H) (child i F x) z)
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
    (h : Has E (member i j F M D y x) w) (k : Has E (Place.right H y) w) :
    Has E (member i j F M D y z) w := by
  refine s.byMember y₀ x₀ w₀ (s.memberAt y₀ m₀.code) h ?_
  intro Y L m v a r v₀ l₀ a₀ g₀ e₀
  let u := s.pull r
  let x' := x₀.pull r
  let y' := y₀.pull r
  let d := u.core.sub x' a₀
  let k' := (p.part y₀).move r (w₀.pull r) v₀ l₀ (k.pull r)
  let z' := (u.core.refineAt x' (p.pull r) a₀ v₀).mpr ⟨g₀,c r y' d v₀ e₀ k'⟩
  exact u.enter (m₀.pull r) y' v₀ a₀ z' e₀

end Sense

open Guard Guard.Outer Guard.Outer.Imprint
open VTree.Bounded (Env Code)
variable {k : Nat} {ρ : Fin k → Obj X} {G : Grid X}
theorem readCookie [Layered.Fits j] [Deep i] (s : Model.Laws E i j F t N G) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Model.Range E i j F N G (Ix i (Name i F) y)
      (cookie i F t y b ρ) (screened i j (Name i F) G y (Bounded.openAt i j (Name i F) N (packet i F t G) b ρ)) := by
  let c := s.target.syntaxTy
  exact ((Model.gatesRead s (size c y₀) (gates c y₀)).conjunction s
    (branchTest (matrixSound i j b) s h y₀)).range s

theorem showSelect [Layered.Fits j] [Deep i] (s : Model.Laws E i j F t N G) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F))) :
    Shows E i j (Name i F) N G (Ix i (Name i F) y)
      (screened i j (Name i F) G y (Bounded.openAt i j (Name i F) N (packet i F t G) b ρ))
      (child i (Name i F) y) (Guard.Outer.Imprint.select i F t y b ρ) := by
  let q := readCookie s b h y₀
  let u := s.target.showNode q.size q.terms (children s.target.syntaxTy y₀)
  refine u.alternative q.batch ?_
  intro Y L m w a r w₀ a₀
  exact (q.atArg r a₀).atPoint w₀

theorem selectLaw [Layered.Fits j] [Deep i] (s : Model.Laws E i j F t N G) (b : Code (k+1))
    (h : Env E i (Name i F) ρ) (y₀ : TermAt E y (Name i (Name i F)))
    (x₀ : TermAt E x (Name i (Name i F))) (w₀ : Here E N w) :
    Has E (member i j (Name i F) N (packet i F t G) x (Guard.Outer.Imprint.select i F t y b ρ)) w ↔
      Has E (member i j (Name i F) N (packet i F t G) x y) w ∧
      Has E (Bounded.val i j (Name i F) N (packet i F t G) b (SetLogic.cons x ρ)) w := by
  let p := (Bounded.semantics (read s) b).scope h
  let q := showSelect s b h y₀
  rw [← Bounded.entry]
  exact ⟨(read s).screenedOnly y₀ p.dataAt p.same q x₀ w₀,
    fun z => (read s).screenedAll y₀ p.dataAt p.same q x₀ w₀ z.1 z.2⟩

theorem sliced [Deep i] [Layered.Fits j] (s : Model.Laws E i j (family i M.pt) (bright i M) N G)
    (b : Code (k+1)) (h : Env E i (localNames i M) ρ)
    (y₀ : TermAt E y (Name i (localNames i M))) (x₀ : TermAt E x (Name i (localNames i M))) (w₀ : Here E N w) :
    Has E (member i j (localNames i M) N (localDeck i M G) x (slice b i M (SetLogic.cons y ρ))) w ↔
      Has E (member i j (localNames i M) N (localDeck i M G) x y) w ∧
      Has E (Bounded.val i j (localNames i M) N (localDeck i M G) b (SetLogic.cons x ρ)) w :=
  selectLaw s b h y₀ x₀ w₀

end Annotated.Layered.Mahlo.VTree.DomainTests

set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
open Guard.Outer (familyAlong)

section
omit [Book] [WithTrees] in
theorem memberAlong (i j : Nat) (F : Obj X) (N : Room X) (D : Deck X) (x y : Obj X) (m : Y → X) :
    member i j F N D x y ∘ m =
      member i j (F ∘ m) (N.to m) (D ∘ m) (x ∘ m) (y ∘ m) := rfl

namespace House
variable (s : Sense E i j F N D) (on₀ : Lit E F N (marks D) z)
variable (b₀ : Branches E i W V A C F)
include s on₀ b₀

theorem occupants [Deep i] [Layered.Fits j] :
    Shows E i j F N (marks D) W (unrestricted j) A (plainFamily i F z W A) :=
  s.core.entire on₀ b₀.base.small b₀.names

theorem enter [Layered.Fits j] [Deep i] (x₀ : TermAt E x (Name i F)) (w₀ : Here E N w)
    (d : Hull.Has E (Name i F) W A x) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  obtain ⟨u,u₀,e⟩ := d
  exact s.each on₀ b₀.base.small b₀.names w₀ u₀ x₀ e

theorem belowEntry [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w) (d : Hull.Has E (Name i F) W A y)
    (h : Has E (member i j F N D x y) w) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  let U := (occupants s on₀ b₀).code
  refine s.byMember x₀ y₀ w₀ (s.memberAt x₀ U) h ?_
  intro Y L m v r l v₀ _ r₀ _ e₀
  let t := s.pull l
  let r₁ := t.core.sub (y₀.pull l) r₀
  obtain ⟨u,u₀,e⟩ := d
  let k := b₀.parts l (y₀.pull l) ⟨_,u₀.pull l,e.pull l⟩ r₀
  rw [memberAlong,familyAlong]
  exact t.changeMember r₁ (x₀.pull l) (occupants t (on₀.pull l) (b₀.pull l)).code v₀ (t.sym (x₀.pull l) r₁ v₀ e₀)
    (enter t (on₀.pull l) (b₀.pull l) r₁ v₀ k.1)

theorem transitive [Deep i] [Layered.Fits j] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (w₀ : Here E N w) (h : Has E (member i j F N D y (plainFamily i F z W A)) w)
    (p : Has E (member i j F N D x y) w) :
    Has E (member i j F N D x (plainFamily i F z W A)) w := by
  let d := occupants s on₀ b₀
  refine s.casesAt d y₀ w₀ (s.memberAt x₀ d.code) h ?_
  intro Y L m v r l v₀ q r₀ _ e₀
  let t := s.pull l
  let h₀ := (s.memberAt x₀ y₀).move l (w₀.pull l) v₀ q (p.pull l)
  let h₁ := use (b₀.base.small.wk l) t.core.namesTy (b₀.names.pull l) r₀
  rw [memberAlong] at h₀
  rw [memberAlong,familyAlong]
  exact belowEntry t (on₀.pull l) (b₀.pull l) (x₀.pull l) h₁ v₀ ⟨_,r₀,h₁.same⟩
    (t.changeSet (x₀.pull l) (y₀.pull l) h₁ v₀ e₀ h₀)

end House

end

section
structure TransitiveDomain (E : Base X) (i j : Nat) (F : Obj X) (N : Room X)
    (D : Deck X) (u : Obj X) (ρ : Fin k → Obj X) : Prop where
  typed : TermAt E u (Name i F)
  contains : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → ∀ n,
      Has L (member i j (F ∘ m) (N.to m) (D ∘ m) (ρ n ∘ m) (u ∘ m)) v
  transitive : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x y : Obj Y},
    Arrow L E m → Here L (N.to m) v → TermAt L x (Name i (F ∘ m)) →
    TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) y (u ∘ m)) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x y) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x (u ∘ m)) v

theorem House.bundle [Deep i] [Layered.Fits j] (s : Sense E i j F N D) (on₀ : Lit E F N (marks D) z)
    (b₀ : Branches E i W V A C F) (h : Env E i F ρ)
    (a₀ : ∀ v, Hull.Has E (Name i F) W A (ρ v)) :
    TransitiveDomain E i j F N D (plainFamily i F z W A) ρ := by
  refine ⟨(occupants s on₀ b₀).code,?_,?_⟩
  · intro Y L m v r v₀ n
    obtain ⟨x,x₀,e⟩ := a₀ n
    rw [familyAlong]
    exact enter (s.pull r) (on₀.pull r) (b₀.pull r) ((h n).pull r) v₀ ⟨_,x₀.pull r,e.pull r⟩
  · intro Y L m v x y r v₀ x₀ y₀
    rw [familyAlong]
    exact transitive (s.pull r) (on₀.pull r) (b₀.pull r) x₀ y₀ v₀

end

end Annotated.Layered.Mahlo.VTree.DomainTests

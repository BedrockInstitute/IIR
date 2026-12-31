module

public import IIR.ReflectionData.Representation
public import IIR.Tests.BoundedTruth

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}

section
/-! Represent any small condition by the value of a program. The original position and
its compiled representative are mutually reachable. -/
def testName (i : Nat) (p : World X) :=
  funOf p.field.room.pt (hold (U i)) (Registry.column p.test)

def rewriteTest (i : Nat) (p : World X) :=
  {p with test := AddressClosure.unary i p.field.room (testName i p)}

omit [WithTrees] in
theorem sameTest [Layered.Fits i] {w : Obj Y} (s : Valid E i M a π p) (r : Arrow L E m) (w₀ : Here L (p.field.room.to m) w) :
    Same L (atW ((rewriteTest i p).test ∘ m) w) (atW (p.test ∘ m) w) i := by
  let b := s.localSite.site.points.wk r
  exact Script.beta b (univ b.bind i) (s.small (r.comp b.drop) b.var) w₀

omit [WithTrees] in
theorem Valid.quote [Layered.Fits i] (s : Valid E i M a π p) :
    Valid E i M a π (rewriteTest i p) ∧ Quoted E i (rewriteTest i p) ∧
      Step E i M a π p (rewriteTest i p) unitRow ∧ Step E i M a π (rewriteTest i p) p unitRow := by
  let b := s.localSite.site.points
  have l : TermAt E (testName i p) (line p.field.room.pt (hold (U i))) :=
    funLam b (univ E i) (s.small b.drop b.var)
  refine ⟨⟨s.origin,s.localSite,s.connect,s.root,asFits s.localSite.site l,?_,?_,s.prompt⟩,
    ⟨_,l,rfl⟩,⟨s.self.ride,s.self.advance,?_,s.self.admits⟩,
    ⟨s.self.ride,s.self.advance,?_,s.self.admits⟩⟩
  · intro Y L m v w r v₀ w₀ t z
    exact (s.rising r v₀ w₀ t (z.byEq (sameTest s r v₀))).byEq (sameTest s r w₀).rev
  · intro Y L m w r w₀ z
    exact s.above r w₀ (z.byEq (sameTest s r w₀))
  · intro Y L m w r w₀ z
    exact z.byEq (sameTest s r w₀)
  · intro Y L m w r w₀ z
    exact z.byEq (sameTest s r w₀).rev

end

section
/-! Code any given position. Its representative inherits the hypotheses, and stopping
at the representative implies stopping at the original position. -/
def atCode (r : World (X × Word)) (m : Y → X) (x : Obj Y) :=
  r.to (fun y => (m y,x y))

structure Desk (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (I : Obj X) (r : World (X × Word)) : Prop where
  form : Form E I (i+1)
  point : Valid form.bind i (M.to Prod.fst) (a.to Prod.fst) (π ∘ Prod.fst) r
  place : ∀ {Y : Type} {L : Base Y} {m : Y → X} {p : World Y}, Arrow L E m →
    Valid L i (M.to m) (a.to m) (π ∘ m) p →
    ∃ x, TermAt L x (I ∘ m) ∧
      Step L i (M.to m) (a.to m) (π ∘ m) p (atCode r m x) unitRow ∧
      (Stop L i (M.to m) (a.to m) (π ∘ m) (atCode r m x) → Stop L i (M.to m) (a.to m) (π ∘ m) p)

variable {r : World (X × Word)}
omit [WithTrees] in
theorem Desk.valid (h : Desk E i M a π I r) (g : Arrow L E m) {x : Obj Y}
    (u : TermAt L x (I ∘ m)) :
    Valid L i (M.to m) (a.to m) (π ∘ m) (atCode r m x) :=
  h.point.pull (Mahlo.along g h.form u)

theorem originalStop [Deep i] {r l : Y → X} (h : ObjectTrees.Change L E r l) (s : Valid E i M a π p)
    (z : Stop L i (M.to l) (a.to l) (π ∘ l) (p.to l)) :
    Stop L i (M.to r) (a.to r) (π ∘ r) (p.to r) := by
  obtain ⟨_,t⟩ := s.terminal
  exact (t.read h.fst).mp (((t.read h.snd).mpr z).byEq (h.atType t.form).rev)

theorem desk [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ I r, Desk E i M a π I r := by
  obtain ⟨Y,L,m,p,h⟩ := positions s a₀
  obtain ⟨I,z,d,b⟩ := h.code
  have e : m ∘ d = Prod.fst := funext b.tail
  have l : Valid b.head.bind i (M.to (m ∘ d)) (a.to (m ∘ d)) (π ∘ m ∘ d) (p.to d) :=
    h.point.pull b.inspect
  rw [e] at l
  refine ⟨I,_,b.head,l,?_⟩
  intro Z K n q j v
  obtain ⟨u,u₀,h₀,h₁⟩ := v.quote
  obtain ⟨w,y,rfl,k⟩ := h.full j u u₀
  let g := b.join.pull y
  let c := b.taken y g g.same
  let f := Mahlo.along j b.head g
  have v' := l.pull f
  refine ⟨_,g,?_,?_⟩
  · have l₀ := byChange c h.point v'
    rw [k] at l₀
    exact h₀.compose l₀ v u v'
  · intro t
    apply h₁.pay u v
    rw [← k]
    let o := fun q => d (m (w q),z (w q))
    have y' : m ∘ o = m ∘ w := funext fun q => b.tail (m (w q),z (w q))
    apply originalStop (l:=o) c h.point
    change Stop K i (M.to (m ∘ o)) (a.to (m ∘ o)) (π ∘ (m ∘ o)) (p.to o)
    rw [y']
    exact t

end

section
/-! Positions, advances and stopping for the full outer field all lie one level
higher. Interpret the outer relations at each original position. -/
structure Table (X : Type) where
  width : Obj X
  log : World (X × Word)
  path : Obj X
  paid : Obj X

def Table.to (c : Table X) (m : Y → X) : Table Y :=
  ⟨c.width ∘ m,c.log.to (fun z => (m z.1,z.2)),c.path ∘ m,c.paid ∘ m⟩
def Table.entry (c : Table X) (x : Obj X) := atCode c.log id x
def Table.room (c : Table X) (i : Nat) := Terrain.build (i+1) c.width c.path c.paid

def payable (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X) (r : World (X × Word)) : TestAt X :=
  fun L m x => Stop L i (M.to m) (a.to m) (π ∘ m) (atCode r m x)
def forward (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (r : World (X × Word)) : CheckAt X :=
  fun L m x y => Later L i (M.to m) (a.to m) (π ∘ m) (atCode r m x) (atCode r m y)

structure Ledger (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) : Prop where
  table : Desk E i M a π c.width c.log
  moving : Binary E (i+1) c.width c.width c.path (forward i M a π c.log)
  stop : Unary E (i+1) c.width c.paid (payable i M a π c.log)

theorem ledger [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ c, Ledger E i M a π c := by
  obtain ⟨I,r,h⟩ := desk s a₀
  obtain ⟨z,t⟩ := describeTwo (D:=forward i M a π r) h.form h.form
    fun g x₀ y₀ => laterAt (h.valid g x₀) (h.valid g y₀)
  obtain ⟨x,v⟩ := describe (D:=payable i M a π r) h.form
    fun g x₀ => (h.valid g x₀).terminal
  exact ⟨⟨I,r,z,x⟩,h,t,v⟩

variable {c : Table X}
omit [WithTrees] in
theorem Ledger.fields (b : Ledger E i M a π c) :
    Terrain.Fields E (i+1) c.width c.path c.paid :=
  ⟨b.table.form,b.moving.formed,b.stop.formed⟩

theorem Ledger.site [Deep i] (b : Ledger E i M a π c) : Site E (i+1) (c.room i) := by
  refine ⟨b.fields.unpack,?_,?_,?_⟩
  · intro Y L m x h x₀
    exact (b.moving.read h x₀ x₀).mpr ⟨_,(b.table.valid h x₀).self⟩
  · intro Y L m x y z h x₀ y₀ z₀ s t
    obtain ⟨_,u⟩ := (b.moving.read h x₀ y₀).mp s
    obtain ⟨_,v⟩ := (b.moving.read h y₀ z₀).mp t
    exact (b.moving.read h x₀ z₀).mpr ⟨_,u.compose v (b.table.valid h x₀)
      (b.table.valid h y₀) (b.table.valid h z₀)⟩
  · intro Y L m x y h x₀ y₀ s t
    obtain ⟨_,u⟩ := (b.moving.read h x₀ y₀).mp s
    exact (b.stop.read h y₀).mpr (u.pay (b.table.valid h x₀) (b.table.valid h y₀)
      ((b.stop.read h x₀).mp t))

end

section
variable {c : Table X} {r : World (X × Word)}

section
/-! Every successor can be represented by a code in the outer field. In the reverse
direction it suffices to transfer stopping. -/
omit [WithTrees] in
theorem Desk.pull (s : Desk E i M a π I r) (h : Arrow L E m) :
    Desk L i (M.to m) (a.to m) (π ∘ m) (I ∘ m) (r.to (fun z => (m z.1,z.2))) :=
  ⟨s.form.wk h,s.point.pull (h.pair s.form),fun j => s.place (h.comp j)⟩

namespace Ledger
variable (book : Ledger E i M a π c)
include book

omit [WithTrees] in
theorem pull (h : Arrow L E m) : Ledger L i (M.to m) (a.to m) (π ∘ m) (c.to m) :=
  ⟨book.table.pull h,⟨book.moving.formed.pull h,fun j => book.moving.read (h.comp j)⟩,
    ⟨book.stop.formed.pull h,fun j => book.stop.read (h.comp j)⟩⟩

omit [WithTrees] in
theorem actual (x₀ : Here E (c.room i) x) : Valid E i M a π (c.entry x) :=
  book.table.valid (.refl E) x₀

omit [WithTrees] in
theorem later (x₀ : Here E (c.room i) x) (y₀ : Here E (c.room i) y) :
    Way E (c.room i) x y ↔ Later E i M a π (c.entry x) (c.entry y) :=
  book.moving.read (.refl E) x₀ y₀

omit [WithTrees] in
theorem stopAt (x₀ : Here E (c.room i) x) : Halt E (c.room i) x ↔ Stop E i M a π (c.entry x) :=
  book.stop.read (.refl E) x₀

omit [WithTrees] in
theorem advance (x₀ : Here E (c.room i) x) (v : Valid E i M a π p)
    (b : Step E i M a π (c.entry x) p σ) :
    ∃ y, Here E (c.room i) y ∧ Way E (c.room i) x y ∧ Step E i M a π p (c.entry y) unitRow ∧
      (Halt E (c.room i) y → Stop E i M a π p) := by
  obtain ⟨y,y₀,k,g⟩ := book.table.place (.refl E) v
  exact ⟨y,y₀,(book.later x₀ y₀).mpr ⟨_,b.compose k (book.actual x₀) v (book.actual y₀)⟩,k,
    fun h => g ((book.stopAt y₀).mp h)⟩

end Ledger

end

section
/-! Represent all guards in a single table one level higher. Read their truth under
the current condition pointwise before taking double denial. -/
def seen (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X) (c : Table X) : CheckAt X :=
  fun L m x y => Live L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry y) x

structure Visible (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (x : Obj X) (H : Place.Row X) : Prop where
  fit : Place.Fits E (c.room i) (i+1) H
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L ((c.room i).to m) v →
    (Has L (H ∘ m) v ↔ Live L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v) (x ∘ m))

omit [WithTrees] in
theorem Visible.pull (h : Visible E i M a π c x H) (b : Arrow L E m) :
    Visible L i (M.to m) (a.to m) (π ∘ m) (c.to m) (x ∘ m) (H ∘ m) :=
  ⟨h.fit.pull b,fun r => h.read (b.comp r)⟩

theorem Ledger.display [Deep i] (b : Ledger E i M a π c) (s : Site E i M) :
    ∃ f, Binary E (i+1) (localNames i M) c.width f (seen i M a π c) := by
  apply describeTwo (localWords s).namesTy b.table.form
  intro Y L m x y g x₀ y₀
  exact (liveAt (x:=x) (b.table.valid g y₀) x₀).congr fun _ => .rfl

theorem Ledger.showAt [Deep i] (b : Ledger E i M a π c) (s : Site E i M)
    (h : Binary E (i+1) (localNames i M) c.width f (seen i M a π c))
    (g : Arrow L E m) {x : Obj Y} (x₀ : TermAt L x (localNames i M ∘ m)) :
    Visible L i (M.to m) (a.to m) (π ∘ m) (c.to m) x (AddressClosure.unary (i+1) ((c.to m).room i)
      (call (localNames i M ∘ m) (family (i+1) (c.width ∘ m)) (f ∘ m) x)) := by
  refine ⟨asFits (b.site.pull g) ?_,fun k => h.read (g.comp k) (x₀.pull k)⟩
  exact use ((localWords s).namesTy.wk g) (famTy (b.site.points.wk g)) (h.formed.pull g) x₀

end

section
/-! Transferring stopping back from a representative suffices to reflect both denial
and double denial. -/
theorem Visible.refused [Deep i] (h : Visible E i M a π c x H) (b : Ledger E i M a π c)
    (x₀ : TermAt E x (localNames i M)) (w₀ : Here E (c.room i) w) :
    Has E (Place.no (c.room i) H) w ↔ Refute E i M a π (c.entry w) x := by
  constructor
  · intro z Y L m q σ g q₀ t k
    let d := b.pull g
    let u := w₀.pull g
    obtain ⟨v,v₀,j,e,r₀⟩ := d.advance u q₀ t
    apply r₀
    apply d.site.refute (h.fit.pull g) u (z.pull g) v₀ j
    exact (h.read g v₀).mpr (e.preserve q₀ (d.actual v₀) (x₀.pull g) k)
  · intro z
    refine b.site.dismiss h.fit w₀ ?_
    intro Y L m v g v₀ j k
    let d := b.pull g
    obtain ⟨_,e⟩ := (d.later (w₀.pull g) v₀).mp j
    exact (d.stopAt v₀).mpr (z g (d.actual v₀) e ((h.read g v₀).mp k))

theorem Visible.forced [Deep i] (h : Visible E i M a π c x H) (b : Ledger E i M a π c)
    (x₀ : TermAt E x (localNames i M)) (w₀ : Here E (c.room i) w) :
    Has E (closedAt (c.room i) H) w ↔ Force E i M a π (c.entry w) x := by
  constructor
  · intro z Y L m q σ g q₀ t k
    let d := b.pull g
    let u := w₀.pull g
    obtain ⟨v,v₀,j,e,r₀⟩ := d.advance u q₀ t
    apply r₀
    apply d.site.refute ((b.site.fitsNo h.fit).pull g) u (z.pull g) v₀ j
    exact ((h.pull g).refused d (x₀.pull g) v₀).mpr (e.refute q₀ (d.actual v₀) k)
  · intro z
    refine b.site.dismiss (b.site.fitsNo h.fit) w₀ ?_
    intro Y L m v g v₀ j k
    let d := b.pull g
    obtain ⟨_,e⟩ := (d.later (w₀.pull g) v₀).mp j
    exact (d.stopAt v₀).mpr (z g (d.actual v₀) e
      (((h.pull g).refused d (x₀.pull g) v₀).mp k))

end

section
/-! Encode all projection data in one space of positions in the object calculus. At
the higher level each guard on old names has a stable interpretation. -/
def lanterns (i : Nat) (M : Room X) (c : Table X) (f : Obj X) : Grid X :=
  fun z x => closedAt (c.room i) (AddressClosure.unary (i+1) (c.room i) (call (localNames i M) (family (i+1) c.width) f (hold x))) z

omit [Book] [WithTrees] in
theorem ray (i : Nat) (M : Room X) (c : Table X) (f : Obj X) (m : Y → X) (x : Obj Y) :
    Place.right (lanterns i M c f ∘ m) x =
      closedAt ((c.to m).room i) (AddressClosure.unary (i+1) ((c.to m).room i)
        (call (localNames i M ∘ m) (family (i+1) (c.width ∘ m)) (f ∘ m) x)) := rfl

structure Interpretation (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (c : Table X) (G : Grid X) : Prop where
  positions : Ledger E i M a π c
  names : Sense E i (i+1) (localNames i M) (c.room i) G
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y},
    Arrow L E m → TermAt L x (localNames i M ∘ m) → Here L ((c.room i).to m) w →
    (Has L (Place.right (G ∘ m) x) w ↔
      Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry w) x)

theorem interpret [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ c G, Interpretation E i M a π c G := by
  obtain ⟨c,b⟩ := ledger s a₀
  obtain ⟨f,t⟩ := b.display s.source
  refine ⟨c,lanterns i M c f,b,⟨(localWords s.source).namesTy,b.site,Nat.le_succ _,?_⟩,?_⟩
  · intro Y L m x j x₀
    rw [ray]
    exact ((b.pull j).site.stable (b.showAt s.source t j x₀).fit).levelAt (Nat.max_self _)
  · intro Y L m x w j x₀ w₀
    rw [ray]
    exact (b.showAt s.source t j x₀).forced (b.pull j) x₀ w₀

omit [WithTrees] in
theorem Interpretation.pull (d : Interpretation E i M a π c G) (h : Arrow L E m) :
    Interpretation L i (M.to m) (a.to m) (π ∘ m) (c.to m) (G ∘ m) :=
  ⟨d.positions.pull h,d.names.pull h,fun j => d.reads (h.comp j)⟩

end

/-! Stable readings of guards preserve negation, conjunction and universal
quantification over any small domain. -/
namespace Interpretation
variable (model : Interpretation E i M a π c G)
include model

omit [WithTrees] in
theorem here (x₀ : TermAt E x (localNames i M)) (w₀ : Here E (c.room i) w) :
    Has E (Place.right G x) w ↔ Force E i M a π (c.entry w) x := model.reads (.refl _) x₀ w₀

theorem invert [BottomRoom] [Deep i] (x₀ : TermAt E x (localNames i M)) (w₀ : Here E (c.room i) w) :
    Has E (Place.right G (opposite i M x)) w ↔ Has E (Place.no (c.room i) (Place.right G x)) w := by
  let v := model.positions.actual w₀
  let f := (model.names.light (.refl _) x₀).typed
  refine (model.here (oppositeOn v.view x₀).code w₀).trans ((negative v x₀).trans ?_)
  constructor
  · intro n₀
    refine model.names.site.dismiss f w₀ ?_
    intro Y L m y j y₀ z t
    let d := model.positions.pull j
    obtain ⟨_,e⟩ := (d.later (w₀.pull j) y₀).mp z
    let q := d.actual y₀
    exact (d.stopAt y₀).mpr (((model.pull j).here (x₀.pull j) y₀).mp t (.refl L) q q.self
      (e.refute (v.pull j) q (Refute.pull n₀ j)))
  · intro n₀ Y L m q σ j q₀ h k
    let d := model.positions.pull j
    let u := w₀.pull j
    obtain ⟨y,y₀,z,e,k₀⟩ := d.advance u q₀ h
    let l := d.actual y₀
    apply k₀
    apply d.site.refute (f.pull j) u (n₀.pull j) y₀ z
    exact ((model.pull j).here (x₀.pull j) y₀).mpr
      (liveForce l (x₀.pull j) (e.preserve q₀ l (x₀.pull j) k))

theorem combine [Deep i] (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (w₀ : Here E (c.room i) w) :
    Has E (Place.right G (meetName i M x y)) w ↔
    Has E (Place.right G x) w ∧ Has E (Place.right G y) w := by
  let u := model.positions.actual w₀
  exact (model.here (meetAt u.view x₀ y₀) w₀).trans ((conjunction u x₀ y₀).trans
    (and_congr (model.here x₀ w₀).symm (model.here y₀ w₀).symm))

variable [WithComputation]

theorem gatherAt [Charged i] [BottomRoom] [Deep i] (k : Form E I i) (g₀ : TermAt E g (line I (localNames i M)))
    (w₀ : Here E (c.room i) w) :
    Has E (Place.right G (everyName i M I g)) w ↔ Has E (gather I (hi G I (localNames i M) g)) w := by
  let u := model.positions.actual w₀
  let j := model.names.guards k g₀
  refine (model.here (everyTyped u.view k g₀) w₀).trans ((allSmall u k g₀).trans ?_)
  constructor
  · intro h
    apply j.bring w₀
    intro Y L m x r x₀
    exact (model.reads r (use (k.wk r) (model.names.syntaxTy.wk r) (g₀.pull r) x₀)
      (w₀.pull r)).mpr (h r x₀)
  · intro h Y L m x r x₀
    exact (model.reads r (use (k.wk r) (model.names.syntaxTy.wk r) (g₀.pull r) x₀)
      (w₀.pull r)).mp ((j.pull r).apply (w₀.pull r) (h.pull r) x₀)

end Interpretation

end

end Outer

end

/-! The outer field satisfies the three semantic laws for guards pointwise at the next
higher level. -/
namespace Model
variable {j : Nat} {G H : Grid X}
variable [WithComputation]

theorem outer [Charged i] [BottomRoom] [Deep i] {a : AddressClosure.Field X} {c : Outer.Table X}
    (s : Site E i M) (b : Outer.Interpretation E i M a π c G) :
    Laws E i (i+1) (family i M.pt) (bright i M) (c.room i) G :=
  ⟨⟨_,_,localWords s,alwaysOn s⟩,b.names,fun r => (b.pull r).invert,
    fun r => (b.pull r).combine,fun r => (b.pull r).gatherAt⟩

end Model

end Mahlo.VTree.Guard
end Annotated.Layered

/-! A point records a guard evaluator and its proposed comparison.
No universe of codes for predicates at level j is needed. -/
set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}

structure Packet where
  marks : GridAt
  pair : Word → Word → Word → Word

abbrev Deck (X : Type) := X → Packet

def marks (R : Deck X) : Grid X := fun q => (R q).marks
def similar (_i _j : Nat) (_F : Obj X) (_M : Room X) (R : Deck X) (x y : Obj X) : Place.Row X :=
  fun q => (R q).pair (x q) (y q)
def lantern (i : Nat) (F : Obj X) (R : Deck X) (x : Obj X) :=
  VTree.lantern i F (marks R) x
def cells (i _j : Nat) (F : Obj X) (_M : Room X) (R : Deck X) (x y : Obj X) :
    Place.Matrix X :=
  fun q a b => (R q).pair (below i F x (hold a) q) (below i F y (hold b) q)
def window (i j : Nat) (F : Obj X) (M : Room X) (R : Deck X) (x y : Obj X) :=
  compareAt j M (Ix i F x) (Ix i F y) (lantern i F R x) (lantern i F R y)
    (cells i j F M R x y)

structure Sense (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (R : Deck X) : Prop where
  core : VTree.Sense E i j F M (marks R)
  stable : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Fixed L (M.to m) j (similar i j (F ∘ m) (M.to m) (R ∘ m) x y)
  split : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Here L (M.to m) w →
    (Has L (similar i j (F ∘ m) (M.to m) (R ∘ m) x y) w ↔
     Has L (window i j (F ∘ m) (M.to m) (R ∘ m) x y) w)

namespace Sense
variable {R : Deck X} (s : Sense E i j F M R)
include s

omit [WithTrees] in
theorem pull (r : Arrow L E m) : Sense L i j (F ∘ m) (M.to m) (R ∘ m) :=
  ⟨s.core.pull r,fun q => s.stable (r.comp q),fun q => s.split (r.comp q)⟩

omit [WithTrees] in
theorem similarAt (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (similar i j F M R x y) :=
  s.stable (.refl _) x₀ y₀

omit [WithTrees] in
theorem unfoldPair (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w) :
    Has E (similar i j F M R x y) w ↔ Has E (window i j F M R x y) w :=
  s.split (.refl _) x₀ y₀ w₀

theorem table [Deep i] (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Table E M i j (Ix i F x) (Ix i F y) (lantern i F R x) (lantern i F R y)
      (cells i j F M R x y) :=
  ⟨s.core.site,s.core.width,s.core.lights x₀,s.core.lights y₀,fun r a₀ b₀ =>
    s.stable r ((s.core.pull r).sub (x₀.pull r) a₀) ((s.core.pull r).sub (y₀.pull r) b₀)⟩
end Sense

end Annotated.Layered.Mahlo.VTree.DomainTests

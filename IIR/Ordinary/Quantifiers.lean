module

public import IIR.Ordinary.Separation

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4200
set_option maxHeartbeats 550000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
open Annotated.Layered.StableTest (Present)
open Annotated.Layered.StableTest.Rise
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
variable {t a b : Obj w.X}

section
def Continues (w : World) (x : w.D) : Prop :=
  ∃ t, TermAt w.base t w.T ∧ w.sees (Place.right w.deck t) ∧
    Endless w.base w.i w.V w.A w.T t x.val

omit [Recipes] [WithTrees] [WithW] in
theorem Continues.next (h : Continues w x) (f : Step w v) :
    Continues v (send f x) := by
  induction f with
  | stay => exact h
  | comp _ _ g l => exact l (g h)
  | along w r u e =>
    obtain ⟨t,t₀,h,q⟩ := h
    let s := w.sense.fixed (GeneralIIR.Tight.Section.Arrow.refl _) t₀
    exact ⟨_,t₀.pull r,s.move r (w.here.pull r) u e (h.pull r),q.pull r⟩

theorem Continues.starts (h : Continues w x) : ∃ y : w.D, inside w y x := by
  obtain ⟨t,_,p,q⟩ := h
  obtain ⟨a,a₀,e⟩ := q.starts
  exact ⟨branchOf w x a₀, isChild a₀ ((guardEq w.sense e w.here).mpr p)⟩

theorem Continues.more (h : Continues w x) (e : inside w y x)
    (g : ∀ {v : World} (f : Step w v) (z : v.D),
      inside v z (send f x) → inside v (send f y) z → v.endAt) : w.endAt := by
  refine visit e ?_
  intro v f a a₀ _ eq
  obtain ⟨t,_,p,q⟩ := h.next f
  obtain ⟨b,b₀,l,hb⟩ := q.advances (GeneralIIR.Tight.Section.Arrow.refl _) a₀
  let z := branchOf v (send f x) b₀
  apply g f z
  · exact isChild b₀ ((guardEq v.sense l v.here).mpr p)
  · exact (resize eq (sameRefl z)).mpr (offered hb p)

theorem Continues.actual (h : Continues w x) : Present localDiagram w SetLogic.infAx := by
  apply Frame.Truth.pack _ x
  constructor
  · obtain ⟨y,a⟩ := h.starts
    apply Frame.Truth.pack _ y
    refine ⟨(Diagram.lookup _ _ _).mpr a,?_⟩
    apply Diagram.bounded
    intro v b z e
    exact (Diagram.lookup _ _ _).mpr e
  · apply Diagram.bounded
    intro v f y a u g reject
    refine (h.next (f.comp g)).more (persist g a) ?_
    intro l r z p q
    exact Frame.Truth.clash (reject r z)
      ⟨(Diagram.lookup _ _ _).mpr p,(Diagram.lookup _ _ _).mpr q⟩

theorem infinity [WithComputation] (d : EquippedAt w) : Present localDiagram w SetLogic.infAx := by
  obtain ⟨t,t₀,h⟩ := d.yes
  let q := w.sense.syntaxAt
  obtain ⟨x,l⟩ := infinite q.content q.syntaxTy t₀ d.lower d.one d.number
  apply Continues.actual (x := ⟨x,l.node⟩) (w := w)
  exact ⟨t,t₀,h,l⟩

end

section
/-- A reflexive equality is a usable guard, even if the width inventory
did not specify a constant for truth. -/
theorem litGuard (w : World) :
    ∃ t, TermAt w.base t w.T ∧ w.sees (Place.right w.deck t) :=
  ⟨_,equalAt w.sense.syntaxAt w.seed.property w.seed.property,sameRefl w.seed⟩

theorem equipped (w : World) {M N : Room w.X} {π : Place.Row w.X}
    {c : Place.AddressClosure.Cases w.X} {J R S B : Obj w.X}
    (d : ObjectTrees.Free.Width.Inventory w.base w.i w.V w.A M N π c J R S B) :
    EquippedAt w :=
  ⟨d.closed,d.lower,d.single,d.two,d.natural,litGuard w⟩

theorem pairAx (d : EquippedAt w) : Present localDiagram w SetLogic.pair :=
  (pairProperty d).fulfills

theorem unionAx (d : EquippedAt w) : Present localDiagram w SetLogic.unionAx :=
  (unionProperty d).fulfills

end

end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
set_option maxHeartbeats 545000
set_option maxRecDepth 4000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)
open SetLogic.Seven

theorem tableAt [WithComputation] (u : EquippedAt w) (p : Provision w)
    (C : SetLogic.F 0) (h : C ∈ SetLogic.infAx :: Rise.rates) :
    Present localDiagram w C := by
  change C ∈ [SetLogic.infAx,SetLogic.pair,SetLogic.unionAx,
    SetLogic.close (SetLogic.separate sPair.form), SetLogic.close (SetLogic.separate sUnion.form),
    SetLogic.close (SetLogic.separate sRow.form), SetLogic.close (SetLogic.separate sPack.form),
    SetLogic.close (SetLogic.collect SetLogic.Seven.C)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact infinity u
  · exact pairAx u
  · exact unionAx u
  · exact separate w sPair.cert
  · exact separate w sUnion.cert
  · exact separate w sRow.cert
  · exact separate w sPack.cert
  · exact collection p SetLogic.Seven.bounded

end Annotated.Layered.Mahlo.VTree.SmallNames

end

section
set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable {U₀ : Obj X} {δ : Press.Settings X}

section
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]

section
def Allocated (E : Base X) (i : Nat) (M : Room X) (W V A T : Obj X) (D : Grid X) (v : Obj X) :=
  ∀ {I : Obj X} {b : Family X} (j : Form E I i), Width.Shows E i V A I →
    TermAt j.bind b (line (next W) (next T)) →
    let G := hi (D ∘ Prod.fst) (next W) (next T) b
    Possible j.bind (M.to Prod.fst) (next v) (next W) G →
    let o : Data X := ⟨M,V,A,W,T,D⟩
    ∃ l, TermAt E l (o.lists i) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
        Arrow L E m → TermAt L x (I ∘ m) →
        Possible L (M.to m) (v ∘ m) (o.slots i l ∘ m)
          ((o.to m).part i (l ∘ m) (G ∘ fun y => (m y,x y)))

variable (e : Company E i M N π W U₀ V A J B δ c)
include e

theorem Company.allocate
    (v₀ : Here E (c.room i (court i M N π W V A J B)) v) :
    Allocated E i (c.room i (court i M N π W V A J B)) W V A (Press.small i V A J)
      (companyTrack i M N π W V A J B c) v :=
  fun {_ _} j a b => e.unify j a b v₀

end

section
variable (e : Company E i M N π W U₀ V A J B δ c)
include e

def Reserved (E : Base X) (i : Nat) (M : Room X) (W V A T : Obj X) (D : Grid X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → Here L (M.to m) y →
    Allocated L i (M.to m) (W ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (D ∘ m) y

theorem Company.reserved :
    Reserved E i (c.room i (court i M N π W V A J B)) W V A (Press.small i V A J)
      (companyTrack i M N π W V A J B c) := by
  intro Y L m y r y₀
  have a := (e.pull r).allocate (v:=y)
  rw [← companyMove,← courtMove] at a
  exact @a y₀

omit e [Recipes] [Deep i] [WithTrees] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom] in
theorem payEverywhere (w : SmallNames.World)
    (h : Reserved w.base w.i w.room w.names w.V w.A w.T w.deck) : SmallNames.Provision w := by
  intro u a
  refine SmallNames.single a (fun u _ => SmallNames.Supplied u) ?_
  intro Y L m y r y₀ _
  exact ⟨h r y₀⟩

end

end

section
open Guard

abbrev stand (i : Nat) (V A J : Obj X) :=
  SmallNames.tree i V A (Press.small i V A J)

def Fitted (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) (V A J B : Obj X) : Prop :=
  Reserved E i N (stand i V A J) V A (Press.small i V A J) (Press.tracks i M N π V A J B)

theorem Fitted.pull (h : Fitted E i M N π V A J B) (r : Arrow L E m) :
    Fitted L i (M.to m) (N.to m) (π ∘ m) (V ∘ m) (A ∘ m) (J ∘ m) (B ∘ m) := by
  unfold Fitted
  rw [← trackMove]
  intro Z K n z a z₀
  exact h (r.comp a) z₀

variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]
variable {D : Field X}

theorem fit (g : Ground E i D) (v₀ : View E i i M D.room π)
    (x₀ : TermAt E x (Name i (localNames i M))) :
    ∃ (D' : Field X) (θ τ : Place.Row X) (p V A J B : Obj X) (δ : Press.Settings X),
      Ground E i D' ∧ Enlarges E i D D' θ τ ∧
      Press.Library E i M p V A J B δ ∧ Orchard.Seed E i (Name i (localNames i M)) p x ∧
      (∃ N σ c, Press.Range E i M N σ c p V A J B) ∧
      Fitted E i M D'.room (Place.raw θ π) V A J B := by

  obtain ⟨j,p,V,A,J,B,δ,b,d,z,y,t,s⟩ := Press.start g v₀ x₀
  let u := (SmallNames.placement t.program v₀).small.syntaxAt
  let k := SmallNames.treeAt u.content u.syntaxTy
  obtain ⟨c,n,r,e,h,a⟩ := arrange t v₀ y z b.toInOrder k
  let l := Guard.Outer.stack d a
  refine ⟨_,_,_,p,V,A,J,B,δ,h,l,t,s,⟨_,_,_,y⟩,?_⟩
  exact e.reserved

end

end Annotated.Layered.Mahlo.VTree.Inner

end

set_option maxRecDepth 3600
set_option maxHeartbeats 600000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Annotated.Write hiding U
open Annotated.Layered.Script Place Guard
open Canopy (Recipes WithTrees)
open ObjectTrees (FamilyOf)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat} {V A J T R a b x y u v z w f : Obj X}
  {M N : Room X} {π : Place.Row X}
open Annotated.Layered.Tableau
open ObjectTrees (Handler applied chain branch sup)
open ObjectTrees.Free (Positive chainAt chainBeta)
variable {B I g : Obj X}
variable {p q : Obj X} {P : Guard.Property X} {l : Nat}
open ObjectTrees
variable [Recipes] {F : Obj X}
variable {G : Grid X} {s : Press.Ops X}

section
/-! For each old child name, produce one small tree representing it at every position.
The induction motive applies only to names that occur on the list. -/
open Orchard (Seed owner roster)

def Recorded (E : Base X) (i : Nat) (V A T R : Obj X) (N : Room X)
    (F : Obj X) (G : Grid X) (x : Obj X) : Prop :=
  ∃ y, TermAt E y (tree i V A T) ∧
    Place.Everywhere E N (VTree.similar i i F N G x (scene i F V A T R y))

def listedAt (i : Nat) (V A T R : Obj X) (N : Room X) (F : Obj X) (G : Grid X) :
    Test X := ⟨fun L m x => Recorded L i (V ∘ m) (A ∘ m) (T ∘ m)
      (R ∘ m) (N.to m) (F ∘ m) (G ∘ m) x⟩

def covering (i : Nat) (V A T R : Obj X) (N : Room X) (F : Obj X)
    (G : Grid X) (p : Obj X) : Test X :=
  ⟨fun L m x =>
    ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    Seed K i (Name i F ∘ m ∘ n) (p ∘ m ∘ n) (x ∘ n) →
    (listedAt i V A T R N F G).run K (m ∘ n) (x ∘ n)⟩

def onEdges (i : Nat) (F : Obj X) (U : Test X) : Test X :=
  ⟨fun L m x => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃a : Obj Z⦄,
    Arrow K L n → TermAt K a (Ix i (F ∘ m) x ∘ n) →
    U.run K (m ∘ n) (below i (F ∘ m ∘ n) (x ∘ n) a)⟩

theorem onEdgesReal [Deep i] [WithTrees] (a₀ : Form E F (i+1))
    {D : Test X} (u : Test.Real E (i+1) (Name i F) D) :
    Test.Real E (i+1) (Name i F) (onEdges i F D) := by
  intro Y L m x r x₀
  let b := VTree.size (a₀.wk r) x₀
  let t := r.comp b.drop
  exact Say.each b (u t (Orchard.son (a₀.wk t) (x₀.pull b.drop) b.var)) (Nat.le_succ i)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem listedReal : Test.Real E (i+1) (Name i F) (listedAt i V A T R N F G) := by
  intro Y L m x r x₀
  let u := u₀.pull r
  let a := treeAt u.small.syntaxAt.content u.small.syntaxAt.syntaxTy
  let b := u.big.site.points
  let t := (u.pull a.drop).imageAt a.var
  let j := (u.big.pull a.drop).similarAt (x₀.pull a.drop) t
  let k := b.wk a.drop
  let c := Say.embody (j.typed k.drop k.var)
  exact Say.reply a (Say.each k (liftTo c (Nat.le_succ i)) (Nat.le_succ i)) (Nat.le_succ i)

theorem coverReal (p₀ : Menu.Ready E i (Name i F) p) :
    Test.Real E (i+1) (Name i F) (covering i V A T R N F G p) := by
  intro Y L m x r x₀
  let d := Orchard.seedForm (u₀.big.namesTy.wk r) (p₀.pull r) x₀
  exact d.arrow (u₀.listedReal r x₀)

end Placing

end

section
/-! A small tree and an existing name with the same width, pointwise guards and
children are extensionally equal in the original field. -/
structure Copies (E : Base X) (i : Nat) (V A T R : Obj X) (N : Room X)
    (F : Obj X) (G : Grid X) (x y : Obj X) : Prop where
  source : TermAt E x (Name i F)
  image : TermAt E y (tree i V A T)
  index : Same E (area i V A T y) (Ix i F x) i
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a w : Obj Y}, Arrow L E m →
    TermAt L a (Ix i F x ∘ m) → Here L (N.to m) w →
    (Has L (Place.right (hi G T F R ∘ m) (door i (V ∘ m) (A ∘ m) (T ∘ m) (y ∘ m) a)) w ↔
     Has L (visible i (F ∘ m) (G ∘ m) (x ∘ m) a) w) ∧
    Has L (VTree.similar i i (F ∘ m) (N.to m) (G ∘ m) (below i (F ∘ m) (x ∘ m) a)
      (scene i (F ∘ m) (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
        (son i (V ∘ m) (A ∘ m) (T ∘ m) (y ∘ m) a))) w

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem copies (e : Copies E i V A T R N F G x y) :
    Recorded E i V A T R N F G x := by
  refine ⟨y,e.image,?_⟩
  intro Y L m w r w₀
  let a := u₀.pull r
  let y' := u₀.imageAt e.image
  refine (a.big.extension (e.source.pull r) (y'.pull r) w₀).mpr ?_
  intro Z K n v b f v₀ _ b₀
  let j := r.comp f
  let u := u₀.pull j
  constructor
  · intro t
    refine u.big.byMember b₀ (e.source.pull j) v₀ (u.big.memberAt b₀ (y'.pull j)) t ?_
    intro Y₁ L₁ l z d p z₀ _ d₀ h eq
    let g := j.comp p
    let c := e.read g d₀ z₀
    let k := u₀.pull g
    let d' := d₀.conv (e.index.rev.pull g)
    let t₀ := k.big.sub (e.source.pull g) d₀
    let t₁ := (k.imageChild (e.image.pull g) d').second
    let z' := k.atSon (e.image.pull g) z₀ d' (c.1.mpr h)
    let w' := k.big.trans (b₀.pull p) t₀ t₁ z₀ eq c.2
    exact k.big.changeMember t₁ (b₀.pull p) (y'.pull g) z₀
      (k.big.sym (b₀.pull p) t₁ z₀ w') z'
  · intro t
    refine u.fromSon (e.image.pull j) b₀ v₀ (u.big.memberAt b₀ (e.source.pull j)) t ?_
    intro Y₁ L₁ l z d p z₀ _ d₀ h eq
    let g := j.comp p
    let d' := d₀.conv (e.index.pull g)
    let c := e.read g d' z₀
    let k := u₀.pull g
    let t₀ := k.big.sub (e.source.pull g) d'
    let t₁ := (k.imageChild (e.image.pull g) d₀).second
    exact k.big.insert (b₀.pull p) (e.source.pull g) z₀ d' (c.1.mp h)
      (k.big.trans (b₀.pull p) t₁ t₀ z₀ eq (k.big.sym t₀ t₁ z₀ c.2))

end Placing

end

section
/-! Take the guard and child once at a generic branch. A preimage of the required
width then supplies an actual tree. -/
structure Furnished (E : Base X) (i : Nat) (V A T R : Obj X) (N : Room X)
    (F : Obj X) (G : Grid X) (x : Obj X) : Prop where
  size : Free.Width.Shows E i V A (Ix i F x)
  lamp : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (Ix i F x ∘ m) →
    ∃ t, TermAt L t (T ∘ m) ∧
      Guard.Equivalent L (N.to m) (Place.right (hi G T F R ∘ m) t)
        (visible i (F ∘ m) (G ∘ m) (x ∘ m) a)
  record : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (Ix i F x ∘ m) →
    Recorded L i (V ∘ m) (A ∘ m) (T ∘ m) (R ∘ m)
      (N.to m) (F ∘ m) (G ∘ m) (below i (F ∘ m) (x ∘ m) a)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem furnish (x₀ : TermAt E x (Name i F)) (p₀ : Furnished E i V A T R N F G x) :
    Recorded E i V A T R N F G x := by
  let h := u₀.small.syntaxAt.content
  let k := u₀.small.syntaxAt.syntaxTy
  let j := size u₀.big.syntaxTy x₀
  obtain ⟨a,a₀,lens⟩ := p₀.lamp j.drop j.var
  obtain ⟨b,b₀,acts⟩ := p₀.record j.drop j.var
  have u : Typed E (Ix i F x) T (Function.curry a) := fun r d => a₀.pull (Mahlo.along r j d)
  have z : Typed E (Ix i F x) (tree i V A T) (Function.curry b) :=
    fun r d => b₀.pull (Mahlo.along r j d)
  obtain ⟨y,c⟩ := present h k p₀.size u z
  refine u₀.copies ⟨x₀,c.node,c.size,?_⟩
  intro Y L m d w r d₀ w₀
  let e := u₀.pull r
  let g := Mahlo.along r j d₀
  let a' := c.gates r d₀
  let b' := c.children r d₀
  let h' := arrowEq (k.wk r) e.big.syntaxTy e.maps.same a'.first a'
  let t := e.big.guardEq h'.first h'.second h' w₀
  let e₁ := arrowEq ((treeAt h k).wk r) e.big.namesTy
    ((unrollAt h k u₀.big.syntaxTy u₀.maps).pull r).same b'.first b'
  let v := e.big.sub (x₀.pull r) d₀
  refine ⟨?_,e.big.trans v e₁.second e₁.first w₀ (acts g w₀)
    (e.big.conform e₁.second e₁.first w₀ e₁.rev)⟩
  exact Iff.trans ⟨fun r => r.byEq t,fun r => r.byEq t.rev⟩ (lens g w₀)

end Placing

end

section
/-! For each name on the old list, first read its own children and then transport them
to the corresponding list position. Both substitutions use only the object identity
witnessing that occurrence. -/
open Orchard (owner roster Seed Closed)

structure Prepared (E : Base X) (i : Nat) (V A T R : Obj X) (N : Room X)
    (F : Obj X) (G : Grid X) (p : Obj X) : Prop where
  ready : Menu.Ready E i (Name i F) p
  closed : Closed E i F p
  fill : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (roster i F p ∘ m) →
    ((onEdges i F (listedAt i V A T R N F G)).run L m
      (owner i (F ∘ m) (p ∘ m) a)) →
    Recorded L i (V ∘ m) (A ∘ m) (T ∘ m)
      (R ∘ m) (N.to m) (F ∘ m) (G ∘ m) (owner i (F ∘ m) (p ∘ m) a)

namespace Placing
variable [Deep i] [WithW] [WithTrees] [Annotated.Layered.Zero.Up i]
variable (u₀ : Placing E i V A T R s N F G)
include u₀

theorem recover (d : Prepared E i V A T R N F G p)
    (x₀ : TermAt E x (Name i F)) (x₁ : Seed E i (Name i F) p x) :
    Recorded E i V A T R N F G x := by
  let a := u₀.big.syntaxTy
  let U := covering i V A T R N F G p
  have t : Test.Real E (i+1) (Name i F) U := u₀.coverReal d.ready
  have v : Test.Real E (i+1) (Name i F) (onEdges i F U) := onEdgesReal a t
  suffices q : U.here E x by exact q (.refl E) x₁
  refine Guard.infer (T:=U.run) a (Test.Real.display t u₀.big.namesTy) x₀ ?_
  intro Y L m y r y₀ ih Z K n j hit
  obtain ⟨b,b₀,c⟩ := hit
  let e := r.comp j
  let w := u₀.big.namesTy.wk e
  let f := a.wk e
  let y' := y₀.pull j
  let z := Orchard.listed f (d.ready.pull e) b₀
  have prev : ((onEdges i F U).to (m ∘ n)).here K (y ∘ n) := by
    intro P B l a t a₀
    exact ih (j.comp t) a₀
  have prev' : ((onEdges i F U).to (m ∘ n)).here K (owner i (F ∘ m ∘ n) (p ∘ m ∘ n) b) := Test.Real.transport (Test.Real.pull v e) w y' z c prev
  refine Test.Real.transport (Test.Real.pull u₀.listedReal e) w z y' (c.rev w y' z) (d.fill e b₀ ?_)
  intro D B l a k a₀
  exact prev' k a₀ (.refl B) (d.closed e b₀ k a₀)

end Placing

end

end Annotated.Layered.Mahlo.VTree.SmallNames

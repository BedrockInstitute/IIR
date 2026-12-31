module

public import IIR.Ordinary.Extensionality
public import IIR.Ordinary.Tests

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 4096

section
set_option maxHeartbeats 520000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)
open SetLogic (cons)
variable {u v : Point}
variable {A : Code (k+2)} {ρ : u.args k} {o z : u.D}

omit [BottomRoom] in
theorem rowsBound (a : DomainTests.AllSolved u.base u.i (u.i+1) u.F u.room u.deck
    (rel u A ρ) o.val z.val u.term) :
    Bound localDiagram (formula A) ρ o z := by
  intro v r
  refine single r (fun v f => ∀ x : v.D, inside v x (f o) →
    (∀ ⦃t : Point⦄ (j : Step v t) (y : t.D), inside t y (send j (f z)) →
      At t (cons y (cons (send j x) (move j (f ∘ ρ)))) (formula A) → t.endAt) → v.endAt) ?_
  intro Y L m t f t₀ h x x₀ b
  let p := u.after f t₀
  let c := (DomainTests.Bounded.regular u.view A (valuesAt _ ρ)).pull f
  refine c.useChoice x.property (z.property.pull f) t₀ (a f t₀ h x.property x₀)
    p.site.stopped ?_
  intro Z K n v y g v₀ e y₀ q l
  let j := Step.along p g v₀ e
  refine b j ⟨y,y₀⟩ q ?_
  apply (relAt _ A _ _ _).mp
  change Has K (holds (rel u A ρ ∘ (m ∘ n)) (x.val ∘ n) y) v at l
  rw [relMove (u:=u) (m:=m ∘ n) (f.comp g) v₀ A ρ] at l
  exact l

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

section
/-! A list for the actual members, under the continuation that consumes it.
No unguarded choice of a bound, and no same-level indexed recursion. -/
set_option maxHeartbeats 280000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)
open SetLogic (cons)
variable {u v : Point}

def ListsAt (u : Point) : Prop :=
  ∀ ⦃k⦄ (A : SetLogic.F (k+2)), SetLogic.Matrix A → ∀ (ρ : u.args k) (o : u.D),
    At u ρ (IIR.RecursiveMahlo.ask A) →
    (∀ ⦃v : Point⦄ (f : Step u v) (z : v.D),
      Bound localDiagram A (move f ρ) (send f o) z → v.endAt) → u.endAt

theorem wordLists : ListsAt (freePoint s d w₀) := by
  intro k A a ρ o h j
  obtain ⟨B,rfl⟩ := Bounded.reify a
  let u := freePoint s d w₀
  let r₀ : Env E i (localNames i M) (values u ρ) := valuesAt u ρ
  have p₀ : TermAt E o.val (candidates i M) := o.property
  let g := d.positions.actual w₀
  have q := wordRequested s d w₀ B ρ h
  refine obtainList (E:=E) (w:=w) d (size d.names.syntaxTy p₀)
    (children d.names.syntaxTy p₀) (inputs g B r₀).ask w₀
    ((DomainTests.Interpretation.wordTotal d B r₀ w₀).mpr q) ?_
  intro Y L m v y r v₀ e y₀ t
  let l := Step.along u r v₀ e
  let d' := d.pull r
  let p := u.after r v₀
  let ty := DomainTests.Interpretation.listAt d' v₀ y₀
  let z : p.D := ⟨DomainTests.listName i (M.to m) y,ty⟩
  refine j l z (rowsBound (A:=B) (u:=p) (ρ:=u.past r v₀ ∘ ρ) (o:=u.past r v₀ o) (z:=z) ?_)
  let b := r₀.pull r
  rw [scriptMove i M B (values u ρ) m] at t
  exact DomainTests.Interpretation.coversList d' (inputs (d'.positions.actual v₀) B b).ask
    (p₀.pull r) y₀ (DomainTests.Interpretation.wordQuestions d' B b)
    (DomainTests.Bounded.regular (DomainTests.Interpretation.walkTop d') B b) v₀ t

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

end

section
/-! For collection the returned name need not itself be transitive, or a model.
Widen the question to all inputs and restrict the result to the old members. -/
namespace Annotated.Layered.StableTest.Rise
open IIR.Beth IIR.Beth.Frame IIR.Beth.Frame.Truth IIR.Beth.Diagram
open SetLogic (F Matrix cons)
variable {M : Frame} {d : Diagram M} {w : M.World} {x z : M.D w}
variable {k : Nat} {ρ : M.Env k w} {C : F (k+2)}

theorem Bound.unguard (h : Bound d (guardMatrix C) (cons x ρ) x z) :
    Bound d C ρ x z := by
  intro v a i l goal
  refine h a i l ?_
  intro u b y m n
  rw [Frame.insert,Frame.insert] at n
  exact goal b y m (n.discharge (ship b l))

end Annotated.Layered.StableTest.Rise
set_option maxRecDepth 4096
set_option maxHeartbeats 520000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)

open SetLogic (cons)
variable {u v : Point}

open IIR.Beth.Frame IIR.Beth.Diagram
variable {C : SetLogic.F (k+2)}

omit [BottomRoom] in
theorem boundedAt {x : u.D} {ρ : u.args k}
    (h : ∀ ⦃v⦄, Step u v → ListsAt v) (b : SetLogic.Matrix C)
    (p : Rise.Ready localDiagram C ρ x) :
    At u (cons x ρ) (.ex (Rise.result C)) := by
  intro t m n
  have a : At t (frame.move m (cons x ρ)) (IIR.RecursiveMahlo.ask (guardMatrix C)) :=
    stronger (d:=localDiagram) (A:=IIR.RecursiveMahlo.ask (guardMatrix C)) m p.global
  refine h m (guardMatrix C) (guardBounded b) _ (send m x) a ?_
  intro y j z r
  change Bound localDiagram (guardMatrix C) (frame.move j (frame.move m (cons x ρ)))
    (frame.send j (frame.send m x)) z at r
  erw [Frame.insert,Frame.insert] at r
  refine Truth.clash (P:=localDiagram.val (Rise.result C)) (n j z) ?_
  erw [Frame.insert,Frame.insert]
  exact r.unguard.answer

theorem collectWords (b : SetLogic.Matrix C) :
    Present localDiagram (freePoint s d w₀) (SetLogic.close (SetLogic.collect C)) := by
  apply withParams
  intro v f ρ u a x
  apply Diagram.imply (A:=Rise.query C) (B:=.ex (Rise.result C))
  intro t m r
  rw [Frame.insert] at r ⊢
  refine boundedAt (u:=t) (x:=send m x) ?_ b (Rise.ask r)
  intro v g
  refine single (Step.comp f (.comp a (.comp m g))) (fun w _ => ListsAt w) ?_
  intro Y L n z p z₀ _
  rw [freeMove s d w₀ p z₀]
  exact wordLists (s.pull p) (d.pull p) z₀

theorem supplyCollection (i : Nat) [Deep i] [AddressClosure.Walk i] :
    AtWordRooms i fixedCollection := by
  intro X E M s a π G c w d w₀
  exact collectWords s d w₀ SetLogic.Seven.bounded

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

set_option maxHeartbeats 545000
set_option maxRecDepth 4000
namespace Annotated.Layered.Mahlo.VTree.SmallNames
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
open ObjectTrees.Free (Positive)

section
variable [Book]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)

abbrev World.indexed (w : World) : Inner.Data w.X :=
  ⟨w.room,w.V,w.A,w.names,w.T,w.deck⟩

structure Supplied (w : World) : Prop where
  unify : ∀ {I : Obj w.X} {b : Family w.X} (j : Form w.base I w.i), Width.Shows w.base w.i w.V w.A I →
    TermAt j.bind b (line (next w.names) (next w.T)) →
    let G := hi (w.deck ∘ Prod.fst) (next w.names) (next w.T) b
    Possible j.bind (w.room.to Prod.fst) (next w.term) (next w.names) G →
    ∃ l, TermAt w.base l (w.indexed.lists w.i) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {x : Obj Y},
        Arrow L w.base m → TermAt L x (I ∘ m) →
        Possible L (w.room.to m) (w.term ∘ m) (w.indexed.slots w.i l ∘ m)
          ((w.indexed.to m).part w.i (l ∘ m) (G ∘ fun y => (m y,x y)))

end

section
variable [Book] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)

abbrev World.trees (w : World) : Form w.base w.names w.i :=
  treeAt w.sense.syntaxAt.content w.sense.syntaxAt.syntaxTy

def queryBody (w : World) (A : Code (k+1)) (ρ : w.args k) :=
  matrix w.i (next w.V) (next w.A) (next w.T) (w.ops.to Prod.fst) A
    (cons Prod.snd (Bounded.change (values w ρ) Prod.fst))

def questions (w : World) (A : Code (k+1)) (ρ : w.args k) :=
  funOf w.names w.T (queryBody w A ρ)

theorem queryBodyAt (w : World) (A : Code (k+1)) (ρ : w.args k) :
    TermAt w.trees.bind (queryBody w A ρ) (next w.T) :=
  (matrixSound w.i A (w.sense.pull w.trees.drop)
    (((valuesAt w ρ).pull w.trees.drop).more w.trees.var)).code

theorem questionsAt (w : World) (A : Code (k+1)) (ρ : w.args k) :
    TermAt w.base (questions w A ρ) (line w.names w.T) :=
  funLam w.trees w.sense.syntaxAt.syntaxTy (queryBodyAt w A ρ)

end

section
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)

section
abbrev replies (w : World) (A : Code (k+1)) (ρ : w.args k) :=
  hi w.deck w.names w.T (questions w A ρ)

theorem replyAt (w : World) (A : Code (k+1)) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t z : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (z₀ : TermAt L z (w.names ∘ m)) :
    Has L (Place.right (replies w A ρ ∘ m) z) t ↔
      At (w.after r u) (cons ⟨z,z₀⟩ (fun j => w.past r u (ρ j))) (formula A) := by
  let h := w.trees
  let a := h.wk r
  let b := w.sense.syntaxAt.syntaxTy
  let e := Script.beta a ((b.wk r).wk a.drop) ((queryBodyAt w A ρ).pull (r.pair h)) z₀
  rw [matrixCode]
  refine (guardEq (w.sense.pull r) e u).trans ?_
  change Has L (Place.right (w.deck ∘ m)
    (queryBody w A ρ ∘ fun j => (m j,z j))) t ↔ _
  rw [queryBody,matrixMove,Bounded.consChange,valuesCons]
  rfl

end

section
omit [Recipes] [WithTrees] in
theorem replyFixed (w : World) (A : Code (k+1)) (ρ : w.args k)
    {Y : Type} {L : Base Y} {m : Y → w.X} {z : Obj Y}
    (r : Arrow L w.base m) (z₀ : TermAt L z (w.names ∘ m)) :
    Fixed L (w.room.to m) w.i (Place.right (replies w A ρ ∘ m) z) :=
  w.sense.fixed r (use (w.trees.wk r) (w.sense.syntaxAt.syntaxTy.wk r)
    ((questionsAt w A ρ).pull r) z₀)

theorem possibleOf (A : Code (k+1)) (h : At w ρ (.ex (formula A))) :
    Possible w.base w.room w.term w.names (replies w A ρ) := by
  intro Y L m t r t₀ δ fail
  let a := Step.along w r t₀ δ
  apply h a
  intro v b x u c pos
  rw [Frame.insert] at pos
  let q := w.after r t₀
  refine single (.comp b c) (fun u f => ∀ z : u.D,
    At u (cons z (fun j => f (w.past r t₀ (ρ j)))) (formula A) → u.endAt) ?_ (send c x) pos
  intro Z K n v s v₀ l z yes
  exact (q.site.pull s).refute (replyFixed w A ρ (r.comp s) z.property).typed
    (t₀.pull s) (fail s z.property) v₀ l ((replyAt w A ρ (r.comp s) v₀ z.property).mpr yes)

end

end

section
variable [Book]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)

def Serves (w : World) (l : Obj w.X) (y : w.D) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {v t : Obj Y}
    (r : Arrow L w.base m) (v₀ : Here L (w.room.to m) v),
    TermAt L t (w.indexed.slots w.i l ∘ m) →
    ∃ z₀, inside (w.after r v₀)
      ⟨(w.indexed.to m).atSlot w.i (l ∘ m) t,z₀⟩ (w.past r v₀ y)

def Silence (w : World) (A : Code (k+1)) (ρ : w.args k) (y : w.D) :=
  ∀ {u : World} (b : Step w u) (z : u.D), inside u z (send b y) →
    At u (cons z (move b ρ)) (formula A) → u.endAt

abbrev availability (w : World) (A : Code (k+1)) (ρ : w.args k) (l : Obj w.X)
    {Y : Type} (m : Y → w.X) (L : Base Y) :=
  Possible L (w.room.to m) (w.term ∘ m) (w.indexed.slots w.i l ∘ m)
    ((w.indexed.to m).part w.i (l ∘ m) (replies w A ρ ∘ m))

end

section
variable [Book] [Recipes] [WithTrees] [WithW]
variable {w v u : World} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open Bounded (Code formula)
open SetLogic (cons)
open Inner (Possible)
open ObjectTrees.Free
open Annotated.Layered.StableTest StableTest.Rise
open IIR.Beth.Frame IIR.Beth.Diagram
open ObjectTrees.Free.Menu (list dom item)

section
theorem hearing {l : Obj w.X} (h : Serves w l y) (A : Code (k+1))
    {Y : Type} {L : Base Y} {m : Y → w.X} {v : Obj Y}
    (r : Arrow L w.base m) (v₀ : Here L (w.room.to m) v)
    (e : Way L (w.room.to m) (w.term ∘ m) v)
    (p : availability w A ρ l m L)
    (f : Silence (w.after r v₀) A (fun j => w.past r v₀ (ρ j)) (w.past r v₀ y)) :
    Halt L (w.room.to m) v := by
  apply p (.refl _) v₀ e
  intro Z K n t s t₀
  obtain ⟨z₀,g⟩ := h (r.comp s) (v₀.pull s) t₀
  let j := replyFixed w A ρ (r.comp s) z₀
  refine (w.site.pull (r.comp s)).dismiss j.typed (v₀.pull s) ?_
  intro U D b u a u₀ δ ok
  have b₀ := t₀.pull a
  obtain ⟨z₁,d⟩ := h (r.comp (s.comp a)) u₀ b₀
  exact f (.along (w.after r v₀) (s.comp a) u₀ δ) ⟨_,z₁⟩ d
    ((replyAt w A ρ (r.comp (s.comp a)) u₀ z₁).mp ok)

end

section
omit [Recipes] [WithTrees] [WithW] in
theorem Serves.future {l : Obj w.X} (h : Serves w l y)
    {Y : Type} {L : Base Y} {m : Y → w.X} {v : Obj Y} (r : Arrow L w.base m)
    (v₀ : Here L (w.room.to m) v) :
    Serves (w.after r v₀) (l ∘ m) (w.past r v₀ y) :=
  fun {_ _ _ _ _} a b => h (r.comp a) b

variable {l : Obj w.X}

def RoomFor (w : World) (A : Code (k+1)) (ρ : w.args k) (l : Obj w.X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → w.X}, Arrow L w.base m →
    availability w A ρ l m L

theorem RoomFor.enough {A : Code (k+1)} (t : RoomFor w A ρ l)
    (h : Serves w l y) (g : Step w v) :
    Silence v A (move g ρ) (send g y) → v.endAt := by
  refine single g (fun v f => Silence v A (fun j => f (ρ j)) (f y) → v.endAt) ?_
  intro Y L m u r u₀ δ
  exact hearing h A r u₀ δ (t r)

end

end

end Annotated.Layered.Mahlo.VTree.SmallNames

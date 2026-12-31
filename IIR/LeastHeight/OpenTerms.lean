module

public import IIR.LeastHeight.Persistence

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3800
set_option maxHeartbeats 680000
namespace Annotated.Layered.Ground.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Ground.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
variable [Recipes] [WithTrees] [WithComputation] [Low i]
variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

section
open Annotated.Layered.Mahlo.VTree (hi)

section
/-! Universal quantification at matching width works for any code for a width at this
level and for each older width with a section. -/
omit [Recipes] [WithTrees] in
theorem own (c₀ : Form E C i) (u : TermAt E I (Marks i C)) :
    Spans E i C (Slots i C I) i :=
  let q := slotsAt c₀ u
  ⟨_,Prod.snd,Prod.snd,c₀,q,u,⟨q.var,q.var,q.var.same⟩⟩

variable (h : Logic E i C T s₁ M D)
include h

variable (a₀ : Form E A j) (f₀ : TermAt E f (line A T))
include a₀ f₀

omit [Recipes]
  [WithTrees]
  [WithComputation]
  [Low i] in
theorem oldRows : Mahlo.Place.Batch E M j i A (hi D A T f) :=
  ⟨a₀,fun r q => h.fixed r (use (a₀.wk r) (h.syntaxAt.syntaxTy.wk r) (f₀.pull r) q)⟩

variable (t₀ : Equipped E i C T)
include t₀

theorem newRows : Mahlo.Place.Batch E (station i C T M D) j i A
    (hi (roll i C T M D) A T f) := by
  refine ⟨a₀,?_⟩
  intro Y L m x r q
  exact register h t₀ r (use (a₀.wk r) (h.syntaxAt.syntaxTy.wk r) (f₀.pull r) q)

omit h t₀ a₀ f₀ [Book] [WithTrees] [WithComputation] [Low i] in
theorem eachPull {b : Obj Y} :
    Mahlo.Place.right (hi (roll i C T M D) A T f ∘ m) b =
    promotes i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m)
      (Mahlo.Place.right (hi D A T f ∘ m) b) := rfl

theorem carriesAll (p : Spans E i C A j) (l : j ≤ i) (w₀ : TermAt E w (Seat i C T M)) :
    Has E (promotes i C T M D (gather A (hi D A T f))) w ↔
    Has E (gather A (hi (roll i C T M D) A T f)) w := by
  let t := currentAt h w₀
  let q := oldAt h w₀
  let d := oldRows h a₀ f₀
  let e := newRows h a₀ f₀ t₀
  rw [decodeAt]
  constructor
  · intro u
    refine e.bring w₀ ?_
    intro Y L m b r b₀
    rw [eachPull,decodeAt]
    exact extractOne (h.pull r) (t.pull r) (q.pull r) (d.pull r) l (u.pull r) b₀
  · intro u
    refine togetherAll h t q d l p ?_
    intro Y L m b r b₀
    have k := (e.pull r).apply (w₀.pull r) (u.pull r) b₀
    rw [eachPull,decodeAt] at k
    exact k

end

section
/-! Build a list world preserving the original syntax and guards. -/
omit [Book] [WithTrees] [WithComputation] [Low i] in
theorem gridPull :
    roll i C T M D ∘ m = roll i (C ∘ m) (T ∘ m) (M.to m) (D ∘ m) := rfl

variable (h : Logic E i C T s₁ M D)
include h

variable (t₀ : Equipped E i C T)
include t₀

theorem entirety (u : TermAt E I (Marks i C)) (f₀ : TermAt E f (Rules i C T I))
    (w₀ : TermAt E w (Seat i C T M)) :
    Has E (promotes i C T M D (Mahlo.Place.right D (s₁.each I f))) w ↔
    Has E (gather (Slots i C I) (hi (roll i C T M D) (Slots i C I) T f)) w := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let l := slotsAt h.syntaxAt.content u
  let g := oldRows h l f₀
  let k := h.fixed r (h.syntaxAt.each r u f₀)
  refine Iff.trans ?_ (carriesAll h l f₀ t₀ (own h.syntaxAt.content u) (Nat.le_refl _) w₀)
  exact replace h k (gatherFixed h g (Nat.le_refl _))
    (fun m v₀ => h.each m (u.pull m) (f₀.pull m) v₀) w₀

theorem logic : Logic E i C T s₁ (station i C T M D) (roll i C T M D) := by
  refine ⟨h.syntaxAt,site h,fun r => register h t₀ r,fun r => truth h t₀ r,
    fun r => denied h t₀ r,?_,?_⟩
  · intro Y L m a b v r x₀ y₀ v₀
    rw [rollPull,rollPull,rollPull]
    exact combination (h.pull r) (t₀.parts.pull r) v₀ x₀ y₀
  · intro Y L m I f v r i₀ f₀ v₀
    rw [rollPull,gridPull]
    exact entirety (h.pull r) (t₀.pull r) i₀ f₀ v₀

end

end

section
/-! At the empty register, representation agrees in both directions with the old
interpretation. In particular one can recover stopping in the old world. -/
def blank (i : Nat) (C T : Obj X) (s₁ : Ops X) :=
  funOf (Tree i C T) T (s₁.light ∘ Prod.fst)
def start (i : Nat) (C T : Obj X) (s₁ : Ops X) (M : Room X) (w : Obj X) :=
  seat i C T M w (blank i C T s₁)

variable (h : Logic E i C T s₁ M D)
include h

theorem blankAt : TermAt E (blank i C T s₁) (Agenda i C T) :=
  funLam (tree h) h.syntaxAt.syntaxTy (h.syntaxAt.light.pull (tree h).drop)

theorem clear (x₀ : TermAt E x (Tree i C T)) (w₀ : Here E M w) :
    Has E (mentions i C T (blank i C T s₁) x D) w := by
  let j := tree h
  let eq := Annotated.Layered.Script.beta j (h.syntaxAt.syntaxTy.wk j.drop)
    (h.syntaxAt.light.pull j.drop) x₀
  exact (guardEq h eq w₀).mpr (h.light (GeneralIIR.Tight.Section.Arrow.refl _) w₀)

theorem startAt (w₀ : Here E M w) :
    Here E (station i C T M D) (start i C T s₁ M w) :=
  seatAt h w₀ (blankAt h)

theorem onBlank (t₀ : Equipped E i C T) (w₀ : Here E M w) (d : Fixed E M i α) :
    Has E (promotes i C T M D α) (start i C T s₁ M w) ↔ Has E α w := by
  let j := blankAt h
  refine (seatReads h d w₀ j).trans ?_
  obtain ⟨_,u⟩ := t₀.seed
  refine ⟨?_,admissibleName h j w₀ d u⟩
  intro p
  obtain ⟨_,_,i₀,f₀,k⟩ := splitPay h j w₀ d p
  let l := GeneralIIR.Tight.Section.Arrow.refl E
  refine k l w₀ (h.site.stay l w₀) ((group h j i₀ f₀).bring w₀ ?_)
  intro Y L m a r a₀
  exact clear (h.pull r)
    (use ((slotsAt h.syntaxAt.content i₀).wk r) ((tree h).wk r) (f₀.pull r) a₀) (w₀.pull r)

theorem reflects (t₀ : Equipped E i C T) (w₀ : Here E M w) :
    Halt E (station i C T M D) (start i C T s₁ M w) ↔ Halt E M w :=
  onBlank h t₀ w₀ h.site.stopped

end

end Annotated.Layered.Ground.Width.SameLevel.Roster

end

set_option maxRecDepth 4400
set_option maxHeartbeats 680000

/-! One real free branch over x, at the same room and guard table. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open StableTest.Rise (Slot Equal)

def indices (w : Point) (x : w.D) := items w.i w.C w.T x.val
theorem indicesAt (w : Point) (x : w.D) : Form w.base (indices w x) w.i :=
  itemsAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy x.property

abbrev fresh (w : Point) (x : w.D) : Point :=
  let r := (indicesAt w x).drop
  w.after r (w.here.pull r)

def line (w : Point) (x : w.D) : Step w (fresh w x) :=
  let r := (indicesAt w x).drop
  .along w r (w.here.pull r) (w.site.stay r (w.here.pull r))

def item (w : Point) (x : w.D) : (fresh w x).D :=
  let u := indicesAt w x
  let h := w.view.syntaxAt.pull u.drop
  ⟨_,childAt h.content h.syntaxTy (x.property.pull u.drop) u.var⟩

abbrev guard (w : Point) (x : w.D) :=
  lit w.i (w.C ∘ Prod.fst) (w.T ∘ Prod.fst) (w.deck ∘ Prod.fst)
    (x.val ∘ Prod.fst) (Prod.snd : Obj (w.X × Term))

def active (w : Point) (x : w.D) {v : Point} (a : Step (fresh w x) v) : Prop :=
  ∀ P : (v : Point) → ((fresh w x).D → v.D) → Prop,
    (∀ {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t : Obj Y}
      (r : Arrow L (fresh w x).base m) (u : Here L ((fresh w x).room.to m) t),
      Way L ((fresh w x).room.to m) ((fresh w x).term ∘ m) t →
      Has L (guard w x ∘ m) t → P ((fresh w x).after r u) ((fresh w x).past r u)) →
    P v (send a)

theorem activate {Y : Type} {L : Base Y} {m : Y → (fresh w x).X} {t : Obj Y}
    (r : Arrow L (fresh w x).base m) (u : Here L ((fresh w x).room.to m) t)
    (e : Way L ((fresh w x).room.to m) ((fresh w x).term ∘ m) t)
    (g : Has L (guard w x ∘ m) t) :
    active w x (.along (fresh w x) r u e) :=
  fun _ p => p r u e g

theorem hits (a : Step (fresh w x) v) (g : active w x a) :
    inside v (send a (item w x)) (send a (send (line w x) x)) := by
  refine g (fun v f => inside v (f (item w x)) (f (send (line w x) x))) ?_
  intro Y L m t r u _ h
  let k := indicesAt w x
  let l := k.drop.comp r
  exact registered (w.view.pull l) (x.property.pull l) u (k.var.pull r) h

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! A matrix admits a guard code even after an arbitrary substitution
at the chosen point. Codes can be chosen separately in each context. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F cons)
variable {P Q : frame.Truth k} {a b : Obj w.X}

structure Encodes (P : frame.Truth k) (w : Point) (ρ : w.args k) (a : Obj w.X) : Prop where
  code : TermAt w.base a w.T
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
    Has L (Mahlo.Place.right (w.deck ∘ m) (a ∘ m)) t ↔
      P.atW (w:=w.after r u) (fun j => w.past r u (ρ j))

def Readable (P : frame.Truth k) := ∀ (w : Point) (ρ : w.args k), ∃ a, Encodes P w ρ a

theorem Readable.mem (i j : Fin k) : Readable (localDiagram.val (.mem i j)) := by
  intro w ρ
  exact ⟨_,memberAt w.view.syntaxAt (ρ i).property (ρ j).property,fun _ _ => Iff.rfl⟩

omit [WithTrees] [WithComputation] in
theorem Encodes.here (p : Encodes P w ρ a) :
    w.sees (Mahlo.Place.right w.deck a) ↔ P.atW (w:=w) ρ :=
  p.reads (.refl _) w.here

omit [WithTrees] [WithComputation] in
theorem Encodes.pull (p : Encodes P w ρ a)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    Encodes P (w.after r u) (fun j => w.past r u (ρ j)) (a ∘ m) :=
  ⟨p.code.pull r,fun l => p.reads (r.comp l)⟩

omit [WithTrees] [WithComputation] in
theorem Readable.both (p : Readable P) (q : Readable Q) : Readable (P.meet Q) := by
  intro w ρ
  obtain ⟨a,l⟩ := p w ρ
  obtain ⟨b,r⟩ := q w ρ
  refine ⟨_,w.view.syntaxAt.meet (.refl _) l.code r.code,?_⟩
  intro Y L m t v u
  exact (w.view.meet v (l.code.pull v) (r.code.pull v) u).trans
    (and_congr (l.reads v u) (r.reads v u))

omit [WithTrees] [WithComputation] in
theorem Encodes.flip (p : Encodes P w ρ a) :
    w.sees (Mahlo.Place.no w.room (Mahlo.Place.right w.deck a)) ↔ P.deny.atW (w:=w) ρ := by
  let f := w.view.fixed (.refl _) p.code
  constructor
  · intro g v l
    refine single l (fun v h => P.atW (w:=v) (fun j => h (ρ j)) → v.endAt) ?_
    intro Y L m t r u e b
    exact (w.site.pull r).refute (f.typed.pull r) (w.here.pull r) (g.pull r) u e
      ((p.reads r u).mpr b)
  · intro g
    refine w.site.dismiss f.typed w.here ?_
    intro Y L m t r u l b
    exact g (.along w r u l) ((p.reads r u).mp b)

omit [WithTrees] [WithComputation] in
theorem Readable.deny (p : Readable P) : Readable P.deny := by
  intro w ρ
  obtain ⟨a,l⟩ := p w ρ
  refine ⟨_,w.view.syntaxAt.deny (.refl _) l.code,?_⟩
  intro Y L m t v u
  exact (w.view.deny v (l.code.pull v) u).trans ((l.pull v u).flip)

omit [WithTrees] [WithComputation] in
theorem Readable.either (p : Readable P) (q : Readable Q) : Readable (P.join Q) :=
  (p.deny.both q.deny).deny

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Install a code at the open child. At a new position pull that code
back along the map which still retains the child coordinate. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F cons)
variable {P : frame.Truth (k+1)} {R : Family w.X}

def lineEnv (w : Point) (x : w.D) (ρ : w.args k) :=
  cons (item w x) (move (line w x) ρ)

abbrev Living (P : frame.Truth (k+1)) (w : Point) (x : w.D) (ρ : w.args k) (R : Family w.X) :=
  Encodes P (fresh w x) (lineEnv w x ρ) R

theorem Living.pull (h : Living P w x ρ R)
    {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    Living P (w.after r u) (w.past r u x) (fun i => w.past r u (ρ i)) (Arithmetic.rebase R m) := by
  let i := indicesAt w x
  let d := r.pair i
  let j := indicesAt (w.after r u) (w.past r u x)
  let p := Encodes.pull h d (u.pull j.drop)
  have e : (fun l => (fresh w x).past d (u.pull j.drop) (lineEnv w x ρ l)) =
      lineEnv (w.after r u) (w.past r u x) (fun i => w.past r u (ρ i)) := by
    funext l
    cases l using Fin.cases <;> rfl
  rw [e] at p
  exact p

def checking (w : Point) (R : Family w.X) : Grid w.X :=
  fun q b => w.deck q (R (q,b))

theorem Living.row (h : Living P w x ρ R) :
    Rows w.base w.i w.T w.room w.deck (indices w x) (Function.curry R) (checking w R) := by
  refine ⟨indicesAt w x,?_⟩
  intro Y L m a r a₀
  exact Express.atom (w.view.pull r) (h.code.pull (insertOver r (indicesAt w x) a₀))

def across (w : Point) (x : w.D) (R : Family w.X) :=
  universal w.i w.C w.T w.s (dom w.i w.C w.T x.val) (Function.curry R)

theorem Living.test (h : Living P w x ρ R) :
    Express w.base w.i w.T w.room w.deck (across w x R)
      (gather (indices w x) (checking w R)) :=
  allRead w.view (domAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy x.property) h.row

theorem Living.verify (h : Living P w x ρ R) :
    w.sees (Mahlo.Place.right w.deck (across w x R)) ↔
      P.atW (w:=fresh w x) (lineEnv w x ρ) := by
  let i := indicesAt w x
  let k := h.row.batch
  refine h.test.here w.here |>.trans (Iff.trans ?_ (Encodes.here h))
  exact ⟨fun g => (k.pull i.drop).apply (w.here.pull i.drop) (g.pull i.drop) i.var,
    fun g => Mahlo.Able.all k.size (k.inside w.here) g⟩

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! An arbitrary member is a match for the generic branch at a genuine
extension. The new branch substitution and the actual route commute
on every old name. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}
open StableTest.Rise (Slot Equal)

def Returns (w : Point) (x : w.D) (v : Point) (f : w.D → v.D) : Prop :=
  ∀ z : v.D, inside v z (f x) →
    (∀ ⦃u : Point⦄ (a : Step v u) (b : Step (fresh w x) u),
       (∀ y, send a (f y) = send b (send (line w x) y)) →
       Equal localDiagram (w:=u) (send b (item w x)) (send a z) → active w x b → u.endAt) →
    v.endAt

theorem cover (x : w.D) (f : Step w v) : Returns w x v (send f) := by
  refine single f (Returns w x) ?_
  intro Y L m t r v₀ path z p k
  let u := w.after r v₀
  refine useAt u.view z.property (x.property.pull r) v₀ u.site.stopped p ?_
  intro Z N n o a g o₀ edge a₀ sig link
  let j := r.comp g
  let b := insertOver j (indicesAt w x) a₀
  let l := w.site.chain j (w.here.pull j) (v₀.pull g) o₀ (path.pull g) edge
  let s := Step.along (fresh w x) b o₀ l
  let t' := Step.along u g o₀ edge
  refine k t' s (fun _ => rfl) ?_ (activate b o₀ l sig)
  let y := send t' z
  let d := send s (item w x)
  let q := u.after g o₀
  exact (extent q d y).mp (symmetric q.view y.property d.property o₀ link)

def slot (w : Point) (x : w.D) : Slot localDiagram (w:=w) x where
  fresh := fresh w x
  line := line w x
  item := item w x
  active := fun ⦃_⦄ f => active w x f
  hits := fun {_} f => hits f
  cover := fun {_} f => cover x f

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Read a bounded quantifier on the generic child. Membership at the
open child already includes every possible matching representative. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F cons)
variable {P : frame.Truth (k+1)} {R : Family w.X}
variable {A : F (k+1)}

omit [Book] [Recipes] [WithTrees] [WithComputation] in
theorem atSlot {M : Frame} {d : Diagram M} {v : M.World} {env : M.Env k v}
    (e : StableTest.Rise.Extends d v) (p : SetLogic.Pure A) (i : Fin k)
    (s : StableTest.Rise.Slot d (env i)) :
    d.Holds (cons s.item (M.move s.line env)) (SetLogic.imp (.mem 0 i.succ) A) ↔
      d.Holds env (SetLogic.ball i A) := by
  constructor
  · intro b
    have j : s.Children A env := by
      intro t f g
      have c : d.Holds (M.move f (cons s.item (M.move s.line env))) (SetLogic.imp (.mem 0 i.succ) A) :=
        Diagram.stronger (d:=d) (A:=SetLogic.imp (.mem 0 i.succ) A)
          (ρ:=cons s.item (M.move s.line env)) f (fun {u} => @b u)
      rw [Frame.insert] at c
      apply Diagram.applyAt (d:=d) (ρ:=cons (M.send f s.item) (M.move f (M.move s.line env)))
        (A:=.mem 0 i.succ) (B:=A) (fun {u} => @c u)
      exact (Diagram.lookup _ _ _).mpr (s.hits f g)
    apply Diagram.bounded (d:=d) (ρ:=env) (x:=i) (B:=A)
    intro t f y h
    exact s.below p e j f y h
  · intro b
    exact b s.line s.item

theorem narrow (p : SetLogic.Pure A) (w : Point) (ρ : w.args k) (i : Fin k) :
    (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)).atW (w:=fresh w (ρ i))
        (lineEnv w (ρ i) ρ) ↔
    (localDiagram.val (SetLogic.ball i A)).atW (w:=w) ρ :=
  atSlot (M:=frame) (d:=localDiagram) (v:=w) (env:=ρ) (extended w) p i (slot w (ρ i))

theorem Readable.every (p : SetLogic.Pure A) (q : Readable (localDiagram.val A))
    (i : Fin k) : Readable (localDiagram.val (SetLogic.ball i A)) := by
  intro w ρ
  let z : Readable (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)) :=
    by
      rw [SetLogic.imp,Diagram.val,Diagram.opposite]
      exact (Readable.mem (k:=k+1) 0 i.succ).deny.either q
  obtain ⟨c,d⟩ := z (fresh w (ρ i)) (lineEnv w (ρ i) ρ)
  have h : Living (localDiagram.val (SetLogic.imp (.mem 0 i.succ) A)) w (ρ i) ρ c := d
  refine ⟨_,h.test.code,?_⟩
  intro Y L m t r v
  exact (Living.verify (Living.pull h r v)).trans (narrow p _ (fun j => w.past r v (ρ j)) i)

theorem Readable.existsAt (p : SetLogic.Matrix A) (q : Readable (localDiagram.val A))
    (i : Fin k) : Readable (localDiagram.val (SetLogic.bex i A)) := by
  have d : Readable (localDiagram.val (SetLogic.neg A)) := by
    rw [Diagram.opposite]
    exact q.deny
  have t := (d.every p.dual.pure i).deny
  rw [← Diagram.opposite] at t
  simpa only [SetLogic.ball, SetLogic.bex, SetLogic.neg, SetLogic.neg_neg] using t

theorem matrix {A : F k} (p : SetLogic.Matrix A) : Readable (localDiagram.val A) := by
  induction p with
  | @pos n i j => exact Readable.mem i j
  | @negated n i j => exact (Readable.mem i j).deny
  | both _ _ l r => exact l.both r
  | either _ _ l r => exact l.either r
  | every h c => exact c.every h.pure _
  | some h c => exact c.existsAt h _

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Keep the prospective answer open. No bound is chosen when the
matrix is compiled. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F cons)
open StableTest.Rise (Reply)
variable {C : F (k+2)} {R : Family w.X}

theorem tree (w : Point) : Form w.base w.names w.i :=
  treeAt w.view.syntaxAt.content w.view.syntaxAt.syntaxTy

structure Payload (w : Point) (C : F (k+2)) (ρ : w.args k) (x : w.D) (R : Family w.X) : Prop where
  code : TermAt (tree w).bind R (w.T ∘ Prod.fst)
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (z : (w.after r u).D),
    Has L (Mahlo.Place.right (w.deck ∘ m) (plug R m z.val)) t ↔
      Reply (M:=frame) (w:=w.after r u) (k:=k) localDiagram C
        (fun j => w.past r u (ρ j)) (w.past r u x) z

theorem payload (w : Point) (p : SetLogic.Matrix C) (ρ : w.args k) (x : w.D) :
    ∃ R, Payload w C ρ x R := by
  let k₀ := tree w
  let d := k₀.drop
  let q := w.here.pull d
  let y := w.after d q
  let a : y.D := ⟨_,k₀.var⟩
  let f := w.past d q
  let σ := cons a (cons (f x) (fun j => f (ρ j)))
  obtain ⟨R,h⟩ := matrix p y σ
  refine ⟨R,h.code,?_⟩
  intro Y L m t r u z
  let g := insertOver r k₀ z.property
  let b := h.reads g u
  have e : (fun j => y.past g u (σ j)) =
      cons z (cons (w.past r u x) (fun j => w.past r u (ρ j))) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [e] at b
  exact b

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! Form a challenge in the original syntax. Extract a list only after obtaining a
proof of stopping for the challenge. -/
namespace Annotated.Layered.Ground.Width.SameLevel.Roster
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c z x y s t f g n F I J : Obj X} {i j k : Nat}

open Annotated.Layered.Ground.Canopy

open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)

open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}

variable [Recipes] [WithTrees] [WithComputation] [Low i]

variable {s₁ : Ops X} {γ δ η v r z₁ : Obj X} {α β θ : Mahlo.Place.Row X}

def Bars (E : Base X) (M : Room X) (w A : Obj X) (D : Grid X) (P : Family X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L b (A ∘ m) → Has L (Mahlo.Place.right (D ∘ m) (plug P m b)) v →
    Halt L (M.to m) v

def solveOn (A B f : Obj X) (P : Family X) : Family X :=
  feed P (call (A ∘ Prod.fst) (B ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd)

def Wins (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (w a : Obj X) (P : Family X) (I f : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    Has L (Mahlo.Place.right (D ∘ m) (a ∘ m)) v →
    Bars L (M.to m) v ((Slots i C I) ∘ m) (D ∘ m)
      (rebase (solveOn (Slots i C I) (Tree i C T) f P) m) → Halt L (M.to m) v

structure Challenge (E : Base X) (i : Nat) (C T : Obj X) (M : Room X) (D : Grid X)
    (w a : Obj X) (P : Family X) (v : Obj X) : Prop where
  here : Here E M v
  path : Way E M w v
  lit : Has E (Mahlo.Place.right D a) v
  bars : Bars E M v (Tree i C T) D P
  collect : Halt E M v →
    ∃ I f, TermAt E I (Marks i C) ∧ TermAt E f (Rules i C (Tree i C T) I) ∧
      Wins E i C T M D w a P I f

end Annotated.Layered.Ground.Width.SameLevel.Roster

namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Script
variable [Book] [Recipes] [WithTrees] [WithComputation]

def Contests (w : Point) : Prop :=
  ∀ {a : Obj w.X} {P : Family w.X}, TermAt w.base a w.T →
    TermAt (tree w).bind P (w.T ∘ Prod.fst) →
    ∃ v, Roster.Challenge w.base w.i w.C w.T w.room w.deck w.term a P v

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

/-! An open denial at the actual child yields the challenge in the
original frame, including replies arriving after a composite move. -/
namespace Annotated.Layered.Ground.Width.SameLevel.NextDomain
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Write hiding U
open Annotated.Layered.Script IIR.Beth
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D}

open SetLogic (F)
open StableTest.Rise (Reply Ask Menu)
variable {A : F (k+2)}

def trigger (w : Point) (x : w.D) : Obj (fresh w x).X :=
  gate w.i (fresh w x).C (fresh w x).T (x.val ∘ Prod.fst) Prod.snd

theorem triggerAt (w : Point) (x : w.D) :
    TermAt (fresh w x).base (trigger w x) (fresh w x).T :=
  let d := (fresh w x).view.syntaxAt
  gateAt d.content d.syntaxTy (x.property.pull (indicesAt w x).drop) (indicesAt w x).var

abbrev Trial (w : Point) (x : w.D) (R : Family (fresh w x).X) (t : Obj (fresh w x).X) :=
  let u := fresh w x
  Roster.Challenge u.base u.i u.C u.T u.room u.deck u.term (trigger w x) R t

def askAt (w : Point) (x : w.D) (ρ : w.args k) {R : Family (fresh w x).X}
    (p : Payload (fresh w x) A (move (line w x) ρ) (item w x) R)
    {t : Obj (fresh w x).X} (h : Trial w x R t) :
    Ask (k:=k) (slot w x) A ρ where
  challenged := (fresh w x).after (.refl _) h.here
  step := .along (fresh w x) (.refl _) h.here h.path
  guard := activate (.refl _) h.here h.path h.lit
  rejects := by
    intro v g
    let u := fresh w x
    let o := u.after (.refl _) h.here
    let m := u.past (.refl _) h.here
    refine single (w:=o) g (fun v f => ∀ z : v.D,
      Reply (M:=frame) (w:=v) (k:=k) localDiagram A
        (fun j => f (m (move (line w x) ρ j))) (f (m (item w x))) z → v.endAt) ?_
    intro Y L n b r u₀ path z a
    exact h.bars r u₀ path z.property ((p.reads r u₀ z).mpr a)

end Annotated.Layered.Ground.Width.SameLevel.NextDomain

module

public import IIR.Ordinary.Questions

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a b f g J : Obj X}
variable {d : Data X} {p q z : Point X}

section
variable {S : Room X}

def Future (E : Base X) (S : Room X) (u : Obj X) (P Q : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (S.to m) v → Way L (S.to m) (u ∘ m) v →
    Has L (P ∘ m) v → Has L (Q ∘ m) v

theorem Future.pull (f : Future E S u P Q) (h : Arrow L E m) :
    Future L (S.to m) (u ∘ m) (P ∘ m) (Q ∘ m) :=
  fun r => f (h.comp r)

theorem Future.here (f : Future E S u P Q) (v₀ : Here E S v) (e : Way E S u v) :
    Has E P v → Has E Q v := f (.refl _) v₀ e

theorem sayFuture (s : Site E i S) (u₀ : Here E S u)
    (h : Place.Fits E S i P) (k : Place.Fits E S i Q) :
    Say E i (fun L m => Future L (S.to m) (u ∘ m) (P ∘ m) (Q ∘ m)) := by
  let b := s.points
  let a := s.passage b.drop (u₀.pull b.drop) b.var
  let j := h b.drop b.var
  let l := k b.drop b.var
  refine (Say.each b ((Say.embody a).arrow ((Say.embody j).arrow (Say.embody l)))
    (Nat.le_refl _)).congr ?_
  intro Y L m r
  constructor
  · intro f Z K n t g t₀ e
    exact f g t₀ (.refl _) e (.refl _)
  · intro f Z K n t g t₀ Z₁ K₁ n₁ g₁ e Z₂ K₂ n₂ g₂
    exact f (g.comp (g₁.comp g₂)) (t₀.pull (g₁.comp g₂)) (e.pull g₂)

theorem Future.later (f : Future E S u P Q) (s : Site E i S)
    (u₀ : Here E S u) (v₀ : Here E S v) (e : Way E S u v) :
    Future E S v P Q := by
  intro Y L m t g t₀ j
  exact f g t₀ (s.chain g (u₀.pull g) (v₀.pull g) t₀ (e.pull g) j)

end

section
def Offered (E : Base X) (d : Data X) (p q : Point X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃x : Obj Y⦄, Arrow L E m →
    TermAt L x (d.W ∘ m) → Future L (d.room.to m) (q.base ∘ m)
      ((d.to m).truth ((d.to m).query (p.ask ∘ m) x))
      ((d.to m).truth ((d.to m).query (q.ask ∘ m) x))

structure Advance (E : Base X) (d : Data X) (p q : Point X) : Prop where
  way : Way E d.room p.base q.base
  test : Future E d.room q.base (d.truth q.test) (d.truth p.test)
  replies : Offered E d p q

theorem Advance.pull (e : Advance E d p q) (h : Arrow L E m) :
    Advance L (d.to m) (p.to m) (q.to m) := by
  refine ⟨e.way.pull h,Future.pull e.test h,?_⟩
  intro Z K n x r
  exact e.replies (h.comp r)

theorem Valid.step (s : SiteData E i d) (h : Valid E d p) : Advance E d p p :=
  ⟨s.site.stay (.refl _) h.here,fun _ _ _ t => t,by intro Y L m x r x₀ Z K n v h v₀ w t; exact t⟩

theorem Advance.chain (e : Advance E d p q) (f : Advance E d q z)
    (s : SiteData E i d) (a : Valid E d p) (b : Valid E d q) (c : Valid E d z) :
    Advance E d p z := by
  refine ⟨s.site.chain (.refl _) a.here b.here c.here e.way f.way,?_,?_⟩
  · intro Y L m v r v₀ w t
    exact (Future.later e.test s.site b.here c.here f.way) r v₀ w (f.test r v₀ w t)
  · intro Y L m x r x₀ Z K n v h v₀ w t
    have g := Future.later (e.replies r x₀) (s.site.pull r) (b.here.pull r) (c.here.pull r) (f.way.pull r) h v₀ w t
    exact f.replies r x₀ h v₀ w g

theorem sayAdvance [Deep i] (s : SiteData E i d) (a : Valid E d p) (b : Valid E d q) :
    Say E i (fun L m => Advance L (d.to m) (p.to m) (q.to m)) := by
  have h : Say E i (fun L m => Offered L (d.to m) (p.to m) (q.to m)) := by
    let k := s.options
    let r := k.drop
    exact Say.each k (sayFuture (s.site.pull r) (b.here.pull r)
      ((s.pull r).askAt (a.pull r) k.var).typed
      ((s.pull r).askAt (b.pull r) k.var).typed) (Nat.le_refl _)
  let l := sayFuture s.site b.here (s.rows.part b.test).typed (s.rows.part a.test).typed
  let u := s.site.passage (.refl _) a.here b.here
  refine ((Say.embody u).pair (l.pair h)).congr ?_
  intro Y L m r
  exact ⟨fun e => ⟨e.1,e.2.1,e.2.2⟩,fun e => ⟨e.way,e.test,e.replies⟩⟩

end

end

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}

section
def Data.questions (d : Data X) (i : Nat) (p : Point X) (l : Obj X) : Grid X :=
  fun r t => d.truth (d.query p.ask (d.atSlot i l (hold t))) r

def Data.blocked (d : Data X) (i : Nat) (p : Point X) (l : Obj X) :=
  gather (d.slots i l) (denied d.room (d.questions i p l))

variable [Deep i] (s : SiteData E i d) (k : Valid E d p) (b : TermAt E l (d.lists i))
include s

theorem SiteData.size (x : TermAt E l (d.lists i)) : Form E (d.slots i l) i :=
  ObjectTrees.Free.Menu.domAt s.widths s.options x

theorem SiteData.item (x : TermAt E l (d.lists i)) (v : TermAt E t (d.slots i l)) :
    TermAt E (d.atSlot i l t) d.W :=
  ObjectTrees.Free.Menu.itemAt s.widths s.options x v

include k b

theorem questionRows : Batch E d.room i i (d.slots i l) (d.questions i p l) := by
  refine ⟨s.size b,?_⟩
  intro Y L m t e t₀
  exact (s.pull e).askAt (k.pull e) ((s.pull e).item (b.pull e) t₀)

theorem blockedAt : Fixed E d.room i (d.blocked i p l) :=
  (((questionRows s k b).stops s.site).valid s.site).levelAt (by simp)

theorem blockedItem (v₀ : Here E d.room v) (e : Has E (d.blocked i p l) v)
    (x₀ : TermAt E x (d.slots i l)) :
    Has E (Place.no d.room (d.truth (d.query p.ask (d.atSlot i l x)))) v :=
  ((questionRows s k b).stops s.site).apply v₀ e x₀

theorem blockedOf (v₀ : Here E d.room v)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (d.slots i l ∘ m) → Has L
        (Place.no (d.room.to m) ((d.to m).truth ((d.to m).query (p.ask ∘ m)
          ((d.to m).atSlot i (l ∘ m) x)))) (v ∘ m)) :
    Has E (d.blocked i p l) v :=
  ((questionRows s k b).stops s.site).bring v₀ f

theorem openAt : Fixed E d.room i (Place.both i (d.truth p.test) (d.blocked i p l)) :=
  s.site.meetAt (s.rows.part k.test) (blockedAt s k b)

end

section
def Covers (E : Base X) (i : Nat) (d : Data X) (p : Point X) (l : Obj X) (P : Place.Row X) :=
  Future E d.room p.base (Place.both i (d.truth p.test) (d.blocked i p l)) P

def Grant (E : Base X) (i : Nat) (d : Data X) (p : Point X) (P : Place.Row X) :=
  ∃ l, TermAt E l (d.lists i) ∧ Covers E i d p l P

theorem Grant.pull (t : Grant E i d p P) (h : Arrow L E m) :
    Grant L i (d.to m) (p.to m) (P ∘ m) := by
  obtain ⟨l,b,f⟩ := t
  exact ⟨_,b.pull h,Future.pull f h⟩

variable [Deep i] (s : SiteData E i d) (k : Valid E d p)
include s k

theorem sayGrant (b : Place.Fits E d.room i P) :
    Say E i (fun L m => Grant L i (d.to m) (p.to m) (P ∘ m)) := by
  let a := s.listAt
  let r := a.drop
  exact Say.reply a (sayFuture (s.site.pull r) (k.here.pull r)
    (openAt (s.pull r) (k.pull r) a.var).typed (b.pull r)) (Nat.le_refl _)

theorem coverBy (l₀ : TermAt E l (d.lists i))
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (d.room.to m) v → Way L (d.room.to m) (p.base ∘ m) v →
      Has L (d.truth p.test ∘ m) v → Has L (d.blocked i p l ∘ m) v →
      Has L (P ∘ m) v) : Covers E i d p l P := by
  intro Y L m v r v₀ e u
  obtain ⟨j,b⟩ := (paired ((s.rows.part k.test).pull r) ((blockedAt s k l₀).pull r) v₀).mp u
  exact f r v₀ e j b

theorem coverAt (l₀ : TermAt E l (d.lists i)) (g : Covers E i d p l P)
    (v₀ : Here E d.room v) (e : Way E d.room p.base v)
    (a : Has E (d.truth p.test) v) (b : Has E (d.blocked i p l) v) :
    Has E P v :=
  g (.refl _) v₀ e ((paired (s.rows.part k.test) (blockedAt s k l₀) v₀).mpr ⟨a,b⟩)

theorem Grant.ofTest (f : Future E d.room p.base (d.truth p.test) P) :
    Grant E i d p P := by
  obtain ⟨l,b,_⟩ := ObjectTrees.Free.Menu.empty s.widths s.options s.none
  exact ⟨_,b,coverBy s k b fun r v₀ e a _ => f r v₀ e a⟩

theorem Grant.ofHere (b : Fixed E d.room i P) (f : Has E P p.base) :
    Grant E i d p P :=
  Grant.ofTest s k fun r v₀ e _ => b.move r (k.here.pull r) v₀ e (f.pull r)

end

section
variable [Deep i] (s : SiteData E i d) (k : Valid E d p)
include s k

section
theorem Advance.block (z : Valid E d q) (e : Advance E d p q)
    (b : TermAt E l (d.lists i)) (v₀ : Here E d.room v) (h : Way E d.room q.base v)
    (u : Has E (d.blocked i q l) v) : Has E (d.blocked i p l) v := by
  apply blockedOf s k b v₀
  intro Y L m x f x₀
  let t := (s.pull f).item (b.pull f) x₀
  let l₀ := (s.pull f).askAt (k.pull f) t
  let l₁ := (s.pull f).askAt (z.pull f) t
  let a := blockedItem (s.pull f) (z.pull f) (b.pull f) (v₀.pull f) (u.pull f) x₀
  apply (s.site.pull f).dismiss l₀.typed (v₀.pull f)
  intro Z K n w g w₀ j b₀
  let r := f.comp g
  exact (s.site.pull r).refute (l₁.typed.pull g) (v₀.pull r) (a.pull g) w₀ j
    (e.replies f t g w₀ (s.site.chain r (z.here.pull r) (v₀.pull r) w₀ (h.pull r) j) b₀)

theorem Grant.move (z : Valid E d q) (e : Advance E d p q) (u : Grant E i d p P) :
    Grant E i d q P := by
  obtain ⟨l,b,h⟩ := u
  refine ⟨l,b,coverBy s z b ?_⟩
  intro Y L m v r v₀ g t a
  have w := s.site.chain r (k.here.pull r) (z.here.pull r) v₀ (e.way.pull r) g
  exact coverAt (s.pull r) (k.pull r) (b.pull r) (Future.pull h r) v₀ w (e.test r v₀ g t)
    (Advance.block (s.pull r) (k.pull r) (z.pull r) (e.pull r) (b.pull r) v₀ g a)

end

section
theorem thinRejection (b : TermAt E l (d.lists i)) (c : TermAt E r (d.lists i))
    (e : ObjectTrees.Free.Menu.Includes E i d.V d.A d.W l r)
    (v₀ : Here E d.room v) (u : Has E (d.blocked i p r) v) :
    Has E (d.blocked i p l) v := by
  refine blockedOf s k b v₀ ?_
  intro Y L m x f x₀
  let j := s.pull f
  let a := j.options
  let h := f.comp a.drop
  let y := (s.pull h).askAt (k.pull h) a.var
  let t := ((s.site.pull h).fitsNo y.typed).use (v₀.pull h)
  refine ObjectTrees.Free.Menu.Includes.consume j.widths j.options (b.pull f) (c.pull f)
    (e.pull f) (Say.embody (t.level (Nat.max_self i))) ?_ x₀
  intro z z₀
  exact blockedItem j (k.pull f) (c.pull f) (v₀.pull f) (u.pull f) z₀

theorem commonList (u : Grant E i d p P) (v : Grant E i d p Q) :
    ∃ r, TermAt E r (d.lists i) ∧ Covers E i d p r P ∧ Covers E i d p r Q := by
  obtain ⟨l,b,f⟩ := u
  obtain ⟨j,c,g⟩ := v
  obtain ⟨r,r₀,e,h⟩ := ObjectTrees.Free.Menu.both s.widths s.options s.closed s.two b c
  refine ⟨r,r₀,coverBy s k r₀ ?_,coverBy s k r₀ ?_⟩
  · intro Y L m w t w₀ δ y z
    exact coverAt (s.pull t) (k.pull t) (b.pull t) (Future.pull f t) w₀ δ y
      (thinRejection (s.pull t) (k.pull t) (b.pull t) (r₀.pull t) (e.pull t) w₀ z)
  · intro Y L m w t w₀ δ y z
    exact coverAt (s.pull t) (k.pull t) (c.pull t) (Future.pull g t) w₀ δ y
      (thinRejection (s.pull t) (k.pull t) (c.pull t) (r₀.pull t) (h.pull t) w₀ z)

theorem Grant.joined (h : Fixed E d.room i P) (j : Fixed E d.room i Q)
    (u : Grant E i d p P) (v : Grant E i d p Q) :
    Grant E i d p (Place.both i P Q) := by
  obtain ⟨l,b,f,g⟩ := commonList s k u v
  refine ⟨l,b,?_⟩
  intro Y L m w r w₀ e z
  exact (paired (h.pull r) (j.pull r) w₀).mpr ⟨f r w₀ e z,g r w₀ e z⟩

end

section
theorem Grant.collect {G : Grid X} (a : Batch E d.room i i J G)
    (z : Width.Shows E i d.V d.A J)
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (J ∘ m) → Grant L i (d.to m) (p.to m) (Place.right (G ∘ m) x)) :
    Grant E i d p (gather J G) := by
  let j := a.size
  obtain ⟨l,b,h⟩ := g j.drop j.var
  obtain ⟨r,r₀,f⟩ := ObjectTrees.Free.Menu.merge s.widths s.options s.closed j z b
  refine ⟨r,r₀,coverBy s k r₀ ?_⟩
  intro Y L m v t v₀ u e q
  apply (a.pull t).bring v₀
  intro Z K n x y x₀
  let c := t.comp y
  let δ := along c j x₀
  let b' := b.pull δ
  have q' := thinRejection (s.pull c) (k.pull c) b' (r₀.pull c) (f.pull δ) (v₀.pull y) (q.pull y)
  exact coverAt (s.pull c) (k.pull c) b' (Future.pull h δ) (v₀.pull y) (u.pull y)
    (e.pull y) q'

end

end

section
def Data.args (d : Data X) := line d.W d.T

def Data.rest (d : Data X) (i : Nat) := Parcel.packed i d.T (next d.args)
def Data.code (d : Data X) (i : Nat) := Parcel.packed i d.room.pt (next (d.rest i))
def Data.join (d : Data X) (i : Nat) (p : Point X) :=
  ObjectTrees.link i d.room.pt (next (d.rest i)) p.base
    (ObjectTrees.link i d.T (next d.args) p.test p.ask)

def Data.opened (d : Data X) (i : Nat) (x : Obj X) : Point X :=
  let r := ObjectTrees.snd i d.room.pt (next (d.rest i)) x
  ⟨ObjectTrees.fst i d.room.pt (next (d.rest i)) x,
   ObjectTrees.fst i d.T (next d.args) r,
   ObjectTrees.snd i d.T (next d.args) r⟩

structure SamePoint (E : Base X) (d : Data X) (p q : Point X) : Prop where
  base : EqAt E p.base q.base d.room.pt
  test : EqAt E p.test q.test d.T
  ask : EqAt E p.ask q.ask d.args

theorem SamePoint.rev (h : SamePoint E d p q) : SamePoint E d q p :=
  ⟨h.base.rev,h.test.rev,h.ask.rev⟩

variable [Deep i] (s : SiteData E i d)
include s

omit [Deep i] in
theorem SiteData.argsAt : Form E d.args i :=
  (funSpace s.options s.rows.size).level (Nat.max_self _)

theorem SiteData.tail :
    ObjectTrees.Pairing E i (d.rest i) d.T (next d.args) :=
  Parcel.pairing s.rows.size (s.argsAt.wk s.rows.size.drop)

theorem SiteData.package :
    ObjectTrees.Pairing E i (d.code i) d.room.pt (next (d.rest i)) :=
  Parcel.pairing s.site.points (s.tail.total.wk s.site.points.drop)

theorem SiteData.named (x₀ : TermAt E x (d.code i)) : Valid E d (d.opened i x) :=
  ⟨s.package.left x₀,s.tail.left (s.package.right x₀),s.tail.right (s.package.right x₀)⟩

theorem Valid.pack (k : Valid E d p) : TermAt E (d.join i p) (d.code i) :=
  s.package.join k.here (s.tail.join k.test k.ask)

theorem Valid.recover (k : Valid E d p) : SamePoint E d (d.opened i (d.join i p)) p := by
  let l := s.tail.join k.test k.ask
  let a := s.package.beta₂ k.here l
  let h := s.tail.total
  let j := s.tail.pull h.drop
  exact ⟨s.package.beta₁ k.here l,
    (sameBody h (s.rows.size.wk h.drop) (j.left h.var) a.first l a).thenEq
      (s.tail.beta₁ k.test k.ask),
    (sameBody h (s.argsAt.wk h.drop) (j.right h.var) a.first l a).thenEq
      (s.tail.beta₂ k.test k.ask)⟩

end

section
variable (s : SiteData E i d)
include s

theorem SiteData.truthEq (v₀ : Here E d.room v) (e : EqAt E x y d.T) :
    Same E (atW (d.truth x) v) (atW (d.truth y) v) i := by
  let a := s.rows.size
  let f := (s.rows.item a.drop a.var).typed.use (v₀.pull a.drop)
  exact sameFill a f e.first e.second e

theorem SamePoint.advance (e : SamePoint E d p q) : Advance E d p q := by
  refine ⟨?_,?_,?_⟩
  · exact (s.site.stay (.refl _) e.base.first).byEq
      (s.site.sameAt (s.site.paths e.base.first) e.base.first e.base.second e.base)
  · intro Y L m v f v₀ _ u
    exact u.byEq ((s.pull f).truthEq v₀ (e.test.rev.pull f))
  · intro Y L m x r x₀ Z K n v f v₀ _ t
    let c := r.comp f
    have b := arrowAlong (s.options.wk c).same (s.rows.size.wk c).same
      (e.ask.pull c) (x₀.pull f).same
    exact t.byEq ((s.pull c).truthEq v₀ b)

end

section
def passing (i : Nat) (d : Data X) : CheckAt X := fun L m x y =>
  Advance L (d.to m) ((d.to m).opened i x) ((d.to m).opened i y)
def stopped (i : Nat) (d : Data X) : TestAt X := fun L m x =>
  Grant L i (d.to m) ((d.to m).opened i x) (d.room.stop ∘ m)

structure Table (X : Type) where
  rel : Obj X
  stop : Obj X

def Table.to (c : Table X) (m : Y → X) : Table Y := ⟨c.rel ∘ m,c.stop ∘ m⟩
def Table.room (c : Table X) (i : Nat) (d : Data X) : Room X :=
  Terrain.build i (d.code i) c.rel c.stop

structure Built (E : Base X) (i : Nat) (d : Data X) (c : Table X) : Prop where
  source : SiteData E i d
  way : Binary E i (d.code i) (d.code i) c.rel (passing i d)
  last : Unary E i (d.code i) c.stop (stopped i d)

variable {c : Table X}

theorem Built.pull (h : Built E i d c) (r : Arrow L E m) :
    Built L i (d.to m) (c.to m) :=
  ⟨h.source.pull r,⟨h.way.formed.pull r,fun j => h.way.read (r.comp j)⟩,
    ⟨h.last.formed.pull r,fun j => h.last.read (r.comp j)⟩⟩

variable [Deep i]

theorem SiteData.build (s : SiteData E i d) : ∃ c, Built E i d c := by
  let a := s.package.total
  obtain ⟨f,k⟩ := describeTwo (D:=passing i d) a a (fun r x y =>
    sayAdvance (s.pull r) ((s.pull r).named x) ((s.pull r).named y))
  obtain ⟨g,j⟩ := describe (D:=stopped i d) a fun r x =>
    sayGrant (s.pull r) ((s.pull r).named x) (s.site.pull r).stopped.typed
  exact ⟨⟨f,g⟩,s,k,j⟩

namespace Built
variable (h : Built E i d c)
include h

theorem fields : Terrain.Fields E i (d.code i) c.rel c.stop :=
  ⟨h.source.package.total,h.way.formed,h.last.formed⟩

theorem marked : MarkedRoom E i (c.room i d) := ⟨_,_,_,h.fields,rfl⟩

theorem site : Site E i (c.room i d) := by
  refine ⟨h.fields.unpack,?_,?_,?_⟩
  · intro Y L m x r x₀
    let s := h.source.pull r
    exact (h.way.read r x₀ x₀).mpr (Valid.step s (s.named x₀))
  · intro Y L m x y z r x₀ y₀ z₀ e f
    let s := h.source.pull r
    exact (h.way.read r x₀ z₀).mpr
      (Advance.chain ((h.way.read r x₀ y₀).mp e) ((h.way.read r y₀ z₀).mp f)
        s (s.named x₀) (s.named y₀) (s.named z₀))
  · intro Y L m x y r x₀ y₀ e u
    let s := h.source.pull r
    exact (h.last.read r y₀).mpr (Grant.move s (s.named x₀) (s.named y₀)
      ((h.way.read r x₀ y₀).mp e) ((h.last.read r x₀).mp u))
end Built

end

end

end Annotated.Layered.Mahlo.VTree.Inner

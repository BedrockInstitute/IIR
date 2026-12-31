module

public import IIR.Successor.UnboundedTests

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 440000
set_option maxRecDepth 3800
namespace Annotated.Layered.StableTest.Width.SameLevel.Citation
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {i j : Nat} {A C T a b c e f I x y z w : Obj X}
variable {M N : Room X} {G D : Grid X} {s : Ops X}
open Annotated.Layered.Script.Arithmetic hiding K
variable {B u v t : Obj X} {α β γ : Mahlo.Place.Row X}

section
variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}
variable [Deep i] {p : Sheet E M i}

section
/-! A whole guard family, including each of its arbitrary new
arguments, is represented by a single map of the object language. -/
structure FamilyMap (p : Sheet E M i) (A : Obj X) (G : Grid X) (f : Obj X) : Prop where
  batch : Batch E M (i+1) (i+1) A G
  typed : TermAt E f (line A p.A)
  similar : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) →
    Coincide L (M.to m) (Atom (hi p.G A p.A f ∘ m) x) (Atom (G ∘ m) x)

omit [Deep i] in
theorem Sheet.bind {q : Sheet E M i} (d : p.Contains q) :
    ∃ f, FamilyMap p q.A q.G f := by
  obtain ⟨b,b₀,h⟩ := d q.size.drop q.size.var
  refine ⟨_,q.batch,funLam q.size p.size b₀,?_⟩
  intro Y L m x r x₀ Z J n v s w₀
  exact (written p.batch q.size b₀ r x₀ s w₀).trans (h ((insertOver r q.size x₀).comp s) w₀)

namespace FamilyMap
variable (d : FamilyMap p A G f)
include d
omit [Deep i] in
theorem pull (r : Arrow L E m) :
    FamilyMap (p.pull r) (A ∘ m) (G ∘ m) (f ∘ m) :=
  ⟨d.batch.pull r,d.typed.pull r,fun s => d.similar (r.comp s)⟩

omit [Deep i] in
theorem dual (N : Room X) (H : Grid X) (a₀ : TermAt E a A) :
    Dual p N H (Atom G a) (Atom (hi H A p.A f) a) :=
  ⟨_,use d.batch.size p.size d.typed a₀,d.similar (.refl _) a₀,fun _ _ => Iff.rfl⟩

omit [Deep i] in
theorem batchAt (r : Batch E N (i+1) (i+1) p.A H) :
    Batch E N (i+1) (i+1) A (hi H A p.A f) :=
  onArguments r d.batch.size d.typed

end FamilyMap
namespace Extension
variable (b : Extension E i C M p.A p.G)
abbrev images := hi b.deck p.A b.T b.index
theorem payment : Transfer E i C M b.room p (images (p:=p) b) :=
  ⟨b.view.source,b.view.target,
    ⟨p.size,fun r x₀ => b.logic.fixed r
      (use (p.size.wk r) (b.logic.syntaxAt.syntaxTy.wk r) (b.typed.pull r) x₀)⟩,b.laws⟩

variable (d : FamilyMap p A G f)
include d
theorem register :
    ∃ e, TermAt E e (line A b.T) ∧
      Quoted E b.room A b.T e (hi (images (p:=p) b) A p.A f) b.deck := by
  let a := d.batch.size
  let q := b.logic.syntaxAt.syntaxTy
  refine ⟨_,Mahlo.VTree.compose a p.size q b.typed d.typed,?_⟩
  intro Y L m w x r w₀ x₀
  let h := Mahlo.VTree.composeBeta (a.wk r) (p.size.wk r) (q.wk r)
    (b.typed.pull r) (d.typed.pull r) x₀
  exact (guardEq (b.logic.pull r) h w₀).symm
end Extension

end

/-! Use the old alphabet's actual operation codes, not arbitrary new
words. For a universally quantified argument only its split image is needed. -/
namespace FamilyMap
variable (t₀ : Transfer E i C M N p H) (d : FamilyMap p A G f)
include d

omit [Deep i] in
theorem fact (a₀ : TermAt E a A) (k : Coincide E M (Atom G a) α) :
    p.Prints α :=
  ⟨_,use d.batch.size p.size d.typed a₀,
    fun r u => (d.similar (.refl E) a₀ r u).trans (k r u)⟩

include t₀
theorem give (a₀ : TermAt E a A) (k : Coincide E M (Atom G a) α) (v : Dual p N H α β) :
    Coincide E N (Atom (hi H A p.A f) a) β :=
  t₀.recover v (use d.batch.size p.size d.typed a₀)
    (fun r u => (d.similar (.refl E) a₀ r u).trans (k r u))

theorem denial (a₀ : TermAt E a A) (b₀ : TermAt E b A)
    (q : Coincide E M (Atom G a) (no M (Atom G b))) :
    Coincide E N (Atom (hi H A p.A f) a) (no N (Atom (hi H A p.A f) b)) :=
  d.give t₀ a₀ q (t₀.denial (d.dual N H b₀) (d.batch.part b₀)
    ((d.batchAt t₀.new).part b₀) (d.fact a₀ q))

theorem join (a₀ : TermAt E a A) (b₀ : TermAt E b A) (c₀ : TermAt E c A)
    (q : Coincide E M (Atom G a) (Mahlo.Place.both (i+1) (Atom G b) (Atom G c))) :
    Coincide E N (Atom (hi H A p.A f) a)
      (Mahlo.Place.both (i+1) (Atom (hi H A p.A f) b) (Atom (hi H A p.A f) c)) :=
  d.give t₀ a₀ q (t₀.join (d.dual N H b₀) (d.dual N H c₀)
    (d.batch.part b₀) (d.batch.part c₀)
    ((d.batchAt t₀.new).part b₀) ((d.batchAt t₀.new).part c₀) (d.fact a₀ q))

theorem allAt (a₀ : TermAt E a A) (b₀ : TermAt E b (line I A))
    (h : Form E I j) (e : Spans E i C I j) (l : j ≤ i+1)
    (q : Coincide E M (Atom G a) (gather I (hi G I A b))) :
    Coincide E N (Atom (hi H A p.A f) a) (gather I (hi (hi H A p.A f) I A b)) :=
  d.give t₀ a₀ q (t₀.allAt (onArguments d.batch h b₀)
    (onArguments (d.batchAt t₀.new) h b₀) e l
      ((d.pull h.drop).dual _ _ (use (h.wk h.drop) (d.batch.size.wk h.drop)
        (b₀.pull h.drop) h.var))
      (d.fact a₀ q))

end FamilyMap

section
/-! The whole previous guard logic survives extension. A mark of
the previous syntax is interpreted by its actual split image. -/
variable [Mahlo.Canopy.Recipes] [Mahlo.Canopy.WithTrees] [WithComputation]

theorem reinstate
    (t₀ : Transfer E i (Next.carrier i B A) M N p H)
    (h : Logic E i B A s M G) (d : FamilyMap p A G f)
    (x₀ : TermAt E x (Tree i B A)) :
    Logic E i B A s N (hi H A p.A f) := by
  let g := d.batchAt t₀.new
  refine ⟨h.syntaxAt,t₀.tgt,fun r => g.item r,?_,?_,?_,?_⟩
  · intro Y L m w r u
    let a := h.syntaxAt.light
    let b := use d.batch.size p.size d.typed a
    refine t₀.rules.truth (.refl _) b ?_ r u
    intro Z J n v k z
    exact (d.similar (.refl _) a k z).mpr (h.light k z)
  · intro Y L m y w r y₀ u
    let q := h.syntaxAt.deny r y₀
    exact (d.pull r).denial (t₀.pull r) q y₀
      (fun k t => h.deny (r.comp k) (y₀.pull k) t) (.refl _) u
  · intro Y L m y z w r y₀ z₀ u
    let q := h.syntaxAt.meet r y₀ z₀
    refine ((d.pull r).join (t₀.pull r) q y₀ z₀ ?_ (.refl _) u).trans
      (paired (g.item r y₀) (g.item r z₀) u)
    intro Z J n v k t
    let e := r.comp k
    exact (h.meet e (y₀.pull k) (z₀.pull k) t).trans
      (paired (h.fixed e (y₀.pull k)) (h.fixed e (z₀.pull k)) t).symm

  · intro Y L m I t w r i₀ f₀ u
    let a := h.syntaxAt.content.wk r
    let q := h.syntaxAt.each r i₀ f₀
    let y := Next.rise a (h.syntaxAt.syntaxTy.wk r) (x₀.pull r) i₀
    exact (d.pull r).allAt (t₀.pull r) q f₀ (slotsAt a i₀) y (Nat.le_refl _)
      (fun k v => h.each (r.comp k) (i₀.pull k) (f₀.pull k) v) (.refl _) u

end

end

namespace Sheet
variable {P Q R : Sheet E M i}
variable [Deep i] (s₀ : Site E (i+1) M)

section
/-! One round of Boolean formation on a total alphabet. -/
def deniedRows (M : Room X) (G : Grid X) : Grid X :=
  fun r x => no M (Atom G (K x)) r

def negative (p : Sheet E M i) : Sheet E M i where
  A := p.A
  G := deniedRows M p.G
  batch := ⟨p.size,fun r a => (p.batch.item r a).flip (s₀.pull r)⟩
  seed := p.seed

def bothRows (i : Nat) (A : Obj X) (G : Grid X) : Grid X :=
  fun r x => Mahlo.Place.both (i+1)
    (Atom G (fstAt (i+1) (i+1) A A (K x)))
    (Atom G (sndAt (i+1) (i+1) A A (K x))) r

def binary (p : Sheet E M i) : Sheet E M i where
  A := Duo (i+1) (i+1) p.A p.A
  G := bothRows i p.A p.G
  batch := by
    refine ⟨(duo p.size p.size).level (Nat.max_self _),?_⟩
    intro Y L m y r z
    let u := p.size.wk r
    exact (s₀.pull r).meetAt (p.batch.item r (projectA u u z)) (p.batch.item r (projectB u u z))
  seed := ⟨_,putAt p.size p.size p.seed.property p.seed.property⟩

omit [Deep i] in
theorem printsNeg (a₀ : Fixed E M (i+1) α) (h : P.Prints α) :
    (negative s₀ P).Prints (no M α) := by
  obtain ⟨x,x₀,k⟩ := h
  exact ⟨x,x₀,coincideNeg s₀ (P.batch.part x₀) a₀ k⟩

theorem printsBoth (a₀ : Fixed E M (i+1) α) (b₀ : Fixed E M (i+1) β)
    (h : P.Prints α) (g : P.Prints β) :
    (binary s₀ P).Prints (Mahlo.Place.both (i+1) α β) := by
  obtain ⟨x,x₀,k⟩ := h
  obtain ⟨y,y₀,l⟩ := g
  let e := insertedA P.size P.size x₀ y₀
  let f := insertedB P.size P.size x₀ y₀
  refine ⟨_,putAt P.size P.size x₀ y₀,
    coincideBoth (P.batch.part e.first) (P.batch.part f.first) a₀ b₀ ?_ ?_⟩
  · intro Y L m w r t
    exact (atomEq (P.batch.pull r) (e.pull r) t).trans (k r t)
  · intro Y L m w r t
    exact (atomEq (P.batch.pull r) (f.pull r) t).trans (l r t)

end

section
/-! A small universal letter consists of a type in U i and an actual
map from that type to the preceding alphabet. -/
def tags (i : Nat) (A : Obj X) := abs (K (U i)) (K (U (i+1))) (line Prod.snd (A ∘ Prod.fst))
def couple (i : Nat) (A : Obj X) := sum (i+1) (i+1) (K (U i)) (tags i A)
def setOf (i : Nat) (A y : Obj X) := fun q => (couple i A q).fst (y q)
def acts (i : Nat) (A y : Obj X) := fun q => (couple i A q).snd (y q)

theorem byTag (a₀ : Form E A (i+1)) :
    Form (univ E i).bind (line Prod.snd (A ∘ Prod.fst)) (i+1) :=
  (funSpace (univ E i).var (a₀.wk (univ E i).drop)).level (Nat.max_eq_right (Nat.le_succ _))

theorem packed (a₀ : Form E A (i+1)) (d : Form E I i)
    (f₀ : TermAt E f (line I A)) :
    TermAt E (fun q => (couple i A q).pair (I q) (f q))
      (fun q => (couple i A q).ty) :=
  Annotated.Layered.Script.pack (univ E i) (chooseType (univ E i) (byTag a₀)) d
    (f₀.conv (letType (univ E i) (byTag a₀) d).rev)

theorem unpacked (a₀ : Form E A (i+1)) (h : TermAt E x (fun q => (couple i A q).ty)) :
    Form E (setOf i A x) i ∧ TermAt E (acts i A x) (line (setOf i A x) A) := by
  let u := univ E i
  let k := chooseType u (byTag a₀)
  let d := proj₁ u k h
  exact ⟨d,(proj₂ u k h).conv (letType u (byTag a₀) d)⟩

def miniRows (i : Nat) (A : Obj X) (G : Grid X) : Grid X := fun q x =>
  gather (setOf i A (K x)) (hi G (setOf i A (K x)) A (acts i A (K x))) q

def small (p : Sheet E M i) : Sheet E M i where
  A := fun q => (couple i p.A q).ty
  G := miniRows i p.A p.G
  batch := by
    refine ⟨(sumForm (univ E i) (chooseType (univ E i) (byTag p.size))).level (Nat.max_self _),?_⟩
    intro Y L m x r x₀
    obtain ⟨d,f₀⟩ := unpacked (p.size.wk r) x₀
    exact ((onArguments (p.batch.pull r) d f₀).valid (s₀.pull r)).levelAt (Nat.max_eq_right (Nat.le_succ _))
  seed := ⟨_,packed p.size (Script.one E i)
    (funLam (Script.one E i) p.size (p.seed.property.pull (Script.one E i).drop))⟩

end

section
omit [Deep i] in
theorem gatherAlong (h : Batch E M (i+1) (i+1) A G) {g : Obj X}
    (e : Same E I B j) (u : TermAt E f (line I A)) (z : EqAt E f g (line B A)) :
    Coincide E M (gather I (hi G I A f)) (gather B (hi G B A g)) := by
  let d := onArguments h e.first u
  let k := onArguments h e.second z.second
  intro Y L m w r w₀
  constructor
  · intro a₀
    apply (k.pull r).bring w₀
    intro Z J n x l x₀
    let t := r.comp l
    let p := arrowAlong (e.rev.pull t) (h.size.wk t).same (z.rev.pull t) x₀.same
    exact (atomEq (h.pull t) p (w₀.pull l)).mpr
      ((d.pull t).apply (w₀.pull l) (a₀.pull l) (x₀.conv (e.rev.pull t)))
  · intro a₀
    apply (d.pull r).bring w₀
    intro Z J n x l x₀
    let t := r.comp l
    let y := x₀.conv (e.pull t)
    let p := arrowAlong (e.rev.pull t) (h.size.wk t).same (z.rev.pull t) y.same
    exact (atomEq (h.pull t) p (w₀.pull l)).mp ((k.pull t).apply (w₀.pull l) (a₀.pull l) y)

theorem printsSmall (v : Batch E M i (i+1) I G)
    (h : (P.pull v.size.drop).Prints (Atom (G ∘ Prod.fst) Prod.snd)) :
    (small s₀ P).Prints (gather I G) := by
  obtain ⟨a,a₀,g⟩ := h
  let u := univ E i
  let d := v.size
  let l := letType u (byTag P.size) d
  let k := chooseType u (byTag P.size)
  let f₀ := funLam d P.size a₀
  let b := f₀.conv l.rev
  let t := packed P.size d f₀
  let z := (secondBeta u k d b).conv l
  refine ⟨_,t,?_⟩
  intro Y L m w r w₀
  exact (gatherAlong P.batch (firstBeta u k d b) (unpacked P.size t).2 z r w₀).trans
    (prepared P.batch v a₀ g r w₀)

end

section
/-! One further sort of universal letter is enough at the top:
its domain is the type of names, fixed before the room changes. -/
def wideRows (I A : Obj X) (G : Grid X) : Grid X := fun q f =>
  gather I (hi G I A (K f)) q

def large (d : Form E A (i+1)) (p : Sheet E M i) : Sheet E M i where
  A := line A p.A
  G := wideRows A p.A p.G
  batch := by
    refine ⟨(funSpace d p.size).level (Nat.max_self _),?_⟩
    intro Y L m f r f₀
    exact ((onArguments (p.batch.pull r) (d.wk r) f₀).valid (s₀.pull r)).levelAt (Nat.max_self _)
  seed := ⟨_,funLam d p.size (p.seed.property.pull d.drop)⟩

omit [Deep i] in
theorem printsLarge (v : Batch E M (i+1) (i+1) A G)
    (h : (P.pull v.size.drop).Prints (Atom (G ∘ Prod.fst) Prod.snd)) :
    (large s₀ v.size P).Prints (gather A G) := by
  obtain ⟨a,a₀,g⟩ := h
  exact ⟨_,funLam v.size P.size a₀,prepared P.batch v a₀ g⟩

structure NextRound (s₀ : Site E (i+1) M) (d : Form E A (i+1)) (p q : Sheet E M i) : Prop where
  keep : q.Contains p
  neg : q.Contains (negative s₀ p)
  pairs : q.Contains (binary s₀ p)
  low : q.Contains (small s₀ p)
  high : q.Contains (large s₀ d p)

variable {s₁ : Site E (i+1) M} {d : Form E A (i+1)}
theorem NextRound.pull (v : NextRound s₁ d P Q) (r : Arrow L E m) :
    NextRound (s₁.pull r) (d.wk r) (P.pull r) (Q.pull r) :=
  ⟨Contains.pull v.keep r,Contains.pull v.neg r,Contains.pull v.pairs r,Contains.pull v.low r,Contains.pull v.high r⟩

def extend [BottomRoom] (d : Form E A (i+1)) (p : Sheet E M i) :
    { q // NextRound s₀ d p q } := by
  let q := union s₀ (small s₀ p) (large s₀ d p)
  let r := union s₀ (binary s₀ p) q
  let t := union s₀ (negative s₀ p) r
  refine ⟨union s₀ p t,unionLeft s₀ p t,?_,?_,?_,?_⟩
  · exact Contains.through (unionRight s₀ p t) (unionLeft s₀ _ _)
  · exact Contains.through (unionRight s₀ p t) (Contains.through (unionRight s₀ _ r) (unionLeft s₀ _ _))
  · exact Contains.through (unionRight s₀ p t) (Contains.through (unionRight s₀ _ r)
      (Contains.through (unionRight s₀ _ q) (unionLeft s₀ _ _)))
  · exact Contains.through (unionRight s₀ p t) (Contains.through (unionRight s₀ _ r)
      (Contains.through (unionRight s₀ _ q) (unionRight s₀ _ _)))

end

end Sheet

section
variable {Z : Type} {K₀ : Base Z} {n : Z → Y}
  {H P Q : Grid X} {α' β' : Mahlo.Place.Row X}
variable [Deep i] {p : Sheet E M i}

section
/-! We ask for a single finite alphabet. The Lean sequence is only a
recipe for producing it at the required external syntactic depth. -/
structure Series (E : Base X) (i : Nat) [Deep i] (A : Obj X) (M : Room X) where
  src : Site E (i+1) M
  names : Form E A (i+1)
  row : Nat → Sheet E M i
  after : ∀ n, Sheet.NextRound src names (row n) (row (n+1))

variable {d k l : Nat}

namespace Series
variable (u : Series E i A M)
def pull (r : Arrow L E m) : Series L i (A ∘ m) (M.to m) :=
  ⟨u.src.pull r,u.names.wk r,fun t => (u.row t).pull r,fun t => (u.after t).pull r⟩

theorem mono (z : k ≤ l) : (u.row l).Contains (u.row k) := by
  induction z with
  | refl => exact Sheet.self _
  | step _ ih => exact Sheet.Contains.through (u.after _).keep ih

theorem beginAt [BottomRoom] (q : Sheet E M i) (s₀ : Site E (i+1) M)
    (a₀ : Form E A (i+1)) : ∃ u : Series E i A M, u.row 0 = q := by
  let line : Nat → Sheet E M i := Nat.rec q (fun _ t => (Sheet.extend s₀ a₀ t).val)
  exact ⟨⟨s₀,a₀,line,fun n => (Sheet.extend s₀ a₀ (line n)).property⟩,rfl⟩
end Series

structure Window (E : Base X) (i d : Nat) [Deep i] (A C : Obj X)
    (M N : Room X) (p : Sheet E M i) (H : Grid X) where
  chain : Series E i A M
  ticket : Transfer E i C M N p H
  paid : p.Contains (chain.row d)

variable (u₀ : Window E i d A C M N p H)
def Window.pull (r : Arrow L E m) :
    Window L i d (A ∘ m) (C ∘ m) (M.to m) (N.to m) (p.pull r) (H ∘ m) :=
  ⟨u₀.chain.pull r,u₀.ticket.pull r,Sheet.Contains.pull u₀.paid r⟩

structure Read (u₀ : Window E i d A C M N p H) (k : Nat)
    (α β : Mahlo.Place.Row X) : Prop where
  old : Fixed E M (i+1) α
  new : Fixed E N (i+1) β
  saved : (u₀.chain.row k).Prints α
  quoted : Dual p N H α β

variable {u₀}
namespace Read
theorem pull (h : Read u₀ k α β) (r : Arrow L E m) :
    Read (u₀.pull r) k (α ∘ m) (β ∘ m) :=
  ⟨h.old.pull r,h.new.pull r,h.saved.shift r,h.quoted.pull r⟩

theorem lift (h : Read u₀ k α β) (z : k ≤ l) :
    Read u₀ l α β :=
  ⟨h.old,h.new,h.saved.raise (u₀.chain.mono z),h.quoted⟩
end Read

end

section
variable {d k l : Nat} {U₀ : Window E i d A C M N p H}
namespace Read

theorem cite (h : (U₀.chain.row k).Prints α) (z : k ≤ d) : p.Prints α :=
  h.raise (Sheet.Contains.through U₀.paid (U₀.chain.mono z))

theorem negate (h : Read U₀ k α β) (z : k+1 ≤ d) :
    Read U₀ (k+1) (no M α) (no N β) := by
  have a := (Sheet.printsNeg U₀.chain.src h.old h.saved).raise (U₀.chain.after k).neg
  exact ⟨h.old.flip U₀.ticket.src,h.new.flip U₀.ticket.tgt,a,
    U₀.ticket.denial h.quoted h.old h.new (cite (U₀ := U₀) a z)⟩

theorem andAt (h : Read U₀ k α α') (g : Read U₀ k β β') (z : k+1 ≤ d) :
    Read U₀ (k+1) (Mahlo.Place.both (i+1) α β) (Mahlo.Place.both (i+1) α' β') := by
  have a := (Sheet.printsBoth U₀.chain.src h.old g.old h.saved g.saved).raise (U₀.chain.after k).pairs
  exact ⟨U₀.ticket.src.meetAt h.old g.old,U₀.ticket.tgt.meetAt h.new g.new,a,
    U₀.ticket.join h.quoted g.quoted h.old g.old h.new g.new (cite (U₀ := U₀) a z)⟩

theorem allSmall (a : Form E I i) (e : Spans E i C I i)
    (h : Read (U₀.pull a.drop) k (Atom (P ∘ Prod.fst) Prod.snd) (Atom (Q ∘ Prod.fst) Prod.snd))
    (z : k+1 ≤ d) : Read U₀ (k+1) (gather I P) (gather I Q) := by
  let b : Batch E M i (i+1) I P := ⟨a,fun r x => h.old.pull (insertOver r a x)⟩
  let c : Batch E N i (i+1) I Q := ⟨a,fun r x => h.new.pull (insertOver r a x)⟩
  have v := (Sheet.printsSmall U₀.chain.src b (P := U₀.chain.row k) h.saved).raise
    (U₀.chain.after k).low
  exact ⟨(b.valid U₀.ticket.src).levelAt (Nat.max_eq_right (Nat.le_succ _)),
    (c.valid U₀.ticket.tgt).levelAt (Nat.max_eq_right (Nat.le_succ _)),v,
    U₀.ticket.allAt b c e (Nat.le_succ _) h.quoted (cite (U₀ := U₀) v z)⟩

theorem allNames (e : Spans E i C A (i+1))
    (h : Read (U₀.pull U₀.chain.names.drop) k
      (Atom (P ∘ Prod.fst) Prod.snd) (Atom (Q ∘ Prod.fst) Prod.snd))
    (z : k+1 ≤ d) : Read U₀ (k+1) (gather A P) (gather A Q) := by
  let a := U₀.chain.names
  let b : Batch E M (i+1) (i+1) A P := ⟨a,fun r x => h.old.pull (insertOver r a x)⟩
  let c : Batch E N (i+1) (i+1) A Q := ⟨a,fun r x => h.new.pull (insertOver r a x)⟩
  have v := (Sheet.printsLarge U₀.chain.src b (P := U₀.chain.row k) h.saved).raise
    (U₀.chain.after k).high
  exact ⟨(b.valid U₀.ticket.src).levelAt (Nat.max_self _),
    (c.valid U₀.ticket.tgt).levelAt (Nat.max_self _),v,
    U₀.ticket.allAt b c e (Nat.le_refl _) h.quoted (cite (U₀ := U₀) v z)⟩

end Read

end

end

end Annotated.Layered.StableTest.Width.SameLevel.Citation

module

public import IIR.TreeComparison.Relation

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 4400
set_option maxHeartbeats 680000
namespace Annotated.Layered.Unified.Width.SameLevel
open Annotated.Layered.Mahlo (line see Able)
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate bothPaths)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Write hiding U
open Annotated.Layered.Script
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {U₀ : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {C : Widths X} {T x y z I J a b f g w v t : Obj X}
  {M : Room X} {D G H : Grid X} {s : Ops X}

/-! Compositional reading at every later context. -/
section

variable {P Q : Mahlo.Place.Row X} {A B : Obj X}

structure Express (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X)
    (x : Obj X) (P : Mahlo.Place.Row X) : Prop where
  code : TermAt E x T
  stable : Fixed E M i P
  reads : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (M.to m) v → (Has L (Mahlo.Place.right (D ∘ m) (x ∘ m)) v ↔ Has L (P ∘ m) v)

namespace Express
variable (p : Express E i T M D x P)
include p
theorem pull (r : Arrow L E m) :
    Express L i (T ∘ m) (M.to m) (D ∘ m) (x ∘ m) (P ∘ m) :=
  ⟨p.code.pull r,p.stable.pull r,fun u => p.reads (r.comp u)⟩

theorem here (w₀ : Here E M w) : Has E (Mahlo.Place.right D x) w ↔ Has E P w :=
  p.reads (.refl _) w₀

variable (h : Logic E i C T s M D)
include h
omit p in
theorem atom (x₀ : TermAt E x T) : Express E i T M D x (Mahlo.Place.right D x) :=
  ⟨x₀,h.fixed (.refl _) x₀,fun _ _ => Iff.rfl⟩

theorem change (e : EqAt E y x T) : Express E i T M D y P :=
  ⟨e.first,p.stable,fun r w₀ => (guardEq (h.pull r) (e.pull r) w₀).trans (p.reads r w₀)⟩

theorem dual : Express E i T M D (s.deny x) (Mahlo.Place.no M P) := by
  refine ⟨h.syntaxAt.deny (.refl _) p.code,p.stable.flip h.site,?_⟩
  intro Y L m v r v₀
  let u := p.pull r
  exact (h.deny r u.code v₀).trans
    ((h.site.pull r).exchange (h.fixed r u.code).typed u.stable.typed v₀ fun e z => u.reads e z)

variable [Layered.Fits i]
theorem meet (q : Express E i T M D y Q) :
    Express E i T M D (s.meet x y) (both i P Q) := by
  refine ⟨h.syntaxAt.meet (.refl _) p.code q.code,h.site.meetAt p.stable q.stable,?_⟩
  intro Y L m v r v₀
  let u := p.pull r
  let t := q.pull r
  exact (h.meet r u.code t.code v₀).trans
    ((and_congr (u.here v₀) (t.here v₀)).trans (paired u.stable t.stable v₀).symm)

theorem implies (q : Express E i T M D y Q) :
    Express E i T M D (entails s x y) (arrowTo i M P Q) :=
  (p.meet h (q.dual h)).dual h
end Express

end

/-! Quantification over one supplied width, without enumerating all widths. -/
section

variable {U V : Strip X} {R : Pairing X}

variable {P Q : Mahlo.Place.Row X} {A B : Obj X}

structure Rows (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X)
    (A : Obj X) (U : Strip X) (G : Grid X) : Prop where
  size : Form E A i
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) →
    Express L i (T ∘ m) (M.to m) (D ∘ m) (get (U ∘ m) a) (Mahlo.Place.right (G ∘ m) a)

namespace Rows
variable (p : Rows E i T M D A U G)
include p
theorem pull (u : Arrow L E m) :
    Rows L i (T ∘ m) (M.to m) (D ∘ m) (A ∘ m) (U ∘ m) (G ∘ m) :=
  ⟨p.size.wk u,fun l => p.item (u.comp l)⟩

theorem typed : Typed E A T U := fun u a₀ => (p.item u a₀).code

theorem batch : Batch E M i i A G := ⟨p.size,fun u a₀ => (p.item u a₀).stable⟩

variable (h : Logic E i C T s M D)
include h

theorem denied : Rows E i T M D A (forbid s U) (Mahlo.Place.denied M G) :=
  ⟨p.size,fun u a₀ => (p.item u a₀).dual (h.pull u)⟩

variable [Layered.Fits i]
theorem joint (q : Rows E i T M D A V H) :
    Rows E i T M D A (meeting s U V) (guardPair i G H) :=
  ⟨p.size,fun u a₀ => (p.item u a₀).meet (h.pull u) (q.item u a₀)⟩

omit [Layered.Fits i] in
theorem packed (r : Arrow L E m) {a v : Obj Y}
    (a₀ : TermAt L a (A ∘ m)) (v₀ : Here L (M.to m) v) :
    Has L (Mahlo.Place.right (hi D A T (pack A T U) ∘ m) a) v ↔
    Has L (Mahlo.Place.right (G ∘ m) a) v := by
  let q := p.pull r
  let b := Typed.computes q.typed q.size (h.syntaxAt.syntaxTy.wk r) a₀
  exact ((p.item r a₀).change (h.pull r) b).here v₀

omit [Layered.Fits i] in
theorem allAt (w₀ : Here E M w) :
    Has E (gather A (hi D A T (pack A T U))) w ↔ Has E (gather A G) w := by
  let t := h.syntaxAt.syntaxTy
  let f := Typed.packAt p.typed p.size t
  have b : Batch E M i i A (hi D A T (pack A T U)) :=
    ⟨p.size,fun r a₀ => h.fixed r (use (p.size.wk r) (t.wk r) (f.pull r) a₀)⟩
  constructor
  · intro z
    exact p.batch.bring w₀ fun r a₀ => (p.packed h r a₀ (w₀.pull r)).mp
      ((b.pull r).apply (w₀.pull r) (z.pull r) a₀)
  · intro z
    exact b.bring w₀ fun r a₀ => (p.packed h r a₀ (w₀.pull r)).mpr
      ((p.batch.pull r).apply (w₀.pull r) (z.pull r) a₀)
end Rows

variable [Layered.Fits i] (h : Logic E i C T s M D)
include h

omit [Layered.Fits i] in
theorem allRead (k : TermAt E I (Marks i C)) (p : Rows E i T M D (Slots i C I) U G) :
    Express E i T M D (universal i C T s I U) (gather (Slots i C I) G) := by
  refine ⟨universalAt h.syntaxAt k p.typed,
    (p.batch.valid h.site).levelAt (Nat.max_self _),?_⟩
  intro Y L m v r v₀
  let f := Typed.packAt p.typed p.size h.syntaxAt.syntaxTy
  exact (h.each r (k.pull r) (f.pull r) v₀).trans ((p.pull r).allAt (h.pull r) v₀)

theorem someRead (k : TermAt E I (Marks i C))
    (p : Rows E i T M D (Slots i C I) U G) (q : Rows E i T M D (Slots i C I) V H) :
    Express E i T M D (selected i C T s I U V)
      (someAt M (Slots i C I) (guardPair i G H)) :=
  (allRead h k ((p.joint h q).denied h)).dual h

end

/-! Each witness remains relative to a single later world. Both projections
of the result use exactly the same table entries. -/
section

variable {U V : Strip X} {R : Pairing X}

variable {P Q : Mahlo.Place.Row X} {A B : Obj X}
variable {R₀ : Mahlo.Place.Matrix X}

structure Entries (E : Base X) (i : Nat) (T : Obj X) (M : Room X) (D : Grid X)
    (A B : Obj X) (R : Pairing X) (R₀ : Mahlo.Place.Matrix X) : Prop where
  entry : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
    TermAt L a (A ∘ m) → TermAt L b (B ∘ m) →
    Express L i (T ∘ m) (M.to m) (D ∘ m) (get (atLeft (R ∘ m) a) b)
      (Mahlo.Place.right (slice (R₀ ∘ m) a) b)

namespace Entries
variable (p : Entries E i T M D A B R R₀)
include p

theorem pull (u : Arrow L E m) :
    Entries L i (T ∘ m) (M.to m) (D ∘ m) (A ∘ m) (B ∘ m) (R ∘ m) (R₀ ∘ m) :=
  ⟨fun k => p.entry (u.comp k)⟩

theorem turn :
    Entries E i T M D B A (flipPair R) (Mahlo.Place.turn R₀) :=
  ⟨fun u b₀ a₀ => p.entry u a₀ b₀⟩

theorem row (k : Form E B i) (a₀ : TermAt E a A) :
    Rows E i T M D B (atLeft R a) (slice R₀ a) :=
  ⟨k,fun u => p.entry u (a₀.pull u)⟩
end Entries

variable [Layered.Fits i] (h : Logic E i C T s M D)
include h

variable (l : TermAt E I (Marks i C)) (r : TermAt E J (Marks i C))
  (p : Rows E i T M D (Slots i C I) U G) (q : Rows E i T M D (Slots i C J) V H)
  (u : Entries E i T M D (Slots i C I) (Slots i C J) R R₀)
include l r p q u

omit l in
theorem needsRead :
    Rows E i T M D (Slots i C I) (needs i C T s J U V R)
      (requireMatch i M (Slots i C J) G H R₀) := by
  refine ⟨p.size,?_⟩
  intro Y L m a v a₀
  let z := h.pull v
  let t := q.pull v
  exact (p.item v a₀).implies z (someRead z (r.pull v) t ((u.pull v).row t.size a₀))

theorem matchingRead : Express E i T M D (matching i C T s I J U V R)
    (coversEach i M (Slots i C I) (Slots i C J) G H R₀) :=
  allRead h l (needsRead h r p q u)

theorem agreeingRead : Express E i T M D (agreeing i C T s I J U V R)
    (compareAt i M (Slots i C I) (Slots i C J) G H R₀) :=
  (matchingRead h l r p q u).meet h (matchingRead h r l q p u.turn)

end

/-! Extensional comparison and membership of open names. -/
section

variable [Kit] [Supported i]
variable [Layered.Fits i] (h : Logic E i C T s M D)
include h
variable (p : TermAt E x (Tree i C T)) (q : TermAt E y (Tree i C T))
include p

theorem lightsAt :
    Rows E i T M D (items i C T x) (signs i C T x) (lights i C T D x) :=
  ⟨itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy p,
    fun r a₀ => Express.atom (h.pull r) (signsAt h.syntaxAt p r a₀)⟩

include q

theorem cellsAt : Entries E i T M D (items i C T x) (items i C T y)
    (cross i C T (dom i C T x) (childAnswers i C T s x) y) (pairs i C T s D x y) := by
  constructor
  intro Y L m a b r a₀ b₀
  let t := h.pull r
  let e := crossEq t.syntaxAt (p.pull r) (q.pull r) a₀ b₀
  exact (Express.atom t e.second).change t e

theorem table : Table E M i i (items i C T x) (items i C T y)
    (lights i C T D x) (lights i C T D y) (pairs i C T s D x y) :=
  ⟨h.site,Nat.le_refl _,(lightsAt h p).batch,(lightsAt h q).batch,
    fun r a₀ b₀ => ((cellsAt h p q).entry r a₀ b₀).stable⟩

theorem matchesAt (w₀ : Here E M w) :
    Has E (similar i C T s D x y) w ↔
    Has E (compareAt i M (items i C T x) (items i C T y)
      (lights i C T D x) (lights i C T D y) (pairs i C T s D x y)) w :=
  let c := h.syntaxAt.content
  let t := h.syntaxAt.syntaxTy
  (readOpen h p q w₀).trans
    ((agreeingRead h (domAt c t p) (domAt c t q)
      (lightsAt h p) (lightsAt h q) (cellsAt h p q)).here w₀)

theorem neighborsAt :
    Rows E i T M D (items i C T y) (related i C T s x y) (neighbors i C T s D x y) :=
  ⟨itemsAt h.syntaxAt.content h.syntaxAt.syntaxTy q,
    fun r a₀ => Express.atom (h.pull r) (relatedAt h.syntaxAt p q r a₀)⟩

theorem contains (w₀ : Here E M w) :
    Has E (belongs i C T s D x y) w ↔ Has E (someAt M (items i C T y)
      (guardPair i (lights i C T D y) (neighbors i C T s D x y))) w :=
  let l := domAt h.syntaxAt.content h.syntaxAt.syntaxTy q
  (someRead h l (lightsAt h q) (neighborsAt h p q)).here w₀

theorem similarAt : Fixed E M i (similar i C T s D x y) :=
  h.fixed (.refl _) (equalAt h.syntaxAt p q)

theorem belongsAt : Fixed E M i (belongs i C T s D x y) :=
  h.fixed (.refl _) (memberAt h.syntaxAt p q)

end

end Annotated.Layered.Unified.Width.SameLevel

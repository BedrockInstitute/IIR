module

public import IIR.ReflectionData.Extension

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {R₀ : Review X}

section
/-! Transfer the actual projection in one direction, and use the refund only in the reverse direction. -/
theorem presentOfScreen [Layered.Fits i] (u : Display E i d T b₀ l₀)
    (h : Form E W i) (k : TermAt E D (line W T))
    (v : screening i a b₀ T D W B V A R₀ E id) :
    Present E i a T b₀ W B D V A R₀ := by
  intro Y L m x f r x₀ x₁ l
  obtain ⟨w,w₀,e⟩ := x₁
  let y₀ := use (h.wk r) (u.form.wk r) (k.pull r) w₀
  let c := Display.shuttle u r x₀ y₀ e.rev l
  let j := Copy.relink c.promote c.points l
  obtain ⟨t,t₀,u',v',z,q,q₀,b⟩ := v r w₀ j
  let g := use (h.wk r) (u.form.wk r) (k.pull r) t₀
  refine ⟨_,u',v',q,g,⟨_,t₀,g.same⟩,c.incoming z,q₀,_,j.obeys.compose z.link.obeys,?_,b⟩
  intro Z K n w k₀ x'
  let t := c.same k₀ (z.link.obeys.view.maps k₀ x')
  let h := (arrowAlong (z.link.obeys.dst.site.points.wk k₀).same (c.points.rev.pull k₀)
    (z.out.same.pull k₀) x'.same).conv (c.points.rev.pull k₀)
  exact t.rev.thenEq (arrowEq (l.obeys.dst.site.points.wk k₀)
    (l.obeys.src.site.points.wk k₀) (l.term.same.pull k₀) h.first h)

theorem realiseAction [Deep i] (r : Refund E i a A R₀) (s : Form E A (i+1))
    (b : Ground E i e) (h : Link E i a d f)
    (p : Act E i a d e A R₀ f g u v q) :
    R₀ E id e (raw (via d e u) (via a d f)) q := by
  let w := h.obeys.compose p.enlarge.link.obeys
  refine r.realise s b w p.menu ?_
  intro Y L m j
  let v := w.pull j
  obtain ⟨φ,z,t,g⟩ := p.answer j (b.pull j) (Projection.unit (b.toInOrder.pull j))
  refine ⟨_,z,eqPass v.src.site z.view.maps v.view.maps ?_,g⟩
  intro Z K n y l y₀
  exact (t l y₀).thenEq (p.aligned (j.comp l) y₀)

theorem screenOfPending [Deep i] (u : Display E i d T b₀ l₀)
    (h : Form E W i) (k : TermAt E D (line W T))
    (s : Form E A (i+1)) (q₀ : Refund E i a A R₀)
    (v : Pending E i a T b₀ W B D V A R₀) :
    screening i a b₀ T D W B V A R₀ E id := by
  intro Y L m x f r x₀ l
  let b := use (h.wk r) (u.form.wk r) (k.pull r) x₀
  obtain ⟨y,_,t,z,q,y₀,⟨w,w₀,e⟩,p,j,g⟩ := v r b ⟨_,x₀,b.same⟩ l
  let a₀ := use (h.wk r) (u.form.wk r) (k.pull r) w₀
  let c := Display.shuttle u r y₀ a₀ e.rev p
  let p₀ := j.copy c l
  refine ⟨_,w₀,t,z,p₀.enlarge,q,g,?_⟩
  have q₁ : Refund L i (a.to m) (A ∘ m) (after R₀ m) :=
    fun t => q₀ (r.comp t)
  exact realiseAction q₁ (s.wk r) (u.atSite r a₀) l p₀

end

section
/-! The field test suffices for the pending request at every reindexing. -/
def answered (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term))
    (D W B V A : Obj X) (R₀ : Review X) : Question X :=
  fun L m => Pending L i (a.to m) (T ∘ m) (b.to (changed m))
    (W ∘ m) (B ∘ m) (D ∘ m) (V ∘ m) (A ∘ m) (after R₀ m)

theorem byScreening [Deep i] (u : Display E i d T b₀ l₀)
    (h : Form E W i) (k : TermAt E D (line W T))
    (s : Form E A (i+1)) (q : Refund E i a A R₀)
    (p : Say E i (screening i a b₀ T D W B V A R₀))
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Present L i (a.to m) (T ∘ m) (b₀.to (changed m))
       (W ∘ m) (B ∘ m) (D ∘ m) (V ∘ m) (A ∘ m) (after R₀ m) →
      answered i a T b₀ D W B V A R₀ L m) :
    Say E i (answered i a T b₀ D W B V A R₀) := by
  refine p.congr ?_
  intro Y L m r
  have q' : Refund L i (a.to m) (A ∘ m) (after R₀ m) :=
    fun t => q (r.comp t)
  constructor
  · intro y
    refine v r ?_
    intro Z K n x f l x₀ x₁ b
    exact presentOfScreen (u.pull r) (h.wk r) (k.pull r) (R₀:=after R₀ m)
      y l x₀ x₁ b
  · intro y Z K n x f l x₀ b
    exact screenOfPending (u.pull r) (h.wk r) (k.pull r) (s.wk r) q'
      y l x₀ b

end

end LocalFields
end AddressClosure
end Place

end

section
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}

section
/-! Use an actual logbook to obtain the small test for the full pending request. -/
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

theorem Logbook.answerAt [Deep i] {J₀ : Obj X} (c : Logbook E i M a π T b₀ l₀ W B J₀ C D R)
    (v : Projection E i a d σ) (k : Cabinet E i W B V A)
    (t : TermAt E f (question i M A)) (p : Scoped E i M W V C A f)
    (u : Fits E d.room i H) (w : Travels E d.room H) :
    Say E i (answered i d T b₀ D W B V A (submit i M (raw σ π) H A f)) := by
  let j := c.original.compose v.view
  have q : Refund E i d A (submit i M (raw σ π) H A f) :=
    (Registering.basis j k.data t).refund u w
  have s := smallScreening k c.display c.ages j v.dst t u
  refine byScreening c.display c.names.base.small c.ages k.data q s ?_
  intro Y L m r z Z K n x g h x₀ x₁ a₀
  let b := c.pull r
  exact normalize b.alerts b.blocks b.original (v.pull r) (k.data.wk r)
    (t.pull r) (p.pull r) (u.pull r) (w.pull r) z h x₀ x₁ a₀

end LocalFields

end

section
/-! A single small endomap chooses the guard at each candidate. -/
variable {W D V T : Obj X} {b : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
open Place.Registry (pad up forget)

def deck (i : Nat) (W : Obj X) := pad i (i+1) W
def printCard (i : Nat) (W : Obj X) := funOf W (deck i W) (up i (i+1) (next W) Prod.snd)
def issue (i : Nat) (M : Room X) (W C f : Obj X) :=
  spread i (i+1) W (localNames i M) (ObjectTrees.chain W W (localNames i M) C f)

namespace Basis
variable (s : Basis E i W B)
include s

omit [Recipes] [WithTrees] in
theorem menuType [Deep i] : Cabinet E i W B (printCard i W) (deck i W) := by
  let t := s.small
  let v := (timesForm t (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  exact ⟨s,v,funLam t v (Place.Registry.plus (j:=i+1) (t.wk t.drop) t.var)⟩

omit [Recipes] [WithTrees] in
theorem printBeta [Deep i] (u : TermAt E x W) :
    EqAt E (call W (deck i W) (printCard i W) x) (up i (i+1) W x) (deck i W) :=
  Script.beta s.small (s.menuType.data.wk s.small.drop)
    (Place.Registry.plus (j:=i+1) (s.small.wk s.small.drop) s.small.var) u

end Basis

namespace Branches
variable (c : Branches E i W B A C (localNames i M))
include c

omit [WithTrees] in
theorem issueAt [Deep i] (r : TermAt E f (line W W)) :
    TermAt E (issue i M W C f) (question i M (deck i W)) :=
  let h := c.base.small
  spreadAt h c.form (VTree.compose h h c.form c.expr r)

omit [WithTrees] in
theorem issueBeta [Deep i] (r : TermAt E f (line W W)) (x₀ : TermAt E x (deck i W)) :
    EqAt E (call (deck i W) (localNames i M) (issue i M W C f) x)
      (call W (localNames i M) C (call W W f (forget i (i+1) W x))) (localNames i M) := by
  let k := c.base.small
  let y := project k (one E (i+1)) x₀
  let v := VTree.compose k k c.form c.expr r
  exact (spreadBeta k c.form v x₀).thenEq (composeBeta k k c.form c.expr r y)

omit [WithTrees] in
theorem isScoped [Deep i] (r : TermAt E f (line W W)) :
    Scoped E i M W (printCard i W) C (deck i W) (issue i M W C f) := by
  intro Y L m x u x₀ _
  let v := c.pull u
  let h := v.base.small
  let y := project h (one L (i+1)) x₀
  exact ⟨_,use h h (r.pull u) y, (v.issueBeta (r.pull u) x₀).rev⟩

end Branches

end LocalFields

end

section
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

section
/-! The terminal request has a small test in the current field. -/
def claim (i : Nat) (M : Room X) (π H : Place.Row X) (W C f : Obj X) : Review X :=
  submit i M π H (deck i W) (issue i M W C f)

def last (i : Nat) (M : Room X) (a : Field X) (π H : Place.Row X)
    (T : Obj X) (b : Field (X × Term)) (W B C D f : Obj X) : Question X :=
  answered i a T b D W B (printCard i W) (deck i W) (claim i M π H W C f)

theorem Logbook.terminal [Deep i] (c : Logbook E i M a π T b₀ l₀ W B A C D R)
    (p : Projection E i a d σ) (z : TermAt E f (line W W))
    (h : Fits E d.room i H) (w : Travels E d.room H) :
    Say E i (last i M d (raw σ π) H T b₀ W B C D f) :=
  c.answerAt p c.names.base.menuType (c.names.toBranches.issueAt z)
    (c.names.toBranches.isScoped z) h w

theorem Logbook.fromHere [Deep i] (c : Logbook E i M a π T b₀ l₀ W B A C D R)
    (p : Projection E i a d σ) (z : TermAt E f (line W W))
    (h : Fits E d.room i H) (w : Travels E d.room H)
    (v : Present E i d T b₀ W B D (printCard i W) (deck i W)
      (claim i M (raw σ π) H W C f)) :
    last i M d (raw σ π) H T b₀ W B C D f E id := by
  intro Y L m x g r x₀ x₁ s
  exact normalize c.alerts c.blocks c.original p c.names.base.menuType.data
    (c.names.toBranches.issueAt z) (c.names.toBranches.isScoped z)
    h w v r x₀ x₁ s

end

section
/-! Decode a singleton refusal by the typed beta laws. -/
open Place.Registry (up forget)

def onlyOne (i : Nat) (W x : Obj X) :=
  Menu.unary i (deck i W) (call W (deck i W) (printCard i W) x)

variable (s : Branches E i W B A C (localNames i M)) (t₀ : TermAt E f (line W W))
  (x₀ : TermAt E x W)
include s t₀ x₀

theorem oneHit [Deep i] (k : View E i i M N π) (w₀ : Here E N w)
    (h : Has E (reject i M N π (deck i W) (issue i M W C f) (onlyOne i W x)) w) :
    Has E (Place.no N (meaning i M N π (call W (localNames i M) C (call W W f x)))) w := by
  let d := s.base.menuType
  let y := use s.base.small d.data d.decode x₀
  let y₀ := singleAt d.data y
  let a := singleHit d.data y
  let r := Registering.take k d.data (s.issueAt t₀) y₀ w₀ h a.1
  let u := itemAt d.data y₀ a.1
  let c := arrowEq d.data s.form (s.issueAt t₀).same u (a.2.thenEq (s.base.printBeta x₀))
  let z := Place.Registry.plus (j:=i+1) s.base.small x₀
  let j := s.issueBeta t₀ z
  let p := project s.base.small (one E (i+1)) z
  let e := arrowEq s.base.small s.base.small t₀.same p
    (Place.Registry.retract (j:=i+1) s.base.small x₀)
  let b := arrowEq s.base.small s.form s.expr.same (use s.base.small s.base.small t₀ p) e
  exact (Registering.change k (use d.data s.form (s.issueAt t₀) u)
    (use s.base.small s.form s.expr (use s.base.small s.base.small t₀ x₀))
      ((c.thenEq j).thenEq b) w₀).mp r

end

end LocalFields

end

end AddressClosure
end Place

end

section
/-! Register the small costs of the origin and all displayed fields. -/
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def Costs (E : Base X) (i : Nat) (a : Field X) (W B : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j v : Obj Y},
    Arrow L E m → TermAt L j (a.cases.ix ∘ m) → Here L (a.room.to m) v →
      Internal L i (W ∘ m) (B ∘ m) (cell (a.cases.hits ∘ m) j v)

def Roadmap (E : Base X) (i : Nat) (T : Obj X) (d : Field (X × Term)) (W B D : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
      Internal L i (W ∘ m) (B ∘ m) (component d m x).room.pt ∧
      ∀ {u v}, Here L (component d m x).room u → Here L (component d m x).room v →
        Internal L i (W ∘ m) (B ∘ m) (cell (component d m x).room.rel u v)

omit [WithComputation] in
theorem Costs.pull (p : Costs E i a W B) (r : Arrow L E m) :
    Costs L i (a.to m) (W ∘ m) (B ∘ m) :=
  fun t => p (r.comp t)
omit [WithComputation] in
theorem Roadmap.pull (p : Roadmap E i T b₀ W B D) (r : Arrow L E m) :
    Roadmap L i (T ∘ m) (b₀.to (changed m)) (W ∘ m) (B ∘ m) (D ∘ m) :=
  fun t => p (r.comp t)

theorem Code.costs [Deep i] (q : Port E i O (hold (U i)) B u) (h : InOrder E i a) :
    Code E i O (fun L m W y =>
      Costs L i (a.to m) W (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)) := by
  let k := h.quoted.bearing
  let v := h.site.points.wk k.drop
  let r := k.drop.comp v.drop
  let z := h.quoted.prices r (k.var.pull v.drop) v.var
  let b := Code.input q.big k (Code.input (q.big.wk k.drop) v (Code.birth (q.pull r) z))
  refine b.deduce ?_
  intro Y L m W y _ _ e Z K n j v h j₀ v₀
  exact e h j₀ v₀

theorem Code.roads [Deep i] (q : Port E i O (hold (U i)) B u) (p : Port E i O T D v)
    (h : Display E i a T b₀ l₀) :
    Code E i O (fun L m W y =>
      Roadmap L i (T ∘ m) (b₀.to (changed m)) W (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)) := by
  let k := h.form
  let v := h.read.site.points
  let w := v.wk v.drop
  let r := v.drop.comp w.drop
  let z := h.read.site.passage r (v.var.pull w.drop) w.var
  let a₀ := q.big.wk k.drop
  let j := q.pull k.drop
  let b := Code.input a₀ v (Code.input (a₀.wk v.drop) w (Code.birth (j.pull r) z))
  let c := Code.prev p (Code.both a₀ (Code.birth j v) b)
  refine c.deduce ?_
  intro Y L m W y _ _ e Z K n x h x₀ a₁
  obtain ⟨u,j⟩ := e h x₀ a₁
  exact ⟨u,fun w v => j w v⟩

end LocalFields
end AddressClosure
end Place

end

section
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

section
/-! Read a name in each registered field with the projection actually supplied. -/
def Readable (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (T : Obj X) (b : Field (X × Term)) (W B C D : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u t f v : Obj Y},
    Arrow L E m → TermAt L u (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) u →
    TermAt L t (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) t →
    Link L i (a.to m) (component b m t) f → Here L (component b m t).room v →
      Internal L i (W ∘ m) (B ∘ m)
        (atW (meaning i (M.to m) (component b m t).room (raw (via (a.to m) (component b m t) f) (π ∘ m)) u) v)

omit [WithTrees] [WithComputation] in
theorem Readable.pull (z : Readable E i M a π T b₀ W B C D) (r : Arrow L E m) :
    Readable L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (B ∘ m) (C ∘ m) (D ∘ m) := fun h => z (r.comp h)

theorem Code.readHere [Deep i] (h : Port E i O (hold (U i)) B w)
    (s : Ground E i d) (t : InOrder E i a) (u : View E i i M a.room π)
    (z : TermAt E x (localNames i M)) :
    Code E i O (fun L m W y =>
      ∀ {f v}, Link L i (a.to m) (d.to m) f → Here L (d.room.to m) v →
      Internal L i W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
        (atW (meaning i (M.to m) (d.room.to m) (raw (AddressClosure.via (a.to m) (d.to m) f) (π ∘ m)) (x ∘ m)) v)) := by
  let P : Request X := fun L m f W y =>
    ∀ {v}, Here L (d.room.to m) v →
      Internal L i W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
        (atW (meaning i (M.to m) (d.room.to m) (raw (AddressClosure.via (a.to m) (d.to m) f) (π ∘ m)) (x ∘ m)) v)
  suffices v : Code E i O (fun L m W y => ∀ {f}, Link L i (a.to m) (d.to m) f → P L m f W y) from by
    refine v.deduce ?_
    intro Y L m W y _ _ e f t j k
    exact e (.refl _) j k
  apply Code.via (P:=P) h.big t s
  intro Y L m f r k
  let j := (s.pull r).site.points
  let view := (u.pull r).compose k.obeys.view
  let g := (fixed (Guard.along (view.pull j.drop)) (z.pull (r.comp j.drop))).typed.use j.var
  exact Code.input (h.big.wk r) j (Code.birth (h.pull (r.comp j.drop)) g)

end

section
/-! Combine dynamic readings with all costs and paths. -/
theorem Slots.allRead [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W y =>
      Readable L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y) (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)) := by
  obtain ⟨_,q⟩ := p.branch
  obtain ⟨_,j⟩ := p.entry
  obtain ⟨_,v⟩ := p.whenAt
  let s := j.target
  let d := v.target.wk s.drop
  let r := s.drop.comp d.drop
  let c := Code.readHere (q.pull r) (h.atSite r d.var) (t.pull r) (u.pull r) (s.var.pull d.drop)
  refine (Code.prev j (Code.prev (v.pull s.drop) c)).deduce ?_
  intro Y L m W y _ _ e Z K n u t f z a₀ u₀ u₁ t₀ t₁ f₀ z₀
  exact e a₀ u₀ u₁ t₀ t₁ f₀ z₀

structure Charges (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (T : Obj X) (b : Field (X × Term)) (W B C D : Obj X) : Prop where
  costs : Costs E i a W B
  roads : Roadmap E i T b W B D
  reads : Readable E i M a π T b W B C D

omit [WithTrees] [WithComputation] in
theorem Charges.pull (c : Charges E i M a π T b₀ W B C D) (r : Arrow L E m) :
    Charges L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (B ∘ m) (C ∘ m) (D ∘ m) :=
  ⟨Costs.pull c.costs r,Roadmap.pull c.roads r,Readable.pull c.reads r⟩

theorem Slots.charges [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W y =>
      Charges L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
        W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y) (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)) := by
  obtain ⟨_,q⟩ := p.branch
  obtain ⟨_,v⟩ := p.whenAt
  let k := Code.both p.output (Code.costs q t) (Code.roads q v h)
  refine (Code.both p.output k (p.allRead h t u)).deduce ?_
  intro Y L m W y _ _ e
  obtain ⟨⟨a,b⟩,c⟩ := e (.refl _)
  exact ⟨a,b,c⟩

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

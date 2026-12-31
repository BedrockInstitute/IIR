module

public import IIR.Successor.Correspondence
public import IIR.Successor.Inclusions

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

section
variable {r t₁ : Pattern X} {e : Obj X} [Annotated.Layered.Fits j]

/-! Use the induction hypothesis only on children of the old name on the left. The
second argument is arbitrary. -/
namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

theorem localStep (x₀ : TermAt E x r.A) (y₀ : TermAt E y r.A) (w₀ : Here E M w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b v : Obj Y}, Arrow L E m →
      TermAt L a (r.size x ∘ m) → TermAt L b (r.A ∘ m) → Here L (M.to m) v →
      (Has L ((r.to m).cell (fill (rebase (r.kids x) m) a) b) v ↔
       Has L ((t₁.to m).cell (fill (rebase (shoots r t₁ e x) m) a)
         (planted (r.to m) (t₁.to m) (e ∘ m) b)) v)) :
    Has E (r.cell x y) w ↔ Has E (t₁.cell (planted r t₁ e x) (planted r t₁ e y)) w := by
  let id₀ : Arrow E E id := .refl _
  obtain ⟨u,u₀,b,t⟩ := p.showAt id₀ x₀
  obtain ⟨v,v₀,c,z⟩ := p.showAt id₀ y₀
  let i₀ := p.src.panel id₀ x₀ y₀
  let i₁ := p.dst.panel id₀ u₀ v₀
  have q : Paired E M (r.size x) (r.size y) (t₁.size u) (t₁.size v) t₁.A
      (shoots r t₁ e x) (t₁.kids u) (shoots r t₁ e y) (t₁.kids v)
      (r.matrix x y) (t₁.matrix u v) := by
    intro Y L m d a f a' f' m₀ d₀ a₀ f₀ _ _ g l
    let z₀ := p.src.below m₀ (y₀.pull m₀) f₀
    exact (h m₀ a₀ z₀ d₀).trans ((p.dst.pull m₀).change d₀ g l)
  exact (p.src.unfold id₀ x₀ y₀ w₀).trans ((q.both i₀ i₁ t z w₀).trans
    ((p.dst.unfold id₀ u₀ v₀ w₀).symm.trans
      (p.dst.shift u₀ (p.put x₀) v₀ (p.put y₀) w₀ b c)))

end Correspond

section
/-! Form a two-way comparison in the object calculus for use at all subsequent
positions. -/
def OnKids (E : Base X) (M : Room X) (r : Pattern X) (x : Obj X) (H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w a : Obj Y⦄, Arrow L E m →
    Here L (M.to m) w → TermAt L a (r.size x ∘ m) →
    Has L (Mahlo.Place.right (H ∘ m) (fill (rebase (r.kids x) m) a)) w

def Opened (E : Base X) (M : Room X) (j : Nat) (r : Pattern X) : Prop :=
  ∀ {H : Grid X} {x w : Obj X}, Mahlo.Place.Batch E M j j r.A H →
    TermAt E x r.A → Here E M w →
    (∀ {Y : Type} {L : Base Y} {m : Y → X} {y v : Obj Y},
      Arrow L E m → TermAt L y (r.A ∘ m) → Here L (M.to m) v →
      OnKids L (M.to m) (r.to m) y (H ∘ m) → Has L (Mahlo.Place.right (H ∘ m) y) v) →
    Has E (Mahlo.Place.right H x) w

def bi (j : Nat) (M : Room X) (u v : Mahlo.Place.Row X) :=
  both j (arrowTo j M u v) (arrowTo j M v u)

variable {α β : Mahlo.Place.Row X} (s₀ : Site E j M) (a₀ : Fixed E M j α) (b₀ : Fixed E M j β)
include s₀ a₀ b₀

theorem biAt : Fixed E M j (bi j M α β) :=
  s₀.meetAt (s₀.arrow a₀ b₀) (s₀.arrow b₀ a₀)

theorem biUse (w₀ : Here E M w) (h : Has E (bi j M α β) w) :
    Has E α w ↔ Has E β w :=
  let z := (paired (s₀.arrow a₀ b₀) (s₀.arrow b₀ a₀) w₀).mp h
  ⟨s₀.arrive a₀ b₀ w₀ z.1,s₀.arrive b₀ a₀ w₀ z.2⟩

theorem biGive (w₀ : Here E M w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → (Has L (α ∘ m) v ↔ Has L (β ∘ m) v)) :
    Has E (bi j M α β) w :=
  (paired (s₀.arrow a₀ b₀) (s₀.arrow b₀ a₀) w₀).mpr
    ⟨s₀.produce a₀ b₀ w₀ (fun u g _ => (h u g).mp),
      s₀.produce b₀ a₀ w₀ (fun u g _ => (h u g).mpr)⟩

end

/-! Induct on the left name, comparing the readings of name equality for every right
argument at every successor. -/
namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

def comparing (j : Nat) (M : Room X) (r t : Pattern X) (e x : Obj X) : Grid X :=
  fun q y => bi j M (r.cell x (fun _ => y)) (t.cell (planted r t e x) (planted r t e (fun _ => y))) q
def motive (j : Nat) (M : Room X) (r t : Pattern X) (e : Obj X) : Grid X :=
  fun q x => gather r.A (comparing j M r t e (fun _ => x)) q

theorem pairsAt (x₀ : TermAt E x r.A) :
    Mahlo.Place.Batch E M j j r.A (comparing j M r t₁ e x) := by
  refine ⟨p.src.names,?_⟩
  intro Y L m y u y₀
  let z := p.pull u
  exact biAt z.src.site (p.src.stable u (x₀.pull u) y₀)
    (p.dst.stable u (z.put (x₀.pull u)) (z.put y₀))

theorem motiveAt : Mahlo.Place.Batch E M j j r.A (motive j M r t₁ e) :=
  ⟨p.src.names,fun u x₀ => (((p.pull u).pairsAt x₀).valid (p.src.site.pull u)).levelAt (Nat.max_self j)⟩

theorem unpack (x₀ : TermAt E x r.A) (w₀ : Here E M w)
    (h : Has E (Mahlo.Place.right (motive j M r t₁ e) x) w) (y₀ : TermAt E y r.A) :
    Has E (r.cell x y) w ↔ Has E (t₁.cell (planted r t₁ e x) (planted r t₁ e y)) w :=
  biUse p.src.site (p.src.stable (.refl _) x₀ y₀)
    (p.dst.stable (.refl _) (p.put x₀) (p.put y₀)) w₀ ((p.pairsAt x₀).apply w₀ h y₀)

theorem prove (x₀ : TermAt E x r.A) (w₀ : Here E M w)
    (h : OnKids E M r x (motive j M r t₁ e)) :
    Has E (Mahlo.Place.right (motive j M r t₁ e) x) w := by
  refine (p.pairsAt x₀).bring w₀ ?_
  intro Y L m y u y₀
  let q := p.pull u
  refine biGive q.src.site (p.src.stable u (x₀.pull u) y₀)
    (p.dst.stable u (q.put (x₀.pull u)) (q.put y₀)) (w₀.pull u) ?_
  intro Z K n v t v₀
  let d := u.comp t
  refine (p.pull d).localStep (x₀.pull d) (y₀.pull t) v₀ ?_
  intro W N o a b w' k a₀ b₀ w₁
  let l := d.comp k
  exact (p.pull l).unpack (p.src.below l (x₀.pull l) a₀) w₁ (h l w₁ a₀) b₀

theorem comparison (o : Opened E M j r) (x₀ : TermAt E x r.A)
    (y₀ : TermAt E y r.A) (w₀ : Here E M w) :
    Has E (r.cell x y) w ↔ Has E (t₁.cell (planted r t₁ e x) (planted r t₁ e y)) w :=
  p.unpack x₀ w₀ (o p.motiveAt x₀ w₀ fun u => (p.pull u).prove) y₀

end Correspond

section
/-! Use the same membership judgement in the old and new domains. Elimination requires
a stable goal. -/
namespace Pattern
def checks (r : Pattern X) (x y : Obj X) : Grid X :=
  fun q b => r.link q (x q) (r.branch q (y q) b)
def member (r : Pattern X) (M : Room X) (j : Nat) (x y : Obj X) :=
  someAt M (r.size y) (guardPair j (r.light y) (r.checks x y))
end Pattern

namespace Charted
variable (h : Charted E i j M r) (x₀ : TermAt E x r.A) (y₀ : TermAt E y r.A)
include h x₀ y₀

omit [Annotated.Layered.Fits j] in
theorem tests :
    Mahlo.Place.Batch E M i j (r.size y) (r.checks x y) :=
  ⟨(h.panel (.refl _) x₀ y₀).rightSide.size,
    fun t b₀ => h.stable t (x₀.pull t) (h.below t (y₀.pull t) b₀)⟩

theorem proposals :
    Mahlo.Place.Batch E M i j (r.size y) (guardPair j (r.light y) (r.checks x y)) :=
  (h.panel (.refl _) x₀ y₀).rightSide.guarded h.site (h.tests x₀ y₀)

theorem memberAt : Fixed E M j (r.member M j x y) :=
  ((h.proposals x₀ y₀).anyRow h.site).levelAt
    (by have := (h.panel (.refl _) x₀ y₀).width; omega)

theorem propose (w₀ : Here E M w) (a₀ : TermAt E a (r.size y))
    (u : Has E (Mahlo.Place.right (r.light y) a) w)
    (s : Has E (r.cell x (fill (r.kids y) a)) w) :
    Has E (r.member M j x y) w :=
  (h.proposals x₀ y₀).witness h.site w₀ a₀
    ((paired ((h.panel (.refl _) x₀ y₀).rightSide.part a₀) ((h.tests x₀ y₀).part a₀) w₀).mpr ⟨u,s⟩)

theorem deliver {α : Mahlo.Place.Row X} (w₀ : Here E M w) (q : Fixed E M d α)
    (s : Has E (r.member M j x y) w)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v a : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L a (r.size y ∘ m) →
      Has L (Mahlo.Place.right (r.light y ∘ m) a) v →
      Has L ((r.to m).cell (x ∘ m) (fill (rebase (r.kids y) m) a)) v → Has L (α ∘ m) v) :
    Has E α w := by
  refine (h.proposals x₀ y₀).obtainSome h.site q w₀ s ?_
  intro Y L m v a t v₀ c a₀ u
  let g := (paired ((h.panel (.refl _) x₀ y₀).rightSide.item t a₀)
    ((h.tests x₀ y₀).item t a₀) v₀).mp u
  exact k t v₀ c a₀ g.1 g.2

theorem holdRight (a₀ : TermAt E a r.A) (w₀ : Here E M w)
    (p : Able E (equate j r.A y a)) :
    Has E (r.member M j x y) w ↔ Has E (r.member M j x a) w :=
  let u := h.names
  Mahlo.ObjectTrees.bothPaths u
    (((h.pull u.drop).memberAt (x₀.pull u.drop) u.var).typed.use (w₀.pull u.drop)) y₀ a₀ p

end Charted

end

section
/-! Transport an old membership judgement to the new name domain using quotation of
the given guards and coverage of the subtrees. -/
def ActiveOn (E : Base X) (M : Room X) (j : Nat) (r : Pattern X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄, Arrow L E m → Opened L (M.to m) j (r.to m)

namespace Correspond
variable (p : Correspond E i k j M r t₁ e)
include p

theorem member (o : ActiveOn E M j r) (x₀ : TermAt E x r.A)
    (y₀ : TermAt E y r.A) (w₀ : Here E M w) :
    Has E (r.member M j x y) w ↔ Has E (t₁.member M j (planted r t₁ e x) (planted r t₁ e y)) w := by
  obtain ⟨u,u₀,z,l⟩ := p.showAt (.refl _) y₀
  let g := p.put x₀
  refine Iff.trans ?_ (p.dst.holdRight g u₀ (p.put y₀) w₀ z)
  constructor
  · intro a
    refine p.src.deliver x₀ y₀ w₀ (p.dst.memberAt g u₀) a ?_
    intro Y L m v b t v₀ _ b₀ d h
    obtain ⟨c,c₀,f,q⟩ := l.send t v₀ b₀ d
    let m₀ := p.src.below t (y₀.pull t) b₀
    let k₀ := ((p.pull t).comparison (o t) (x₀.pull t) m₀ v₀).mp h
    let i₀ := ((p.dst.pull t).change v₀ (g.pull t).same q).mp k₀
    exact (p.dst.pull t).propose (g.pull t) (u₀.pull t) v₀ c₀ f i₀
  · intro a
    refine p.dst.deliver g u₀ w₀ (p.src.memberAt x₀ y₀) a ?_
    intro Y L m v b t v₀ _ b₀ d h
    obtain ⟨c,c₀,f,q⟩ := l.back t v₀ b₀ d
    let m₀ := p.src.below t (y₀.pull t) c₀
    let k₀ := ((p.dst.pull t).change v₀ (g.pull t).same q).mp h
    let i₀ := ((p.pull t).comparison (o t) (x₀.pull t) m₀ v₀).mpr k₀
    exact (p.src.pull t).propose (x₀.pull t) (y₀.pull t) v₀ c₀ f i₀

end Correspond

end

end

section
/-! Compare two kinds of names in the same field. The first step has small indices and
higher readings. Later steps have both at the higher level. -/
variable [Recipes] [WithTrees] [WithComputation] [Deep i]

def vault (i : Nat) (C T : Obj X) (s : Ops X) (D : Grid X) : Pattern X :=
  ⟨Tree i C T, fun q x => items i C T (fun _ => x) q,
    fun q x => lights i C T D (fun _ => x) q,
    fun q x a => child i C T (fun _ => x) (fun _ => a) q,
    fun q x y => similar i C T s D (fun _ => x) (fun _ => y) q⟩

theorem vaultAt {s : Ops X} (h : Logic E i C T s M D) :
    Charted E (i+1) (i+1) M (vault i C T s D) :=
  let c := h.syntaxAt
  ⟨treeAt c.content c.syntaxTy,h.site,fun q => childAt (c.content.wk q) (c.syntaxTy.wk q),
    fun q => similarAt (h.pull q),fun q => table (h.pull q),fun q => matchesAt (h.pull q)⟩

theorem vaultActive {s : Ops X} (h : Logic E i C T s M D) :
    ActiveOn E M (i+1) (vault i C T s D) := by
  intro Y L m t H x w p x₀ w₀ g
  exact openMotive (H:=H) (h.pull t) (fun u z => (p.item u z).typed) x₀ w₀ g

namespace Initial
open Annotated.Layered.Mahlo.VTree (Name Ix below everyWorld)
open Annotated.Layered.Mahlo.VTree.DomainTests (Deck Sense)

def crest (i : Nat) (F : Obj X) (R : Deck X) : Pattern X :=
  ⟨Name i F, fun q x => Ix i F (fun _ => x) q,
    fun q x => Mahlo.VTree.DomainTests.lantern i F R (fun _ => x) q,
    fun q x a => below i F (fun _ => x) (fun _ => a) q,
    fun q => (R q).pair⟩

omit [WithComputation] in
theorem crestAt {R : Deck X} (h : Sense E i (i+1) F M R) :
    Charted E i (i+1) M (crest i F R) :=
  ⟨h.core.namesTy,h.core.site,fun q => (h.core.pull q).sub,
    fun q => (h.pull q).similarAt,fun q => (h.pull q).table,fun q => (h.pull q).unfoldPair⟩

omit [WithComputation] in
theorem crestActive {R : Deck X} (h : Sense E i (i+1) F M R) :
    ActiveOn E M (i+1) (crest i F R) := by
  intro Y L m t H x w p x₀ w₀ g
  exact everyWorld (H:=H) (h.core.syntaxTy.wk t) (h.core.site.pull t) p x₀ w₀ g

end Initial

end

end Annotated.Layered.StableTest.Width.SameLevel

end

section
/-! The name representing the domain contains every image of an old name. Following
membership twice still yields a member of that same name. -/
set_option maxRecDepth 2600
set_option maxHeartbeats 560000
namespace Annotated.Layered.StableTest.Width.SameLevel.NextDomain
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Script
open Annotated.Write hiding U
open IIR.Beth
open StableTest.Rise (Part Equal Extends Packed ClosedUnder)
variable [Book] [Recipes] [WithTrees] [WithComputation]
variable {w v u : Point} {k : Nat} {ρ σ : w.args k} {x y z : w.D} {a : Obj w.X}

theorem relatedVia (p : related w x y)
    (h : Mahlo.Able w.base (Mahlo.ObjectTrees.equate (w.i+1) w.names y.val z.val)) :
    related w x z :=
  let s := vaultAt w.view
  let a := s.names
  let k := (s.stable a.drop (x.property.pull a.drop) a.var).typed.use (w.here.pull a.drop)
  (Mahlo.ObjectTrees.bothPaths a k y.property z.property h).mp p

theorem ContainsAll.insideName (h : ContainsAll w z) (t : Listed w z x) : inside w x z := by
  obtain ⟨A,f,p⟩ := h
  obtain ⟨a,r,rfl⟩ := t
  let q := p (GeneralIIR.Tight.Section.Arrow.refl _)
  let l := (guardEq w.view (q.exactAt r).1 w.here).mpr (w.view.light (.refl _) w.here)
  exact registered w.view z.property w.here r l

theorem ContainsAll.complete (h : ContainsAll w z) (t : Listed w z x) (b₀ : Marked w x a) :
    ∃ y, Listed w z y ∧
      Mahlo.Able w.base (Mahlo.ObjectTrees.equate (w.i+1) w.names (realChild w x b₀).val y.val) := by
  obtain ⟨A,f,p⟩ := h
  obtain ⟨b,r,rfl⟩ := t
  obtain ⟨c,c₀,_,g⟩ := (p (GeneralIIR.Tight.Section.Arrow.refl _)).stable r b₀
  exact ⟨realChild w z c₀,⟨c,c₀,rfl⟩,g⟩

def ContainsAll.packed (h : ContainsAll w z) : Packed localDiagram (w:=w) z where
  old := fun {v} j x => Listed v (send j z) x
  lands := fun {v} j _ t => (h.later j).insideName t
  exhaust := by
    intro v j x i g
    refine visit (x:=x) (y:=send j z) i ?_
    intro Y L m t a r u path a₀ _ p
    exact g (.along v r u path) _ ⟨a,a₀,rfl⟩ (intoPart p)
  children := by
    intro v j x y b t f
    obtain ⟨a,a₀,rfl⟩ := b
    refine visit (x:=y) (y:=realChild v (send j z) a₀) t ?_
    intro Y L m n c r u path c₀ _ q
    let d := Step.along v r u path
    let l : Listed (v.after r u) (send d (send j z))
        (send d (realChild v (send j z) a₀)) := ⟨_,a₀.pull r,rfl⟩
    obtain ⟨y',t',e⟩ := ((h.later j).later d).complete l c₀
    let s : related (v.after r u) (send d y) y' := relatedVia q e
    let k := ((extent (v.after r u) _ _).mp s)
    exact f d y' t' ⟨k.2,k.1⟩

theorem ContainsAll.transitive (h : ContainsAll w z) :
    ClosedUnder localDiagram (w:=w) z :=
  h.packed.under (extended w)

end Annotated.Layered.StableTest.Width.SameLevel.NextDomain

end

set_option maxRecDepth 2500
set_option maxHeartbeats 480000
namespace Annotated.Layered.StableTest.Width.SameLevel
open Annotated.Layered.Mahlo (line)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}

section
/-! For the reverse interpretation at the first step use the given old quotations and
their equations on open trees. This requires no registration of all future small
tables. -/
variable {A B C T a b c u z x y s t f n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
open Annotated.Layered.Mahlo.Place
variable {M : Room X} {D G H G' H' : Grid X}
  {P Q R S : Family X} {A' B' w w' : Obj X} {J₀ J₁ : Annotated.Layered.Mahlo.Place.Matrix X}
  {d : Nat}

theorem Quoted.pull (v : Quoted E M F T f G D) (t : Arrow L E m) :
    Quoted L (M.to m) (F ∘ m) (T ∘ m) (f ∘ m) (G ∘ m) (D ∘ m) := by
  intro Z K n w a k
  exact v (t.comp k)

variable [Recipes] [WithTrees] [WithComputation] [Deep i]
namespace Initial
open Annotated.Layered.Mahlo.VTree (Name Ix below)
open Annotated.Layered.Mahlo.VTree.DomainTests (Deck Sense marks)
variable {R : Deck X} {s : Ops X} (a₁ : Sense E i (i+1) F M R)
  (b₁ : Logic E i (carrier i F) T s M D)
  (x₀ : TermAt E x (Name i F))
  (f₀ : TermAt E f (line F T))
  (g : Quoted E M F T f (marks R) D)
include a₁ b₁ x₀ f₀ g

theorem follow :
    Correspond E i (i+1) (i+1) M (crest i F R) (vault i (carrier i F) T s D) (liftAll i F T x f) := by
  let h := a₁.core.syntaxTy
  let t := b₁.syntaxAt.syntaxTy
  refine ⟨crestAt a₁,vaultAt b₁,(real h x₀ t f₀).transfer,?_⟩
  intro Y L m y k y₀
  let a := h.wk k
  let b := t.wk k
  let v := real a (x₀.pull k) b (f₀.pull k)
  refine ⟨_,(v.openEq y₀).second,v.path y₀,?_⟩
  refine traceOrbit (P:=oldFlame i (F ∘ m) y)
    (R:=flames i (carrier i (F ∘ m)) (T ∘ m) (opened i (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) y))
    (b₁.pull k) (g.pull k) ?_ ?_
  · intro Z K n u r u₀
    let p := a.wk r
    let l := y₀.pull r
    exact use (Mahlo.VTree.size p l) p (Mahlo.VTree.gates p l) u₀
  · intro Z K n r
    let d := k.comp r
    exact align (h.wk d) (x₀.pull d) (t.wk d) (f₀.pull d) (y₀.pull r)

end Initial

end

section
variable {A B C T a b c u z x y s t f g n F I J : Obj X} {i j k : Nat}
open Annotated.Layered.Mahlo.Canopy
open Annotated.Layered.Mahlo (see Able)
open Annotated.Layered.Mahlo.ObjectTrees (applied Handler equate)
open Annotated.Layered.Mahlo.VTree (compose composeBeta)
variable [Recipes]

omit [Book] in
theorem pullDisplayed (p : Codec X) (m : Y → X) (i : Nat) :
    display i A B C T p y ∘ m =
      display i (A ∘ m) (B ∘ m) (C ∘ m) (T ∘ m) (p.to m) (y ∘ m) := rfl

omit [Book] in
theorem pullConvert (p : Codec X) (m : Y → X) (i : Nat) :
    convert i A B C T p ∘ m = convert i (A ∘ m) (B ∘ m) (C ∘ m) (T ∘ m) (p.to m) := rfl

namespace Next
omit [Book] in
theorem pullRecipe (m : Y → X) (i : Nat) :
    (recipe i B F T x f).to m = recipe i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) := rfl

omit [Book] in
theorem pullOpened (m : Y → X) (i : Nat) :
    opened i B F T x f y ∘ m = opened i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) (y ∘ m) := by
  unfold opened
  rw [pullDisplayed, pullRecipe]
  rfl

omit [Book] in
theorem pullLift (m : Y → X) (i : Nat) :
    liftAll i B F T x f ∘ m = liftAll i (B ∘ m) (F ∘ m) (T ∘ m) (x ∘ m) (f ∘ m) := by
  unfold liftAll
  rw [pullConvert, pullRecipe]
  rfl
end Next

end

end Annotated.Layered.StableTest.Width.SameLevel

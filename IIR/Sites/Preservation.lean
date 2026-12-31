module

public import IIR.Sites.Interpretation

@[expose] public section

set_option autoImplicit false

/-! Reannotate explicit applications using the types at both ends. The object calculus
gives equality by its rule for changing annotations. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open ObjectTrees
variable {a b c d t : Field X}
variable {π' σ' : Place.Row X}

theorem Projection.relabel (p : Projection E i a d π) (e : EqualMap E a.room d.room π π') :
    Projection E i a d π' := by
  let r := p.src.site
  have v : MapTo E a.room d.room π' := fun l u => (e l u).second
  let w := otherView p.view v (eqPass r p.view.maps v e)
  refine ⟨p.src,p.dst,w,?_⟩
  intro Y L m x h k
  obtain ⟨y,b,t⟩ := p.passage h k
  refine ⟨y,b,?_⟩
  intro Z K n w j a₀ t₀
  let l := h.comp j
  let f := (p.src.quoted.pull l).fits (k.pull j)
  exact (t j a₀ t₀).byEq ((r.pull l).sameAt f (p.view.maps l a₀) (v l a₀) (e l a₀))

theorem Enlarges.relabel (p : Enlarges E i a d π σ) (h : EqualMap E a.room d.room π π')
    (e : EqualMap E d.room a.room σ σ') : Enlarges E i a d π' σ' := by
  let b := p.down.relabel h
  let r := p.down.src.site
  let s := p.down.dst.site
  let u := p.down.view
  have m : MapTo E d.room a.room σ' := fun l z => (e l z).second
  let k := eqPass s p.start.maps m e
  let v := otherView p.start m k
  let t := eqPass r u.maps b.view.maps h
  refine ⟨b,v,⟨?_,?_⟩⟩
  · intro Y L n z h z₀
    let c := p.start.maps h z₀
    let d := m h z₀
    exact r.chain h (b.view.maps h d) (u.maps h d) z₀ (t.backward h d)
      (r.chain h (u.maps h d) (u.maps h c) z₀
        (u.future h d c (k.backward h z₀)) (p.back.forward h z₀))
  · intro Y L n z h z₀
    let c := p.start.maps h z₀
    let d := m h z₀
    exact r.chain h z₀ (u.maps h d) (b.view.maps h d)
      (r.chain h z₀ (u.maps h c) (u.maps h d) (p.back.backward h z₀)
        (u.future h c d (k.forward h z₀))) (t.forward h d)

theorem Copy.replace (u : Copy E i a b c f g) (h : Link E i c d z) : Link E i b d z := by
  let r := h.obeys.dst.site.points
  have e := h.term.conv (funEq r r.same u.points.rev)
  refine ⟨e,(u.promote.down.compose h.obeys).relabel ?_⟩
  intro Y L m y j v
  exact (arrowAlong (r.wk j).same (u.points.rev.pull j) (h.term.same.pull j) v.same).conv
    (u.points.rev.pull j)

theorem Copy.forth (u : Copy E i a b c f g) (h : Extend E i d b x y) :
    EqualMap E d.room c.room (via d b x) (via d c x) := by
  intro Y L m z j v
  let r := h.back.down.src.site.points
  exact arrowAlong (u.points.pull j) (r.wk j).same (h.out.same.pull j)
    (v.conv (u.points.rev.pull j)).same

theorem Copy.inherits (u : Copy E i a b c f g) (h : Extend E i d b x y) :
    Extend E i d c x y := by
  let r := h.back.down.src.site.points
  let s := u.promote.down.src.site.points
  let k := u.promote
  have p : Enlarges E i d c (via d b x) (via b d y) :=
    ⟨h.link.obeys.compose k.down,⟨k.down.dst.site,h.link.obeys.src.site,
      fun j a => k.start.maps j (h.back.start.maps j a),
      fun j a b v => k.start.future j (h.back.start.maps j a) (h.back.start.maps j b)
        (h.back.start.future j a b v),
      fun j a v => h.back.start.finish j a (k.start.finish j (h.back.start.maps j a) v)⟩,
      h.back.back⟩
  refine ⟨h.out.conv (funEq s u.points r.same),h.enter.conv (funEq r r.same u.points),
    p.relabel (u.forth h) ?_⟩
  intro Y L m z j v
  exact (arrowAlong (r.wk j).same (u.points.pull j) (h.enter.same.pull j) v.same).conv
    (u.points.pull j)

end AddressClosure
end Place
end Annotated.Layered.Mahlo

section
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {b d c e : Field Y} {a : Field X}
variable {y z f₀ g₀ t x₀ : Obj Y} {R : Review Y} {B : Obj Y}

/-! For each projection a reply supplies a witness pointwise judgementally equal to
the composite. The relation R need not respect changes of annotation. -/
structure Act (L : Base Y) (i : Nat) (b d c : Field Y) (B : Obj Y)
    (R : Review Y) (f₀ g₀ y z t : Obj Y) : Prop where
  enlarge : Extend L i d c y z
  aligned : EqualMap L b.room c.room (via b c g₀) (Place.raw (via d c y) (via b d f₀))
  menu : Ready L i B t
  answer : ∀ {Z : Type} {K : Base Z} {n : Z → Y} {k : Field Z} {θ : Place.Row Z},
    Arrow K L n → Ground K i k → Projection K i (c.to n) k θ →
    ∃ φ, Projection K i (b.to n) k φ ∧
      EqualMap K (b.room.to n) k.room φ (Place.raw θ (via b c g₀ ∘ n)) ∧
      R K n k φ (t ∘ n)

theorem Act.ofBought (h : Link L i b d f₀) (v : Extend L i d c y z)
    (a : EqualMap L b.room c.room (via b c g₀) (Place.raw (via d c y) (via b d f₀)))
    (u : Ready L i B t)
    (r : bought i c R (Place.raw (via d c y) (via b d f₀)) t L id) :
    Act L i b d c B R f₀ g₀ y z t := by
  refine ⟨v,a,u,?_⟩
  intro Z K n k θ e k₀ p
  let q := p.asLink
  let j := h.obeys.compose v.link.obeys
  refine ⟨_,(j.pull e).compose q.obeys,?_,r e k₀ q⟩
  intro T D o w l l₀
  have m := expandGraph p.src.site p.dst.site p.view.maps l l₀
  let s := e.comp l
  let x := q.obeys.view.maps l l₀
  let p₀ := j.src.site.points.wk s
  let p₁ := j.dst.site.points.wk s
  let f := h.term.pull s
  let g := v.out.pull s
  let k' := arrowEq p₁ (v.link.obeys.src.site.points.wk s) g.same x m
  exact (arrowEq (h.obeys.dst.site.points.wk s) p₀ f.same k'.first k').thenEq
    (a s (p.view.maps l l₀)).rev

theorem Act.pull (p : Act L i b d c B R f₀ g₀ y z t) (h : Arrow K L n) :
    Act K i (b.to n) (d.to n) (c.to n) (B ∘ n) (after R n) (f₀ ∘ n) (g₀ ∘ n)
      (y ∘ n) (z ∘ n) (t ∘ n) :=
  ⟨p.enlarge.pull h,EqualMap.pull p.aligned h,p.menu.pull h,
    fun u => p.answer (h.comp u)⟩

theorem Act.copy (p : Act L i b d c B R f₀ g₀ y z t)
    (q : Copy L i b c e g₀ x₀) (h : Link L i b d f₀) :
    Act L i b d e B R f₀ x₀ y z t := by
  refine ⟨q.inherits p.enlarge,?_,p.menu,?_⟩
  · intro Z K n a j u
    let v := q.promote.down.view.maps j u
    let w := q.forth p.enlarge j u
    exact (q.same j u).rev.thenEq ((p.aligned j v).thenEq
      (arrowEq (h.obeys.dst.site.points.wk j) (h.obeys.src.site.points.wk j)
        (h.term.same.pull j) w.first w))
  · intro Z K n k θ j g r
    obtain ⟨φ,m,x,w⟩ := p.answer j g ((q.promote.down.pull j).compose r)
    refine ⟨_,m,?_,w⟩
    intro T D o w' l u
    exact (x l u).thenEq (q.same (j.comp l) (r.view.maps l u))

theorem response (s : Ground L i d) (h : Link L i b d f₀)
    (w : due i b B R L id) :
    ∃ c g y z t, Ground L i c ∧ Link L i b c g ∧ Act L i b d c B R f₀ g y z t := by
  obtain ⟨c,q,y,z,e,t,m,r⟩ := w (.refl _) s h
  let u := h.obeys.compose e.link.obeys
  exact ⟨c,_,y,z,t,q,u.asLink,Act.ofBought h e (expandGraph u.src.site u.dst.site u.view.maps) m r⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Use a generic successor for the previous record and a task index for the new
request. The reply obtained with these two free variables can be reused under
arbitrary substitutions. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure

abbrev Rate (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Field Y → Place.Row Y → Obj Y → Prop

def task (R : Rate X) (m : Y → X) (j : Obj Y) : Review Y :=
  fun K n => R K (m ∘ n) (j ∘ n)

def Team (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) → due i (a.to m) (A ∘ m) (task R m j) L id

abbrev Twin (X : Type) := Obj ((X × Word) × Word)
def onTwo (f : Twin X) (m : Y → X) (x j : Obj Y) : Obj Y :=
  fun y => f ((m y,x y),j y)

variable {a : Field X} {R : Rate X} {T I : Obj X}
  {d : Field (X × Word)} {l : Obj (X × Word)} {b : Field Y} {o : Obj Y}

def Serves (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (T : Obj X) (d : Field (X × Word)) (l : Obj (X × Word))
    (s u v t : Twin X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → TermAt L j (I ∘ m) →
    let y := onTwo s m x j
    ∀ {z : Obj Y}, TermAt L z (T ∘ m) → EqAt L y z (T ∘ m) →
    Act L i (a.to m) (component d m x) (component d m z) (A ∘ m) (task R m j)
      (index l m x) (index l m z) (onTwo u m x j) (onTwo v m x j) (onTwo t m x j)

theorem serve (p : Display E i a T d l) (h : Form E I i) (q : Team E i a A I R) :
    ∃ s u v t : Twin X, TermAt (h.wk p.form.drop).bind s (again T) ∧
      Serves E i a A I R T d l s u v t := by
  let j := h.wk p.form.drop
  let r := p.form.drop.comp j.drop
  obtain ⟨b,f,y,z,t,k,l',pay⟩ := response (p.read.pull j.drop) (p.over.pull j.drop) (q r j.var)
  obtain ⟨s,t₀,g⟩ := p.embed r k l'
  refine ⟨s,y,z,t,t₀,?_⟩
  intro Y L m x j₀ e x₀ j₁ _ v z₀ eq
  let w := along (along e p.form x₀) j j₁
  exact (pay.pull w).copy (g w z₀ eq) ((p.over.pull j.drop).pull w)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

section
/-! Projections to an earlier stage need not be unique. Their images in the original
field need only be mutually reachable. This permits both composition and explicit
function codes. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

theorem Parallel.follow (p : Parallel E M N π σ) (q : Parallel E M N σ H)
    (s : Site E i M) (x : MapTo E M N π) (y : MapTo E M N σ) (z : MapTo E M N H) :
    Parallel E M N π H :=
  ⟨fun r h => s.chain r (x r h) (y r h) (z r h) (p.forward r h) (q.forward r h),
   fun r h => s.chain r (z r h) (y r h) (x r h) (q.backward r h) (p.backward r h)⟩

theorem Parallel.aim (p : Parallel E M N π σ) (q : View E i i S M H)
    (x : MapTo E M N π) (y : MapTo E M N σ) :
    Parallel E S N (raw π H) (raw σ H) :=
  ⟨fun r h => q.future r (x r h) (y r h) (p.forward r h),
   fun r h => q.future r (y r h) (x r h) (p.backward r h)⟩

structure Ride (E : Base X) (i : Nat) (a b c : Field X)
    (f g : Obj X) (π : Place.Row X) : Prop where
  source : Link E i a b f
  target : Link E i a c g
  projection : Projection E i b c π
  sync : Parallel E a.room c.room (raw π (via a b f)) (via a c g)

namespace Ride

theorem pull (p : Ride E i a b c f g π) (r : Arrow L E m) :
    Ride L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) (π ∘ m) :=
  ⟨p.source.pull r,p.target.pull r,p.projection.pull r,p.sync.pull r⟩

theorem unit (h : Link E i a b f) : Ride E i a b b f f unitRow :=
  let s := h.obeys.src.site
  ⟨h,h,.unit h.obeys.dst,⟨fun r t => s.stay r (h.obeys.view.maps r t),
    fun r t => s.stay r (h.obeys.view.maps r t)⟩⟩

theorem compose (p : Ride E i a b c f g π) (q : Ride E i a c d g k σ) :
    Ride E i a b d f k (raw σ π) := by
  let s := p.source.obeys.src.site
  let t := q.projection.view
  have h : Parallel E a.room d.room (raw (raw σ π) (via a b f)) (raw σ (via a c g)) :=
    ⟨fun r z => p.sync.forward r (t.maps r z),fun r z => p.sync.backward r (t.maps r z)⟩
  exact ⟨p.source,q.target,p.projection.compose q.projection,
    h.follow q.sync s (fun r z => p.source.obeys.view.maps r
      (p.projection.view.maps r (t.maps r z)))
      (fun r z => p.target.obeys.view.maps r (t.maps r z)) q.target.obeys.view.maps⟩

theorem actual (p : Ride E i a b c f g π) :
    Ride E i a b c f g (via b c (graph b.room c.room π)) := by
  let t := p.projection
  let k := t.asLink.obeys
  let h := p.source.obeys.view
  let l := eqPass t.src.site k.view.maps t.view.maps (expandGraph t.src.site t.dst.site t.view.maps)
  exact ⟨p.source,p.target,k,(l.aim h k.view.maps t.view.maps).follow p.sync h.source
    (fun r z => h.maps r (k.view.maps r z)) (fun r z => h.maps r (t.view.maps r z))
    p.target.obeys.view.maps⟩

def test (i : Nat) (a b c : Field X) (f g : Obj X) (π : Place.Row X) : Question X :=
  fun L m => Ride L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) (π ∘ m)

theorem ask [Layered.Fits i] (s : Link E i a b f) (t : Link E i a c g)
    (u : MapTo E b.room c.room π) : Say E i (test i a b c f g π) := by
  let p := s.obeys
  let q := t.obeys
  have h : MapTo E a.room c.room (raw π (via a b f)) := fun r v => p.view.maps r (u r v)
  refine ((Projection.ask p.dst q.dst u).pair
    (sayParallel p.src.site q.dst.site h q.view.maps)).congr ?_
  intro Y L m r
  exact ⟨fun z => ⟨s.pull r,t.pull r,z.1,z.2⟩,fun z => ⟨z.projection,z.sync⟩⟩

end Ride

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Existence of a projection, reachability of an old point and reachability with a
cover hit all fit at the original small level. In the reverse direction compile the
semantic projection to a function and substitute using pointwise judgemental equality. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

def Hit (E : Base X) (i : Nat) (a b c : Field X)
    (f g v : Obj X) (P : Place.Row X) :=
  ∃ π, Ride E i a b c f g π ∧ Has E P (atW π v)

def hit (i : Nat) (a b c : Field X) (f g v : Obj X) (P : Place.Row X) : Question X :=
  fun L m => Hit L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) (v ∘ m) (P ∘ m)

theorem askHit [Layered.Fits i] (s : Link E i a b f) (t : Link E i a c g)
    (p : Fits E b.room i π) (q : Here E c.room v) :
    Say E i (hit i a b c f g v π) := by
  let a₀ := s.obeys.dst.site
  let b₀ := t.obeys.dst.site
  let h := (funSpace b₀.points a₀.points).level (Nat.max_self _)
  let r := h.drop
  let m : MapTo h.bind (b.room.to Prod.fst) (c.room.to Prod.fst) (via (b.to Prod.fst) (c.to Prod.fst) Prod.snd) := byLine (a₀.pull r) (b₀.pull r) h.var
  have z := Ride.ask (s.pull r) (t.pull r) m
  have u := z.pair (Say.embody (p r (m (.refl _) (q.pull r))))
  refine (Say.reply h u (Nat.le_refl _)).congr ?_
  intro Y L n e
  constructor
  · rintro ⟨x,_,u₀,h₀⟩
    exact ⟨via (b.to n) (c.to n) x,u₀,h₀⟩
  · rintro ⟨φ,h₀,w⟩
    let v₀ := q.pull e
    let a₁ := a₀.pull e
    let t₀ : MapTo L (b.room.to n) (c.room.to n) φ := h₀.projection.view.maps
    let v₁ : MapTo L (b.room.to n) (c.room.to n) (via (b.to n) (c.to n) (graph (b.room.to n) (c.room.to n) φ)) := h₀.actual.projection.view.maps
    let x : EqualMap L (b.room.to n) (c.room.to n) (via (b.to n) (c.to n) (graph (b.room.to n) (c.room.to n) φ)) φ := expandGraph a₁ (b₀.pull e) t₀
    exact ⟨graph (b.room.to n) (c.room.to n) φ,h₀.projection.asLink.term,h₀.actual,w.byEq
      (a₁.sameAt (p.pull e) (t₀ (.refl _) v₀) (v₁ (.refl _) v₀)
        (x (.refl _) v₀).rev)⟩

def Seen (E : Base X) (i : Nat) (a b c : Field X) (f g : Obj X) :=
  ∃ π, Ride E i a b c f g π

def seen (i : Nat) (a b c : Field X) (f g : Obj X) : Question X :=
  fun L m => Seen L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m)

theorem askSeen [Layered.Fits i] (s : Link E i a b f) (t : Link E i a c g) :
    Say E i (seen i a b c f g) := by
  let a₀ := s.obeys.dst.site
  let b₀ := t.obeys.dst.site
  let h := (funSpace b₀.points a₀.points).level (Nat.max_self _)
  let r := h.drop
  let z := Ride.ask (s.pull r) (t.pull r) (byLine (a₀.pull r) (b₀.pull r) h.var)
  refine (Say.reply h z (Nat.le_refl _)).congr ?_
  intro Y L n e
  constructor
  · rintro ⟨x,_,u₀⟩
    exact ⟨via (b.to n) (c.to n) x,u₀⟩
  · rintro ⟨φ,h₀⟩
    exact ⟨_,h₀.projection.asLink.term,h₀.actual⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Turn tests at free points into unary and binary functions. Later applications
require no equality of functions. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

abbrev TestAt (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Prop
abbrev CheckAt (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Prop

def asks (D : TestAt X) (m : Y → X) (x : Obj Y) : Question Y :=
  fun K n => D K (m ∘ n) (x ∘ n)
def asksTwo (D : CheckAt X) (m : Y → X) (x y : Obj Y) : Question Y :=
  fun K n => D K (m ∘ n) (x ∘ n) (y ∘ n)

structure Unary (E : Base X) (i : Nat) (A f : Obj X) (D : TestAt X) : Prop where
  formed : TermAt E f (family i A)
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → (Able L (see i (A ∘ m) (f ∘ m) x) ↔ D L m x)

structure Binary (E : Base X) (i : Nat) (A B f : Obj X) (D : CheckAt X) : Prop where
  formed : TermAt E f (line A (family i B))
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → TermAt L y (B ∘ m) →
      (Able L (see i (B ∘ m) (call (A ∘ m) (family i (B ∘ m)) (f ∘ m) x) y) ↔ D L m x y)

theorem describe [Layered.Fits i] {D : TestAt X} (h : Form E A i)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → Say L i (asks D m x)) :
    ∃ f, Unary E i A f D := by
  obtain ⟨u,s⟩ := k h.drop h.var
  refine ⟨funOf A (hold (U i)) u,⟨chooseType h s.form,?_⟩⟩
  intro Y L m x r x₀
  let p := s.read (along r h x₀)
  let e := letType (h.wk r) (s.form.wk (r.pair h)) x₀
  exact ⟨fun t => p.mp (t.byEq e),fun t => (p.mpr t).byEq e.rev⟩

theorem describeTwo [Layered.Fits i] {D : CheckAt X} (h : Form E A i) (k : Form E B i)
    (p : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → TermAt L y (B ∘ m) → Say L i (asksTwo D m x y)) :
    ∃ f, Binary E i A B f D := by
  let s := k.wk h.drop
  let a := h.drop.comp s.drop
  obtain ⟨t,c⟩ := p a (h.var.pull s.drop) s.var
  let v := chooseType s c.form
  refine ⟨funOf A (family i B) (funOf (next B) (hold (U i)) t),⟨funLam h (famTy k) v,?_⟩⟩
  intro Y L m x y r x₀ y₀
  let r₁ := along r h x₀
  let q := c.read (along r₁ s y₀)
  let f := beta (h.wk r) (famTy (k.wk (r.comp (h.wk r).drop)))
    (v.pull (r.pair h)) x₀
  let e := (arrowEq (k.wk r) (univ L i) f y₀ y₀.same).thenEq
    (letType (k.wk r) (c.form.wk (r₁.pair s)) y₀)
  exact ⟨fun t => q.mp (t.byEq e),fun t => (q.mpr t).byEq e.rev⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Pair a point of the current small field with a projection to the original field.
Passing between different successor fields requires just one suitable projection to
the earlier stage. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

structure Address (X : Type) where
  site : Field X
  map : Obj X
  loc : Obj X

def Address.to (p : Address X) (m : Y → X) : Address Y :=
  ⟨p.site.to m,p.map ∘ m,p.loc ∘ m⟩
def Address.out (p : Address X) (a : Field X) : Obj X := atW (via a p.site p.map) p.loc
def Address.end (p : Address X) : Obj X := atW p.site.room.stop p.loc
def Address.paths (p : Address X) : Place.Row X := right p.site.room.rel p.loc

structure Chosen (E : Base X) (i : Nat) (a : Field X) (p : Address X) : Prop where
  given : Link E i a p.site p.map
  localPt : Here E p.site.room p.loc

def Reaches (E : Base X) (i : Nat) (a : Field X) (p q : Address X) :=
  Hit E i a p.site q.site p.map q.map q.loc p.paths
def reach (i : Nat) (a : Field X) (p q : Address X) : Question X :=
  fun L m => Reaches L i (a.to m) (p.to m) (q.to m)

variable {p q t : Address X}
theorem Chosen.pull (s : Chosen E i a p) (r : Arrow L E m) :
    Chosen L i (a.to m) (p.to m) := ⟨s.given.pull r,s.localPt.pull r⟩
theorem Chosen.localSite (s : Chosen E i a p) : Site E i p.site.room :=
  s.given.obeys.dst.site
theorem Chosen.ask [Layered.Fits i] (s : Chosen E i a p) (r : Chosen E i a q) : Say E i (reach i a p q) :=
  askHit s.given r.given (s.localSite.paths s.localPt) r.localPt
theorem Chosen.out (s : Chosen E i a p) : Here E a.room (p.out a) :=
  s.given.obeys.view.maps (.refl _) s.localPt

theorem Reaches.stay (s : Chosen E i a p) : Reaches E i a p p :=
  ⟨_,.unit s.given,s.localSite.stay (.refl _) s.localPt⟩
theorem Reaches.next (s : Chosen E i a p) (r : Chosen E i a q)
    (u : Chosen E i a t) (h : Reaches E i a p q) (l : Reaches E i a q t) :
    Reaches E i a p t := by
  obtain ⟨π,k,b⟩ := h
  obtain ⟨σ,j,c⟩ := l
  let e := k.projection.view
  let z := j.projection.view.maps (.refl _) u.localPt
  exact ⟨_,k.compose j,s.localSite.chain (.refl _) s.localPt
    (e.maps (.refl _) r.localPt) (e.maps (.refl _) z) b
      (e.future (.refl _) r.localPt z c)⟩
theorem Reaches.final (s : Chosen E i a p) (r : Chosen E i a q)
    (h : Reaches E i a p q) (l : Able E p.end) : Able E q.end := by
  obtain ⟨π,k,b⟩ := h
  let e := k.projection.view
  exact e.finish (.refl _) r.localPt
    (s.localSite.pass (.refl _) s.localPt (e.maps (.refl _) r.localPt) b l)
theorem Reaches.lower (s : Chosen E i a p) (r : Chosen E i a q)
    (h : Reaches E i a p q) : Way E a.room (p.out a) (q.out a) := by
  obtain ⟨π,k,b⟩ := h
  let e := s.given.obeys.view
  let z := k.projection.view.maps (.refl _) r.localPt
  exact e.source.chain (.refl _) s.out (e.maps (.refl _) z) r.out
    (e.future (.refl _) s.localPt z b) (k.sync.forward (.refl _) r.localPt)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Receive a point of a given stage in the composite field. For judgementally equal
first coordinates, connect the two interpretations by the identity projection.
Judgemental equality also suffices for the last coordinate, so even pointwise hits
that are not yet stable can be transported. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a b c d e : Field X} {k : Obj X}

variable {p q t : Address X}

structure Birth (E : Base X) (i : Nat) (a : Field X) (p q : Address X) : Prop where
  before : Chosen E i a p
  arrived : Chosen E i a q
  turn : Ride E i a p.site q.site p.map q.map unitRow
  reflect : View E i i q.site.room p.site.room unitRow
  same : EqAt E q.loc p.loc p.site.room.pt

theorem Birth.enter (h : Birth E i a p q) : Reaches E i a p q := by
  let s := h.before
  let z := h.turn.projection.view.maps (.refl _) h.arrived.localPt
  exact ⟨_,h.turn,(s.localSite.stay (.refl _) s.localPt).byEq
    (s.localSite.sameAt (s.localSite.paths s.localPt) s.localPt z h.same.rev)⟩

theorem Birth.back (h : Birth E i a p q) (v : Able E q.end) : Able E p.end := by
  let s := h.before
  let w := h.arrived
  let g := h.turn.projection.view.maps (.refl _) w.localPt
  let k := h.reflect.finish (.refl _) g v
  exact k.byEq (s.localSite.sameAt (l:=i) (fun _ _ _ _ e a => s.localSite.bottom e a) g s.localPt h.same)

theorem Birth.extend (h : Birth E i a p q) (r : Chosen E i a t)
    (l : Reaches E i a t p) : Reaches E i a t q :=
  Reaches.next r h.before h.arrived l h.enter

theorem Chosen.revise (s : Chosen E i a p) (r : Chosen E i a q)
    (h : Copy E i a p.site q.site p.map q.map)
    (l : EqAt E q.loc p.loc p.site.room.pt) : Birth E i a p q := by
  let k := h.promote.down
  have v : MapTo E a.room q.site.room (raw unitRow (via a p.site p.map)) :=
    fun e z => s.given.obeys.view.maps e (k.view.maps e z)
  exact ⟨s,r,⟨s.given,r.given,k,eqPass s.given.obeys.src.site v r.given.obeys.view.maps
    h.same⟩,h.promote.start,l⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
/-! A row of proposition codes at the same level. A projection interprets the atom,
while subformulas use truth at the target position. -/
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

/-- A row denies simultaneous truth of the atom and its subformula. -/
def refuse (i : Nat) (M : Room X) (D : Grid X) (F I f g : Obj X) : Grid X :=
  fun q u => no M (both i (Place.right (hi D I F f) (hold u))
    (Place.right (hi (words i M) I (family i M.pt) g) (hold u))) q

def verdict (i : Nat) (M : Room X) (D : Grid X) (F I f g : Obj X) : Place.Row X :=
  gather I (refuse i M D F I f g)

def sentence (i : Nat) (M : Room X) (D : Grid X) (F I f g : Obj X) : Obj X :=
  funOf M.pt (hold (U i)) (Registry.column (verdict i M D F I f g))

variable (s : Sense E i i F M D) (k : Form E I i) (p : TermAt E f (line I F))
    (u : TermAt E g (line I (family i M.pt)))
include s k p u

omit [Recipes] in
theorem cells [Layered.Fits i] : Batch E M i i I (refuse i M D F I f g) := by
  refine ⟨k,?_⟩
  intro Y L m a r a₀
  let q := s.site.pull r
  let b := q.meetAt ((s.guards k p).item r a₀)
    (((localWords s.site).guards k u).item r a₀)
  exact (q.negative b.typed b.move).levelAt (Nat.max_self _)

omit [Recipes] in
theorem result [Layered.Fits i] : Fixed E M i (verdict i M D F I f g) :=
  ((cells s k p u).valid s.site).levelAt (Nat.max_self _)

omit [Recipes] in
theorem sentenceAt [Layered.Fits i] : TermAt E (sentence i M D F I f g) (family i M.pt) :=
  chooseType s.site.points (Registry.inside s.site (result s k p u).typed)

end

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

section
/-! Compile propositions by recursion on names in the object calculus. Every
projection between positions at the same level allows reinterpretation in the target. -/
def rule (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : ObjectTrees.Handler X :=
  fun q a _ t => sentence i M D F (classOf i F (hold a)) (guardAt i F (hold a))
    (restrict i (i+1) (classOf i F (hold a)) (family i M.pt) (hold t)) q

def interpret (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Obj X :=
  Canopy.iterate (i+1) (i+1) (label i F) (span i F) (family i M.pt) (rule i F M D)

def values (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  hi (words i M) (Name i F) (family i M.pt) (interpret i F M D)

omit [Recipes] [Book] [WithTrees] in
theorem coincident {N : Room Y} {D' : Grid Y} {I' f' g' F' : Obj Y}
    (i : Nat) (M : Room X) (D : Grid X) (q : X) (v : Y)
    (hf : F q = F' v) (h₀ : M.pt q = N.pt v) (hᵣ : M.rel q = N.rel v) (hₛ : M.stop q = N.stop v)
    (h : D q = D' v) (h₁ : I q = I' v) (h₂ : f q = f' v) (h₃ : g q = g' v) :
    sentence i M D F I f g q = sentence i N D' F' I' f' g' v := by
  unfold sentence funOf GeneralIIR.Section.abs GeneralIIR.Section.openBody
  simp only [Registry.column,verdict,gather,refuse,Place.no,both,Place.right,hi,
    words,closedAt,family,line,Function.comp_apply,hold,hf,h₀,hᵣ,hₛ,h,h₁,h₂,h₃]

omit [Recipes] [Book] [WithTrees] in
theorem ruleAt (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (a b t : Obj X) :
    ObjectTrees.applied (rule i F M D) a b t =
      sentence i M D F (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (family i M.pt) t) := by
  funext q
  unfold ObjectTrees.applied rule
  exact coincident i M D q q rfl rfl rfl rfl rfl rfl rfl rfl

variable (s : Sense E i i F M D)
include s

omit [Recipes] [WithTrees] in
theorem branches [Deep i] (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (see (i+1) (label i F) (span i F) a) (family i M.pt))) :
    TermAt E (restrict i (i+1) (classOf i F a) (family i M.pt) t) (line (classOf i F a) (family i M.pt)) := by
  let h := s.syntaxTy
  let k := famTy s.site.points
  exact restrictAt (arity h a₀) k (t₀.conv
    (funEq ((spine h).field a₀) (spanBeta h a₀) k.same))

omit [WithTrees] in
theorem step [Deep i] : Canopy.Step E (i+1) (label i F) (span i F) (family i M.pt)
    (rule i F M D) := by
  intro Y L m a b t r a₀ _ t₀
  let v := s.pull r
  let P := v.syntaxTy
  have h : ObjectTrees.applied (rule i F M D ∘ m) a b t =
      sentence i (M.to m) (D ∘ m) (F ∘ m) (classOf i (F ∘ m) a) (guardAt i (F ∘ m) a)
        (restrict i (i+1) (classOf i (F ∘ m) a) (family i (M.to m).pt) t) := by
    funext q
    unfold ObjectTrees.applied rule
    simp only [Function.comp_apply]
    exact coincident i M D (m q) q rfl rfl rfl rfl rfl rfl rfl rfl
  rw [h]
  exact sentenceAt v (arity P a₀) (gateAt P a₀) (branches v a₀ t₀)

theorem interpretAt [Deep i] : TermAt E (interpret i F M D) (line (Name i F) (family i M.pt)) :=
  (spine s.syntaxTy).iterates (famTy s.site.points) (step s)

theorem decode [Deep i] : Sense E i i (Name i F) M (values i F M D) := by
  refine ⟨s.namesTy,s.site,Nat.le_refl _,?_⟩
  intro Y L m x r x₀
  exact (localWords s.site).light r
    (use (s.namesTy.wk r) (famTy (s.site.points.wk r)) ((interpretAt s).pull r) x₀)

omit [Recipes] s [WithTrees] in
theorem along [Layered.Fits i] (u : View E i i M N π) :
    Sense E i i (family i M.pt) N (forwards N π (words i M)) :=
  ⟨famTy u.source.points,u.target,Nat.le_refl _,
    fun r f => (forwardsAt (localWords u.source) u (Nat.le_refl i)).item r f⟩

omit s in
theorem read [Deep i] (u : View E i i M N π) :
    Sense E i i (localNames i M) N
      (values i (family i M.pt) N (forwards N π (words i M))) := decode (along u)

end

section
/-! Compute the proposition code at each child by the original W-eliminator and
projection away from the unit argument. -/
def nested (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  restrict i (i+1) (Ix i F x) (family i M.pt) (Canopy.chain (see (i+1) (label i F) (span i F) (root i F x)) (Name i F) (family i M.pt) (interpret i F M D) (tail i F x))

def clause (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  verdict i M D F (Ix i F x) (gate i F x) (nested i F M D x)

variable (s : Sense E i i F M D)
include s

theorem foldBeta [Deep i] (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Canopy.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (call (Name i F) (family i M.pt) (interpret i F M D) (raw i F a b))
      (sentence i M D F (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (family i M.pt) (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (family i M.pt) (interpret i F M D) b)))
      (family i M.pt) := by
  rw [← ruleAt i F M D a b (Canopy.chain (see (i+1) (label i F) (span i F) a) (Name i F) (family i M.pt) (interpret i F M D) b)]
  exact (spine s.syntaxTy).iteratesBeta (famTy s.site.points) (step s) a₀ b₀

theorem nestedAt [Deep i] (x₀ : TermAt E x (Name i F)) :
    TermAt E (nested i F M D x) (line (Ix i F x) (family i M.pt)) :=
  let k := spine s.syntaxTy
  let r := k.heading x₀
  branches s r (compose (k.field r) s.namesTy (famTy s.site.points) (interpretAt s)
    (k.familyBelow x₀))

end

end

end Mahlo.VTree.Guard
end Annotated.Layered

module

public import IIR.ReflectionData.Iteration

@[expose] public section

set_option autoImplicit false

section
/-! Redirect the old field along judgemental equality. At every position use the
original reply at all successors and the identity open projection to return the same
list. This needs no further extensionality law for Review. -/
namespace Annotated.Layered.Mahlo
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

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Word)} {l₀ : Family X}

variable {R : Review X}

omit [Recipes] [WithTrees] in
theorem OpenMap.identity (h : InOrder E i a) : OpenMap E i a.room a.room unitRow :=
  ⟨(Projection.unit h).view,fun _ _ k => k,fun _ _ u z => ⟨_,u,z,u.same⟩⟩

omit [Recipes] [WithTrees] in
theorem Refund.change [Deep i] (r : Refund E i a A R) (s : Form E A (i+1))
    (u : Projection E i a d π) (v : Projection E i a d σ)
    (p₀ : EqualMap E a.room d.room π σ) (k : Ready E i A p)
    (h : bought i d R π p E id) : bought i d R σ p E id := by
  intro Y L m b g t h₀ l
  let w := (v.pull t).compose l.obeys
  let z := (u.pull t).compose l.obeys
  let j := k.pull t
  refine r t h₀ w j ?_
  intro Z K n x j₀ x₀ k₀
  let s₀ := t.comp j₀
  let m₀ := h₀.pull j₀
  let f₀ := l.pull j₀
  let z₀ := z.pull j₀
  let t₀ := w.pull j₀
  have e : EqualMap K (a.room.to (m ∘ n)) (b.room.to n)
      (raw (via (d.to m) b g) (π ∘ m) ∘ n) (raw (via (d.to m) b g) (σ ∘ m) ∘ n) :=
    fun j y => p₀ (s₀.comp j) (f₀.obeys.view.maps j y)
  let b₀ := eqPass t₀.src.site z₀.view.maps t₀.view.maps e
  let p₁ := j.pull j₀
  exact k₀ (.refl K) x₀ (m₀.site.stay (.refl _) x₀)
    ⟨_,_,_,_,_,m₀,OpenMap.identity m₀.toInOrder,x₀,x₀.same,z₀,b₀,p₁,
      Includes.stay (s.wk s₀) p₁,h s₀ m₀ f₀⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Retain the reply after changing the decoding in any registered old field. -/

namespace Annotated.Layered.Mahlo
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

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Word)} {l₀ : Family X}

open ObjectTrees
variable {R : Review X}

omit [Recipes] [WithTrees] in
theorem Copy.incoming [Layered.Fits i] (k : Copy E i a c b g f)
    (p : Extend E i b d u v) : Extend E i c d u v := by
  let r := p.link.obeys.dst.site.points
  let s := k.promote.down.src.site.points
  let t := k.promote.down.dst.site.points
  let h := univ E i
  let w := (reflChange (.refl E)).more h t s k.points.rev
  let l := k.promote
  let x := l.down.view
  let z := p.back
  let y := l.start
  have m₀ : MapTo E b.room c.room (raw (via d b v) (via b d u)) :=
    fun r a => z.down.view.maps r (z.start.maps r (y.maps r a))
  have za : Enlarges E i c d (via b d u) (via d b v) :=
    ⟨l.down.compose p.link.obeys,p.back.start.compose l.start,
      fun r a => x.future r (m₀ r a) (y.maps r a) (z.back.forward r (y.maps r a)),
      fun r a => x.future r (y.maps r a) (m₀ r a) (z.back.backward r (y.maps r a))⟩
  refine ⟨p.out.conv (w.atType (funSpace (r.wk h.drop) h.var)),
    p.enter.conv (w.atType (funSpace h.var (r.wk h.drop))),za.relabel ?_ ?_⟩
  · intro Y L m y j a₀
    exact (arrowAlong (r.wk j).same (k.points.rev.pull j) (p.out.same.pull j) a₀.same).conv
      (k.points.rev.pull j)
  · intro Y L m y j a₀
    exact arrowAlong (k.points.rev.pull j) (r.wk j).same (p.enter.same.pull j)
      (a₀.conv (k.points.pull j)).same

omit [Recipes] [WithTrees] in
theorem Act.rebase [Layered.Fits i] (k : Copy E i a c b g f)
    (z₀ : Act E i a b d A R f x u v p)
    (_h : Link E i a b f) (j : Link E i a c g)
    (_s : Form E A (i+1)) (_r : Refund E i a A R) :
    Act E i a c d A R g x u v p := by
  let e₀ := k.incoming z₀.enlarge
  refine ⟨e₀,?_,z₀.menu,z₀.answer⟩
  intro Y L m y l a₀
  let t := k.same l (z₀.enlarge.link.obeys.view.maps l a₀)
  let r := z₀.enlarge.back.down.dst.site.points
  let e := (arrowAlong (r.wk l).same (k.points.rev.pull l)
    (z₀.enlarge.out.same.pull l) a₀.same).conv (k.points.rev.pull l)
  exact ((z₀.aligned l a₀).thenEq t.rev).thenEq
    (arrowAlong (k.points.first.pull l).same (j.obeys.src.site.points.wk l).same
      (j.term.same.pull l) e)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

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

section
/-! Change labels and destination while using the actual projection for the review. -/
variable {R : Review X}

theorem Refund.realise [Deep i] (r : Refund E i a A R) (s : Form E A (i+1))
    (b : Ground E i d) (v : Projection E i a d σ) (k : Ready E i A p)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ∃ η, Projection L i (a.to m) (d.to m) η ∧
        Parallel L (a.room.to m) (d.room.to m) η (σ ∘ m) ∧ R L m (d.to m) η (p ∘ m)) :
    R E id d σ p := by
  refine r (.refl E) b v k ?_
  intro Z K n x l x₀ f
  let d₀ := b.pull l
  let p₀ := k.pull l
  obtain ⟨_,z,t,q⟩ := h l
  exact f (.refl K) x₀ (d₀.site.stay (.refl _) x₀)
    ⟨_,_,_,_,_,d₀,OpenMap.identity d₀.toInOrder,x₀,x₀.same,z,t,p₀,
      Includes.stay (s.wk l) p₀,q⟩

theorem Refund.redirect [Deep i] (r : Refund E i a A R) (s : Form E A (i+1))
    (u : Projection E i a d π) (b : Projection E i d e τ)
    (v : Projection E i a e σ) (z : EqualMap E a.room e.room (raw τ π) σ)
    (k : Ready E i A p) (h : bought i d R π p E id) :
    bought i e R σ p E id := by
  intro Y L m c g t c₀ l
  have r' : Refund L i (a.to m) (A ∘ m) (after R m) := fun j => r (t.comp j)
  refine r'.realise (s.wk t) c₀ ((v.pull t).compose l.obeys) (k.pull t) ?_
  intro Z K n j
  let o := t.comp j
  let t' := (l.pull j).obeys
  let q := (b.pull o).compose t'
  let a₀ := u.pull o
  let y := a₀.compose q.asLink.obeys
  let d₀ := a₀.compose q
  let w := (v.pull o).compose t'
  let p₀ := eqPass q.src.site q.asLink.obeys.view.maps q.view.maps
    (expandGraph q.src.site q.dst.site q.view.maps)
  let p₁ := p₀.aim a₀.view q.asLink.obeys.view.maps q.view.maps
  let p₂ := eqPass a₀.src.site d₀.view.maps w.view.maps
    (fun f x => z (o.comp f) (t'.view.maps f x))
  exact ⟨_,y,p₁.follow p₂ a₀.src.site y.view.maps d₀.view.maps w.view.maps,
    h o (c₀.pull j) q.asLink⟩

end

/-! Change the projection after the answer is available on every target. -/
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

theorem forwardAgain [Deep i] {R₀ : Review X}
    (l : Link E i a d f) (u : Extend E i d e x y)
    (b : Enlarges E i e c unitRow unitRow)
    (p : Refund E i a A R₀) (h : Form E A (i+1)) (k : Ready E i A q)
    (w : Projection E i a e σ) (v₀ : EqualMap E a.room e.room σ (raw (via d e x) (via a d f)))
    (t : bought i c R₀ σ q E id) :
    ∃ x' y', Extend E i d c x' y' ∧
      bought i c R₀ (raw (via d c x') (via a d f)) q E id := by
  let j := u.back
  have g : Enlarges E i d c (via d e x) (via e d y) :=
    ⟨j.down.compose b.down,b.start.compose j.start,j.back⟩
  let z := g.asExtend
  let t₀ := g.down
  let s := l.obeys
  let m := z.link.obeys
  refine ⟨_,_,z,Refund.change p h (w.compose b.down) (s.compose m) ?_ k t⟩
  intro Y L n w r w₀
  let a₀ := s.src.site.points
  let d₀ := s.dst.site.points.wk r
  let h₀ := expandGraph t₀.src.site t₀.dst.site t₀.view.maps r w₀
  exact (v₀ r (b.down.view.maps r w₀)).thenEq
    (arrowEq d₀ (a₀.wk r) (l.term.pull r).same (t₀.view.maps r w₀) h₀.rev)

def Present (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component b₀ m x) f →
    ∃ y u v t, TermAt L y (T ∘ m) ∧ Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) y ∧
      Extend L i (component b₀ m x) (component b₀ m y) u v ∧
      Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t ∧
      ∃ φ, Projection L i (a.to m) (component b₀ m y) φ ∧
        EqualMap L (a.room.to m) (component b₀ m y).room φ
          (raw (via (component b₀ m x) (component b₀ m y) u) (via (a.to m) (component b₀ m x) f)) ∧
        R L m (component b₀ m y) φ t

end LocalFields

end AddressClosure
end Place

end

section
/-! From a present review to an action valid on future projections by registering its refusal. -/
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
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem normalize [Deep i] (r : Reminder E i M a π T b₀ W D C)
    (g : Blocks E i M W B C) (s : View E i i M a.room π)
    (v : Projection E i a d σ)
    (h : Form E A (i+1)) (k : TermAt E f (question i M A))
    (t : Scoped E i M W V C A f) (b : Fits E d.room i H) (b₁ : Travels E d.room H)
    (u : Present E i d T b₀ W B D V A (submit i M (raw σ π) H A f)) :
    Pending E i d T b₀ W B D V A (submit i M (raw σ π) H A f) := by
  intro Y L m x j q₀ x₀ x₁ l
  obtain ⟨y,f₀,f₁,p,y₀,y₁,z,e,_,a₀,u₀,w₀⟩ := u q₀ x₀ x₁ l
  let s₁ := s.pull q₀
  let h₀ := h.wk q₀
  let k₀ := k.pull q₀
  have v₀ := v.pull q₀
  let c := Blocks.receipt (g.pull q₀) s₁.source h₀ k₀ (t.pull q₀) e
  let c₀ := refusalTyped s₁.source h₀ k₀ e.typed
  obtain ⟨y',y'₀,y'₁,e',w'⟩ :=
    Reminder.atProjection (r.pull q₀) s₁ c₀ c y₀ y₁ (v₀.compose a₀)
  let z₀ := s₁.compose v₀.view
  let a₁ := b₁.pull q₀
  have j₀ : Refund L i (d.to m) (A ∘ m)
      (submit i (M.to m) (raw (σ ∘ m) (π ∘ m)) (H ∘ m) (A ∘ m) (f ∘ m)) := (Registering.basis z₀ h₀ k₀).refund (b.pull q₀) a₁
  obtain ⟨_,_,n,o⟩ := forwardAgain l z e' j₀ h₀ e.typed a₀ u₀
    (Understood.promote z₀ a₀ e'.down h₀ k₀ e.typed a₁ w' w₀)
  let b' := l.obeys.compose n.link.obeys
  exact ⟨y',_,_,_,p,y'₀,y'₁,b'.asLink,
    Act.ofBought l n (expandGraph b'.src.site b'.dst.site b'.view.maps) e.typed o,e⟩

end LocalFields
end AddressClosure
end Place

end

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

section
/-! Transport a link in both directions across a change of the filed value. -/
theorem Link.redirect (s : Link E i a d f)
    (g₀ : TermAt E g (line d.room.pt a.room.pt))
    (c : EqualMap E a.room d.room (via a d f) (via a d g)) : Link E i a d g :=
  ⟨g₀,s.obeys.relabel c⟩

namespace LocalFields
open ObjectTrees

structure Transit (E : Base X) (i : Nat) (a b c : Field X) (f g : Obj X) : Prop where
  source : Link E i a b f
  target : Link E i a c g
  forth : Copy E i a b c f g
  back : Copy E i a c b g f

theorem Transit.pull (t : Transit E i a b c f g) (r : Arrow L E m) :
    Transit L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) :=
  ⟨t.source.pull r,t.target.pull r,t.forth.pull r,t.back.pull r⟩

theorem alongTransit [Layered.Fits i] (h : Display E i d T b₀ l₀)
    (u : TermAt E x T) (v : TermAt E y T) (e : EqAt E x y T)
    (p : Link E i a (component b₀ id x) f)
    (g₀ : TermAt E g (line (component b₀ id y).room.pt a.room.pt))
    (w : EqAt E f g (line (component b₀ id y).room.pt a.room.pt)) :
    Transit E i a (component b₀ id x) (component b₀ id y) f g := by
  obtain ⟨l,l₁⟩ := h.changeAge (.refl _) u v e
  obtain ⟨j,j₁⟩ := h.changeAge (.refl _) v u e.rev
  let k := Copy.relink l l₁ p
  let s := k.obeys.src.site
  let t := k.obeys.dst.site
  have c : EqualMap E a.room (component b₀ id y).room (via a (component b₀ id y) f)
      (via a (component b₀ id y) g) :=
    fun e p => arrowEq (t.points.wk e) (s.points.wk e) (w.pull e) p p.same
  refine ⟨p,k.redirect g₀ c,⟨l,l₁,?_⟩,⟨j,j₁,?_⟩⟩
  · intro Y L m b r z
    exact (arrowAlong (l₁.pull r) (s.points.wk r).same (p.term.same.pull r)
      (z.conv (l₁.rev.pull r)).same).thenEq (c r z)
  · intro Y L m b r z
    exact (c r (j.down.view.maps r z)).rev.thenEq
      (arrowAlong (j₁.pull r) (s.points.wk r).same (k.term.same.pull r)
        (z.conv (j₁.rev.pull r)).same)

end LocalFields

end

namespace LocalFields
open ObjectTrees
variable {h p : Family X}

section
/-! Abstract both the filed value and the typed dependent map, with their actual labels. -/
open Office

structure Image (E : Base X) (i : Nat) (I T : Obj X) (a : Field X)
    (b : Field (X × Term)) (W D : Obj X) (h p : Family X) (y g : Obj X) : Prop where
  domain : Form E I i
  result : TermAt E y (line I T)
  filed : Hull.Each domain T W D y
  points : Ground domain.bind i (b.to (interpretation I T y))
  typed : TermAt E g (layouts I a (b.to (interpretation I T y)))
  move : Transit domain.bind i (a.to Prod.fst) (b.to fun z => (z.1,h z))
    (b.to (interpretation I T y)) p (consulted I a (b.to (interpretation I T y)) g)

theorem lambdaImage [Layered.Fits i] (k : Form E I i) (q : Display E i d T b₀ l₀)
    (s : TermAt k.bind h (next T))
    (t : Hull.Has k.bind (next T) (next W) (next D) h)
    (v : Link k.bind i (a.to Prod.fst) (b₀.to fun z => (z.1,h z)) p) :
    Image E i I T a b₀ W D h p (funOf I T h)
      (abs I (line (b₀.to (interpretation I T (funOf I T h))).room.pt (next a.room.pt)) p) := by
  let z := funLam k q.form s
  have u : EqAt k.bind h (call (next I) (next T) (next (funOf I T h)) Prod.snd) (next T) :=
    (Script.beta (k.wk k.drop) ((q.form.wk k.drop).wk (k.drop.pair k))
      (s.pull (k.drop.pair k)) k.var).rev
  let y₀ := use (k.wk k.drop) (q.form.wk k.drop) (z.pull k.drop) k.var
  let j := q.atSite k.drop y₀
  obtain ⟨c,l,e⟩ := t
  let q₁ := q.pull k.drop
  obtain ⟨u₀,e₀⟩ := q₁.changeAge (.refl _) s y₀ u
  let l' := Copy.relink u₀ e₀ v
  let ty := (funSpace j.site.points l'.obeys.src.site.points).level (Nat.max_self i)
  let g₀ := Script.lambda k ty l'.term
  let g₁ := applyTerm (k.wk k.drop) (ty.wk (k.drop.pair k)) (g₀.pull k.drop) k.var
  have w : EqAt k.bind p (consulted I a (b₀.to (interpretation I T (funOf I T h)))
      (abs I (line (b₀.to (interpretation I T (funOf I T h))).room.pt (next a.room.pt)) p)) (line
      (b₀.to (interpretation I T (funOf I T h))).room.pt (next a.room.pt)) :=
    (Script.beta (k.wk k.drop) (ty.wk (k.drop.pair k))
      (l'.term.pull (k.drop.pair k)) k.var).rev
  exact ⟨k,z,⟨_,l,e.thenEq u⟩,j,g₀,alongTransit q₁ s y₀ u v g₁ w⟩

end

section
/-! Relay a directory along an internal map and recover each displayed projection. -/
variable {R : Rate X} {s : Twin X}

structure Relay (E : Base X) (i : Nat) (a : Field X)
    (T : Obj X) (b : Field (X × Term)) (I V W D : Obj X)
    (h p : Family X) (x y g : Obj X) : Prop where
  width : Form E I i
  current : TermAt E x (line I V)
  files : TermAt E y (line I T)
  filed : Hull.Each width T W D y
  links : TermAt E g (layouts I a (b.to (interpretation I T y)))
  holds : Ground width.bind i (b.to (interpretation I T y))
  moves : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    TermAt L u (I ∘ m) →
    let z := call (I ∘ m) (V ∘ m) (x ∘ m) u
    Transit L i (a.to m) (component b m (index h m z)) (component b m (call (I ∘ m) (T ∘ m) (y ∘ m) u))
      (index p m z) (index (consulted I a (b.to (interpretation I T y)) g) m u)

theorem relay [Layered.Fits i] (k : Directory E i a T b₀ W D V h p)
    (d₁ : Display E i d T b₀ l₀) (u : Form E I i)
    (s : TermAt E x (line I V)) :
    ∃ y g, Relay E i a T b₀ I V W D h p x y g := by
  let m := along u.drop k.form (use (u.wk u.drop) (k.form.wk u.drop) (s.pull u.drop) u.var)
  obtain ⟨z,v,f⟩ := k.filed
  let w := lambdaImage (h:=h ∘ interpretation I V x) (p:=p ∘ interpretation I V x)
    (D:=D) (W:=W) u d₁ (k.current.pull m)
    ⟨z ∘ interpretation I V x,v.pull m,f.pull m⟩ (k.link.pull m)
  exact ⟨_,_,u,s,w.result,w.filed,w.typed,w.points,fun r t => w.move.pull (along r u t)⟩

theorem Relay.opened (l : Relay E i a T b₀ I V W D h p x y g)
    (u : Ground E i a) {f : Obj X} (f₀ : TermAt E f I)
    (c : Copy E i a a (component b₀ id (index h id (call I V x f)))
      (graph a.room a.room unitRow) (index p id (call I V x f))) :
    Office E i a I (b₀.to (interpretation I T y)) (consulted I a (b₀.to (interpretation I T y)) g) := by
  let b := l.moves (.refl E) f₀
  let j := l.moves l.width.drop l.width.var
  exact ⟨u,l.width,⟨_,f₀,c.seq b.forth⟩,l.holds,j.target⟩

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
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X} {s : Twin X}

section
/-! Read the selected actions back along each prefix after the two changes of labels. -/
omit [Recipes] [WithTrees] in
theorem Relay.paid [Deep i] (k : Directory E i a T b₀ W D V h p)
    (r : Form E I i) (v : TermAt (r.wk k.form.drop).bind s (again V))
    (x₀ : TermAt E z V)
    (l : Relay E i a T b₀ (Trails.list i I) V W D h p (Trails.path i i I V z s) y g)
    (u : Drives E i a b₀ W B C A I V h p R s)
    (k₀ : Form E A (i+1)) (v₀ : Reusable E i a A I R) :
    PaidAlong E i a A I R W B C (Trails.list i I)
      (b₀.to (interpretation (Trails.list i I) T y)) (consulted (Trails.list i I) a (b₀.to (interpretation (Trails.list i I) T y)) g) (consTrail i I) := by
  intro Y L m t j₀ t₀ e x
  let b := (Trails.listAt r).wk t₀
  let h' := use b (k.form.wk t₀) (l.current.pull t₀) e
  let d := Trails.consAt (r.wk t₀) e x
  let e' := use b (k.form.wk t₀) (l.current.pull t₀) d
  let a₁ := l.moves t₀ e
  let a₂ := l.moves t₀ d
  let q := Trails.continueAfter r k.form v x₀ t₀ e x
  obtain ⟨u',v',w,j',p⟩ := u t₀ h' x e' q.rev
  let w' := j'.rebase a₁.back a₁.source a₁.target (k₀.wk t₀) (v₀ t₀ x)
  exact ⟨_,_,_,w'.copy a₂.forth a₁.target,p⟩

def Streaming (E : Base X) (i : Nat) [Deep i] (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) : Prop :=
  ∃ y g q, TermAt E y (line (Trails.list i I) T) ∧
    (∃ h : Form E I i, Hull.Each (Trails.listAt h) T W D y) ∧
    TermAt E g (layouts (Trails.list i I) a (d.to (interpretation (Trails.list i I) T y))) ∧
    Running E i a A I R (Trails.list i I) (d.to (interpretation (Trails.list i I) T y))
      (consulted (Trails.list i I) a (d.to (interpretation (Trails.list i I) T y)) g) (consTrail i I) q ∧ Recorded E i W B C A q

end

section
/-! Combine the transitions and recover one recorded payment over the paths. -/
theorem stream [Deep i] (d₁ : Display E i d T b₀ l₀) (s : TermAt E D (line W T))
    (w : Basis E i W B) (x₀ : TermAt E x T) (x₁ : Hull.Has E T W D x)
    (j : Form E I i) (l : Internal E i W B I) (h₀ : Form E A (i+1))
    (u : Declared E i (component b₀ id x) T b₀ W B D C A I R)
    (r : Reusable E i (component b₀ id x) A I R) :
    Streaming E i (component b₀ id x) T b₀ W B D C A I R := by
  let g := d₁.atSite (.refl E) x₀
  obtain ⟨V,h,p,k⟩ := directory d₁ g.toInOrder w.small s
  obtain ⟨z,z₀,v⟩ := k.embed (.refl _) x₀ x₁ (.unit g.toInOrder)
  obtain ⟨s,s₀,c⟩ := power k j u
  let q := Trails.pathAt j k.form s₀ z₀
  obtain ⟨y,f,m⟩ := relay k d₁ (Trails.listAt j) q
  let t := Trails.emptyAt j
  let b := v (.refl _) (use (Trails.listAt j) k.form q t)
    (Trails.startAt j k.form s₀ z₀).rev
  let o := m.opened g t b
  obtain ⟨_,f,p⟩ := atTrails w j l h₀ o (m.paid k j s₀ z₀ c h₀ r)
  exact ⟨_,_,_,m.files,⟨j,m.filed⟩,m.links,f,p⟩

end

section
/-! Read the joint result in its copied field using the actual paid map. -/
def Credited (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) :=
  ∃ y u v q, TermAt E y T ∧ Hull.Has E T W D y ∧
    Extend E i a (component b₀ id y) u v ∧ Recorded E i W B C A q ∧
    Wages E i (component b₀ id y) I R (via a (component b₀ id y) u) q

omit [Recipes] [WithTrees] in
theorem assembledWork [Deep i] {p : Obj X} (z : Projection E i d a π) (R₀ : Reusable E i a A I R)
    (k : Form E A (i+1))
    (b : Ground E i e) (h : Enlarges E i a e σ τ)
    (u : Recorded E i W B C A p)
    (w : Wages E i e I R σ p)
    (p₀ : ∀ {f : Obj X}, Link E i d e f → Stored E i d T b₀ l₀ W D e f) :
    Credited E i a T b₀ W B D C A I R := by
  let n := h.asExtend
  obtain ⟨y,f,g,c⟩ := p₀ (z.compose h.down).asLink
  let c₀ := c (.refl E) f f.same
  refine ⟨_,_,_,_,f,g,c₀.inherits n,u,?_⟩
  intro Y L m j r j₀
  have e₀ : EqualMap E a.room e.room σ (via a e (graph a.room e.room σ)) :=
    EqualMap.rev (expandGraph h.down.src.site b.site h.down.view.maps)
  intro Z₀ K₀ n₀ x₁ l₁ μ p₁ h₁
  refine Refund.redirect (R:=task R m j) (R₀ r j₀) (k.wk r) (h.down.pull r)
    (c₀.promote.down.pull r) ((c₀.inherits n).link.obeys.pull r) ?_ (u.typed.pull r) (w r j₀) μ p₁ h₁
  intro Z K n₀ x₀ l t
  let s := r.comp l
  exact (e₀ s (c₀.promote.down.view.maps s t)).thenEq (c₀.forth n s t)

theorem gathering [Deep i] (d₁ : Display E i d T b₀ l₀) (s : TermAt E D (line W T))
    (w : Basis E i W B) (x₀ : TermAt E x T) (x₁ : Hull.Has E T W D x)
    (j : Form E I i) (l : Internal E i W B I) (h₀ : Form E A (i+1))
    (u : Declared E i (component b₀ id x) T b₀ W B D C A I R)
    (r : Reusable E i (component b₀ id x) A I R)
    (q : Combines E i d T b₀ l₀ W B D) :
    Credited E i (component b₀ id x) T b₀ W B D C A I R := by
  obtain ⟨_,_,_,u₁,⟨_,u₂⟩,g,u₃,b⟩ := stream d₁ s w x₀ x₁ j l h₀ u r
  obtain ⟨_,_,_,_,_,p,v⟩ := q (.refl E) x₀ x₁ j l u₁ u₂ g u₃
  exact assembledWork (d₁.atLink (.refl E) x₀).obeys r h₀ p.complete p.start b (p.wages r) v

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

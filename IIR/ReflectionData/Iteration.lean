module

public import IIR.ReflectionData.Program

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

section
/-! Handle every actual layout over a registered family of stages. Each witness remains an open derivation. -/
variable {p : Family X} {b : Field (X × Term)}

omit [Recipes] [WithTrees] in
theorem Code.layouts [Deep i] (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) (k : Form E I i)
    (x₀ : TermAt E x T) (y₀ : TermAt E y (line (Trails.list i I) T)) :
    Code E i O (fun L m W v => ∀ {g},
      TermAt L g (LocalFields.layouts (Trails.list i (I ∘ m))
        (component b m (x ∘ m)) (b.to ((changed m) ∘ interpretation (Trails.list i (I ∘ m)) (T ∘ m) (y ∘ m)))) →
      Preserved L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m) W
        (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) v) (component b m (x ∘ m)) (Trails.list i (I ∘ m)) (I ∘ m)
        (b.to ((changed m) ∘ interpretation (Trails.list i (I ∘ m)) (T ∘ m) (y ∘ m))) (consulted (Trails.list i (I ∘ m)) (component b m (x ∘ m))
        (b.to ((changed m) ∘ interpretation (Trails.list i (I ∘ m)) (T ∘ m) (y ∘ m))) g) (consTrail i (I ∘ m))) := by
  let d := h.atSite (.refl E) x₀
  let z := Trails.listAt k
  let e := h.atSite z.drop (use (z.wk z.drop) (h.form.wk z.drop) (y₀.pull z.drop) z.var)
  let u := layoutsForm z d e
  let r := u.drop
  exact Code.input t.big u
    (Code.filled (t.pull r) (h.pull r) (a₀.pull r) (k.wk r) (d.pull r)
      (e.pull (r.pair z)) u.var)

def Combines (E : Base X) (i : Nat) [Deep i] (a : Field X) (T : Obj X) (b : Field (X × Term))
    (p : Family X) (W B D : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v y g : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    (h : Form L v i) → Internal L i (W ∘ m) (B ∘ m) v →
    TermAt L y (line (Trails.list i v) (T ∘ m)) →
    Hull.Each (Trails.listAt h) (T ∘ m) (W ∘ m) (D ∘ m) y →
    TermAt L g (layouts (Trails.list i v)
      (component b m x) (b.to ((changed m) ∘ interpretation (Trails.list i v) (T ∘ m) y))) →
    Preserved L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m) (W ∘ m) (D ∘ m)
      (component b m x) (Trails.list i v) v (b.to ((changed m) ∘ interpretation (Trails.list i v) (T ∘ m) y))
      (consulted (Trails.list i v) (component b m x)
        (b.to ((changed m) ∘ interpretation (Trails.list i v) (T ∘ m) y)) g) (consTrail i v)

omit [Recipes] [WithTrees] in
theorem Code.combines [Deep i] (k : Port E i O (hold (U i)) B u)
    (t : Port E i O T D f) (h : Display E i a T b p)
    (a₀ : InOrder E i a) :
    Code E i O (fun L m W v =>
      Combines L i (a.to m) (T ∘ m) (b.to (changed m)) (p ∘ changed m) W
        (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) v) (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) v)) := by
  let x := t.target
  let y := k.target.wk x.drop
  have j : Form y.bind Prod.snd i := y.var
  let r := x.drop.comp y.drop
  let z := Hull.famTy (x.wk r) (Trails.listAt j)
  let l := r.comp z.drop
  let c := Code.layouts (t.pull l) (h.pull l) (a₀.pull l) (j.wk z.drop)
    (x.var.pull (y.drop.comp z.drop)) z.var
  let o := Code.prev t (Code.prev (k.pull x.drop)
    (Code.many (t.pull r) (Trails.listAt j) c))
  refine o.deduce ?_
  intro Y L m W v _ _ g₀ Z K n q q₀ w w₀ r x₀ v₀ v₁ v₂ v₃ v₄ v₅
  exact g₀ r x₀ v₀ v₁ v₂ (Trails.listAt v₁) v₃ v₄ v₅

end

section
/-! The common signature supports the registered requests and every trail layout on the same carrier. -/
variable {F : Obj X}

structure Clock (E : Base X) (i : Nat) [Deep i] (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B A C D F : Obj X) (R : Rate X) : Prop
    extends RegisterList E i a T d l W B A C D F R where
  joint : Combines E i a T d l W B D

omit [WithTrees] in
theorem Clock.pull [Deep i] (h : Clock E i a T d₀ o W B A C D F R) (r : Arrow L E m) :
    Clock L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
      (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (F ∘ m) (rateAt R m) :=
  ⟨h.toRegisterList.pull r,fun u => h.joint (r.comp u)⟩

theorem Slots.clock [Deep i] (p : Slots E i O F T B A C D) (k : Display E i a T d₀ o)
    (s₀ : Ground E i a) (r : Team E i a (Name i F) (Name i F) R) :
    Code E i O (fun L m W y =>
      Clock L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W
          (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
          (Canopy.chain W (O ∘ m) (Name i (F ∘ m)) (A ∘ m) y)
          (Canopy.chain W (O ∘ m) (F ∘ m) (C ∘ m) y)
          (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
        (F ∘ m) (rateAt R m)) := by
  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,l⟩ := p.whenAt
  let g := Code.combines a₀ l k s₀.toInOrder
  exact (Code.both p.output (p.roster k s₀ r) g).deduce fun _ _ h =>
    ⟨(h (.refl _)).1,(h (.refl _)).2⟩

end

end LocalFields
end AddressClosure
end Place

end

section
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
/-! Each clock response already provides the link retained by a pending request. -/
variable {F : Obj X}

omit [WithTrees] in
theorem Clock.supply [Deep i] (c : Clock E i a T b₀ l₀ W B A C D F R)
    (z : TermAt E x (Name i F)) (w : Hull.Has E (Name i F) W A x) :
    Pending E i a T b₀ W B D A (Name i F) (task R id x) := by
  intro Y L m t f r t₀ k v
  obtain ⟨y,h,e⟩ := w
  obtain ⟨_,_,_,_,g,p,u,s⟩ := c.serve r (z.pull r) ⟨_,h.pull r,e.pull r⟩ t₀ k v
  exact ⟨_,_,_,_,_,g,p,c.display.atLink r g,u,s⟩

end

section
/-! Store the tested guard in a field on the same underlying room. -/
open Guard
variable {F O : Obj X}

def Understood (E : Base X) (i : Nat) (M : Room X) (d e : Field X)
    (π : Place.Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : Field Y} {σ : Place.Row Y},
    Arrow L E m → Ground L i q → Projection L i (e.to m) q σ →
    Kept L (d.room.to m) q.room σ i i
      (meaning i (M.to m) (d.room.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) q.room (raw σ (π ∘ m)) (x ∘ m))

omit [WithTrees] in
theorem Understood.pull (v : Understood E i M d e π x) (r : Arrow L E m) :
    Understood L i (M.to m) (d.to m) (e.to m) (π ∘ m) (x ∘ m) :=
  fun s => v (r.comp s)

omit [WithTrees] in
theorem Understood.relay {b : Field X} (v : Understood E i M d e π x)
    (t : Projection E i e b unitRow) : Understood E i M d b π x :=
  fun s h k => v s h ((t.pull s).compose k)

theorem rememberSeed [Deep i] (u : View E i i M d.room π) (t : Ground E i d)
    (x₀ : TermAt E x (localNames i M)) :
    ∃ e, Ground E i e ∧ Enlarges E i d e unitRow unitRow ∧
      Understood E i M d e π x := by
  obtain ⟨c,l,q,f⟩ := Guard.register u x₀
  let b : Bank E i d.room d.cases := ⟨t.site,t.quoted,t.dense⟩
  obtain ⟨v,g,b₁,j,h,_⟩ := b.three ⟨t.site,l,q⟩ b
  let e : Field X := ⟨d.room,v⟩
  have h₀ : Ground E i e := ⟨g.order,t.name,b₁⟩
  let s := Enlarges.refl t.toInOrder
  refine ⟨e,h₀,⟨⟨t.toInOrder,g.order,s.down.view,j⟩,s.start,s.back⟩,?_⟩
  intro Y L m d' σ r z k
  exact f r z k.view (Carry.seq (Refines.under h r) k.passage k.view.maps)

end

end LocalFields
end AddressClosure
end Place

end

section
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
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

section
/-! Close the recorded guards under refusal along a recorded family. -/
def Blocks (E : Base X) (i : Nat) (M : Room X) (W B C : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {I g : Obj Y}, Arrow L E m →
    (k : Form L I i) → Internal L i (W ∘ m) (B ∘ m) I →
    TermAt L g (line I (localNames i (M.to m))) →
    Hull.Each k (localNames i (M.to m)) (W ∘ m) (C ∘ m) g →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
      (plainFamily i (family i (M.pt ∘ m)) (bright i (M.to m)) I g)

theorem Code.plainRow [Deep i] (k : Port E i O (hold (U i)) B u)
    (q : Port E i O (localNames i M) C x) (s : Site E i M) :
    Code E i O (fun L m W z =>
      Blocks L i (M.to m) W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) z) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) z)) := by
  let a := k.target
  have j : Form a.bind Prod.snd i := a.var
  let b := q.pull a.drop
  let v := Hull.famTy b.target j
  let r := a.drop.comp v.drop
  let h := (localWords (s.pull r)).syntaxTy
  let l := j.wk v.drop
  let z := VTree.make h l (ignoreAt l h (alwaysOn (s.pull r)).typed) v.var
  let c := Code.prev k (Code.many b j (Code.birth (b.pull v.drop) z))
  refine c.deduce ?_
  intro Y L m W y _ _ e Z K n I g p₀ k₀ k₁ f₀ f₁
  exact e p₀ k₀ k₁ k₀ f₀ f₁

theorem Slots.blocks [Deep i] (p : Slots E i O (localNames i M) T B A C D) (s : Site E i M) :
    Code E i O (fun L m W z =>
      Blocks L i (M.to m) W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) z) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) z)) := by
  obtain ⟨_,j⟩ := p.branch
  obtain ⟨_,v⟩ := p.entry
  exact Code.plainRow j v s

end

section
/-! Attach an interpreted guard to each actually registered field and link. -/
def Remembered (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π : Place.Row X)
    (T : Obj X) (b : Field (X × Term)) (W D x : Obj X) :=
  ∃ y, TermAt E y T ∧ Hull.Has E T W D y ∧
    Enlarges E i d (component b id y) unitRow unitRow ∧
    Understood E i M d (component b id y) π x

omit [Recipes] [WithTrees] [WithComputation] in
theorem Enlarges.stacked (r : Enlarges E i b c unitRow unitRow)
    (s : Enlarges E i c d unitRow unitRow) : Enlarges E i b d unitRow unitRow :=
  ⟨r.down.compose s.down,s.start.compose r.start,r.back⟩

theorem Code.inSite [Deep i] (p : Port E i O T D v) (h : Display E i a T b₀ l₀)
    (s : Ground E i d) (u : View E i i M d.room π)
    (l : Link E i a d f) (z : TermAt E x (localNames i M)) :
    Code E i O (fun L m W y =>
      Remembered L i (M.to m) (d.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
        W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y) (x ∘ m)) := by
  obtain ⟨b,g,r,k⟩ := rememberSeed u s z
  let l' := (l.obeys.compose r.down).asLink
  refine (Code.adopt p h g l').deduce ?_
  intro Y L m W y e _ H'
  obtain ⟨x,t₀,f₀,c⟩ := H' (.refl _)
  let j := c (.refl L) t₀ t₀.same
  exact ⟨_,t₀,f₀,Enlarges.stacked (r.pull e) j.promote,
    Understood.relay (Understood.pull k e) j.promote.down⟩

def attention (i : Nat) (M : Room X) (d : Field X) (π : Place.Row X)
    (T : Obj X) (b₀ : Field (X × Term)) (O D x : Obj X) : Postcondition X :=
  fun L m W y => Remembered L i (M.to m) (d.to m) (π ∘ m) (T ∘ m)
    (b₀.to (changed m)) W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y) (x ∘ m)

theorem Code.rememberAt [Deep i] (p : Port E i O T D v) (h : Display E i a T b₀ l₀)
    (s : Ground E i d) (t : InOrder E i a) (u : View E i i M a.room π)
    (z : TermAt E x (localNames i M)) :
    Code E i O (fun L m W y =>
      ∀ {f}, Link L i (a.to m) (d.to m) f →
      Remembered L i (M.to m) (d.to m) (raw (AddressClosure.via (a.to m) (d.to m) f) (π ∘ m)) (T ∘ m)
        (b₀.to (changed m)) W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y) (x ∘ m)) := by
  apply Code.via (P:=fun L m f W y =>
      Remembered L i (M.to m) (d.to m) (raw (AddressClosure.via (a.to m) (d.to m) f) (π ∘ m)) (T ∘ m)
        (b₀.to (changed m)) W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y) (x ∘ m)) p.big t s
  intro Y L m f r k
  change Code _ _ _ (attention i (M.to m) (d.to m) (raw (AddressClosure.via (a.to m) (d.to m) f) (π ∘ m)) (T ∘ m)
    (b₀.to (changed m)) (O ∘ m) (D ∘ m) (x ∘ m))
  exact inSite (p.pull r) (h.pull r) (s.pull r)
    ((u.pull r).compose k.obeys.view) k (z.pull r)

end

section
/-! Use both registered antecedents in the finite rule signature. -/
def Reminder (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (T : Obj X) (b : Field (X × Term)) (W D C : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u t f : Obj Y},
    Arrow L E m → TermAt L u (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) u →
    TermAt L t (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) t →
    Link L i (a.to m) (component b m t) f →
      Remembered L i (M.to m) (component b m t) (raw (via (a.to m) (component b m t) f) (π ∘ m))
        (T ∘ m) (b.to (changed m)) (W ∘ m) (D ∘ m) u

theorem Code.remember [Deep i] (v : Port E i O (localNames i M) C x) (j : Port E i O T D y)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W z => Reminder L i (M.to m) (a.to m) (π ∘ m)
      (T ∘ m) (b₀.to (changed m)) W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) z) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) z)) := by
  let s := v.target
  let d := j.target.wk s.drop
  let r := s.drop.comp d.drop
  let b := Code.rememberAt (j.pull r) (h.pull r)
    (h.atSite r d.var) (t.pull r) (u.pull r) (s.var.pull d.drop)
  refine (Code.prev v (Code.prev (j.pull s.drop) b)).deduce ?_
  intro Y L m W z _ _ h' Z K n u t f j t₀ w₀ z₀ z₁ g
  exact h' j t₀ w₀ z₀ z₁ g

theorem Slots.reminder [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W z => Reminder L i (M.to m) (a.to m) (π ∘ m)
      (T ∘ m) (b₀.to (changed m)) W (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) z) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) z)) := by
  obtain ⟨_,c⟩ := p.entry
  obtain ⟨_,v⟩ := p.whenAt
  exact Code.remember c v h t u

end

end LocalFields
end AddressClosure
end Place

end

section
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

section
/-! Move guard transport to a projection via mutual accessibility of its images. -/
theorem Understood.along [Deep i] (h : Understood E i M d e π t)
    (u : View E i i M d.room π) (v : View E i i M d.room σ)
    (j : View E i i d.room e.room unitRow)
    (p : Parallel E M d.room π σ) (k : TermAt E t (localNames i M)) :
    Understood E i M d e σ t := by
  intro Y L m q θ r g a₀
  let f := (j.pull r).compose a₀.view
  let s := u.pull r
  let z := v.pull r
  let y := k.pull r
  have p' : Parallel L (M.to m) q.room
      (raw θ (π ∘ m)) (raw θ (σ ∘ m)) :=
    ⟨fun n w => p.forward (r.comp n) (f.maps n w),
     fun n w => p.backward (r.comp n) (f.maps n w)⟩
  exact f.revise (h r g a₀) (fixed (Guard.along z) y)
    (fixed (Guard.along (z.compose f)) y)
    (fun c k => parallelMeaning s z (p.pull r) y c k)
    (fun c k => parallelMeaning (s.compose f) (z.compose f) p' y c k)

theorem Reminder.atProjection [Deep i] (h : Reminder E i M a π T b₀ W D C)
    (s : View E i i M a.room π) (f : TermAt E x (localNames i M))
    (l : Hull.Has E (localNames i M) W C x) (t₀ : TermAt E t T)
    (k : Hull.Has E T W D t) (p : Projection E i a (component b₀ id t) σ) :
    Remembered E i M (component b₀ id t) (raw σ π) T b₀ W D x := by
  let b := p.asLink
  obtain ⟨y,y₀,z,j,u⟩ := h (.refl _) f l t₀ k b
  let v := b.obeys.view
  let q := eqPass p.src.site v.maps p.view.maps (expandGraph p.src.site p.dst.site p.view.maps)
  exact ⟨y,y₀,z,j,Understood.along u (s.compose v) (s.compose p.view) j.down.view
    (q.aim s v.maps p.view.maps) f⟩

end

section
/-! Record the refusal of each accepted menu in the same guard table. -/
open Registering

def Scoped (E : Base X) (i : Nat) (M : Room X) (W V C A f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → Hull.Has L (A ∘ m) (W ∘ m) (V ∘ m) x →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) (call (A ∘ m) (localNames i (M.to m)) (f ∘ m) x)

omit [WithTrees] in
theorem Scoped.pull (u : Scoped E i M W V C A f) (r : Arrow L E m) :
    Scoped L i (M.to m) (W ∘ m) (V ∘ m) (C ∘ m) (A ∘ m) (f ∘ m) :=
  fun k => u (r.comp k)

omit [WithTrees] in
theorem Blocks.pull (u : Blocks E i M W B C) (r : Arrow L E m) :
    Blocks L i (M.to m) (W ∘ m) (B ∘ m) (C ∘ m) := fun k => u (r.comp k)

omit [WithTrees] in
theorem Reminder.pull (h : Reminder E i M a π T b₀ W D C) (r : Arrow L E m) :
    Reminder L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (D ∘ m) (C ∘ m) := fun k => h (r.comp k)

theorem Blocks.receipt [Deep i] (u : Blocks E i M W B C) (s : Site E i M)
    (h : Form E A (i+1)) (b : TermAt E f (question i M A))
    (l : Scoped E i M W V C A f) (k : Recorded E i W B V A q) :
    Hull.Has E (localNames i M) W C (refusal i M A f q) := by
  let g := arity h k.typed
  refine u (.refl _) g k.width (listedTyped s h b k.typed) ?_
  let c := k.pull g.drop
  let y := itemAt (h.wk g.drop) c.typed g.var
  have t := l g.drop y (k.slots g.drop g.var)
  exact transfer t (listedBeta (s.pull g.drop) (h.wk g.drop)
    (b.pull g.drop) c.typed g.var).rev

end

section
/-! Read the submitted refusal along a projection and retain the old answer. -/
open Registering

theorem Understood.promote [Deep i] (u : View E i i M a.room π)
    (k : Projection E i a d σ) (v : Projection E i d e unitRow)
    (s : Form E A (i+1)) (z : TermAt E f (question i M A)) (t : Ready E i A q)
    (g : Travels E a.room H)
    (c : Understood E i M d e (raw σ π) (refusal i M A f q))
    (h : submit i M π H A f E id d σ q) :
    bought i e (submit i M π H A f) σ q E id := by
  intro Y L m b p r b₀ l Z K n w j w₀ f₀ x₀
  let a₀ := ((v.pull r).compose l.obeys).view
  let y := (u.compose k.view).pull r
  have t₀ := (refusalOn (y.compose a₀) (s.wk r) (z.pull r) (t.pull r) j w₀).mpr x₀
  let o := c r b₀ l.obeys
  let x := (o.agrees j w₀).mpr t₀
  refine (a₀.pull j).run (o.before.typed.pull j) w₀ x ?_
  intro T U p' w' r' v' wv t'
  let s₁ := j.comp r'
  let s₂ := r.comp s₁
  let y₀ := a₀.maps s₁ v'
  let h₀ := (refusalOn y (s.wk r) (z.pull r) (t.pull r) s₁ y₀).mp t'
  have a' : Has U (reject i M d.room (raw σ π) A f q ∘ (m ∘ (n ∘ p')))
      (atW (via (e.to m) b p ∘ n ∘ p') w') := by
    rw [moveReject]
    rw [moveReject] at h₀
    exact h₀
  let m₀ := k.view.maps s₂ y₀
  let d' := k.compose ((v.pull (.refl _)))
  let q₁ := ((d'.pull r).compose l.obeys).view
  have k' := g s₂ (q₁.maps s₁ (w₀.pull r')) m₀
    (q₁.future s₁ (w₀.pull r') v' wv) (f₀.pull r')
  exact a₀.finish s₁ v' (h s₂ y₀ k' a')

end

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

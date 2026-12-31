module

public import IIR.ReflectionData.Merging

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
/-! Pair and compose projections without imposing an identity between their codes. -/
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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
namespace Port

theorem fields {a b : Family X} (o : Form E O (i+1)) (h : Form E A (i+1))
    (u : TermAt o.bind a (next A)) (v : TermAt h.bind b (next O))
    (j : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → EqAt L (fun z => a (m z,b (m z,x z))) x (A ∘ m)) :
    Port E i O A (funOf O A a) (funOf A O b) := by
  refine ⟨o,h,funLam o h u,funLam h o v,?_⟩
  intro Y L m x r x₀
  let t := use (h.wk r) (o.wk r) ((funLam h o v).pull r) x₀
  let e := beta (h.wk r) ((o.wk r).wk (h.wk r).drop) (v.pull (r.pair h)) x₀
  let b₀ := v.pull (along r h x₀)
  let d := arrowEq (o.wk r) (h.wk r) ((funLam o h u).pull r).same t e
  let w := beta (o.wk r) ((h.wk r).wk (o.wk r).drop) (u.pull (r.pair o)) b₀
  exact d.thenEq (w.thenEq (j r x₀))

theorem across (p : Port E i O A f g) (s : Port E i A B u v) :
    Port E i O B (ObjectTrees.chain O A B u f) (ObjectTrees.chain B A O g v) := by
  refine ⟨p.big,s.target,VTree.compose p.big p.target s.target s.pick p.pick,
    VTree.compose s.target s.big p.big p.put s.put,?_⟩
  intro Y L m x r x₀
  let h := p.pull r
  let k := s.pull r
  let x₁ := use k.target h.target k.put x₀
  let x₂ := use k.target h.big
    (VTree.compose k.target k.big h.big h.put k.put) x₀
  let x₃ := use h.big h.target h.pick x₂
  let a₀ := VTree.composeBeta k.target k.big h.big h.put k.put x₀
  let e := (arrowEq h.big h.target h.pick.same x₂ a₀).thenEq (h.back (.refl _) x₁)
  exact (VTree.composeBeta h.big k.big k.target k.pick h.pick x₂).thenEq
    ((arrowEq k.big k.target k.pick.same x₃ e).thenEq (s.back r x₀))

def pair (i : Nat) (A B : Obj X) : Obj X :=
  fun z => (times (i+1) (i+1) (A z) (B z)).ty

theorem left [Deep i] (h : Form E A (i+1)) (k : Form E B (i+1)) (v₀ : TermAt E v B) :
    ∃ f g, Port E i (pair i A B) A f g := by
  let t := (timesForm h k).level (Nat.max_self _)
  let u := project (h.wk t.drop) (k.wk t.drop) t.var
  let w := pairOf (h.wk h.drop) (k.wk h.drop) h.var (v₀.pull h.drop)
  refine ⟨_,_,fields t h u w ?_⟩
  intro Y L m x r x₀
  exact firstBeta (h.wk r) (constant (h.wk r) (k.wk r)) x₀
    ((v₀.pull r).conv (constBeta (h.wk r) x₀ (k.wk r)).rev)

theorem right [Deep i] (h : Form E A (i+1)) (k : Form E B (i+1)) (u₀ : TermAt E u A) :
    ∃ f g, Port E i (pair i A B) B f g := by
  let t := (timesForm h k).level (Nat.max_self _)
  let a := h.wk t.drop
  let b := k.wk t.drop
  let u := (proj₂ a (constant a b) t.var).conv (constBeta a (project a b t.var) b)
  let w := pairOf (h.wk k.drop) (k.wk k.drop) (u₀.pull k.drop) k.var
  refine ⟨_,_,fields t k u w ?_⟩
  intro Y L m x r x₀
  let e := constBeta (h.wk r) (u₀.pull r) (k.wk r)
  exact (secondBeta (h.wk r) (constant (h.wk r) (k.wk r)) (u₀.pull r)
    (x₀.conv e.rev)).conv e

end Port
end LocalFields
end AddressClosure
end Place

end

section
open Canopy (Recipes WithTrees)

section
/-! Four projections of one large output, split using actual terms in the other slots. -/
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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
variable {F : Obj X}

structure Slots (E : Base X) (i : Nat) (O F T B A C D : Obj X) : Prop where
  branch : ∃ p, Port E i O (hold (U i)) B p
  title : ∃ p, Port E i O (Name i F) A p
  entry : ∃ p, Port E i O F C p
  whenAt : ∃ p, Port E i O T D p

namespace Slots

omit [WithTrees] in
theorem output (p : Slots E i O F T B A C D) : Form E O (i+1) :=
  p.entry.elim fun _ h => h.big

theorem allocate [Charged 0] [Deep i] (a : Form E F (i+1)) (k : Form E T (i+1))
    (y₀ : TermAt E y F) (z₀ : TermAt E z T) :
    ∃ O B A C D, Slots E i O F T B A C D := by
  let h := univ E i
  let j := VTree.names a
  let j₀ := VTree.Guard.vacantAt a
  obtain ⟨_,_,p⟩ := Port.left h j j₀
  obtain ⟨_,_,q⟩ := Port.right h j (Script.one E i)
  obtain ⟨_,_,r⟩ := Port.left a k z₀
  obtain ⟨_,_,s⟩ := Port.right a k y₀
  obtain ⟨_,_,u⟩ := Port.left p.big s.big (pairOf a k y₀ z₀)
  obtain ⟨_,_,v⟩ := Port.right p.big s.big (pairOf h j (Script.one E i) j₀)
  exact ⟨_,_,_,_,_,⟨_,u.across p⟩,⟨_,u.across q⟩,⟨_,v.across r⟩,⟨_,v.across s⟩⟩

end Slots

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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
variable {F : Obj X}

section
/-! Register all actual children, tests and arities in the same carrier as the parent. -/
structure Branches (E : Base X) (i : Nat) (W B A C F : Obj X) : Prop where
  base : Basis E i W B
  form : Form E F (i+1)
  names : TermAt E A (line W (Name i F))
  expr : TermAt E C (line W F)
  arities : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) x →
      Internal L i (W ∘ m) (B ∘ m) (Ix i (F ∘ m) x)
  parts : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) x →
      TermAt L j (Ix i (F ∘ m) x) →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) (call (Ix i (F ∘ m) x) (Name i (F ∘ m)) (child i (F ∘ m) x) j) ∧
      Hull.Has L (F ∘ m) (W ∘ m) (C ∘ m) (call (Ix i (F ∘ m) x) (F ∘ m) (gate i (F ∘ m) x) j)

omit [WithTrees] [WithComputation] in
theorem Branches.pull (p : Branches E i W B A C F) (r : Arrow L E m) :
    Branches L i (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (F ∘ m) :=
  ⟨p.base.pull r,p.form.wk r,p.names.pull r,p.expr.pull r,
    fun a => p.arities (r.comp a),fun a => p.parts (r.comp a)⟩

theorem Slots.branches [Deep i] (p : Slots E i O F T B A C D) :
    Code E i O (fun L m W v =>
      Branches L i W
          (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) v)
          (Canopy.chain W (O ∘ m) (Name i (F ∘ m)) (A ∘ m) v)
          (Canopy.chain W (O ∘ m) (F ∘ m) (C ∘ m) v) (F ∘ m)) := by
  obtain ⟨_,k⟩ := p.branch
  obtain ⟨_,h⟩ := p.title
  obtain ⟨_,q⟩ := p.entry
  let a := q.target
  let r := h.target.drop
  let b := VTree.size (a.wk r) h.target.var
  let d := r.comp b.drop
  let m₁ := use (b.wk b.drop) (h.target.wk d)
    ((VTree.children (a.wk r) h.target.var).pull b.drop) b.var
  let m₂ := use (b.wk b.drop) (q.target.wk d)
    ((VTree.gates (a.wk r) h.target.var).pull b.drop) b.var
  let t := Code.both (h.big.wk d)
    (Code.birth (h.pull d) m₁) (Code.birth (q.pull d) m₂)
  let c := Code.prev h (Code.both (h.big.wk r)
    (Code.birth (k.pull r) b) (Code.input (h.big.wk r) b t))
  refine (Code.both h.big (Code.basis k) c).deduce ?_
  intro Y L m W v u x g₀
  refine ⟨(g₀ (.refl _)).1,a.wk u,((h.pull u).projected x).readout,
    ((q.pull u).projected x).readout,?_,?_⟩
  · intro Z L' n p₁ h₀ t₀ b₀
    exact ((g₀ h₀).2 t₀ b₀).1
  · intro Z L' n p₁ j₀ h₀ t₀ b₀ j
    let v := ((g₀ h₀).2 t₀ b₀).2 j
    exact v

end

section
/-! Build a new name from separate open witnesses for its two families on a recorded domain. -/
structure Album (E : Base X) (i : Nat) (W B A C F : Obj X) : Prop
    extends Branches E i W B A C F where
  bundle : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J f g : Obj Y},
    Arrow L E m → (k : Form L J i) → Internal L i (W ∘ m) (B ∘ m) J →
      TermAt L f (line J (F ∘ m)) → Hull.Each k (F ∘ m) (W ∘ m) (C ∘ m) f →
      TermAt L g (line J (Name i (F ∘ m))) →
      Hull.Each k (Name i (F ∘ m)) (W ∘ m) (A ∘ m) g →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) (node i (F ∘ m) J f g)

omit [WithTrees] [WithComputation] in
theorem Album.pull (p : Album E i W B A C F) (r : Arrow L E m) :
    Album L i (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (F ∘ m) :=
  ⟨p.toBranches.pull r,fun a => p.bundle (r.comp a)⟩

theorem Slots.album [Deep i] (p : Slots E i O F T B A C D) :
    Code E i O (fun L m W v =>
      Album L i W
          (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) v)
          (Canopy.chain W (O ∘ m) (Name i (F ∘ m)) (A ∘ m) v)
          (Canopy.chain W (O ∘ m) (F ∘ m) (C ∘ m) v) (F ∘ m)) := by
  obtain ⟨_,k⟩ := p.branch
  obtain ⟨_,h⟩ := p.title
  obtain ⟨_,q⟩ := p.entry
  let a := q.target
  let r := k.target.drop
  have j : Form k.target.bind Prod.snd i := k.target.var
  let b := Hull.famTy (a.wk r) j
  let e := Hull.famTy (h.target.wk (r.comp b.drop)) (j.wk b.drop)
  let d := (r.comp b.drop).comp e.drop
  let t := make (a.wk d) (j.wk (b.drop.comp e.drop))
    (b.var.pull e.drop) e.var
  let y := Code.prev k (Code.many (q.pull r) j
    (Code.many (h.pull (r.comp b.drop)) (j.wk b.drop) (Code.birth (h.pull d) t)))
  refine (Code.both h.big p.branches y).deduce ?_
  intro Y L m W v u x g₀
  exact ⟨(g₀ (.refl _)).1,fun s t₀ b₀ f₀ f₁ g₀' g₁ =>
    (g₀ s).2 t₀ b₀ t₀ f₀ f₁ t₀ g₀' g₁⟩

end

end LocalFields
end AddressClosure
end Place

end

end

section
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

/-! Record the entries of an actual menu. Use a coded premise only in contexts where it holds. -/
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
variable {F : Obj X}

theorem Code.record [Deep i] (k : Port E i O (hold (U i)) B u) (a₀ : Port E i O F A v)
    (h : Ready E i F t) :
    Code E i O (fun L m W v =>
      Recorded L i W (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) v) (ObjectTrees.chain W (O ∘ m) (F ∘ m) (A ∘ m) v)
        (F ∘ m) (t ∘ m)) := by
  let h₀ := VTree.arity a₀.target h
  let r := h₀.drop
  let d := Code.input k.big h₀
    (Code.birth (a₀.pull r) (Menu.itemAt (a₀.target.wk r) (h.pull r) h₀.var))
  refine (Code.both k.big (Code.birth k h₀) d).deduce ?_
  intro Y L m W D r _ H
  refine ⟨h.pull r,(H (.refl _)).1,?_⟩
  intro Z K l j e j₀
  exact (H e).2 j₀

theorem Code.onDemand [Deep i] {P : Postcondition X} (o : Form E O (i+1))
    (h : Say E i Q)
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → Q L m →
      Code L i (O ∘ m) (fun K n => P K (m ∘ n))) :
    Code E i O (fun L m W D => Q L m → P L m W D) := by
  obtain ⟨b,d⟩ := h
  let u := q d.form.drop ((d.read d.form.drop).mp ⟨_,d.form.var⟩)
  refine (Code.input o d.form u).deduce ?_
  intro Y L m W v r _ t h₀
  obtain ⟨_,j⟩ := (d.read r).mpr h₀
  exact t (.refl _) j

abbrev Request (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Obj Y → Prop

theorem Code.via [Deep i] {P : Request X} (o : Form E O (i+1))
    (s : InOrder E i a) (t : Ground E i d)
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
       Link L i (a.to m) (d.to m) f →
       Code L i (O ∘ m) (fun K n => P K (m ∘ n) (f ∘ n))) :
    Code E i O (fun L m W D =>
      ∀ {f}, Link L i (a.to m) (d.to m) f → P L m f W D) := by
  let h := (funSpace t.site.points s.site.points).level (Nat.max_self i)
  let r := h.drop
  let h₀ := inspectLink (s.pull r) (d := d.to Prod.fst)
    ⟨(t.name.pull r),(t.legends.pull r)⟩ h.var
  let u := Code.onDemand (P := fun L m => P L (Prod.fst ∘ m) (Prod.snd ∘ m))
    (o.wk r) h₀ (fun e k => q (r.comp e) k.2)
  refine (Code.input o h u).deduce ?_
  intro Y L m W v d₀ _ w f z
  exact w (.refl _) z.term ⟨t.pull d₀,z⟩

end LocalFields

section
/-! Record a real successor and its copy under later substitutions. -/
variable {O D W T : Obj X} {l₀ : Family X} {b₀ : Field (X × Term)}
namespace LocalFields

def Stored (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b : Field (X × Term)) (l : Family X) (W D : Obj X) (e : Field X) (f : Obj X) :=
  ∃ x, TermAt E x T ∧ Hull.Has E T W D x ∧
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (T ∘ m) → EqAt L (x ∘ m) y (T ∘ m) →
        Copy L i (a.to m) (e.to m) (component b m y) (f ∘ m) (index l m y)

omit [WithComputation] in
theorem Stored.pull (k : Stored E i a T b₀ l₀ W D e f) (r : Arrow L E m) :
    Stored L i (a.to m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m)
      (W ∘ m) (D ∘ m) (e.to m) (f ∘ m) := by
  obtain ⟨_,t,⟨_,x₀,c⟩,u⟩ := k
  exact ⟨_,t.pull r,⟨_,x₀.pull r,c.pull r⟩,fun v => u (r.comp v)⟩

theorem Code.adopt [Deep i] (t : Port E i O T D u)
    (p : Display E i a T b₀ l₀) (g₀ : Ground E i e) (l : Link E i a e f) :
    Code E i O (fun L m W v =>
      Stored L i (a.to m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m) W
        (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) v) (e.to m) (f ∘ m)) := by
  obtain ⟨_,x₀,k⟩ := p.embed (.refl _) g₀ l
  refine (Code.birth t x₀).deduce ?_
  intro Y L m W v r _ H
  exact ⟨_,x₀.pull r,H (.refl _),fun y => k (r.comp y)⟩

end LocalFields

end

/-! Record the reply, the successor and the menu of the same request. -/
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
variable {F : Obj X}

def Issued (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B D A F : Obj X)
    (c : Field X) (f : Obj X) (R : Review X) : Prop :=
  ∃ y u v t, TermAt E y T ∧ Hull.Has E T W D y ∧
    Act E i a c (component d id y) F R f (index l id y) u v t ∧
    Recorded E i W B A F t

theorem Code.issue [Deep i] {R : Review X} (k : Port E i O (hold (U i)) B u)
    (b₀ : Port E i O T D v) (c₀ : Port E i O F A w)
    (p : Display E i a T d₀ o) (d₁ : Ground E i d) (l : Link E i a d f)
    (r : due i a F R E id) :
    Code E i O (fun L m W y =>
      Issued L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W
          (ObjectTrees.chain W (O ∘ m) (hold (U i)) (B ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
          (ObjectTrees.chain W (O ∘ m) (F ∘ m) (A ∘ m) y) (F ∘ m) (d.to m)
        (f ∘ m) (after R m)) := by
  obtain ⟨e,g,_,_,_,h,b,t⟩ := response d₁ l r
  refine (Code.both k.big (Code.adopt b₀ p h b) (Code.record k c₀ t.menu)).deduce ?_
  intro Y L m W y η _ H
  obtain ⟨⟨_,x₀,q,z⟩,u⟩ := H (.refl _)
  exact ⟨_,_,_,_,x₀,q,(t.pull η).copy (z (.refl _) x₀ x₀.same) (l.pull η),u⟩

end LocalFields

end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

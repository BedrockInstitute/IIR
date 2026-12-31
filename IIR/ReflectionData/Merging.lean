module

public import IIR.ReflectionData.Action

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

section
variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {h p : Family X}
variable {R : Rate X} {s : Twin X}

section
/-! Build the transition term by instantiating the action in the generic context. -/
def Declared (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f j : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component d m x) f → TermAt L j (I ∘ m) →
    ∃ y g u v t, TermAt L y (T ∘ m) ∧ Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) y ∧
      Link L i (a.to m) (component d m y) g ∧
      Act L i (a.to m) (component d m x) (component d m y) (A ∘ m) (task R m j)
        f g u v t ∧ Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t

def Drives (E : Base X) (i : Nat) (a : Field X) (d : Field (X × Term))
    (W B C A I V : Obj X) (h p : Family X) (R : Rate X) (s : Twin X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j y : Obj Y},
    Arrow L E m → TermAt L x (V ∘ m) → TermAt L j (I ∘ m) →
    TermAt L y (V ∘ m) → EqAt L (onTwo s m x j) y (V ∘ m) →
    ∃ u v t, Act L i (a.to m) (component d m (index h m x)) (component d m (index h m y))
      (A ∘ m) (task R m j) (index p m x) (index p m y) u v t ∧
      Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t

theorem power (k : Directory E i a T b₀ W D V h p) (j : Form E I i)
    (q : Declared E i a T b₀ W B D C A I R) :
    ∃ s, TermAt (j.wk k.form.drop).bind s (again V) ∧ Drives E i a b₀ W B C A I V h p R s := by
  let u := k.form
  let v := j.wk u.drop
  let l := u.drop.comp v.drop
  obtain ⟨_,e,g⟩ := k.filed
  obtain ⟨_,_,_,_,_,y₀,c,t,z,h₀⟩ :=
    q l (k.current.pull v.drop) ⟨_,e.pull v.drop,g.pull v.drop⟩ (k.link.pull v.drop) v.var
  obtain ⟨_,w,f⟩ := k.embed l y₀ c t
  refine ⟨_,w,?_⟩
  intro Y L m x a y r x₀ a₀ v₁ e₀
  let s := along (along r u x₀) v a₀
  exact ⟨_,_,_,(z.pull s).copy (f s v₁ e₀) ((k.link.pull v.drop).pull s),h₀.pull s⟩

end

section
/-! A pending request retains a link and its action. Later requests can use the action without an extensionality axiom for the review. -/
def Pending (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component b₀ m x) f →
    ∃ y g u v t, TermAt L y (T ∘ m) ∧ Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) y ∧
      Link L i (a.to m) (component b₀ m y) g ∧
      Act L i (a.to m) (component b₀ m x) (component b₀ m y) (A ∘ m) (after R m)
        f g u v t ∧ Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t

def DueEach (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    Pending L i (a.to m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (B ∘ m) (D ∘ m) (C ∘ m) (A ∘ m) (task R m j)

theorem DueEach.declare (h : DueEach E i a T b₀ W B D C A I R) :
    Declared E i a T b₀ W B D C A I R := by
  intro Y L m x f j r x₀ k e j₀
  exact h r j₀ (.refl _) x₀ k e

end

end LocalFields

end

/-! A dependent sum gathers the recorded menus while retaining a witness for every item. -/
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

theorem Recorded.collect [Deep i] (P : Basis E i W B) (h : Form E A (i+1))
    (k : Form E I i) (c : Internal E i W B I)
    (r : Recorded k.bind i (next W) (next B) (next D) (next A) p₀) :
    Recorded E i W B D A (Menu.merge i A I p₀) := by
  let g := Menu.shape h k r.typed
  let θ := P.sum (GeneralIIR.Tight.Section.Arrow.refl _) k c g.tail r.width
  let x₀ := enumeration h k r.typed
  let v := merged h k r.typed
  refine ⟨v,θ.change (tagBeta h g.total x₀).rev,?_⟩
  intro Y L m x s t
  let t' := t.conv ((tagBeta h g.total x₀).pull s)
  let f := g.pull s
  let y := f.left t'
  let z := f.right t'
  let l := along s k y
  let u := r.slots l z
  let u₀ := listing h k r.typed
  let e := Script.beta f.total ((h.wk s).wk f.total.drop)
    (u₀.pull (g.unpacking.comp (s.pair g.total))) t'
  have e' := tagged (h.wk s) f.total (x₀.pull s) t'
  exact transfer u (e.rev.thenEq e'.rev)

end LocalFields

end AddressClosure
end Place

end

section
/-! An address in the same small carrier records the common menu for the whole run. -/
open Canopy (Recipes WithTrees)
variable [Book] [Recipes]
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

def PaidAlong (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (W B D T : Obj X) (d : Field (X × Term)) (l : Obj (X × Term)) (y : Twin X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L j (I ∘ m) →
    let z := onTwo y m x j
    ∃ u v t, Act L i (a.to m) (component d m x) (component d m z) (A ∘ m)
      (task R m j) (index l m x) (index l m z) u v t ∧
      Recorded L i (W ∘ m) (B ∘ m) (D ∘ m) (A ∘ m) t

omit [Recipes] in
theorem logged [Deep i] (P₀ : Basis E i W B) (h : Form E I i) (c : Internal E i W B I)
    (k : Form E A (i+1)) (a₀ : Office E i a T d₀ o) (b₁ : Internal E i W B T)
    (j₀ : TermAt (h.wk a₀.small.drop).bind s (again T))
    (r : PaidAlong E i a A I R W B D T d₀ o s) :
    ∃ q, Running E i a A I R T d₀ o s q ∧ Recorded E i W B D A q := by
  let j := h.wk a₀.small.drop
  let r₀ := a₀.small.drop.comp j.drop
  obtain ⟨f,g,v,p',t⟩ := r r₀ (a₀.small.var.pull j.drop) j.var
  let m₁ := Recorded.collect (D := next D) (P₀.pull a₀.small.drop) (k.wk a₀.small.drop) j
    (c.pull a₀.small.drop) t
  let m₂ := Recorded.collect (D := D) P₀ k a₀.small b₁ m₁
  refine ⟨_,⟨a₀,h,k,m₂.typed,j₀,?_⟩,m₂⟩
  intro Y L m x j₁ r₁ x₀ j₂
  let b₂ := along r₁ a₀.small x₀
  let b₃ := along b₂ j j₂
  let e₁ := partOf (k.wk a₀.small.drop) j p'.menu b₂ j₂
  let e₂ := partOf k a₀.small m₁.typed r₁ x₀
  exact ⟨j₀.pull b₃,_,_,_,p'.pull b₃,e₁.chain e₂⟩

theorem atTrails [Deep i] [WithTrees] (P₀ : Basis E i W B) (h : Form E I i) (c : Internal E i W B I)
    (k : Form E A (i+1)) (a₀ : Office E i a (Trails.list i I) d₀ o)
    (r : PaidAlong E i a A I R W B D (Trails.list i I) d₀ o (consTrail i I)) :
    ∃ q, Running E i a A I R (Trails.list i I) d₀ o (consTrail i I) q ∧
      Recorded E i W B D A q :=
  logged P₀ h c k a₀ (P₀.series (.refl _) h c) (consTrailAt h) r

end LocalFields
end AddressClosure
end Place

end

section
/-! Project one class of results from a shared decoder by a split map. -/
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

structure Port (E : Base X) (i : Nat) (O A f g : Obj X) : Prop where
  big : Form E O (i+1)
  target : Form E A (i+1)
  pick : TermAt E f (line O A)
  put : TermAt E g (line A O)
  back : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → EqAt L (call (O ∘ m) (A ∘ m) (f ∘ m) (call (A ∘ m) (O ∘ m) (g ∘ m) x)) x (A ∘ m)

namespace Port

theorem pull (p : Port E i O A f g) (r : Arrow L E m) :
    Port L i (O ∘ m) (A ∘ m) (f ∘ m) (g ∘ m) :=
  ⟨p.big.wk r,p.target.wk r,p.pick.pull r,p.put.pull r,fun a => p.back (r.comp a)⟩

theorem projected (p : Port E i O A f g) (c : Hull.Marked E i O W D) :
    Hull.Marked E i A W (ObjectTrees.chain W O A f D) :=
  ⟨Hull.core p.target,c.carrier,VTree.compose (show Form E W i from c.carrier) p.big p.target
    p.pick (show TermAt E D (line W O) from c.readout)⟩

theorem includeOne [Deep i] (p : Port E i O A f g) (c : Hull.Marked E i O W D)
    (x₀ : TermAt E x A) (v : Hull.Has E O W D (call A O g x)) :
    Hull.Has E A W (ObjectTrees.chain W O A f D) x := by
  obtain ⟨w,w₀,r⟩ := v
  let s := VTree.composeBeta (show Form E W i from c.carrier) p.big p.target p.pick
    (show TermAt E D (line W O) from c.readout) w₀
  exact ⟨_,w₀,s.thenEq ((arrowEq p.big p.target p.pick.same (Hull.point c w₀) r).thenEq
    (p.back (.refl E) x₀))⟩

theorem cooperate (p : Port E i O A f g) (c : Hull.Marked E i O W D)
    (h : Form E I i) (v : TermAt E z (line I W)) :
    EqAt E (ObjectTrees.chain I O A f (ObjectTrees.chain I W O D z)) (ObjectTrees.chain I W A (ObjectTrees.chain W O A f D) z) (line I A) := by
  let a := h.drop
  have w₀ : Form E W i := c.carrier
  have d₀ : TermAt E D (line W O) := c.readout
  let t := use (h.wk a) (w₀.wk a) (v.pull a) h.var
  let y₀ := VTree.composeBeta (h.wk a) (w₀.wk a) (p.big.wk a) (d₀.pull a) (v.pull a) h.var
  let r := use (h.wk a) (p.big.wk a)
    ((VTree.compose h w₀ p.big d₀ v).pull a) h.var
  let y₁ := VTree.composeBeta (w₀.wk a) (p.big.wk a) (p.target.wk a)
    (p.pick.pull a) (d₀.pull a) t
  exact lamEq h (p.target.wk a)
    ((arrowEq (p.big.wk a) (p.target.wk a) (p.pick.pull a).same r y₀).thenEq y₁.rev)

end Port

end LocalFields
end AddressClosure
end Place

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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}

section
/-! An active branch in any larger joint signature provides the requested postcondition. -/
def Postcondition (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Prop

def Code (E : Base X) (i : Nat) (O : Obj X) (R : Postcondition X) : Prop :=
  ∃ s, Hull.Sig E i O s ∧
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {W D : Obj Y},
      Arrow L E m → Hull.Active L i (O ∘ m) W D (s ∘ m) → R L m W D

def atNext (P : Postcondition X) : Postcondition X :=
  fun L m W D => ∀ {Z : Type} {K : Base Z} {n : Z → _},
    Arrow K L n → P K (m ∘ n) (W ∘ n) (D ∘ n)

namespace Code
variable {P Q : Postcondition X}
theorem derive [Charged i] [Deep i] (o : Form E O (i+1)) (p : Code E i O P) :
    ∃ W D, Hull.Marked E i O W D ∧ atNext P E id W D := by
  obtain ⟨s,s₀,u⟩ := p
  let c := Hull.root o s₀
  exact ⟨_,_,c.carrier,fun r => u r (c.pull r)⟩

theorem both [Deep i] (o : Form E O (i+1)) (p : Code E i O P) (q : Code E i O Q) :
    Code E i O (fun L m W D => P L m W D ∧ Q L m W D) := by
  obtain ⟨s,s₀,u⟩ := p
  obtain ⟨t,t₀,v⟩ := q
  refine ⟨_,Hull.combine o s₀ t₀,?_⟩
  intro Y L m W D r c
  obtain ⟨c₀,c₁⟩ := Hull.split c (s₀.pull r) (t₀.pull r)
  exact ⟨u r c₀,v r c₁⟩

omit [WithComputation] in
theorem deduce (p : Code E i O P)
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X} {W D : Obj Y}, Arrow L E m →
      Hull.Marked L i (O ∘ m) W D → atNext P L m W D → Q L m W D) :
    Code E i O Q := by
  obtain ⟨s,s₀,u⟩ := p
  exact ⟨_,s₀,fun r c => q r c.carrier fun a => u (r.comp a) (c.pull a)⟩

theorem birth [Deep i] (p : Port E i O A f g) (x₀ : TermAt E x A) :
    Code E i O (fun L m W D => Hull.Has L (A ∘ m) W (ObjectTrees.chain W (O ∘ m) (A ∘ m) (f ∘ m) D) (x ∘ m)) := by
  let y := use p.target p.big p.put x₀
  exact ⟨_,Hull.stop p.big y,fun r c =>
    (p.pull r).includeOne c.carrier (x₀.pull r) (Hull.finish c (y.pull r))⟩

theorem input [Deep i] {H : Postcondition (X × Term)}
    (o : Form E O (i+1)) (h : Form E I i) (p : Code h.bind i (O ∘ Prod.fst) H) :
    Code E i O (fun L m W D =>
      ∀ {x}, TermAt L x (I ∘ m) → H L (fun z => (m z,x z)) W D) := by
  obtain ⟨s,s₀,u⟩ := p
  refine ⟨_,Hull.addLam o h s₀,?_⟩
  intro Y L m W D r c x x₀
  exact u (along r h x₀) (Hull.input (Q := fun z => s (m z.1,z.2)) c (h.wk r) (s₀.pull (r.pair h)) x₀)

end Code

end

/-! Read a projected value or a small family of such values, including open witnesses. -/
namespace Code

theorem prev [Deep i] {H : Postcondition (X × Term)}
    (p : Port E i O A f g) (v : Code p.target.bind i (O ∘ Prod.fst) H) :
    Code E i O (fun L m W D =>
      ∀ {x}, TermAt L x (A ∘ m) →
        Hull.Has L (A ∘ m) W (ObjectTrees.chain W (O ∘ m) (A ∘ m) (f ∘ m) D) x →
        H L (fun z => (m z,x z)) W D) := by
  obtain ⟨s,s₀,u⟩ := v
  let o := p.big
  let h := p.target
  let σ := use (o.wk o.drop) (h.wk o.drop) (p.pick.pull o.drop) o.var
  let ℓ := s₀.pull (along o.drop h σ)
  refine ⟨_,Hull.request o ℓ,?_⟩
  intro Y L m W D r c x x₀ e
  obtain ⟨w,w₀,y⟩ := e
  let p₁ := p.pull r
  let b := Hull.point c.carrier w₀
  let t := use p₁.big p₁.target p₁.pick b
  let c₀ := Hull.single (Q := fun z => s (m z.1, val (O (m z.1)) (A (m z.1)) (f (m z.1)) z.2)) c (ℓ.pull (r.pair o)) w₀
  let y' := (VTree.composeBeta c.small p₁.big p₁.target p₁.pick c.decode w₀).rev.thenEq y
  exact u (along r h x₀)
    (Hull.replaceAt (u := call (O ∘ m) (A ∘ m) (f ∘ m) (call W (O ∘ m) D w))
      (Q := fun z => s (m z.1,z.2)) c₀ p₁.target (s₀.pull (r.pair h)) t x₀ y')

theorem many [Deep i] {H : Postcondition (X × Term)}
    (p : Port E i O A f g) (k : Form E I i)
    (v : Code (Hull.famTy p.target k).bind i (O ∘ Prod.fst) H) :
    Code E i O (fun L m W D =>
      ∀ {x} (j : Form L (I ∘ m) i), TermAt L x (line (I ∘ m) (A ∘ m)) →
        Hull.Each j (A ∘ m) W (ObjectTrees.chain W (O ∘ m) (A ∘ m) (f ∘ m) D) x →
        H L (fun z => (m z,x z)) W D) := by
  obtain ⟨s,s₀,u⟩ := v
  let o := Hull.famTy p.big k
  let h := Hull.famTy p.target k
  let σ := VTree.compose (k.wk o.drop) (p.big.wk o.drop) (p.target.wk o.drop)
    (p.pick.pull o.drop) o.var
  let ℓ := s₀.pull (along o.drop h σ)
  refine ⟨_,Hull.askLam p.big k ℓ,?_⟩
  intro Y L m W D r c x j x₀ e
  let p₁ := p.pull r
  obtain ⟨w,w₀,y⟩ := Hull.gather (p₁.projected c.carrier) (k.wk r) x₀ e
  let b := Hull.readAll c.carrier (k.wk r) w₀
  let t := VTree.compose (k.wk r) p₁.big p₁.target p₁.pick b
  let c₀ := Hull.batch c (k.wk r) (ℓ.pull (r.pair o)) w₀
  let y' := (p₁.cooperate c.carrier (k.wk r) w₀).thenEq y
  exact u (along r h x₀)
    (Hull.replaceAt (u := ObjectTrees.chain (I ∘ m) (O ∘ m) (A ∘ m) (f ∘ m) (ObjectTrees.chain (I ∘ m) W (O ∘ m) D w))
      (Q := fun z => s (m z.1,z.2)) c₀ (h.wk r) (s₀.pull (r.pair h)) t x₀ y')

end Code

end LocalFields
end AddressClosure
end Place

end

section
/-! Jointly record internal trail formation and dependent sums in the shared carrier. -/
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
namespace LocalFields
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}
variable {O : Obj X}
namespace Code

omit [Recipes] [WithTrees] in
theorem basis [Deep i] (p : Port E i O (hold (U i)) f g) :
    Code E i O (fun L m W D => Basis L i W (Canopy.chain W (O ∘ m) (hold (U i)) (f ∘ m) D)) := by
  let h := p.target
  have v : Form h.bind Prod.snd i := h.var
  let a := p.pull h.drop
  let l := Hull.famTy a.target v
  let b := prev p (birth a (Trails.listAt v))
  let c := prev p (many a v (birth (a.pull l.drop) (sumWell (v.wk l.drop) l.var)))
  refine (both p.big b c).deduce ?_
  intro Y L m W D r k q
  refine ⟨k.carrier,((p.pull r).projected k).readout,?_,?_⟩
  · intro Z K n J e J₀ u
    exact (q e).1 J₀ u
  · intro Z K n J u e J₀ t a₀ b₀
    refine (q e).2 J₀ t J₀ (chooseType J₀ a₀) ?_
    exact b₀.change (letType (J₀.wk J₀.drop) (a₀.wk (J₀.drop.pair J₀)) J₀.var).rev

end Code
end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

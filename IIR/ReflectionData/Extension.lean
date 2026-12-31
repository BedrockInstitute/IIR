module

public import IIR.ReflectionData.Weakening

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo

section
/-! Unite recorded names, guards, fields and the original clock in one signature. -/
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
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

structure Logbook (E : Base X) (i : Nat) [Deep i] (M : Room X) (a : Field X)
    (π : Place.Row X) (T : Obj X) (b : Field (X × Term)) (l : Family X)
    (W B A C D : Obj X) (R : Rate X) : Prop
    extends Clock E i a T b l W B A C D (localNames i M) R where
  original : View E i i M a.room π
  alerts : Reminder E i M a π T b W D C
  blocks : Blocks E i M W B C

omit [WithTrees] in
theorem Logbook.pull [Deep i] (h : Logbook E i M a π T b₀ l₀ W B A C D R) (r : Arrow L E m) :
    Logbook L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (l₀ ∘ changed m) (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (rateAt R m) :=
  ⟨h.toClock.pull r,h.original.pull r,Reminder.pull h.alerts r,Blocks.pull h.blocks r⟩

theorem Slots.log [Deep i] (p : Slots E i O (localNames i M) T B A C D)
    (k : Display E i a T b₀ l₀) (s : Ground E i a) (v : View E i i M a.room π)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R) :
    Code E i O (fun L m W y =>
      Logbook L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m)
        W (Canopy.chain W (O ∘ m) (hold (U i)) (B ∘ m) y) (Canopy.chain W (O ∘ m) (Name i (localNames i (M.to m))) (A ∘ m) y) (Canopy.chain W (O ∘ m) (localNames i (M.to m)) (C ∘ m) y) (Canopy.chain W (O ∘ m) (T ∘ m) (D ∘ m) y)
        (rateAt R m)) := by
  let g := p.reminder k s.toInOrder v
  let z := Code.both p.output (p.clock k s r) (Code.both p.output g (p.blocks v.source))
  refine z.deduce ?_
  intro Y L m W y t a h
  obtain ⟨u,b,c⟩ := h (.refl _)
  exact ⟨u,v.pull t,b,c⟩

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
namespace LocalFields
open ObjectTrees
variable {h p : Family X}

section
/-! Decode a stored menu by a width and a map of indices. -/
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

structure Cabinet (E : Base X) (i : Nat) (W B V A : Obj X) : Prop where
  basis : Basis E i W B
  data : Form E A (i+1)
  decode : TermAt E V (line W A)

def compactMenu (i : Nat) (W A V B k f : Obj X) := tag i A (call W (hold (U i)) B k) (ObjectTrees.chain (call W (hold (U i)) B k) W A V f)

namespace Cabinet
variable {k : Obj X}
variable (s : Cabinet E i W B V A)
include s

theorem pull (r : Arrow L E m) :
    Cabinet L i (W ∘ m) (B ∘ m) (V ∘ m) (A ∘ m) :=
  ⟨s.basis.pull r,s.data.wk r,s.decode.pull r⟩

theorem width [Layered.Fits i] (t : TermAt E k W) : Form E (call W (hold (U i)) B k) i :=
  use s.basis.small (univ E i) s.basis.read t

theorem indices [Layered.Fits i] (t : TermAt E k W) : Form E (line (call W (hold (U i)) B k) W) i :=
  (funSpace (s.width t) s.basis.small).level (Nat.max_self _)

theorem stock [Deep i] (t : TermAt E k W) (z : TermAt E f (line (call W (hold (U i)) B k) W)) :
    Recorded E i W B V A (compactMenu i W A V B k f) := by
  let j := s.width t
  let h := s.basis.small
  let p := VTree.compose j h s.data s.decode z
  let e := tagBeta s.data j p
  refine ⟨tagAt s.data j p, ⟨_,t,e.rev⟩,?_⟩
  intro Y L m x r x₀
  let y := x₀.conv (e.pull r)
  let a := use (j.wk r) (h.wk r) (z.pull r) y
  let o := composeBeta (j.wk r) (h.wk r) (s.data.wk r)
    (s.decode.pull r) (z.pull r) y
  exact ⟨_,a, o.rev.thenEq (tagged (s.data.wk r) (j.wk r) (p.pull r) y).rev⟩

end Cabinet

end

section
/-! Recover a menu including every member of the original list. -/
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem Cabinet.compress [Deep i] (s : Cabinet E i W B V A)
    (t : Recorded E i W B V A q) :
    ∃ k f, TermAt E k W ∧ TermAt E f (line (call W (hold (U i)) B k) W) ∧
      Includes E i A q (compactMenu i W A V B k f) := by
  obtain ⟨k,k₀,eq⟩ := t.width
  let j := s.width k₀
  let c := s.basis.small
  let x₀ := j.var.conv (eq.pull j.drop)
  obtain ⟨g,g₀,g₁⟩ := t.slots j.drop x₀
  let m₀ := funLam j c g₀
  let d := VTree.compose j c s.data s.decode m₀
  let l := tagBeta s.data j d
  refine ⟨_,_,k₀,m₀,?_⟩
  intro Y L m x r x₁
  let k' := j.wk r
  let z := x₁.conv (eq.rev.pull r)
  let v := z.conv (l.rev.pull r)
  let h := r.pair j
  let e := Script.beta k' ((c.wk j.drop).wk h) (g₀.pull h) z
  let g' := use k' (c.wk r) (m₀.pull r) z
  let a := arrowEq (c.wk r) (s.data.wk r) (s.decode.pull r).same g' e
  let b₁ := composeBeta k' (c.wk r) (s.data.wk r) (s.decode.pull r) (m₀.pull r) z
  let b₂ := tagged (s.data.wk r) k' (d.pull r) z
  let b₃ := g₁.pull (Mahlo.along r j z)
  exact ⟨_,v, (b₂.thenEq (b₁.thenEq (a.thenEq b₃))).rev⟩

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

section
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

section
/-! Use inclusion of the original menu to transport a rejection. -/
theorem substituteMenu [Deep i] {j : Obj X} (u : View E i i M a.room π)
    (s : Ground E i d) (v : Projection E i a d σ) (h : Form E A (i+1))
    (t₀ : TermAt E f (question i M A)) (p₀ : Ready E i A q) (w : Ready E i A j)
    (b : Includes E i A q j)
    (k : submit i M π H A f E id d σ q) :
    submit i M π H A f E id d σ j := by
  let z := u.compose v.view
  let o := OpenMap.identity s.toInOrder
  have g : Parallel E M d.room (raw σ π) (raw unitRow (raw σ π)) :=
    ⟨fun r x₀ => u.source.stay r (z.maps r x₀),
     fun r x₀ => u.source.stay r (z.maps r x₀)⟩
  intro Y L m x r x₀ h₀ a₀
  let e := z.pull r
  have a₁ : Has L (reject i M d.room (raw σ π) A f j ∘ m) x := a₀
  rw [moveReject] at a₁
  refine k r x₀ h₀ ?_
  change Has L (reject i M d.room (raw σ π) A f q ∘ m) x
  rw [moveReject]
  exact restrictMenu e (o.pull r) (s.name.pull r) e (g.pull r)
    (h.wk r) (t₀.pull r) (p₀.pull r) (w.pull r) (b.pull r) x₀ a₁

def Billed (E : Base X) (i : Nat) (d : Field X) (σ : Place.Row X)
    (W B V A : Obj X) (R : Review X) :=
  ∃ q, Recorded E i W B V A q ∧ R E id d σ q

def invoice (i : Nat) (d : Field X) (σ : Place.Row X)
    (W B V A : Obj X) (R : Review X) : Question X :=
  fun L m => Billed L i (d.to m) (σ ∘ m) (W ∘ m) (B ∘ m)
    (V ∘ m) (A ∘ m) (after R m)

end

section
/-! An invoice is expressible at the smaller level by two variables. -/
theorem billedProjection [Deep i] (s : Cabinet E i W B V A)
    (u : View E i i M a.room π) (z : Ground E i d) (v : Projection E i a d σ)
    (h : TermAt E f (question i M A))
    (q : Billed E i d σ W B V A (submit i M π H A f)) :
    ∃ b g, TermAt E b W ∧ TermAt E g (line (call W (hold (U i)) B b) W) ∧
      submit i M π H A f E id d σ (compactMenu i W A V B b g) := by
  obtain ⟨q',v₀,v₁⟩ := q
  obtain ⟨b,g,c,t,e⟩ := s.compress v₀
  refine ⟨_,_,c,t,?_⟩
  intro Z K n y l a b
  exact substituteMenu (H:=H) u z v s.data h v₀.typed (s.stock c t).typed e v₁ l a b

theorem oneInvoice [Deep i] (s : Cabinet E i W B V A)
    (u : View E i i M a.room π) (z : Ground E i d) (v : Projection E i a d σ)
    (h : TermAt E f (question i M A)) (g : Fits E a.room i H) :
    Say E i (invoice i d σ W B V A (submit i M π H A f)) := by
  let t := s.basis.small
  let j := (s.pull t.drop).indices t.var
  let r := t.drop.comp j.drop
  let k := (s.pull r).stock (t.var.pull j.drop) j.var
  let l := v.pull r
  let c := valid ((u.pull r).compose l.view) (s.data.wk r) (h.pull r) k.typed
  let p := denialAt (z.toInOrder.pull r) l (g.pull r) c.typed
  refine (Say.reply t (Say.reply j p (.refl)) (.refl)).congr ?_
  intro Y L m e
  let a₀ := s.pull e
  let j₀ := u.pull e
  let z₀ := z.pull e
  have h₀ : TermAt L (f ∘ m) (question i (M.to m) (A ∘ m)) := h.pull e
  let q := v.pull e
  constructor
  · rintro ⟨y,b,f',a',m'⟩
    let x := a₀.stock b a'
    refine ⟨_,x,?_⟩
    intro Z K n y₀ l' t₀ d₀ w
    have p₀ := m' l' t₀ d₀
    apply p₀
    rw [moveReject]
    change Has K (reject i _ _ _ _ _ _ ∘ n) _ at w
    rw [moveReject] at w
    exact w
  · rintro ⟨q',v₀,v₁⟩
    have paid : submit i (M.to m) (π ∘ m) (H ∘ m) (A ∘ m) (f ∘ m)
        L id (d.to m) (σ ∘ m) q' := by
      intro Z K n y l t u
      exact v₁ l t u
    obtain ⟨b,d',c₀,t',a'⟩ := billedProjection (H:=H ∘ m) (M:=M.to m) (a:=a.to m)
      (A:=A ∘ m) (f:=f ∘ m) a₀ j₀ z₀ q h₀ ⟨q',v₀,paid⟩
    refine ⟨_,c₀,_,t',?_⟩
    intro Z K n y₀ l' t₀ d₀ w
    refine a' l' t₀ d₀ ?_
    change Has K (reject i _ _ _ _ _ _ ∘ n) _
    rw [moveReject]
    rw [moveReject] at w
    exact w

end

end

section
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

section
variable {R₀ : Review X}

section
/-! An extension is recognized using its two typed functions and the smaller invoice. -/
def paidAt (i : Nat) (W B V A : Obj X) (R : Review X) (σ : Place.Row X) : Report X :=
  fun L m e u => Billed L i e (raw u (σ ∘ m)) (W ∘ m)
    (B ∘ m) (V ∘ m) (A ∘ m) (after R m)

def payment (i : Nat) (d e : Field X) (W B V A : Obj X)
    (R : Review X) (σ : Place.Row X) : Question X :=
  fun L m => gain i d (paidAt i W B V A R σ) L m (e.to m)

omit [Recipes] [WithTrees] in
theorem oneExtension [Layered.Fits i] {P₀ : Report X} (s₀ : InOrder E i d)
    (z : Ground E i e)
    (tests : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f g : Obj Y}, Arrow L E m →
      Extend L i (d.to m) (e.to m) f g → Say L i (atLink P₀ m (e.to m) (via (d.to m) (e.to m) f))) :
    Say E i (readAt (gain i d P₀) id e) := by
  let t := s₀.site
  let p := (funSpace z.site.points t.points).level (Nat.max_self _)
  let y := ((funSpace t.points z.site.points).level (Nat.max_self _)).wk p.drop
  let o := p.drop.comp y.drop
  let y₀ := z.toInOrder.pull o
  let d₀ := s₀.pull o
  let b := Enlarges.ask d₀ y₀ (byLine d₀.site y₀.site (p.var.pull y.drop))
    (byLine y₀.site d₀.site y.var)
  have k := Say.together (Q:=atLink P₀
      (Prod.fst ∘ Prod.fst) (e.to (Prod.fst ∘ Prod.fst))
      (via (d.to (Prod.fst ∘ Prod.fst)) (e.to (Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst))) b (.refl)
    (fun j v => tests (o.comp j) ⟨p.var.pull (y.drop.comp j),y.var.pull j,v⟩)
  refine (Say.reply p (Say.reply y k (.refl)) (.refl)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨f,p₀,g,v₀,j,w⟩
    exact ⟨f,g,⟨p₀,v₀,j⟩,w⟩
  · rintro ⟨f,g,j,w⟩
    exact ⟨f,j.out,g,j.enter,j.back,w⟩

theorem paymentAt [Deep i] (s : Cabinet E i W B V A)
    (u : View E i i M a.room π) (z : Ground E i e) (v : Projection E i a d σ)
    (h : TermAt E f (question i M A)) (g : Fits E a.room i H) :
    Say E i (payment i d e W B V A (submit i M π H A f) σ) := by
  refine oneExtension (P₀:=paidAt i W B V A (submit i M π H A f) σ) v.dst z ?_
  intro Y L m t b k j
  refine (oneInvoice (M:=M.to m) (a:=a.to m) (f:=f ∘ m) (s.pull k) (u.pull k) (z.pull k)
    ((v.pull k).compose j.link.obeys) (h.pull k) (g.pull k)).congr ?_
  intro Z K n x
  exact Iff.rfl

end

section
/-! Ask for a payment in a registered field, with the age decoded by an annotated application. -/
def age (b : Field (X × Term)) (T W D : Obj X) (m : Y → X) (x : Obj Y) :=
  component b m (call (W ∘ m) (T ∘ m) (D ∘ m) x)

def settle (i : Nat) (b : Field (X × Term)) (T D W B V A : Obj X)
    (R : Review X) : Report X :=
  fun L m d f => ∃ y, TermAt L y (W ∘ m) ∧
    payment i d (age b T W D m y) (W ∘ m) (B ∘ m)
      (V ∘ m) (A ∘ m) (after R m) f L id

def screening (i : Nat) (a : Field X) (b : Field (X × Term)) (T D W B V A : Obj X)
    (R : Review X) : Question X :=
  fun L m => ∀ {Z : Type} {K : Base Z} {n : Z → _} {x f : Obj Z},
    Arrow K L n → TermAt K x (W ∘ m ∘ n) →
    Link K i (a.to (m ∘ n)) (age b T W D (m ∘ n) x) f →
    settle i b T D W B V A R K (m ∘ n) (age b T W D (m ∘ n) x)
      (via (a.to (m ∘ n)) (age b T W D (m ∘ n) x) f)

theorem smallSettle [Deep i] (s : Cabinet E i W B V A)
    (d₀ : Display E i c T b₀ l₀) (p₀ : TermAt E D (line W T))
    (u : View E i i M a.room π) (k : Link E i a d g)
    (h : TermAt E f (question i M A)) (z : Fits E a.room i H) :
    Say E i (atLink (settle i b₀ T D W B V A (submit i M π H A f)) id d (via a d g)) := by
  let t := s.basis.small
  let j := use (t.wk t.drop) (d₀.form.wk t.drop) (p₀.pull t.drop) t.var
  let p := paymentAt (M:=M.to Prod.fst) (a:=a.to Prod.fst) (f:=next f) (s.pull t.drop) (u.pull t.drop)
    (d₀.atSite t.drop j) (k.obeys.pull t.drop) (h.pull t.drop) (z.pull t.drop)
  refine (Say.reply t p (.refl)).congr ?_
  intro Y L m r
  exact Iff.rfl

end

end

section
/-! All links over registered ages can be tested at the smaller level. -/
variable {P₀ : Report X}

def everyAge (i : Nat) (a : Field X) (b : Field (X × Term))
    (T D W : Obj X) (P₀ : Report X) : Question X :=
  fun L m => ∀ {Z : Type} {K : Base Z} {n : Z → _} {x f : Obj Z},
    Arrow K L n → TermAt K x (W ∘ m ∘ n) →
    Link K i (a.to (m ∘ n)) (age b T W D (m ∘ n) x) f →
    P₀ K (m ∘ n) (age b T W D (m ∘ n) x)
      (via (a.to (m ∘ n)) (age b T W D (m ∘ n) x) f)

omit [Recipes] [WithTrees] in
theorem smallLinks [Layered.Fits i] (d₀ : Display E i d T b₀ l₀) (u : InOrder E i a)
    (t : Form E W i) (v : TermAt E D (line W T))
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
      Arrow L E m → TermAt L x (W ∘ m) → Link L i (a.to m) (age b₀ T W D m x) f →
      Say L i (atLink P₀ m (age b₀ T W D m x) (via (a.to m) (age b₀ T W D m x) f))) :
    Say E i (everyAge i a b₀ T D W P₀) := by
  let y := use (t.wk t.drop) (d₀.form.wk t.drop) (v.pull t.drop) t.var
  let z := d₀.atSite t.drop y
  let k := (funSpace z.site.points (u.site.points.wk t.drop)).level (Nat.max_self _)
  let w := z.toInOrder.pull k.drop
  let r := t.drop.comp k.drop
  let j := Projection.ask (u.pull r) w (byLine (u.pull r).site w.site k.var)
  have h := Say.assuming (Q:=atLink P₀ (Prod.fst ∘ Prod.fst) (age b₀ T W D
      (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst))
      (via (a.to (Prod.fst ∘ Prod.fst)) (age b₀ T W D (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)) Prod.snd)) j (.refl)
    (fun n e => q (r.comp n) (t.var.pull (k.drop.comp n)) ⟨k.var.pull n,e⟩)
  refine (Say.each t (Say.each k h (.refl)) (.refl)).congr ?_
  intro Y L m e
  constructor
  · intro b Z K n x f g x₀ l
    exact b g x₀ (.refl _) l.term (.refl _) l.obeys
  · intro b Z K n x g x₀ U V o f k f₀ S D l z v
    exact b (g.comp (k.comp z)) (x₀.pull (k.comp z)) ⟨f₀.pull z,v⟩

theorem smallScreening [Deep i] (s : Cabinet E i W B V A)
    (d₀ : Display E i c T b₀ l₀) (p₀ : TermAt E D (line W T))
    (u : View E i i M a.room π) (k : InOrder E i a)
    (h : TermAt E f (question i M A)) (z : Fits E a.room i H) :
    Say E i (screening i a b₀ T D W B V A (submit i M π H A f)) := by
  refine smallLinks (P₀:=settle i b₀ T D W B V A (submit i M π H A f))
    d₀ k s.basis.small p₀ ?_
  intro Y L m x g r _ v
  refine (smallSettle (M:=M.to m) (a:=a.to m) (f:=f ∘ m) (s.pull r) (d₀.pull r) (p₀.pull r) (u.pull r) v
    (h.pull r) (z.pull r)).congr ?_
  intro Z K n l
  exact Iff.rfl

end

end

end LocalFields
end AddressClosure
end Place

end

section
/-! A local refund and a change of age use explicit conversions. -/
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
variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering
variable {R₀ : Review X}

theorem localAnswer [Deep i] (u : Refund E i a A R₀) (s : Form E A (i+1))
    (b : Ground E i d) (k : Projection E i a d π)
    (v : Ready E i A q) (h : bought i d R₀ π q E id) :
    R₀ E id d π q := by
  let g := Link.unit b.toInOrder
  let l := k.compose g.obeys
  have r : EqualMap E d.room d.room (via d d (graph d.room d.room unitRow)) unitRow :=
    expandGraph b.site b.site (Projection.unit b.toInOrder).view.maps
  let f := eqPass b.site g.obeys.view.maps (Projection.unit b.toInOrder).view.maps r
  have e : Parallel E a.room d.room (raw (via d d (graph d.room d.room unitRow)) π) π :=
    f.aim k.view g.obeys.view.maps (Projection.unit b.toInOrder).view.maps
  refine u.realise s b k v ?_
  intro Y L m t
  exact ⟨_,l.pull t,e.pull t,h t (b.pull t) (g.pull t)⟩

theorem Display.shuttle (h : Display E i d T b₀ l₀)
    {x y : Obj Y} (r : Arrow L E m) (k : TermAt L x (T ∘ m))
    (t : TermAt L y (T ∘ m)) (e : EqAt L x y (T ∘ m))
    {z : Obj Y} {a : Field Y} (p : Link L i a (component b₀ m x) z) :
    Copy L i a (component b₀ m x) (component b₀ m y) z z := by
  obtain ⟨g,l⟩ := h.changeAge r k t e
  refine ⟨g,l,?_⟩
  intro Z K n y₀ j t₀
  exact arrowAlong (l.pull j) (p.obeys.src.site.points.wk j).same
    (p.term.same.pull j) (g.down.view.maps j t₀).same

end LocalFields
end AddressClosure
end Place

end

end Annotated.Layered.Mahlo

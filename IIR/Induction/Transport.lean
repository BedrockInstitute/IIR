module

public import IIR.Derived.TotalSpace

@[expose] public section

set_option autoImplicit false

section
/-! The motive of path induction depends on both the point and the path. -/
namespace Annotated.Write

def motive (i j : Nat) (A x : Term) :=
  pi A fun y => ident i A x y ⟶ U j

def result (i j : Nat) (A x P y e : Term) :=
  let g := app A (fun z => ident i A x z ⟶ U j) P y
  fibre (ident i A x y) j g e

def fromRefl (i j : Nat) (A x P : Term) :=
  result i j A x P x (refl i A x)

def alongType (i j : Nat) (A x P y : Term) :=
  pi (ident i A x y) (result i j A x P y)

def casesType (i j : Nat) (A x P : Term) :=
  fromRefl i j A x P ⟶ pi A (alongType i j A x P)

def induction (i j : Nat) (A x : Term) :=
  pi (motive i j A x) (casesType i j A x)

def pathApply (i j : Nat) (A x P u y e : Term) :=
  let f := app (U i) (fun D => pi D (induction i j D)) (C (.path i j)) A
  let g := app A (induction i j A) f x
  let m := app (motive i j A x) (casesType i j A x) g P
  let q := val (fromRefl i j A x P) (pi A (alongType i j A x P)) m u
  let w := app A (alongType i j A x P) q y
  app (ident i A x y) (result i j A x P y) w e

def transportMotive (i j : Nat) (A x P : Term) :=
  lam A (fun z => ident i A x z ⟶ U j) fun z =>
    fn (ident i A x z) (U j) fun _ => fibre A j P z

def transport (i j : Nat) (A P x y e t : Term) :=
  pathApply i j A x (transportMotive i j A x P) t y e

end Annotated.Write

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}
variable {P : Obj X}

def atPath (i j : Nat) (a f : Obj X) : Obj X :=
  fun x => motive i j (a x) (f x)

theorem pathMotive (h : Form E a i) (s : TermAt E f a) (j : Nat) :
    Form E (atPath i j a f) (max i (max i (j+1))) :=
  makePi h (funSpace (idForm (h.wk h.drop) (s.pull h.drop) h.var) (univ _ j))

theorem pathInstance (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (atPath i j a f)) (t : TermAt E g a)
    (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    Form E (fun x => result i j (a x) (f x) (P x) (g x) (b x)) j := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  exact mapType (idForm h s t) (applyTerm h (funSpace d (univ _ j)) p t) e

theorem pathBase (h : Form E a i) (s : TermAt E f a) (p : TermAt E P (atPath i j a f)) :
    Form E (fun x => fromRefl i j (a x) (f x) (P x)) j :=
  pathInstance h s p s (reflexive h s)

def marked (h : Form E a i) (s : TermAt E f a) : GeneralIIR.Builder.Mark (Fixed.site E) i :=
  ⟨Fixed.ty h, Fixed.tm h s⟩

theorem path (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (atPath i j a f))
    (w : TermAt E u (fun x => fromRefl i j (a x) (f x) (P x)))
    (t : TermAt E g a) (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    TermAt E (fun x => pathApply i j (a x) (f x) (P x) (u x) (g x) (b x))
      (fun x => result i j (a x) (f x) (P x) (g x) (b x)) :=
  Fixed.typed ((marked h s).rawJ (fun q => (Fixed.ordinary q).toPaths) j
    (Fixed.tm (pathMotive h s j) p) (Fixed.tm (pathBase h s p) w)
    (Fixed.tm h t) (Fixed.tm (idForm h s t) e))

end Annotated.Script

end

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}
variable {P : Obj X}

theorem moveMotive (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (fun x => a x ⟶ U j)) :
    TermAt E (fun x => transportMotive i j (a x) (f x) (P x)) (atPath i j a f) := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  let w := mapType (h.wk h.drop) (p.pull h.drop) h.var
  exact lambda h (funSpace d (univ _ j)) (constant d w)

theorem moveBeta (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (fun x => a x ⟶ U j))
    (t : TermAt E g a) (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    Same E (fun x => result i j (a x) (f x) (transportMotive i j (a x) (f x) (P x)) (g x) (b x))
      (call a (K (U j)) P g) j := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  let w := mapType (h.wk h.drop) (p.pull h.drop) h.var
  have k := beta h (funSpace d (univ _ j)) (constant d w) t
  exact (arrowEq (idForm h s t) (univ E j) k e e.same).thenEq
    (constBeta (idForm h s t) e (mapType h p t))

theorem move (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U j))
    (s : TermAt E f a) (t : TermAt E g a)
    (e : TermAt E b (fun x => ident i (a x) (f x) (g x)))
    (k : TermAt E v (call a (K (U j)) P f)) :
    TermAt E (fun x => transport i j (a x) (P x) (f x) (g x) (b x) (v x))
      (call a (K (U j)) P g) :=
  (path h s (moveMotive h s p) (k.conv (moveBeta h s p s (reflexive h s)).rev)
    t e).conv (moveBeta h s p t e)

end Annotated.Script

/-! Partial and full applications of the dependent eliminator for booleans. -/
namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

def bitLine (i : Nat) (P : Term) :=
  fibre bool i P yes ⟶ fibre bool i P no ⟶ pi bool (fibre bool i P)

def casesFn (i : Nat) (P y n : Term) :=
  let h := app (bool ⟶ U i) (bitLine i) (Write.C (.cases i)) P
  let F := pi bool (fibre bool i P)
  let k := val (fibre bool i P yes) (fibre bool i P no ⟶ F) h y
  val (fibre bool i P no) F k n

def choose (i : Nat) (P y n b : Term) :=
  app bool (fibre bool i P) (casesFn i P y n) b

variable (p : TermAt E a (fun _ => bool ⟶ U i))
    (y : TermAt E f (fun x => fibre bool i (a x) yes))
    (n : TermAt E g (fun x => fibre bool i (a x) no))
include p y n

theorem bitFn :
    TermAt E (fun x => casesFn i (a x) (f x) (g x)) (fun x => pi bool (fibre bool i (a x))) :=
  Fixed.typed (GeneralIIR.Builder.branch (fun q => (Fixed.ordinary q).toBranches) i
    (Fixed.tm (funSpace (bit _) (univ _ i)) p)
    (Fixed.tm (mapType (bit _) p (trueBit _)) y)
    (Fixed.tm (mapType (bit _) p (falseBit _)) n))

theorem byBit (s : TermAt E b (fun _ => bool)) :
    TermAt E (fun x => choose i (a x) (f x) (g x) (b x)) (call (K bool) (K (U i)) a b) :=
  applyTerm (bit E) (mapType (bit _) (p.pull (bit E).drop) (bit E).var) (bitFn p y n) s

theorem bitBeta (flag : Bool) :
    EqAt E (fun x => choose i (a x) (f x) (g x) (if flag then yes else no))
      (if flag then f else g) (fun x => fibre bool i (a x) (if flag then yes else no)) := by
  cases flag
  · exact Fixed.same (GeneralIIR.Builder.betaBool (fun q => (Fixed.ordinary q).toTwoRules) i
      (Fixed.tm (funSpace (bit _) (univ _ i)) p)
      (Fixed.tm (mapType (bit _) p (trueBit _)) y)
      (Fixed.tm (mapType (bit _) p (falseBit _)) n) false)
  · exact Fixed.same (GeneralIIR.Builder.betaBool (fun q => (Fixed.ordinary q).toTwoRules) i
      (Fixed.tm (funSpace (bit _) (univ _ i)) p)
      (Fixed.tm (mapType (bit _) p (trueBit _)) y)
      (Fixed.tm (mapType (bit _) p (falseBit _)) n) true)

end Annotated.Script

/-! Labelled ordinary IR terms for the natural numbers. -/
namespace Annotated.Counting
open Write

def plain : Params := ⟨⟨.plain,0,0⟩,unit 0,unit 0⟩
def done := plain.stop (star 0) (star 0)
def branch := plain.recField (unit 0)
  (fn (unit 0) (unit 0) fun _ => star 0)
  (fn (unit 0 ⟶ unit 0) plain.sig fun _ => done)
def either (b : Term) :=
  Script.choose 1 (fn bool (U 1) fun _ => plain.sig) done branch b
def signature := plain.arg bool (fn bool plain.sig either)
def ℕᵢ := plain.family signature

end Annotated.Counting

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

open GeneralIIR (Tree)
open GeneralIIR.Section (bound newest)

theorem eta {D : Family X} (h : Form E a i) (k : Form h.bind D j)
    (s : TermAt E f (prod a D)) :
    EqAt E (abs a D (fun x => act (a ∘ Prod.fst)
        (D ∘ fun p => (p.1.1,p.2)) (f ∘ Prod.fst) Prod.snd x))
        f (prod a D) := by
  let z := h.wk h.drop
  let w := k.wk (MTArrowPair h.drop h)
  refine ⟨lambda h k (applyTerm z w (s.pull h.drop) h.var),s,?_⟩
  intro Γ x p
  have m := GeneralIIR.Section.Form.fresh h p
  obtain ⟨l⟩ := h.has p
  obtain ⟨b⟩ := k.has m
  obtain ⟨t⟩ := s.has p
  let r := E.proj p l
  obtain ⟨d⟩ := h.sub r
  obtain ⟨c⟩ := k.sub (GeneralIIR.Section.Form.lift h r)
  obtain ⟨e⟩ := s.sub r
  obtain ⟨q⟩ := h.var.has m
  obtain ⟨v⟩ := w.sub (GeneralIIR.Section.Form.visit z m h.var)
  have u := Tree.lam l b ((Tree.app d.symm c.symm e.symm q).convert v)
  change Tree table (.term Γ _ (.lam _ _
    (.app _ _ _ (bound (a x) Γ.length (a x Γ :: Γ)))) _) at u
  rw [newest] at u
  exact ⟨u.trans (.eta l b t)⟩

theorem arrowEta (h : Form E a i) (w : Form E b j)
    (s : TermAt E f (fun x => a x ⟶ b x)) :
    EqAt E (fun x => fn (a x) (b x) (fun y => val (a x) (b x) (f x) y)) f
      (fun x => a x ⟶ b x) := eta h (w.wk h.drop) s

theorem singletonEta (w : Form E a i) (s : TermAt E f (fun x => unit 0 ⟶ a x)) :
    EqAt E (fun x => fn (unit 0) (a x) fun _ => val (unit 0) (a x) (f x) (star 0)) f
        (fun x => unit 0 ⟶ a x) := by
  let h := one E 0
  let c := w.wk h.drop
  let u := arrowEq (one _ 0) c (s.pull h.drop).same (sole _ 0) (unitPath h.var).rev
  exact (lamEq h c u).thenEq (arrowEta h w s)

end Annotated.Script

/-!
Congruence with changes in both type labels. In the dependent case,
a label also occurs inside the lookup operations of the body itself.
-/
namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

open GeneralIIR (Tree)
variable {D D' L L' : Family X}

theorem applyAlong (z : Same E a b i) (w : Same (Form.bind z.first) D D' j)
    (s : EqAt E f g (prod a D)) (e : EqAt E t u a) :
    EqAt E (act a D f t) (act b D' g u) (fill D t) := by
  let r := applyTerm z.first w.first s.first e.first
  have p : GeneralIIR.Section.EqAt E (act a D f t) (act b D' g u) (fill D t) := by
    intro Γ x h
    obtain ⟨c⟩ := z.path h
    obtain ⟨q⟩ := w.path (GeneralIIR.Section.Form.fresh z.first h)
    obtain ⟨k⟩ := viaId w.second (.extend c.base c) (acrossBody z h)
    obtain ⟨m⟩ := s.path h
    obtain ⟨n⟩ := e.path h
    obtain ⟨v⟩ := w.first.sub (GeneralIIR.Section.Form.visit z.first h e.first)
    exact ⟨(Tree.app c (q.trans k) m n).convert v⟩
  exact ⟨r,GeneralIIR.Section.EqAt.other (w.first.pull (e.first.insert z.first)) r p,p⟩

theorem arrowAlong {d d' : Obj X} (z : Same E a b i) (w : Same E d d' j)
    (s : EqAt E f g (fun x => a x ⟶ d x)) (e : EqAt E t u a) :
    EqAt E (call a d f t) (call b d' g u) d :=
  applyAlong z (w.pull (Form.drop z.first)) s e

theorem lambdaAlong (z : Same E a b i) (w : Same (Form.bind z.first) D D' j)
    (s : EqAt (Form.bind z.first) L L' D) :
    EqAt E (abs a D L) (abs b D' L') (prod a D) := by
  let r := lambda z.first w.first s.first
  have p : GeneralIIR.Section.EqAt E (abs a D L) (abs b D' L') (prod a D) := by
    intro Γ x h
    let m := GeneralIIR.Section.Form.fresh z.first h
    obtain ⟨c⟩ := z.path h
    obtain ⟨q⟩ := w.path m
    let e := Tree.extend c.base c
    let u := acrossBody z h
    obtain ⟨k⟩ := viaId w.second e u
    obtain ⟨n⟩ := s.path m
    obtain ⟨r⟩ := s.second.has ((Form.bind z.first).snd u)
    obtain ⟨p⟩ := s.second.sub u
    obtain ⟨v⟩ := viaId w.first e u
    exact ⟨Tree.lam c (q.trans k) (n.trans
      (p.symm.trans ((Tree.changeBase e.contextSymm (Tree.substId r)).convert v.symm)))⟩
  exact ⟨r,GeneralIIR.Section.EqAt.other (makePi z.first w.first) r p,p⟩

end Annotated.Script

section
/-!
A change of assignment is represented by a link over the identity.
Successive extensions give simultaneous substitution without comparing
the spelling of the application labels.
-/
namespace GeneralIIR.Section
theorem Arrow.pair {d : Display} {X Y : Type} {E : Base d X} {F : Base d Y}
    {s : X → Y} {A : Obj Y} {i : Nat} (u : Arrow E F s) (h : Form F A i) :
    Arrow (Form.bind (h.pull u)) h.bind (fun p => (s p.1,p.2)) := by
  have g {Γ : Context} {p : X × Word} (v : Slot E (A ∘ s) Γ p) :
      Slot F A Γ (s p.1,p.2) := ⟨u.pt v.pos,v.use,v.weaken⟩
  exact ⟨fun v => g v,fun r => ⟨g r.left,g r.right,u.link r.base,r.top⟩⟩
end GeneralIIR.Section

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

open GeneralIIR (Tree Context)

abbrev Link {s t : X → Y} (_r : Arrow E F s) (_k : Arrow E F t) :=
  ∀ ⦃Γ : Context⦄ ⦃x : X⦄, E.pt Γ x → F.link Γ (s x) Γ (t x) .id

namespace Link

variable {s l : X → Y} {r : Arrow E F s} {k : Arrow E F l}
variable {A B : Obj Y}

theorem unit (r : Arrow E F s) : Link r r := fun _ _ p => F.refl (r.pt p)

theorem types (e : Link r k) (h : Form F A i) :
    Same E (A ∘ s) (A ∘ l) i := by
  refine ⟨h.wk r,h.wk k,?_⟩
  intro Γ x p
  obtain ⟨w⟩ := E.valid p
  exact viaId h w (e p)

theorem terms (e : Link r k) (h : Form F A i) (q : TermAt F B A) :
    EqAt E (B ∘ s) (B ∘ l) (A ∘ s) := by
  let c := e.types h
  refine ⟨q.pull r,(q.pull k).conv c.rev,?_⟩
  intro Γ x p
  obtain ⟨b⟩ := q.has (k.pt p)
  obtain ⟨z⟩ := c.path p
  obtain ⟨u⟩ := q.sub (e p)
  exact ⟨u.symm.trans ((Tree.substId b).convert z.symm)⟩

theorem extend (e : Link r k) (h : Form F A i)
    (a₀ : TermAt E f (A ∘ s)) (a₁ : TermAt E g (A ∘ l))
    (z : EqAt E f g (A ∘ s)) :
    Link (insertOver r h a₀) (insertOver k h a₁) := by
  intro Γ x p
  refine ⟨(insertOver r h a₀).pt p,(insertOver k h a₁).pt p,e p,?_⟩
  obtain ⟨c⟩ := (e.types h).path p
  obtain ⟨b⟩ := a₁.has p
  obtain ⟨w⟩ := z.path p
  exact ⟨((Tree.substId b).convert c.symm).trans w.symm⟩

end Link

end Annotated.Script

end

namespace Annotated.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

variable {k : Nat}

abbrev Row (X : Type) := Family (X × Term)
def restrictAt (H : Row X) (s : Obj X) : Family X := fun t => H ((t.1,s t.1),t.2)
def useAt (H : Row X) (s t : Obj X) : Obj X := fun x => H ((x,s x),t x)

variable {D : Family X} {R L : Row X} {s t₀ p q : Obj X}
variable (h : Form E a i) (d : Form h.bind D j)
    (m : TermAt E s a) (n : TermAt E t₀ a) (e : EqAt E s t₀ a)
    (u₀ : TermAt E p (fill D s)) (v₀ : TermAt E q (fill D t₀))
    (k₀ : EqAt E p q (fill D s))

include h d m n e u₀ v₀ k₀

theorem together (r : Form d.bind R k) : Same E (useAt R s p) (useAt R t₀ q) k := by
  let v := (Link.unit (GeneralIIR.Section.Arrow.refl E)).extend h m n e
  exact (v.extend d u₀ v₀ k₀).types r

theorem togetherBody (r : Form d.bind R k) (c : TermAt d.bind L R) :
    EqAt E (useAt L s p) (useAt L t₀ q) (useAt R s p) := by
  let v := (Link.unit (GeneralIIR.Section.Arrow.refl E)).extend h m n e
  exact (v.extend d u₀ v₀ k₀).terms r c

end Annotated.Script

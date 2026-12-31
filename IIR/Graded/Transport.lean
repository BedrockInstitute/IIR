module

public import IIR.Graded.Weakening

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

section
variable {P : Obj X}
variable [Fits i] [Fits j]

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

end

section
def bitLine (i : Nat) (P : Term) :=
  fibre bool i P yes ⟶ fibre bool i P no ⟶ pi bool (fibre bool i P)

def casesFn (i : Nat) (P y n : Term) :=
  let h := app (bool ⟶ U i) (bitLine i) (Write.C (.cases i)) P
  let F := pi bool (fibre bool i P)
  let k := val (fibre bool i P yes) (fibre bool i P no ⟶ F) h y
  val (fibre bool i P no) F k n

def choose (i : Nat) (P y n b : Term) :=
  app bool (fibre bool i P) (casesFn i P y n) b

variable [Fits i]
variable (p : TermAt E a (fun _ => bool ⟶ U i))
    (y : TermAt E f (fun x => fibre bool i (a x) yes))
    (n : TermAt E g (fun x => fibre bool i (a x) no))
include p y n

theorem bitFn :
    TermAt E (fun x => casesFn i (a x) (f x) (g x)) (fun x => pi bool (fibre bool i (a x))) :=
  Fixed.typed (GeneralIIR.Tight.Builder.branch (fun q => (Fixed.ordinary q).toBranches) i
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
  · exact Fixed.same (GeneralIIR.Tight.Builder.betaBool (fun q => (Fixed.ordinary q).toTwoRules) i
      (Fixed.tm (funSpace (bit _) (univ _ i)) p)
      (Fixed.tm (mapType (bit _) p (trueBit _)) y)
      (Fixed.tm (mapType (bit _) p (falseBit _)) n) false)
  · exact Fixed.same (GeneralIIR.Tight.Builder.betaBool (fun q => (Fixed.ordinary q).toTwoRules) i
      (Fixed.tm (funSpace (bit _) (univ _ i)) p)
      (Fixed.tm (mapType (bit _) p (trueBit _)) y)
      (Fixed.tm (mapType (bit _) p (falseBit _)) n) true)

end

section
open GeneralIIR.Tight (Tree)

section
open GeneralIIR.Tight.Section (bound newest)

theorem eta {D : Family X} (h : Form E a i) (k : Form h.bind D j)
    (s : TermAt E f (prod a D)) :
    EqAt E (abs a D (fun x => act (a ∘ Prod.fst)
        (D ∘ fun p => (p.1.1,p.2)) (f ∘ Prod.fst) Prod.snd x))
        f (prod a D) := by
  let z := h.wk h.drop
  let w := k.wk (MTArrowPair h.drop h)
  refine ⟨lambda h k (applyTerm z w (s.pull h.drop) h.var),s,?_⟩
  simp only [← GeneralIIR.Tight.Section.oldProd, ← GeneralIIR.Tight.Section.oldAbs, ← GeneralIIR.Tight.Section.oldAct] at s ⊢
  exact GeneralIIR.Tight.Section.eta h k s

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

end

section
variable {D D' L L' : Family X}

theorem applyAlong (z : Same E a b i) (w : Same (Form.bind z.first) D D' j)
    (s : EqAt E f g (prod a D)) (e : EqAt E t u a) :
    EqAt E (act a D f t) (act b D' g u) (fill D t) := by
  let r := applyTerm z.first w.first s.first e.first
  have p : GeneralIIR.Tight.Section.EqAt E (act a D f t) (act b D' g u) (fill D t) := by
    intro Γ x h
    obtain ⟨c⟩ := z.path h
    obtain ⟨q⟩ := w.path (GeneralIIR.Tight.Section.Form.fresh z.first h)
    obtain ⟨k⟩ := viaId w.second (.extend c.base c) (acrossBody z h)
    obtain ⟨m⟩ := s.path h
    obtain ⟨n⟩ := e.path h
    obtain ⟨v⟩ := w.first.sub (GeneralIIR.Tight.Section.Form.visit z.first h e.first)
    simp only [← GeneralIIR.Tight.Section.oldProd, ← GeneralIIR.Tight.Section.oldAct] at m ⊢
    exact ⟨(Tree.app c (q.trans k) m n).convert v⟩
  exact ⟨r,GeneralIIR.Tight.Section.EqAt.other (w.first.pull (e.first.insert z.first)) r p,p⟩

theorem arrowAlong {d d' : Obj X} (z : Same E a b i) (w : Same E d d' j)
    (s : EqAt E f g (fun x => a x ⟶ d x)) (e : EqAt E t u a) :
    EqAt E (call a d f t) (call b d' g u) d :=
  applyAlong z (w.pull (Form.drop z.first)) s e

theorem lambdaAlong (z : Same E a b i) (w : Same (Form.bind z.first) D D' j)
    (s : EqAt (Form.bind z.first) L L' D) :
    EqAt E (abs a D L) (abs b D' L') (prod a D) := by
  let r := lambda z.first w.first s.first
  have p : GeneralIIR.Tight.Section.EqAt E (abs a D L) (abs b D' L') (prod a D) := by
    intro Γ x h
    let m := GeneralIIR.Tight.Section.Form.fresh z.first h
    obtain ⟨c⟩ := z.path h
    obtain ⟨q⟩ := w.path m
    let e := Tree.extend c.base c
    let u := acrossBody z h
    obtain ⟨k⟩ := viaId w.second e u
    obtain ⟨n⟩ := s.path m
    obtain ⟨r⟩ := s.second.has ((Form.bind z.first).snd u)
    obtain ⟨p⟩ := s.second.sub u
    obtain ⟨v⟩ := viaId w.first e u
    simp only [← GeneralIIR.Tight.Section.oldProd, ← GeneralIIR.Tight.Section.oldAbs]
    exact ⟨Tree.lam c (q.trans k) (n.trans
      (p.symm.trans ((Tree.changeBase e.contextSymm (Tree.substId r)).convert v.symm)))⟩
  exact ⟨r,GeneralIIR.Tight.Section.EqAt.other (makePi z.first w.first) r p,p⟩

end

end

end Annotated.Layered.Script

section
namespace GeneralIIR.Tight.Section
theorem Arrow.pair {d : Window} {X Y : Type} {E : Base d X} {F : Base d Y}
    {s : X → Y} {A : Obj Y} {i : Nat} (u : Arrow E F s) (h : Form F A i) :
    Arrow (Form.bind (h.pull u)) h.bind (fun p => (s p.1,p.2)) := by
  have g {Γ : Context} {p : X × Word} (v : Slot E (A ∘ s) Γ p) :
      Slot F A Γ (s p.1,p.2) := ⟨u.pt v.pos,v.use,v.weaken⟩
  exact ⟨fun v => g v,fun r => ⟨g r.left,g r.right,u.link r.base,r.top⟩⟩
end GeneralIIR.Tight.Section

namespace Annotated.Layered.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j : Nat} {a b c f g t v u : Obj X}

open GeneralIIR (Context)
open GeneralIIR.Tight (Tree)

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

end Annotated.Layered.Script

end

namespace Annotated.Layered.Script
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
  let v := (Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)).extend h m n e
  exact (v.extend d u₀ v₀ k₀).types r

theorem togetherBody (r : Form d.bind R k) (c : TermAt d.bind L R) :
    EqAt E (useAt L s p) (useAt L t₀ q) (useAt R s p) := by
  let v := (Link.unit (GeneralIIR.Tight.Section.Arrow.refl E)).extend h m n e
  exact (v.extend d u₀ v₀ k₀).terms r c

end Annotated.Layered.Script

namespace Annotated.Layered

section
/-! Two independent resources. A spare level permits constructor/
eliminator labels. A charge is needed only for expanding small data. -/
open IIR Stratification.FiniteBounds

class Deep [b : Book] (n : Nat) : Prop where
  height : n+2 ≤ b.cap

class Charged [b : Book] (n : Nat) : Prop where
  allowed : b.pay n

class Span [b : Book] (r : Levels) : Prop where
  bound : r.sig + 1 ≤ b.cap

variable [b : Book]
instance shallow : Deep 0 := ⟨b.base⟩

instance deepMax (i j : Nat) [Deep i] [Deep j] : Deep (max i j) := by
  constructor
  have := Deep.height (n:=i)
  have := Deep.height (n:=j)
  omega

instance step (i : Nat) [Deep i] : Fits (i+1) := ⟨Deep.height (n:=i)⟩
instance (priority := low) spare (i : Nat) [Deep i] : Fits i :=
  ⟨Nat.le_of_succ_le (Deep.height (n:=i))⟩

instance plain (i j : Nat) [Deep i] [Fits j] : Span ⟨.plain,i,j⟩ :=
  ⟨by have := Deep.height (n:=i); have := Fits.paid (n:=j); simp [Levels.sig]; omega⟩

instance indexed (k i j : Nat) [Fits k] [Deep i] [Fits j] : Span ⟨.indexed k,i,j⟩ :=
  ⟨by have := Deep.height (n:=i); have := Fits.paid (n:=j)
      have := Fits.paid (n:=k); simp [Levels.sig]; omega⟩

namespace Span
variable (r : Levels) [Span r]

instance first : Deep r.i := by
  have q := bound (r:=r)
  constructor
  rcases r with ⟨_|k,i,j⟩ <;> simp only [Levels.sig] at q ⊢ <;> omega

instance second : Fits r.j := by
  have q := bound (r:=r)
  constructor
  rcases r with ⟨_|k,i,j⟩ <;> simp only [Levels.sig] at q ⊢ <;> omega

instance data : Fits r.data := by
  have q := bound (r:=r)
  constructor
  rcases r with ⟨_|k,i,j⟩ <;> simp only [Levels.data,Levels.sig] at q ⊢ <;> omega

instance total : Fits r.sig := ⟨bound (r:=r)⟩

instance index : Fits (Annotated.Script.ixLevel r) := by
  have q := bound (r:=r)
  constructor
  rcases r with ⟨_|k,i,j⟩ <;> simp only [Annotated.Script.ixLevel,Levels.sig] at q ⊢ <;> omega
end Span

abbrev Allowed (r : Levels) := GeneralIIR.Tight.Builder.Permit r

instance (priority := low) charged (r : Levels) [Charged r.i] : Allowed r := by
  constructor
  intro i p
  unfold active at p
  split at p
  · cases p
  next no =>
    have w : r.i ≤ r.data := by rcases r with ⟨_|k,i,j⟩ <;> simp [Levels.data] <;> omega
    have e : r.i = r.data := by omega
    rw [List.mem_singleton,←e] at p
    subst i
    exact Charged.allowed (n:=r.i)

instance flat (sh : Shape) (i : Nat) : Allowed ⟨sh,i,i⟩ := by
  cases sh <;> constructor <;> simp [active,Levels.data,Nat.le_max_left]

instance over (i j : Nat) : Allowed ⟨.indexed (i+1),i,j⟩ := by
  constructor
  simp [active,Levels.data]

abbrev ledger (k b : Nat) : Book := ⟨k+2,fun n => n < b,by omega⟩

namespace Script
export Annotated.Script (ixLevel familyAt spec ix sigTy toFamily atRoot atFamily atOutput familySlot branchOut branches decoded serve)
end Script

end

section
/-! The same bounds suffice at every stage, including a final
signature indexed by the upper of two adjacent universe levels. -/
section
variable [b : Book]
theorem lowCalls : Span ⟨.indexed 0,0,0⟩ ∧ Allowed ⟨.indexed 0,0,0⟩ ∧
    Span ⟨.indexed 1,0,1⟩ ∧ Allowed ⟨.indexed 1,0,1⟩ :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

theorem chargedAt (i : Nat) [Deep i] [Charged i] :
    Span ⟨.plain,i,i+1⟩ ∧ Allowed ⟨.plain,i,i+1⟩ ∧ Span ⟨.indexed 0,i,i+1⟩ ∧
      Allowed ⟨.indexed 0,i,i+1⟩ ∧ Span ⟨.indexed (i+1),0,i+1⟩ :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

end
theorem ledgerAt (k b i : Nat) (a : i ≤ k) (e : i < b) :
    @Deep (ledger k b) i ∧ @Charged (ledger k b) i :=
  by
    letI := ledger k b
    exact ⟨⟨Nat.add_le_add_right a 2⟩,⟨e⟩⟩

end

section
open GeneralIIR.Tight.Builder

section
/-! Staged insertion of the checked signature rows at a fixed book. -/
class WithIR [Book] : Prop where
  signatures : Core master

instance coreDefault [Book] : WithIR := ⟨fullCore⟩

def nonIndex [Book] (i j : Nat) [Span ⟨.plain,i,j⟩] : Plain.Rank :=
  ⟨i,j,Span.bound (r:=⟨.plain,i,j⟩)⟩
def withIndex [Book] (k i j : Nat) [Span ⟨.indexed k,i,j⟩] : Indexed.Rank :=
  ⟨i,j,k,Span.bound (r:=⟨.indexed k,i,j⟩)⟩

namespace Fixed
variable [Book] [WithIR]

theorem core : Includes atTable Core := fun h => h.symm ▸ WithIR.signatures
theorem fields : Includes atTable Plain.Fields := fun h => (core h).plain.toFields
theorem indexed : Includes atTable Indexed.Fields := fun h => (core h).indexed.toFields

end Fixed
namespace Script
open Write

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {r : IIR.Levels}
  {I O f v z S a u : Obj X} {i j k l : Nat}

structure Index (E : Base X) (r : IIR.Levels) (I : Obj X) : Prop where
  ty : Form E I (ixLevel r)
  skip : r.shape = .plain → I = fun _ => unit 0

structure Scheme (E : Base X) (r : IIR.Levels) (I O : Obj X) : Prop extends Index E r I where
  outputs : TermAt E O (familyAt r I r.j)

theorem Index.pull {m : Y → X} (h : Index E r I) (p : Arrow F E m) :
    Index F r (I ∘ m) := ⟨h.ty.wk p,fun k => by rw [h.skip k]; rfl⟩

theorem Scheme.pull {m : Y → X} (h : Scheme E r I O) (p : Arrow F E m) :
    Scheme F r (I ∘ m) (O ∘ m) :=
  ⟨h.toIndex.pull p,h.outputs.pull p⟩

theorem Index.family (h : Index E r I) (l : Nat) [Fits l] :
    Form E (familyAt r I l) (max (ixLevel r) (l+1)) := by
  rcases r with ⟨_|k,i,j⟩
  · simp only [ixLevel,Nat.zero_max]
    exact univ E l
  · exact funSpace h.ty (univ E l)

theorem Index.read [Fits l] (h : Index E r I) (f : TermAt E O (familyAt r I l))
    (s : TermAt E v I) : Form E (ix r I l O v) l := by
  rcases r with ⟨_|k,i,j⟩
  · exact f
  · exact mapType h.ty f s

theorem Scheme.output [Span r] (h : Scheme E r I O) (s : TermAt E v I) :
    Form E (fun x => (spec r I O x).output (v x)) r.j :=
  h.read h.outputs s

theorem Scheme.basic (i : Nat) (q : Form E O j) :
    Scheme E ⟨.plain,i,j⟩ (fun _ => unit 0) O :=
  ⟨⟨one E 0,fun _ => rfl⟩,q⟩

theorem Scheme.full (i : Nat) (p : Form E I k) (q : TermAt E O (fun x => I x ⟶ U j)) :
    Scheme E ⟨.indexed k,i,j⟩ I O :=
  ⟨⟨p,fun e => by cases e⟩,q⟩

def Scheme.unmarked [Span ⟨.plain,i,j⟩] (p : Scheme E ⟨.plain,i,j⟩ I O) :
    Plain.Params (Fixed.site E) (nonIndex i j) :=
  ⟨Fixed.ty (i := j) p.outputs⟩

def Scheme.labelled [Span ⟨.indexed k,i,j⟩] (p : Scheme E ⟨.indexed k,i,j⟩ I O) :
    Indexed.Params (Fixed.site E) (withIndex k i j) :=
  by
    letI : Annotated.Layered.Fits j := Span.second (r:=⟨.indexed k,i,j⟩)
    exact ⟨Fixed.ty p.ty,Fixed.tm (funSpace p.ty (univ _ j)) p.outputs⟩

variable [Span r]
theorem Scheme.results (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x)) :
    Form E (branchOut r I O a u) (max r.i r.j) := by
  rcases r with ⟨_|k,i,j⟩
  · exact funSpace h p.outputs
  · exact Fixed.formed (p.labelled.outputs (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m))

variable [WithIR]

theorem Scheme.sig (p : Scheme E r I O) : Form E (sigTy r I O) r.sig := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.formed (p.unmarked.sig (Plain.visible Fixed.fields))
  · exact Fixed.formed (p.labelled.sig (Indexed.visible Fixed.indexed))

theorem Scheme.stop (p : Scheme E r I O) (g : TermAt E z I)
    (t : TermAt E v (ix r I r.j O z)) :
    TermAt E (fun x => (spec r I O x).stop (z x) (v x)) (sigTy r I O) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.stop Fixed.fields (Fixed.tm (p.output g) t))
  · exact Fixed.typed (p.labelled.stop Fixed.indexed (Fixed.tm p.ty g) (Fixed.tm (p.output g) t))

theorem Scheme.arg (p : Scheme E r I O) (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ (spec r I O x).sig)) :
    TermAt E (fun x => (spec r I O x).arg (a x) (S x)) (sigTy r I O) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.arg Fixed.fields (Fixed.ty h) (Fixed.tm (funSpace h p.sig) t))
  · exact Fixed.typed (p.labelled.arg Fixed.indexed (Fixed.ty h) (Fixed.tm (funSpace h p.sig) t))

theorem Scheme.recField (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    TermAt E (fun x => (spec r I O x).recField (a x) (u x) (S x)) (sigTy r I O) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.recField Fixed.fields (Fixed.ty h)
      (Fixed.tm (funSpace (p.results h m) p.sig) t))
  · exact Fixed.typed (p.labelled.recField Fixed.indexed (Fixed.ty h) (Fixed.tm (funSpace h p.ty) m)
      (Fixed.tm (funSpace (p.results h m) p.sig) t))

end Script

end

section
/-! Read-only family and decoder syntax in the labelled calculus. -/
class WithData [Book] : Prop extends WithIR where
  plain : Plain.Reading master
  indexed : Indexed.Reading master

instance dataDefault [Book] : WithData where
  plain := Plain.allData
  indexed := Indexed.allData

instance plainPermit [Book] (i j : Nat) [Span ⟨.plain,i,j⟩] [u : Allowed ⟨.plain,i,j⟩] :
    Permit (nonIndex i j).cfg := u
instance indexedPermit [Book] (k i j : Nat) [Span ⟨.indexed k,i,j⟩] [u : Allowed ⟨.indexed k,i,j⟩] :
    Permit (withIndex k i j).cfg := u

namespace Fixed
variable [Book] [WithData]

theorem plainReading : Includes atTable Plain.Reading := fun h => h.symm ▸ WithData.plain
theorem indexedReading : Includes atTable Indexed.Reading := fun h => h.symm ▸ WithData.indexed

end Fixed
namespace Script
open Write

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {r : IIR.Levels}
  {I O T v z S a u : Obj X} {i j k l : Nat}

omit [Book] in
theorem fieldLevel (r : IIR.Levels) : max r.i r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [IIR.Levels.data] <;> omega

omit [Book] in
theorem positionLevel (r : IIR.Levels) : max (ixLevel r) r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [IIR.Levels.data,ixLevel] <;> omega

omit [Book] in
theorem familyLevel (r : IIR.Levels) : max (ixLevel r) (r.data+1) = r.data+1 :=
  Nat.max_eq_right (Nat.le.step ((positionLevel r) ▸ Nat.le_max_left ..))

structure Decoder (E : Base X) (r : IIR.Levels) (I O T v : Obj X) : Prop extends Scheme E r I O where
  carrier : TermAt E T (familyAt r I r.data)
  readout : TermAt E v (atRoot r I O T)

theorem Decoder.pull {m : Y → X} (h : Decoder E r I O T v) (p : Arrow F E m) :
    Decoder F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) :=
  ⟨h.toScheme.pull p,h.carrier.pull p,h.readout.pull p⟩

variable [Span r]
theorem Decoder.fiber (d : Decoder E r I O T v) (s : TermAt E z I) :
    Form E (ix r I r.data T z) r.data := d.read d.carrier s

theorem Scheme.answer (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data))
    (s : TermAt E z I) :
    Form E (fun x => ix r I r.data T z x ⟶ ix r I r.j O z x) (max r.data r.j) :=
  funSpace (p.read c s) (p.output s)

theorem Scheme.atRootType (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data)) :
    Form E (atRoot r I O T) (max r.data r.j) := by
  rcases r with ⟨_|k,i,j⟩
  · exact funSpace c p.outputs
  · exact (makePi p.ty ((p.pull p.ty.drop).answer (c.pull p.ty.drop) p.ty.var)).level
      (by simp [ixLevel,IIR.Levels.data]; omega)

theorem Decoder.inspect (d : Decoder E r I O T v) (s : TermAt E z I) :
    TermAt E (fun x => (spec r I O x).read (T x) (v x) (z x))
      (fun x => ix r I r.data T z x ⟶ ix r I r.j O z x) := by
  rcases r with ⟨_|k,i,j⟩
  · exact d.readout
  · exact applyTerm d.ty ((d.pull d.ty.drop).answer (d.carrier.pull d.ty.drop) d.ty.var) d.readout s

variable [WithData] [Allowed r]

theorem Scheme.carrier (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    TermAt E (atFamily r I O S) (toFamily r I) := by
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.base (fun h => (Fixed.plainReading h).toFamilies)
      (Fixed.tm p.sig s))
  · exact Fixed.typed (p.labelled.base (fun h => (Fixed.indexedReading h).toFamilies)
      (Fixed.tm p.sig s))

theorem Scheme.decoder (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    Decoder E r I O (atFamily r I O S) (atOutput r I O S) := by
  refine ⟨p,p.carrier s,?_⟩
  rcases r with ⟨_|k,i,j⟩
  · exact Fixed.typed (p.unmarked.actual Fixed.plainReading (Fixed.tm p.sig s)).out
  · exact Fixed.typed (p.labelled.actual Fixed.indexedReading (Fixed.tm p.sig s)).out

end Script

end

end

end Annotated.Layered

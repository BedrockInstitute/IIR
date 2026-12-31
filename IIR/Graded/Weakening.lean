module

public import IIR.Tight.Structural

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered

section
/-!
A bridge from a fixed, annotated term calculus to the parametric
signature builder. All expressions, including tags, are retained.
-/
open GeneralIIR.Tight

class Book where
  cap : Nat
  pay : Nat → Prop
  base : 2 ≤ cap

instance panel [b : Book] : Builder.Panel := ⟨b.cap,b.pay⟩

class Fits [b : Book] (n : Nat) : Prop where
  paid : n+1 ≤ b.cap

instance low [b : Book] : Fits 0 := ⟨Nat.le_trans (by decide) b.base⟩
instance firstBound [b : Book] : Fits 1 := ⟨b.base⟩
instance larger [b : Book] (i j : Nat) [Fits i] [Fits j] : Fits (max i j) := by
  constructor
  have a := Fits.paid (n := i)
  have v := Fits.paid (n := j)
  omega
instance grant [b : Book] (i : Nat) [Fits i] : Builder.Fits i := ⟨Fits.paid (n := i)⟩
abbrev table [Book] := Builder.frame Builder.master
abbrev Word := Section.Word

namespace Script

abbrev Base [Book] := Section.Base table
abbrev Family (X : Type) := Section.Body X
export GeneralIIR.Tight.Section (Obj Arrow K U fill)
export GeneralIIR.Section (prod act abs)

variable {X : Type}
abbrev TermAt [Book] (E : Base X) (t A : Obj X) := Section.TermAt E t A
abbrev Form [Book] (E : Base X) (A : Obj X) (i : Nat) := TermAt E A (K (U i))

structure EqAt [Book] (E : Base X) (t u A : Obj X) : Prop where
  first : TermAt E t A
  second : TermAt E u A
  path : Section.EqAt E t u A

abbrev Same [Book] (E : Base X) (A B : Obj X) (i : Nat) := EqAt E A B (K (U i))

end Script

namespace Fixed
open _root_.Annotated.Layered.Script Builder

variable [Book] {X Y : Type} {E : Base X} {F : Base Y} {i j : Nat}

abbrev atTable : Requirement := fun d => d = master

def site (E : Base X) : Stage atTable X where
  site _ h := h.symm ▸ E

theorem ordinary : Includes atTable Ordinary := fun h => h.symm ▸ Builder.ordinary

def ty {a : Obj X} (p : Form E a i) : TypeAt (site E) i where
  code := a
  ok := by
    intro d h
    cases h
    exact p

def tm {a t : Obj X} (p : Form E a i) (u : TermAt E t a) : Value (ty p) where
  code := t
  ok := by
    intro d h
    cases h
    exact u

theorem formed (a : TypeAt (site E) i) : Form E a.code i := a.ok rfl
theorem typed {a : TypeAt (site E) i} (u : Value a) : TermAt E u.code a.code := u.ok rfl

theorem same {a : TypeAt (site E) i} {t u : Value a} (p : t.Path u) :
    EqAt E t.code u.code a.code := ⟨typed t,typed u,p rfl⟩

end Fixed

end

namespace Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {i j k : Nat} {a b c f g t v u : Obj X}

abbrev Form.bind (h : Form E a i) : Base (X × Word) :=
  GeneralIIR.Tight.Section.Form.bind h

theorem Form.drop (h : Form E a i) : Arrow h.bind E Prod.fst :=
  GeneralIIR.Tight.Section.Form.drop h

theorem Form.var (h : Form E a i) : TermAt h.bind Prod.snd (a ∘ Prod.fst) :=
  GeneralIIR.Tight.Section.Form.var h

theorem TermAt.pull {t A : Obj Y} {w : X → Y} (p : TermAt F t A) (r : Arrow E F w) :
    TermAt E (t ∘ w) (A ∘ w) := GeneralIIR.Tight.Section.TermAt.pull p r

theorem TermAt.same (p : TermAt E t a) : EqAt E t t a :=
  ⟨p,p,GeneralIIR.Tight.Section.TermAt.same p⟩

theorem EqAt.rev (p : EqAt E f g a) : EqAt E g f a :=
  ⟨p.second,p.first,GeneralIIR.Tight.Section.EqAt.rev p.path⟩

theorem EqAt.thenEq (p : EqAt E f g a) (q : EqAt E g t a) : EqAt E f t a :=
  ⟨p.first,q.second,GeneralIIR.Tight.Section.EqAt.chain p.path q.path⟩

theorem EqAt.pull {f g a : Obj Y} {w : X → Y} (p : EqAt F f g a) (r : Arrow E F w) :
    EqAt E (f ∘ w) (g ∘ w) (a ∘ w) :=
  ⟨p.first.pull r,p.second.pull r,fun h => p.path (r.pt h)⟩

theorem TermAt.conv (p : TermAt E f a) (e : Same E a b i) : TermAt E f b :=
  p.convert e.first e.path

theorem EqAt.conv (p : EqAt E f g a) (e : Same E a b i) : EqAt E f g b :=
  ⟨p.first.conv e,p.second.conv e,GeneralIIR.Tight.Section.EqAt.convert p.path e.path⟩

theorem EqAt.right (_a₀ : Form E a i) (_h : TermAt E f a) (p : EqAt E f g a) :
    TermAt E g a := p.second

theorem Form.wk {a : Obj Y} {s : X → Y} (h : Form F a i) (r : Arrow E F s) :
    Form E (a ∘ s) i := h.pull r

theorem Form.level (h : Form E a i) (e : i = j) : Form E a j := e ▸ h
theorem univ (E : Base X) (i : Nat) [Fits i] : Form E (K (U i)) (i+1) :=
  GeneralIIR.Tight.Section.universeAt E i Fits.paid

theorem MTArrowPair {s : X → Y} {A : Obj Y} (u : Arrow E F s) (h : Form F A i) :
    Arrow (h.wk u).bind h.bind (fun p => (s p.1,p.2)) := by
  have g {Γ : GeneralIIR.Context} {p : X × Term} (v : GeneralIIR.Tight.Section.Slot E (A ∘ s) Γ p) :
      GeneralIIR.Tight.Section.Slot F A Γ (s p.1,p.2) := ⟨u.pt v.pos,v.use,v.weaken⟩
  exact ⟨fun v => g v,fun r => ⟨g r.left,g r.right,u.link r.base,r.top⟩⟩

variable {B D v' : Family X}

theorem makePi (h : Form E a i) (r : Form h.bind B j) :
    Form E (prod a B) (max i j) := GeneralIIR.Tight.Section.exactPi h r

theorem lambda (h : Form E a i) (r : Form h.bind B j) (p : TermAt h.bind D B) :
    TermAt E (abs a B D) (prod a B) := GeneralIIR.Tight.Section.exactAbs h r p

theorem applyTerm (h : Form E a i) (r : Form h.bind B j) (p : TermAt E f (prod a B))
    (w : TermAt E t a) : TermAt E (act a B f t) (fill B t) :=
  GeneralIIR.Tight.Section.exactAct h r p w

theorem beta (h : Form E a i) (r : Form h.bind B j) (p : TermAt h.bind D B)
    (w : TermAt E t a) : EqAt E (act a B (abs a B D) t) (fill D t) (fill B t) :=
  ⟨applyTerm h r (lambda h r p) w,p.pull (w.insert h),GeneralIIR.Tight.Section.exactBeta h r p w⟩

theorem applyEq (h : Form E a i) (r : Form h.bind B j)
    (s : EqAt E f g (prod a B)) (w : TermAt E t a) (e : EqAt E t u a) :
    EqAt E (act a B f t) (act a B g u) (fill B t) := by
  have v := applyTerm h r s.first w
  have z : GeneralIIR.Tight.Section.EqAt E (act a B f t) (act a B g u) (fill B t) :=
    GeneralIIR.Tight.Section.exactEq h r s.path w e.path
  exact ⟨v,GeneralIIR.Tight.Section.EqAt.other (r.pull (w.insert h)) v z,z⟩

theorem lamEq (h : Form E a i) (r : Form h.bind B j)
    (p : EqAt h.bind D v' B) :
    EqAt E (abs a B D) (abs a B v') (prod a B) := by
  refine ⟨lambda h r p.first,lambda h r p.second,?_⟩
  intro Γ x z
  obtain ⟨m⟩ := h.has z
  obtain ⟨n⟩ := r.has (GeneralIIR.Tight.Section.Form.fresh h z)
  obtain ⟨q⟩ := p.path (GeneralIIR.Tight.Section.Form.fresh h z)
  simp only [← GeneralIIR.Tight.Section.oldAbs,← GeneralIIR.Tight.Section.oldProd]
  exact ⟨.lam m n q⟩

end Script

end Annotated.Layered

namespace Annotated.Layered.Script
open Write
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}

section
variable {i j k : Nat} {a b c f g t v u : Obj X}

section
def call (a b f g : Obj X) := act a (b ∘ Prod.fst) f g
def funOf (a b : Obj X) (v : Family X) := abs a (b ∘ Prod.fst) v

theorem funSpace (u : Form E a i) (v : Form E b j) :
    Form E (fun x => a x ⟶ b x) (max i j) :=
  makePi u (v.wk u.drop)

theorem use (u : Form E a i) (v : Form E b j)
    (s : TermAt E f (fun x => a x ⟶ b x)) (t : TermAt E g a) :
    TermAt E (call a b f g) b :=
  applyTerm u (v.wk u.drop) s t

theorem mapType [Fits j] (u : Form E a i) (v : TermAt E f (fun x => a x ⟶ U j))
    (s : TermAt E g a) : Form E (call a (K (U j)) f g) j :=
  use u (univ E j) v s

theorem funLam {v : Family X} (u : Form E a i) (w : Form E b j)
    (s : TermAt u.bind v (b ∘ Prod.fst)) :
    TermAt E (funOf a b v) (fun x => a x ⟶ b x) :=
  lambda u (w.wk u.drop) s

theorem arrowEq (h : Form E a i) (w : Form E b j)
    (s : EqAt E f g (fun x => a x ⟶ b x)) (t : TermAt E u a) (e : EqAt E u v a) :
    EqAt E (call a b f u) (call a b g v) b :=
  applyEq h (w.wk h.drop) s t e

theorem constBeta [Fits j] (h : Form E a i) (t : TermAt E v a) (b : Form E f j) :
    Same E (fun x => val (a x) (U j) (fn (a x) (U j) (fun _ => f x)) (v x)) f j :=
  beta h (univ _ j) (b.wk h.drop) t

theorem one (E : Base X) (i : Nat) [Fits i] : Form E (fun _ => unit i) i :=
  Fixed.formed (GeneralIIR.Tight.Builder.one (Fixed.site E) (fun p => (Fixed.ordinary p).toAtoms) i)

theorem sole (E : Base X) (i : Nat) [Fits i] : TermAt E (fun _ => star i) (fun _ => unit i) :=
  Fixed.typed (GeneralIIR.Tight.Builder.star (Fixed.site E) (fun p => (Fixed.ordinary p).toPoints) i)

theorem bit (E : Base X) : Form E (fun _ => bool) 0 :=
  Fixed.formed (GeneralIIR.Tight.Builder.bit (Fixed.site E) (fun p => (Fixed.ordinary p).toAtoms))

theorem trueBit (E : Base X) : TermAt E (fun _ => yes) (fun _ => bool) :=
  Fixed.typed (GeneralIIR.Tight.Builder.yes (Fixed.site E) (fun p => (Fixed.ordinary p).toPoints))

theorem falseBit (E : Base X) : TermAt E (fun _ => no) (fun _ => bool) :=
  Fixed.typed (GeneralIIR.Tight.Builder.no (Fixed.site E) (fun p => (Fixed.ordinary p).toPoints))

theorem unitPath [Fits i] (u : TermAt E t (fun _ => unit i)) :
    EqAt E t (fun _ => star i) (fun _ => unit i) :=
  Fixed.same (GeneralIIR.Tight.Builder.unique Fixed.ordinary i (Fixed.tm (one E i) u))

end

section
theorem idForm [Fits i] (h : Form E a i) (s : TermAt E f a) (t : TermAt E g a) :
    Form E (fun x => ident i (a x) (f x) (g x)) i :=
  Fixed.formed ((Fixed.ty h).eqTyAt (fun p => (Fixed.ordinary p).toIdents)
    (Fixed.tm h s) (Fixed.tm h t))

theorem reflexive [Fits i] (h : Form E a i) (s : TermAt E f a) :
    TermAt E (fun x => refl i (a x) (f x)) (fun x => ident i (a x) (f x) (f x)) :=
  Fixed.typed ((Fixed.ty h).reflexive (fun p => (Fixed.ordinary p).toReflections) (Fixed.tm h s))

end

end

section
variable {i j : Nat} {a b c f g t v u : Obj X}

section
def sum (i j : Nat) (a b : Obj X) := fun x => SumTy.mk i j (a x) (b x)

variable [Fits i] [Fits j]
def parts (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j)) :
    GeneralIIR.Tight.Builder.Fibres (Fixed.site E) i j :=
  ⟨Fixed.ty h,Fixed.tm (funSpace h (univ _ j)) k⟩

section
variable (h : Form E a i) (k : TermAt E b (fun x => a x ⟶ U j))
include h k

theorem sumForm : Form E (fun x => (sum i j a b x).ty) (max i j) :=
  Fixed.formed ((parts h k).sigma (fun p => (Fixed.ordinary p).pairs.toSums))

theorem pack (p : TermAt E f a) (q : TermAt E g (call a (K (U j)) b f)) :
    TermAt E (fun x => (sum i j a b x).pair (f x) (g x)) (fun x => (sum i j a b x).ty) :=
  Fixed.typed ((parts h k).pair (fun p => (Fixed.ordinary p).pairs.toPairs)
    (Fixed.tm h p) (Fixed.tm (mapType h k p) q))

theorem proj₁ (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    TermAt E (fun x => (sum i j a b x).fst (f x)) a :=
  Fixed.typed ((parts h k).fst (fun p => (Fixed.ordinary p).pairs.toPairs)
    (Fixed.tm (sumForm h k) p))

theorem proj₂ (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    TermAt E (fun x => (sum i j a b x).snd (f x))
      (fun x => fibre (a x) j (b x) ((sum i j a b x).fst (f x))) :=
  Fixed.typed ((parts h k).snd (fun p => (Fixed.ordinary p).pairs.toProjections)
    (Fixed.tm (sumForm h k) p))

omit [Fits i] in
theorem imageSame (p : TermAt E f a) (e : EqAt E f g a) :
    Same E (call a (K (U j)) b f) (call a (K (U j)) b g) j :=
  applyEq h (univ _ j) k.same p e

theorem firstBeta (p : TermAt E f a) (q : TermAt E g (call a (K (U j)) b f)) :
    EqAt E (fun x => (sum i j a b x).fst ((sum i j a b x).pair (f x) (g x))) f a :=
  Fixed.same ((parts h k).firstBeta (fun p => (Fixed.ordinary p).pairs.toLeftRules)
    (Fixed.tm h p) (Fixed.tm (mapType h k p) q))

theorem secondBeta (p : TermAt E f a) (q : TermAt E g (call a (K (U j)) b f)) :
    EqAt E (fun x => (sum i j a b x).snd ((sum i j a b x).pair (f x) (g x))) g
      (call a (K (U j)) b f) :=
  Fixed.same ((parts h k).secondBeta (fun p => (Fixed.ordinary p).pairs)
    (Fixed.tm h p) (Fixed.tm (mapType h k p) q))

theorem etaPair (p : TermAt E f (fun x => (sum i j a b x).ty)) :
    EqAt E (fun x => let s := sum i j a b x; s.pair (s.fst (f x)) (s.snd (f x))) f
      (fun x => (sum i j a b x).ty) :=
  Fixed.same ((parts h k).eta (fun p => (Fixed.ordinary p).pairs)
    (Fixed.tm (sumForm h k) p))

end

end

section
open GeneralIIR (Context)
open GeneralIIR.Tight (Tree)
open GeneralIIR.Tight.Section (bound openBody newest)

theorem insertOver {s : X → Y} {A : Obj Y}
    (r : Arrow E F s) (h : Form F A i) (u : TermAt E f (A ∘ s)) :
    Arrow E h.bind (fun p => (s p,f p)) := by
  exact (MTArrowPair r h).comp (u.insert (h.wk r))

theorem over (z : Same E a b i) : Arrow (Form.bind z.second) (Form.bind z.first) id :=
  insertOver (Form.drop z.second) z.first ((Form.var z.second).conv (z.rev.pull (Form.drop z.second)))

variable {Γ : Context} {x : X}

theorem across (z : Same E a b i) (p : E.pt Γ x) :
    E.link (a x Γ :: Γ) x (b x Γ :: Γ) x .id := by
  exact GeneralIIR.Tight.Section.across z.first z.second z.path p

theorem viaId {Γ Δ : Context} {x y : X} (h : Form E a i)
    (q : Tree table (.context Γ Δ)) (r : E.link Γ x Δ y .id) :
    GeneralIIR.Tight.Section.Check table (.term Γ (a x Γ) (a y Δ) (.U i)) := by
  obtain ⟨t⟩ := h.has (E.snd r)
  obtain ⟨w⟩ := h.sub r
  exact ⟨w.symm.trans (Tree.changeBase q.contextSymm t.actId)⟩

theorem acrossBody (z : Same E a b i) (p : E.pt Γ x) :
    (Form.bind z.first).link (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (b x Γ :: Γ) (x,bound (b x) Γ.length) .id := by
  have l := GeneralIIR.Tight.Section.Form.fresh z.first p
  have r := (over z).pt (GeneralIIR.Tight.Section.Form.fresh z.second p)
  have m := across z p
  refine ⟨l,r,m,?_⟩
  obtain ⟨w⟩ := z.path p
  have e := Tree.extend w.base w
  obtain ⟨c⟩ := viaId z.first e m
  obtain ⟨k⟩ := (Form.var z.first).has r
  change GeneralIIR.Tight.Section.Check table (.term _ (.sub _ (a x (b x Γ :: Γ))
      (bound (b x) Γ.length (b x Γ :: Γ)) .id)
      (bound (a x) Γ.length (a x Γ :: Γ)) (a x (a x Γ :: Γ)))
  rw [newest,newest]
  change Tree table (.has _ (bound (b x) Γ.length (b x Γ :: Γ)) (a x (b x Γ :: Γ))) at k
  rw [newest] at k
  exact ⟨(Tree.changeBase e.contextSymm (Tree.substId k)).convert c.symm⟩

theorem piEq {D D' : Family X} (h : Form E a i) (z : Same E a b i)
    (w : Same h.bind D D' j) : Same E (prod a D) (prod b D') (max i j) := by
  refine ⟨makePi h w.first,makePi z.second (Form.wk w.second (over z)),?_⟩
  intro Γ x p
  obtain ⟨c⟩ := z.path p
  obtain ⟨q⟩ := w.path (GeneralIIR.Tight.Section.Form.fresh h p)
  obtain ⟨r⟩ := viaId w.second (.extend c.base c) (acrossBody z p)
  simp only [← GeneralIIR.Tight.Section.oldProd]
  exact ⟨Tree.pi c (q.trans r)⟩

theorem funEq (h : Form E a i) (z : Same E a b i) (w : Same E f g j) :
    Same E (fun x => a x ⟶ f x) (fun x => b x ⟶ g x) (max i j) :=
  piEq h z (w.pull h.drop)

end

section
theorem specialize {D L : Family X} (h : Form E a i) (s : TermAt h.bind L D)
    (t : TermAt E f a) : TermAt E (fill L f) (fill D f) :=
  s.pull (t.insert h)

theorem sameFill {D : Family X} (h : Form E a i) (b : Form h.bind D j)
    (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    Same E (fill D f) (fill D g) j :=
  ⟨specialize h b s,specialize h b t,GeneralIIR.Tight.Section.sameFill h b s t q.path⟩

theorem sameBody {D L : Family X} (h : Form E a i) (b : Form h.bind D j)
    (c : TermAt h.bind L D) (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    EqAt E (fill L f) (fill L g) (fill D f) :=
  (beta h b c s).rev.thenEq
    ((applyEq h b (lambda h b c).same s q).thenEq
      ((beta h b c t).conv (sameFill h b s t q).rev))

variable [Fits j]
theorem chooseType {D : Family X} (h : Form E a i) (d : Form h.bind D j) :
    TermAt E (abs a (K (U j)) D) (fun x => a x ⟶ U j) :=
  lambda h (univ _ j) d

theorem letType {D : Family X} (h : Form E a i) (d : Form h.bind D j) (t : TermAt E v a) :
    Same E (call a (K (U j)) (abs a (K (U j)) D) v) (fill D v) j :=
  beta h (univ _ j) d t

def simple (a : Obj X) (j : Nat) (b : Obj X) : Obj X :=
  fun x => fn (a x) (U j) fun _ => b x

theorem constant (h : Form E a i) (d : Form E b j) :
    TermAt E (simple a j b) (fun x => a x ⟶ U j) :=
  chooseType h (d.wk h.drop)

variable [Fits i]
theorem timesForm (h : Form E a i) (d : Form E b j) :
    Form E (fun x => (times i j (a x) (b x)).ty) (max i j) :=
  sumForm h (constant h d)

theorem pairOf (h : Form E a i) (d : Form E b j) (p : TermAt E f a) (q : TermAt E g b) :
    TermAt E (fun x => (times i j (a x) (b x)).pair (f x) (g x))
      (fun x => (times i j (a x) (b x)).ty) :=
  pack h (constant h d) p (q.conv (constBeta h p d).rev)

theorem project (h : Form E a i) (d : Form E b j)
    (p : TermAt E f (fun x => (times i j (a x) (b x)).ty)) :
    TermAt E (fun x => (times i j (a x) (b x)).fst (f x)) a :=
  proj₁ h (constant h d) p

end

section
variable {P : Obj X}
variable [Fits i] [Fits j]

def atPath (i j : Nat) (a f : Obj X) : Obj X :=
  fun x => motive i j (a x) (f x)

theorem pathMotive (h : Form E a i) (s : TermAt E f a) (j : Nat) [Fits j] :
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

def marked (h : Form E a i) (s : TermAt E f a) : GeneralIIR.Tight.Builder.Mark (Fixed.site E) i :=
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

end

end

end Annotated.Layered.Script

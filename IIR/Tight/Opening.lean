module

public import IIR.Tight.Levels

@[expose] public section

set_option autoImplicit false

/-! Using a closed declaration at every assignment. The declaration used in the
syntax is a single term read at the empty context, while an occurrence at Γ
is typed by an explicitly transported representative. -/
namespace GeneralIIR.Tight.Section

variable {d : Window} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J : Body X}

def K (t : Word) : Obj X := fun _ => t

def cst (s : IIR.Symbol) : Word := fun _ => .const s

def Declared (d : Window) (s : IIR.Symbol) (A : Word) (i : Nat) : Prop :=
  d.display.level s = i ∧ d.display.type s = A []

theorem pointMap (E : Base d X) : Arrow E (point d) (fun _ => ()) :=
  ⟨fun e => E.valid e, fun r => E.typing r⟩

theorem fixed {A : Word} (E : Base d X) (p : Form (point d) (K A) i) :
    Form E (K A) i :=
  p.pull (pointMap E)

/-- The bound is needed both for the constant and its reindexing. -/
theorem declared {s : IIR.Symbol} {A : Word} (E : Base d X)
    (k : Declared d s A i) (paid : d.Permits (.inl s)) (p : Form (point d) (K A) i) :
    TermAt E (K (cst s)) (K A) := by
  have c : Check d (.ty [] (d.display.type s) (d.display.level s)) := by
    rw [k.1,k.2]
    exact p.has (Γ := []) (x := ()) ⟨.empty⟩
  have eq : ∀ {Γ x}, E.pt Γ x → Check d (.term Γ (d.display.localType s) (A Γ) (.U i)) := by
    intro Γ x h
    obtain ⟨g⟩ := E.valid h
    unfold Display.localType
    rw [k.1,k.2]
    exact p.sub (Γ := Γ) (Δ := []) (x := ()) (y := ()) (σ := .nil) ⟨.terminal g⟩
  obtain ⟨a₀⟩ := c
  constructor
  · intro Γ x h
    obtain ⟨g⟩ := E.valid h
    obtain ⟨e⟩ := eq h
    exact ⟨(Tree.constant s g a₀ paid).convert e⟩
  · intro Γ x Δ y σ r
    obtain ⟨u⟩ := E.typing r
    obtain ⟨p₀⟩ := eq (E.snd r)
    obtain ⟨q₀⟩ := eq (E.fst r)
    obtain ⟨w⟩ := (fixed E p).sub r
    let actual := Tree.constSub s u.fromCtx u a₀ paid
    let change := Tree.subst u.toCtx p₀.symm ((Tree.constant s u.toCtx a₀ paid).convert p₀) u
    exact ⟨(change.convert w).trans (actual.convert q₀)⟩

def Computed (d : Window) (r : IIR.Rule) (A t u : Word) : Prop :=
  d.display.lawType r = A [] ∧ d.display.lhs r = t [] ∧ d.display.rhs r = u []

theorem computation {r : IIR.Rule} {A t u : Word}
    (E : Base d X) (e : Computed d r A t u) (paid : d.Permits (.inr r))
    (a₀ : Form (point d) (K A) i)
    (v : TermAt (point d) (K t) (K A)) (w : TermAt (point d) (K u) (K A)) :
    EqAt E (K t) (K u) (K A) := by
  have empty : (point d).pt [] () := ⟨.empty⟩
  obtain ⟨z⟩ := a₀.has empty
  obtain ⟨l⟩ := v.has empty
  obtain ⟨m⟩ := w.has empty
  have main : Check d (.term [] (t []) (u []) (A [])) := by
    rw [← e.1,← e.2.1,← e.2.2]
    refine ⟨.compute (i := i) r ?_ ?_ ?_ paid⟩
    · rw [e.1]; exact z
    · rw [e.1,e.2.1]; exact l
    · rw [e.1,e.2.2]; exact m
  obtain ⟨law⟩ := main
  intro Γ x p
  obtain ⟨c⟩ := E.valid p
  have h : (point d).link Γ () [] () .nil := ⟨.terminal c⟩
  obtain ⟨a⟩ := a₀.sub h
  obtain ⟨b⟩ := v.sub h
  obtain ⟨f⟩ := w.sub h
  exact ⟨b.symm.trans (((Tree.reflSubst z law (.terminal c)).convert a).trans f)⟩

end GeneralIIR.Tight.Section

/-! Keep exactly the original annotation functions in the declaration builder.
The two recursive definitions of a bound variable have the same equations. -/
namespace GeneralIIR.Tight.Section

variable {d : Window} {X : Type} {E : Base d X} {i j : Nat}
variable {a f g t u : Obj X} {B C : Body X}

theorem oldBound (w : Word) (n : Nat) : bound w n = GeneralIIR.Section.bound w n := by
  funext Γ
  induction Γ with
  | nil => rfl
  | cons z Δ ih => rw [bound,GeneralIIR.Section.bound,ih]

theorem oldProd (a : Obj X) (B : Body X) : prod a B = GeneralIIR.Section.prod a B := by
  funext x Γ
  unfold prod GeneralIIR.Section.prod openBody GeneralIIR.Section.openBody
  rw [oldBound]

theorem oldAbs (a : Obj X) (B C : Body X) :
    abs a B C = GeneralIIR.Section.abs a B C := by
  funext x Γ
  unfold abs GeneralIIR.Section.abs openBody GeneralIIR.Section.openBody
  rw [oldBound]

theorem oldAct (a : Obj X) (B : Body X) (f t : Obj X) :
    act a B f t = GeneralIIR.Section.act a B f t := by
  funext x Γ
  unfold act GeneralIIR.Section.act openBody GeneralIIR.Section.openBody
  rw [oldBound]

variable (h : Form E a i) (k : Form h.bind B j)
include h k

theorem exactPi : Form E (GeneralIIR.Section.prod a B) (max i j) := by
  rw [← oldProd]
  exact makePi h k

theorem exactAbs (w : TermAt h.bind C B) :
    TermAt E (GeneralIIR.Section.abs a B C) (GeneralIIR.Section.prod a B) := by
  rw [← oldProd,← oldAbs]
  exact lambda h k w

theorem exactAct (v : TermAt E f (GeneralIIR.Section.prod a B)) (p : TermAt E t a) :
    TermAt E (GeneralIIR.Section.act a B f t) (fill B t) := by
  rw [← oldProd] at v
  rw [← oldAct]
  exact applyTerm h k v p

theorem exactEq (v : EqAt E f g (GeneralIIR.Section.prod a B)) (p : TermAt E t a)
    (q : EqAt E t u a) :
    EqAt E (GeneralIIR.Section.act a B f t) (GeneralIIR.Section.act a B g u) (fill B t) := by
  rw [← oldProd] at v
  rw [← oldAct,← oldAct]
  exact applyEq h k v p q

theorem exactBeta (w : TermAt h.bind C B) (p : TermAt E t a) :
    EqAt E (GeneralIIR.Section.act a B (GeneralIIR.Section.abs a B C) t) (fill C t) (fill B t) := by
  rw [← oldAct,← oldAbs]
  exact beta h k w p

end GeneralIIR.Tight.Section

/-!
# A proof-relevant display builder

A construction with hypotheses H computes fully marked syntax even before
a particular display is selected. The certificate is uniform in all displays
satisfying H. This permits a declaration to be built using just its predecessors.
-/
namespace GeneralIIR.Tight.Builder
open GeneralIIR.Tight.Section

class Panel where
  cap : Nat
  cost : Nat → Prop

variable [room : Panel]

def frame (d : Display) : Window := ⟨d,room.cap,room.cost⟩

class Fits (i : Nat) : Prop where
  tall : i+1 ≤ room.cap

abbrev Requirement := Display → Prop

structure Stage (H : Requirement) (X : Type) where
  site : (d : Display) → H d → Base (frame d) X

def root (H : Requirement) : Stage H Unit := ⟨fun d _ => point (frame d)⟩

variable {H : Requirement} {X Y Z : Type}

structure TypeAt (E : Stage H X) (i : Nat) where
  code : Obj X
  ok : ∀ {d} (e : H d), Form (E.site d e) code i

variable {E : Stage H X} {F : Stage H Y} {G : Stage H Z} {i j : Nat}

structure Value (A : TypeAt E i) where
  code : Obj X
  ok : ∀ {d} (e : H d), TermAt (E.site d e) code A.code

structure Move (E : Stage H X) (F : Stage H Y) where
  fn : X → Y
  ok : ∀ {d} (e : H d), Arrow (E.site d e) (F.site d e) fn

def Move.comp (g : Move F G) (f : Move E F) : Move E G :=
  ⟨g.fn ∘ f.fn,fun e => (g.ok e).comp (f.ok e)⟩

def TypeAt.pull (a : TypeAt F i) (m : Move E F) : TypeAt E i :=
  ⟨a.code ∘ m.fn, fun e => (a.ok e).pull (m.ok e)⟩

def Value.pull {a : TypeAt F i} (t : Value a) (m : Move E F) : Value (a.pull m) :=
  ⟨t.code ∘ m.fn, fun e => (t.ok e).pull (m.ok e)⟩

def TypeAt.bind (a : TypeAt E i) : Stage H (X × Word) := ⟨fun _ h => (a.ok h).bind⟩

def TypeAt.drop (a : TypeAt E i) : Move a.bind E :=
  ⟨Prod.fst, fun e => (a.ok e).drop⟩

def TypeAt.var (a : TypeAt E i) : Value (a.pull a.drop) :=
  ⟨Prod.snd, fun e => (a.ok e).var⟩

def Value.insert {a : TypeAt E i} (s : Value a) : Move E a.bind :=
  ⟨fun x => (x,s.code x), fun e => (s.ok e).insert (a.ok e)⟩

def TypeAt.U (E : Stage H X) (i : Nat) [Fits i] : TypeAt E (i+1) :=
  ⟨K (GeneralIIR.Section.U i),fun e => universeAt (E.site _ e) i (Fits.tall (i := i))⟩

def TypeAt.name (a : TypeAt E i) [Fits i] : Value (TypeAt.U E i) := ⟨a.code,a.ok⟩

def Value.el [Fits i] (x : Value (TypeAt.U E i)) : TypeAt E i := ⟨x.code,x.ok⟩

def TypeAt.pi (a : TypeAt E i) (b : TypeAt a.bind j) : TypeAt E (max i j) :=
  ⟨GeneralIIR.Section.prod a.code b.code,fun e => exactPi (a.ok e) (b.ok e)⟩

def TypeAt.arrow (a : TypeAt E i) (b : TypeAt E j) : TypeAt E (max i j) :=
  a.pi (b.pull a.drop)

def TypeAt.lam (a : TypeAt E i) {b : TypeAt a.bind j} (u : Value b) : Value (a.pi b) :=
  ⟨GeneralIIR.Section.abs a.code b.code u.code,fun e => exactAbs (a.ok e) (b.ok e) (u.ok e)⟩

def Value.app {a : TypeAt E i} {b : TypeAt a.bind j} (f : Value (a.pi b)) (t : Value a) :
    Value (b.pull t.insert) :=
  ⟨GeneralIIR.Section.act a.code b.code f.code t.code,fun e => exactAct (a.ok e) (b.ok e) (f.ok e) (t.ok e)⟩

def Value.use {a : TypeAt E i} {b : TypeAt E j} (f : Value (a.arrow b)) (t : Value a) :
    Value b := f.app t

def Value.Path {a : TypeAt E i} (f g : Value a) : Prop :=
  ∀ {d} (e : H d), EqAt (E.site d e) f.code g.code a.code

def TypeAt.Path (a b : TypeAt E i) : Prop :=
  ∀ {d} (e : H d), Same (E.site d e) a.code b.code i

theorem TypeAt.beta (a : TypeAt E i) {b : TypeAt a.bind j} (f : Value b) (t : Value a) :
    ((a.lam f).app t).Path (f.pull t.insert) :=
  fun e => Section.exactBeta (a.ok e) (b.ok e) (f.ok e) (t.ok e)

def Value.cast {a b : TypeAt E i} (t : Value a) (p : a.Path b) : Value b :=
  ⟨t.code,fun e => (t.ok e).convert (a.ok e) (p e)⟩

end GeneralIIR.Tight.Builder

/-!
## Declarations in stages

A closed type recipe determines all annotations of a declaration.
The hypotheses on the previous rows are needed only when checking it.
The same separation applies to the two sides of a primitive equality.
-/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
open GeneralIIR.Tight.Section

variable {H J : Requirement} {X : Type} {E : Stage H X} {i j : Nat}

/-- H authorizes the earlier rows prescribed by J. -/
abbrev Includes (H J : Requirement) := ∀ {d}, H d → J d

def empty : Requirement := fun _ => True

def TypeAt.grade (a : TypeAt E i) (p : i = j) : TypeAt E j :=
  ⟨a.code, fun h => by rw [← p]; exact a.ok h⟩

def TypeAt.global (a : TypeAt (root J) i) (E : Stage H X) (p : Includes H J) : TypeAt E i :=
  ⟨K (a.code ()), fun h => fixed _ (a.ok (p h))⟩

def TypeAt.row (a : TypeAt (root J) i) (s : IIR.Symbol) : Requirement :=
  fun d => Declared (frame d) s (a.code ()) i ∧ (frame d).Permits (.inl s)

def TypeAt.symbol (a : TypeAt (root J) i) (E : Stage H X) (s : IIR.Symbol)
    (p : Includes H J) (r : Includes H (a.row s)) : Value (a.global E p) :=
  ⟨K (cst s),fun h => declared _ (r h).1 (r h).2 (a.ok (p h))⟩

theorem TypeAt.verify (a : TypeAt (root J) i) {s : IIR.Symbol} {d : Display}
    (h : J d) (r : a.row s d) : Check (frame d) (.ty [] (d.type s) (d.level s)) := by
  have u := r.1
  change d.level s = i ∧ d.type s = a.code () [] at u
  rw [u.1,u.2]
  exact (a.ok h).has (Γ := []) (x := ()) ⟨.empty⟩

structure Clause (E : Stage H X) (i : Nat) where
  ty : TypeAt E i
  lhs : Value ty
  rhs : Value ty

def TypeAt.close (a : TypeAt E i) (b : Clause a.bind j) : Clause E (max i j) :=
  ⟨a.pi b.ty, a.lam b.lhs, a.lam b.rhs⟩

def Clause.claim (c : Clause (root J) i) (r : IIR.Rule) : Requirement :=
  fun d => Computed (frame d) r (c.ty.code ()) (c.lhs.code ()) (c.rhs.code ()) ∧
    (frame d).Permits (.inr r)

def Value.global {a : TypeAt (root J) i} (t : Value a) (E : Stage H X) (p : Includes H J) :
    Value (a.global E p) :=
  ⟨K (t.code ()),fun h => (t.ok (p h)).pull (pointMap (E.site _ h))⟩

theorem Clause.perform (c : Clause (root J) i) (E : Stage H X) (r : IIR.Rule)
    (p : Includes H J) (e : Includes H (c.claim r)) :
    (c.lhs.global E p).Path (c.rhs.global E p) :=
  fun h => computation _ (e h).1 (e h).2 (c.ty.ok (p h)) (c.lhs.ok (p h)) (c.rhs.ok (p h))

theorem Clause.verify (c : Clause (root J) i) {r : IIR.Rule} {d : Display}
    (h : J d) (e : c.claim r d) :
    Check (frame d) (.term [] (d.lhs r) (d.rhs r) (d.lawType r)) := by
  have k : (point (frame d)).pt [] () := ⟨.empty⟩
  have eq := computation (point (frame d)) e.1 e.2
    (c.ty.ok h) (c.lhs.ok h) (c.rhs.ok h) k
  have p := e.1
  change d.lawType r = _ ∧ d.lhs r = _ ∧ d.rhs r = _ at p
  rw [p.1,p.2.1,p.2.2]
  exact eq

end GeneralIIR.Tight.Builder

/-! A quantified equality can be instantiated at open arguments. Each
step is justified by the two beta judgements at their displayed types. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
open GeneralIIR.Tight.Section

variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j : Nat}
variable {a : TypeAt E i} {x y z : Value a}

theorem Value.Path.refl (x : Value a) : x.Path x := fun h => (x.ok h).same
theorem Value.Path.symm (e : x.Path y) : y.Path x := fun h => EqAt.rev (e h)
theorem Value.Path.trans (e : x.Path y) (f : y.Path z) : x.Path z :=
  fun h => EqAt.chain (e h) (f h)

theorem Value.Path.atArg {b : TypeAt a.bind j} {f g : Value (a.pi b)}
    (p : f.Path g) (x : Value a) : (f.app x).Path (g.app x) :=
  fun h => exactEq (a.ok h) (b.ok h) (p h) (x.ok h) (x.ok h).same

theorem Value.Path.atBoth {b : TypeAt a.bind j} {f g : Value (a.pi b)}
    (p : f.Path g) (q : x.Path y) :
    ∀ {d} (h : H d), EqAt (E.site d h) (f.app x).code (g.app y).code (b.pull x.insert).code :=
  fun h => exactEq (a.ok h) (b.ok h) (p h) (x.ok h) (q h)

theorem Value.Path.specialize {b : TypeAt a.bind j} {f g : Value b}
    (p : (a.lam f).Path (a.lam g)) (x : Value a) :
    (f.pull x.insert).Path (g.pull x.insert) :=
  Value.Path.trans (Value.Path.trans (Value.Path.symm (a.beta f x)) (Value.Path.atArg p x))
    (a.beta g x)

def Clause.holds (c : Clause E i) : Prop := c.lhs.Path c.rhs

def Clause.pull (c : Clause F i) (m : Move E F) : Clause E i :=
  ⟨c.ty.pull m, c.lhs.pull m, c.rhs.pull m⟩

theorem Clause.holds.fill (c : Clause a.bind j) (t : Value a)
    (e : (a.close c).holds) : (c.pull t.insert).holds :=
  Value.Path.specialize (f := c.lhs) (g := c.rhs) e t

theorem TypeAt.specialize (a : TypeAt E i) (c : Clause a.bind j) (t : Value a)
    (e : (a.close c).holds) : (c.pull t.insert).holds :=
  Clause.holds.fill c t e

end GeneralIIR.Tight.Builder

/-! Operations for type-valued functions and changes of base. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]

variable {H : Requirement} {X Y : Type} {E : Stage H X} {F : Stage H Y} {i j : Nat}

def TypeAt.cut (a : TypeAt E i) (b : TypeAt a.bind j) (f : Value (a.pi b)) (t : Value a) :
    Value (b.pull t.insert) := f.app t
def TypeAt.call (a : TypeAt E i) (b : TypeAt E j) (f : Value (a.arrow b)) (t : Value a) :
    Value b := f.use t

def TypeAt.family (a : TypeAt E i) (j : Nat) [Fits j] := a.arrow (TypeAt.U E j)
def TypeAt.fibre (a : TypeAt E i) (j : Nat) [Fits j] (B : Value (a.family j)) (x : Value a) :
    TypeAt E j := (a.call (TypeAt.U E j) B x).el

theorem TypeAt.respect (a : TypeAt E i) (j : Nat) [Fits j] (B : Value (a.family j))
    {x y : Value a} (p : x.Path y) : (a.fibre j B x).Path (a.fibre j B y) := by
  intro d e
  exact Value.Path.atBoth (b := (TypeAt.U E j).pull a.drop)
    (f := B) (g := B) (Value.Path.refl B) p e

theorem TypeAt.Path.swap {a b : TypeAt E i} (e : a.Path b) : b.Path a :=
  fun h => Section.EqAt.rev (e h)

structure Fibres (E : Stage H X) (i j : Nat) [Fits i] [Fits j] where
  base : TypeAt E i
  sort : Value (base.family j)

variable [Fits i] [Fits j]

def Fibres.pull (D : Fibres F i j) (m : Move E F) : Fibres E i j :=
  ⟨D.base.pull m,D.sort.pull m⟩

def Fibres.atPoint (D : Fibres E i j) (x : Value D.base) : TypeAt E j :=
  D.base.fibre j D.sort x

def Fibres.total (D : Fibres E i j) : TypeAt D.base.bind j :=
  (D.pull D.base.drop).atPoint D.base.var

def skeleton (E : Stage H X) (i j : Nat) [Fits i] [Fits j] :=
  let u := TypeAt.U E i
  let b := u.var.el.family j
  Fibres.mk (u.var.el.pull b.drop) b.var

def Move.lift (f : Move E F) (a : TypeAt F i) : Move (a.pull f).bind a.bind where
  fn p := (f.fn p.1,p.2)
  ok h := by
    constructor
    · exact fun p => ⟨(f.ok h).pt p.pos,p.use,p.weaken⟩
    · exact fun p => ⟨⟨(f.ok h).pt p.left.pos,p.left.use,p.left.weaken⟩,
        ⟨(f.ok h).pt p.right.pos,p.right.use,p.right.weaken⟩,
        (f.ok h).link p.base,p.top⟩

def Move.snoc (f : Move E F) (a : TypeAt F i) (t : Value (a.pull f)) : Move E a.bind :=
  (f.lift a).comp t.insert

def Move.apply (f : Move E F) (a : TypeAt F i) (b : TypeAt a.bind j)
    (u : Value ((a.pi b).pull f)) (t : Value (a.pull f)) :
    Value (b.pull (f.snoc a t)) := (a.pull f).cut (b.pull (f.lift a)) u t

def parameters (E : Stage H X) (i j : Nat) [Fits i] [Fits j] := ((TypeAt.U E i).var.el.family j).bind

def bindBoth {k} (E : Stage H X) (i j : Nat) [Fits i] [Fits j] (b : TypeAt (parameters E i j) k) :=
  let u := TypeAt.U E i
  u.pi ((u.var.el.family j).pi b)

def Fibres.assigned (D : Fibres E i j) : Move E (parameters E i j) :=
  D.base.name.insert.snoc ((TypeAt.U E i).var.el.family j) D.sort

def Fibres.apply {k} (D : Fibres E i j) (b : TypeAt (parameters E i j) k)
    (u : Value (bindBoth E i j b)) : Value (b.pull D.assigned) :=
  let U := TypeAt.U E i
  let B := U.var.el.family j
  D.base.name.insert.apply B b (U.cut (B.pi b) u D.base.name) D.sort

def closeBoth {k} (E : Stage H X) (i j : Nat) [Fits i] [Fits j] (b : Clause (parameters E i j) k) :=
  let u := TypeAt.U E i
  u.close ((u.var.el.family j).close b)

end GeneralIIR.Tight.Builder

/-! One substitution may both specialize the hypotheses on a table
and supply variables. This keeps the formal telescope of a primitive
independent of its context of use. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
open GeneralIIR.Tight.Section

variable {H J K' : Requirement} {X Y Z : Type}
    {E : Stage H X} {F : Stage J Y} {G : Stage K' Z} {i j : Nat}

structure Bridge (E : Stage H X) (F : Stage J Y) where
  pre : Includes H J
  fn : X → Y
  ok : ∀ {d} (p : H d), Arrow (E.site d p) (F.site d (pre p)) fn

def Bridge.top (E : Stage H X) (p : Includes H J) : Bridge E (root J) :=
  ⟨p,fun _ => (),fun _ => pointMap _⟩

def Move.asBridge {D : Stage H Y} (s : Move E D) : Bridge E D :=
  ⟨id,s.fn,fun h => s.ok h⟩

def Bridge.comp (g : Bridge F G) (f : Bridge E F) : Bridge E G :=
  ⟨fun p => g.pre (f.pre p),g.fn ∘ f.fn, fun p => (g.ok (f.pre p)).comp (f.ok p)⟩

def TypeAt.over (a : TypeAt F i) (m : Bridge E F) : TypeAt E i :=
  ⟨a.code ∘ m.fn, fun p => (a.ok (m.pre p)).pull (m.ok p)⟩

def Value.over {a : TypeAt F i} (v : Value a) (m : Bridge E F) : Value (a.over m) :=
  ⟨v.code ∘ m.fn,fun p => (v.ok (m.pre p)).pull (m.ok p)⟩

def Clause.over (c : Clause F i) (m : Bridge E F) : Clause E i :=
  ⟨c.ty.over m, c.lhs.over m, c.rhs.over m⟩

def Bridge.lift (f : Bridge E F) (a : TypeAt F i) : Bridge (a.over f).bind a.bind where
  pre := f.pre
  fn p := (f.fn p.1,p.2)
  ok h := by
    constructor
    · exact fun p => ⟨(f.ok h).pt p.pos,p.use,p.weaken⟩
    · exact fun p => ⟨⟨(f.ok h).pt p.left.pos,p.left.use,p.left.weaken⟩,
        ⟨(f.ok h).pt p.right.pos,p.right.use,p.right.weaken⟩,
        (f.ok h).link p.base,p.top⟩

def Bridge.snoc (f : Bridge E F) (a : TypeAt F i) (t : Value (a.over f)) : Bridge E a.bind :=
  (f.lift a).comp t.insert.asBridge

def Bridge.apply (f : Bridge E F) (a : TypeAt F i) (b : TypeAt a.bind j)
    (u : Value ((a.pi b).over f)) (t : Value (a.over f)) :
    Value (b.over (f.snoc a t)) := (a.over f).cut (b.over (f.lift a)) u t

theorem Bridge.feed (f : Bridge E F) (a : TypeAt F i) (c : Clause a.bind j)
    (t : Value (a.over f)) (e : ((a.close c).over f).holds) :
    (c.over (f.snoc a t)).holds := by
  intro d h Γ x p
  exact @TypeAt.specialize room H X E _ _ (a.over f) (c.over (f.lift a)) t e d h Γ x p

theorem Bridge.start (E : Stage H X) (p : Includes H J) (q : Clause (root J) i) (r : IIR.Rule)
    (claim : Includes H (q.claim r)) : (q.over (Bridge.top E p)).holds := by
  intro d h Γ x z
  exact q.perform E r p claim h z

end GeneralIIR.Tight.Builder

module

public import IIR.External

@[expose] public section

set_option autoImplicit false

/-! Explicit substitutions as in Kovács §4.2, with the general indexed families of
§2.3. Universe levels are external natural numbers. -/
namespace IIR

inductive Shape where
  | plain
  | indexed (index : Nat)
  deriving DecidableEq, Repr

/-- Level i bounds ordinary fields and recursive branching, and j is the output level.
The index type has its own independent level. -/
structure Levels where
  shape : Shape
  i : Nat
  j : Nat
  deriving DecidableEq, Repr

namespace Levels

def data (r : Levels) := match r.shape with
  | .plain => r.i
  | .indexed k => max r.i k

def sig (r : Levels) := match r.shape with
  | .plain => max (r.i + 1) r.j
  | .indexed k => max (max (r.i + 1) r.j) k

def ih (r : Levels) (l : Nat) := max r.i l

end Levels

/-- Π-types, universes and substitutions belong to the syntax itself. The remaining
operations are constants that admit partial application. -/
inductive Symbol where
  | sigma (i j : Nat)
  | pair (i j : Nat)
  | fst (i j : Nat)
  | snd (i j : Nat)
  | unit (i : Nat)
  | star (i : Nat)
  | bool
  | yes
  | no
  | cases (i : Nat)
  | eq (i : Nat)
  | refl (i : Nat)
  | path (i j : Nat)
  | sig (r : Levels)
  | stop (r : Levels)
  | arg (r : Levels)
  | recField (r : Levels)
  | fold (r : Levels) (l : Nat)
  | fam (r : Levels)
  | intro (r : Levels)
  | out (r : Levels)
  | elim (r : Levels) (l : Nat)
  deriving DecidableEq, Repr

mutual
  inductive Expr where
    | U (level : Nat)
    | q
    | const (s : Symbol)
    | pi (A B : Expr)
    | lam (t : Expr)
    | app (t u : Expr)
    | sub (t : Expr) (σ : Sub)
    deriving Repr

  inductive Sub where
    | nil
    | id
    | p
    | comp (σ τ : Sub)
    | snoc (σ : Sub) (t : Expr)
    deriving Repr
end

abbrev Ctx := List Expr

def Sub.lift (σ : Sub) : Sub := .snoc (.comp σ .p) .q
def Sub.atArg (t : Expr) : Sub := .snoc .id t
def Expr.instantiate (B t : Expr) := B.sub (.atArg t)
def Expr.wk (t : Expr) : Expr := .sub t .p
def Expr.applyLast (t : Expr) : Expr := .app t.wk .q

def Expr.var : Nat → Expr
  | 0 => .q
  | n+1 => (var n).wk

/-- Terms in a universe serve directly as types. Substitution in types and in terms
uses a single syntax node. -/
inductive Goal where
  | ctx (Γ Δ : Ctx)
  | sub (Γ : Ctx) (σ τ : Sub) (Δ : Ctx)
  | tm (Γ : Ctx) (t u A : Expr)
  deriving Repr

def Goal.has (Γ : Ctx) (t A : Expr) : Goal := .tm Γ t t A
def Goal.ty (Γ : Ctx) (A : Expr) (i : Nat) : Goal := .has Γ A (.U i)
def Goal.mor (Γ : Ctx) (σ : Sub) (Δ : Ctx) : Goal := .sub Γ σ σ Δ

end IIR

/-! Named binders make long terms readable. The operation run expands them into
first-order Expr syntax, so neither expressions nor derivations contain Lean
functions. -/
namespace IIR

namespace Write

abbrev Term := Nat → Expr

def run (t : Term) := t 0
def bound (h : Nat) : Term := fun d => Expr.var (d - h - 1)
def lam (t : Term → Term) : Term := fun d => .lam (t (bound d) (d+1))
def pi (A : Term) (B : Term → Term) : Term := fun d => .pi (A d) (B (bound d) (d+1))
def arrow (A B : Term) := pi A (fun _ => B)
def app (f t : Term) : Term := fun d => .app (f d) (t d)
def C (s : Symbol) : Term := fun _ => .const s
def U (i : Nat) : Term := fun _ => .U i

infixl:78 " ⬝ " => app
infixr:59 " ⟶ " => arrow

def unit (i : Nat) := C (.unit i)
def star (i : Nat) := C (.star i)
def bool := C .bool
def yes := C .yes
def no := C .no

def ident (i : Nat) (A x y : Term) := C (.eq i) ⬝ A ⬝ x ⬝ y
def refl (i : Nat) (A x : Term) := C (.refl i) ⬝ A ⬝ x
def transport (i j : Nat) (A P x y e t : Term) :=
  C (.path i j) ⬝ A ⬝ x ⬝ lam (fun z => lam (fun _ => P ⬝ z)) ⬝ t ⬝ y ⬝ e

/-- Supply once the parameters shared by the dependent sum and its two projections. -/
structure SumTy where
  i : Nat
  j : Nat
  A : Term
  B : Term

namespace SumTy

def ty (s : SumTy) := C (.sigma s.i s.j) ⬝ s.A ⬝ s.B
def pair (s : SumTy) (x y : Term) := C (.pair s.i s.j) ⬝ s.A ⬝ s.B ⬝ x ⬝ y
def fst (s : SumTy) (x : Term) := C (.fst s.i s.j) ⬝ s.A ⬝ s.B ⬝ x
def snd (s : SumTy) (x : Term) := C (.snd s.i s.j) ⬝ s.A ⬝ s.B ⬝ x

end SumTy

def times (i j : Nat) (A B : Term) : SumTy := ⟨i,j,A,lam fun _ => B⟩
def lift (i j : Nat) (A : Term) := times i j A (unit j)
def sums (i j : Nat) (k : SumTy → Term) :=
  pi (U i) fun A => pi (A ⟶ U j) fun B => k ⟨i,j,A,B⟩

def motive (i j : Nat) (A x : Term) :=
  pi A fun y => ident i A x y ⟶ U j

def pathType (i j : Nat) :=
  pi (U i) fun A => pi A fun x => pi (motive i j A x) fun P =>
    P ⬝ x ⬝ refl i A x ⟶ pi A fun y => pi (ident i A x y) fun e => P ⬝ y ⬝ e

end Write

end IIR

/-! The two kinds of signatures in Kovács §§2.2 and 2.3 and their dependent
eliminators. The ordinary IR expressions omit indices entirely. -/
namespace IIR

namespace Write

structure Params where
  r : Levels
  I : Term
  O : Term

/-- Omitted formal parameters introduce no object arguments. In particular the dummy
index used to write the ordinary case creates no binder. -/
def params (r : Levels) (k : Params → Term) : Term :=
  match r.shape with
  | .plain => pi (U r.j) fun O => k ⟨r,unit 0,O⟩
  | .indexed i => pi (U i) fun I => pi (I ⟶ U r.j) fun O => k ⟨r,I,O⟩

namespace Params

variable (p : Params)

def atIndex (t z : Term) := match p.r.shape with
  | .plain => t
  | .indexed _ => t ⬝ z

def bindIx (k : Term → Term) := match p.r.shape with
  | .plain => k (star 0)
  | .indexed _ => pi p.I k

def lamIx (k : Term → Term) := match p.r.shape with
  | .plain => k (star 0)
  | .indexed _ => lam k

def bindMap (A : Term) (k : Term → Term) := match p.r.shape with
  | .plain => k (lam fun _ => star 0)
  | .indexed _ => pi (A ⟶ p.I) k

def tag (s : Symbol) := p.atIndex (C s) p.I ⬝ p.O
def sig := p.tag (.sig p.r)
def output (z : Term) := p.atIndex p.O z
def stop (z o : Term) := p.atIndex (p.tag (.stop p.r)) z ⬝ o
def arg (A S : Term) := p.tag (.arg p.r) ⬝ A ⬝ S
def recField (A idx S : Term) := p.atIndex (p.tag (.recField p.r) ⬝ A) idx ⬝ S
def results (A idx : Term) := pi A fun x => p.output (idx ⬝ x)
def fold (l : Nat) (P i s d : Term) := p.tag (.fold p.r l) ⬝ P ⬝ i ⬝ s ⬝ d

def stopType := p.bindIx fun z => p.output z ⟶ p.sig
def argType := pi (U p.r.i) fun A => (A ⟶ p.sig) ⟶ p.sig
def recType := pi (U p.r.i) fun A => p.bindMap A fun idx =>
  (p.results A idx ⟶ p.sig) ⟶ p.sig

def stopCase (P : Term) :=
  p.bindIx fun z => pi (p.output z) fun o => P ⬝ p.stop z o

def argCase (P : Term) :=
  pi (U p.r.i) fun A => pi (A ⟶ p.sig) fun S =>
    (pi A fun a => P ⬝ (S ⬝ a)) ⟶ P ⬝ p.arg A S

def recCase (P : Term) :=
  pi (U p.r.i) fun A => p.bindMap A fun idx =>
    pi (p.results A idx ⟶ p.sig) fun S =>
      (pi (p.results A idx) fun f => P ⬝ (S ⬝ f)) ⟶ P ⬝ p.recField A idx S

def foldType (l : Nat) :=
  pi (p.sig ⟶ U l) fun P => p.stopCase P ⟶ p.argCase P ⟶ p.recCase P ⟶
    pi p.sig fun S => P ⬝ S

def family (S : Term) := p.tag (.fam p.r) ⬝ S
def intro (S z x : Term) := p.atIndex (p.tag (.intro p.r) ⬝ S) z ⬝ x
def out (S : Term) := p.tag (.out p.r) ⬝ S
def elim (l : Nat) (S P h : Term) := p.tag (.elim p.r l) ⬝ S ⬝ P ⬝ h
def predType (l : Nat) (X : Term) := p.bindIx fun z => p.atIndex X z ⟶ U l
def sectionType (X P : Term) := p.bindIx fun z =>
  pi (p.atIndex X z) fun x => p.atIndex P z ⬝ x

end Params
end Write

end IIR

/-! Expand E and F by eliminating an arbitrary signature. The terminal case keeps the
index identity proof and J transports the output along that path. -/
namespace IIR

namespace Write.Params
variable (p : Params)

/-- First expand the operations for arbitrary X and v. In the constant declarations
instantiate them with the generated family and decoder. -/
def field (X A idx : Term) := pi A fun a => p.atIndex X (idx ⬝ a)
def values (v idx f : Term) := lam fun a => p.atIndex v (idx ⬝ a) ⬝ (f ⬝ a)
def lastTy (z y : Term) : Term := match p.r.shape with
  | .plain => unit p.r.i
  | .indexed k => (lift k p.r.i (ident k p.I z y)).ty

def lastValue (z o y t : Term) : Term := match p.r.shape with
  | .plain => o
  | .indexed k =>
    let e := (lift k p.r.i (ident k p.I z y)).fst t
    transport k p.r.j p.I p.O z y e o

def lamMap (k : Term → Term) := match p.r.shape with
  | .plain => k (lam fun _ => star 0)
  | .indexed _ => lam k

def E (X v S : Term) : Term :=
  let P := lam fun _ => p.bindIx fun _ => U p.r.data
  let i := p.lamIx fun z => lam fun _ => p.lamIx fun y => p.lastTy z y
  let s := lam fun A => lam fun _ => lam fun h => p.lamIx fun z =>
    SumTy.ty ⟨p.r.i,p.r.data,A,lam fun a => p.atIndex (h ⬝ a) z⟩
  let d := lam fun A => p.lamMap fun idx => lam fun _ => lam fun h => p.lamIx fun z =>
    SumTy.ty ⟨p.r.data,p.r.data,p.field X A idx,
      lam fun f => p.atIndex (h ⬝ p.values v idx f) z⟩
  p.fold (p.r.data+1) P i s d ⬝ S

def shapeType (X v S z : Term) := p.atIndex (p.E X v S) z
def normalPair (X v A S z : Term) : SumTy :=
  ⟨p.r.i,p.r.data,A,lam fun a => p.shapeType X v (S ⬝ a) z⟩
def recPair (X v A idx S z : Term) : SumTy :=
  ⟨p.r.data,p.r.data,p.field X A idx,
    lam fun f => p.shapeType X v (S ⬝ p.values v idx f) z⟩

def F (X v S : Term) : Term :=
  let P := lam fun R => p.bindIx fun z => p.shapeType X v R z ⟶ p.output z
  let i := p.lamIx fun z => lam fun o => p.lamIx fun y => lam fun t =>
    p.lastValue z o y t
  let s := lam fun A => lam fun R => lam fun h => p.lamIx fun z => lam fun t =>
    let u := p.normalPair X v A R z
    p.atIndex (h ⬝ u.fst t) z ⬝ u.snd t
  let d := lam fun A => p.lamMap fun idx => lam fun R => lam fun h =>
    p.lamIx fun z => lam fun t =>
      let u := p.recPair X v A idx R z
      p.atIndex (h ⬝ p.values v idx (u.fst t)) z ⬝ u.snd t
  p.fold (max p.r.data p.r.j) P i s d ⬝ S

end Write.Params

end IIR

/-! The hypotheses IH and their map. In the δ case recurse pointwise over the branches
and supply all decoded values of the selected subfamily to the continuation signature. -/
namespace IIR

namespace Write.Params
variable (p : Params)

def branchIH (P A idx f : Term) :=
  pi A fun a => p.atIndex P (idx ⬝ a) ⬝ (f ⬝ a)

def IH (l : Nat) (X v S P : Term) : Term :=
  let L := p.r.ih l
  let Q := lam fun R => p.bindIx fun z => p.shapeType X v R z ⟶ U L
  let i := p.lamIx fun _ => lam fun _ => p.lamIx fun _ => lam fun _ => unit L
  let s := lam fun A => lam fun R => lam fun h => p.lamIx fun z => lam fun t =>
    let u := p.normalPair X v A R z
    p.atIndex (h ⬝ u.fst t) z ⬝ u.snd t
  let d := lam fun A => p.lamMap fun idx => lam fun R => lam fun h =>
    p.lamIx fun z => lam fun t =>
      let u := p.recPair X v A idx R z
      let f := u.fst t
      let more := p.atIndex (h ⬝ p.values v idx f) z ⬝ u.snd t
      (times L L (p.branchIH P A idx f) more).ty
  p.fold (max p.r.data (L+1)) Q i s d ⬝ S

def hypotheses (l : Nat) (X v S P z t : Term) :=
  p.atIndex (p.IH l X v S P) z ⬝ t

def mapIH (l : Nat) (X v S P g : Term) : Term :=
  let L := p.r.ih l
  let Q := lam fun R => p.bindIx fun z => pi (p.shapeType X v R z) fun t =>
    p.hypotheses l X v R P z t
  let i := p.lamIx fun _ => lam fun _ => p.lamIx fun _ => lam fun _ => star L
  let s := lam fun A => lam fun R => lam fun h => p.lamIx fun z => lam fun t =>
    let u := p.normalPair X v A R z
    p.atIndex (h ⬝ u.fst t) z ⬝ u.snd t
  let d := lam fun A => p.lamMap fun idx => lam fun R => lam fun h =>
    p.lamIx fun z => lam fun t =>
      let u := p.recPair X v A idx R z
      let f := u.fst t
      let os := p.values v idx f
      let rest := p.hypotheses l X v (R ⬝ os) P z (u.snd t)
      let both := times L L (p.branchIH P A idx f) rest
      both.pair (p.values g idx f) (p.atIndex (h ⬝ os) z ⬝ u.snd t)
  p.fold (max p.r.data L) Q i s d ⬝ S

def input (S z : Term) := p.shapeType (p.family S) (p.out S) S z
def algebra (l : Nat) (S P : Term) :=
  p.bindIx fun z => pi (p.input S z) fun t =>
    p.hypotheses l (p.family S) (p.out S) S P z t ⟶ p.atIndex P z ⬝ p.intro S z t

def elimType (l : Nat) :=
  pi p.sig fun S => pi (p.predType l (p.family S)) fun P =>
    p.algebra l S P ⟶ p.sectionType (p.family S) P

end Write.Params

end IIR

/-! Constants for Kovács §4.2 and general IIR as in §2.3. Each declared type expands
to a closed expression. -/
namespace IIR

open Write

def Symbol.schema : Symbol → Term
  | .sigma i j => sums i j fun _ => U (max i j)
  | .pair i j => sums i j fun s => pi s.A fun x => s.B ⬝ x ⟶ s.ty
  | .fst i j => sums i j fun s => s.ty ⟶ s.A
  | .snd i j => sums i j fun s => pi s.ty fun z => s.B ⬝ s.fst z
  | .unit i => U i
  | .star i => Write.unit i
  | .bool => U 0
  | .yes | .no => Write.bool
  | .cases i =>
    pi (Write.bool ⟶ U i) fun P => P ⬝ Write.yes ⟶ P ⬝ Write.no ⟶ pi Write.bool fun b => P ⬝ b
  | .eq i => pi (U i) fun A => A ⟶ A ⟶ U i
  | .refl i => pi (U i) fun A => pi A fun x => ident i A x x
  | .path i j => pathType i j
  | .sig r => params r fun _ => U r.sig
  | .stop r => params r Params.stopType
  | .arg r => params r Params.argType
  | .recField r => params r Params.recType
  | .fold r l => params r fun p => p.foldType l
  | .fam r => params r fun p => p.sig ⟶ p.bindIx fun _ => U r.data
  | .intro r => params r fun p => pi p.sig fun S => p.bindIx fun z =>
    p.input S z ⟶ p.atIndex (p.family S) z
  | .out r => params r fun p => pi p.sig fun S => p.bindIx fun z =>
    p.atIndex (p.family S) z ⟶ p.output z
  | .elim r l => params r fun p => p.elimType l

def Symbol.type (s : Symbol) : Expr := run s.schema

end IIR

/-! State judgemental equations under universal closure using object Π-types and
λ-abstractions. The β-rule lets us instantiate them in any context. -/
namespace IIR

namespace Write
structure Law where
  ty : Term
  lhs : Term
  rhs : Term

def Law.goal (c : Law) (Γ : Ctx) := Goal.tm Γ (run c.lhs) (run c.rhs) (run c.ty)

def bind (A : Term) (k : Term → Law) : Law :=
  ⟨pi A fun x => (k x).ty,lam fun x => (k x).lhs,lam fun x => (k x).rhs⟩

def sumLaw (i j : Nat) (k : SumTy → Law) :=
  bind (U i) fun A => bind (A ⟶ U j) fun B => k ⟨i,j,A,B⟩

def leftEq (i j : Nat) :=
  sumLaw i j fun s => bind s.A fun x => bind (s.B ⬝ x) fun y =>
    ⟨s.A,s.fst (s.pair x y),x⟩

def rightEq (i j : Nat) :=
  sumLaw i j fun s => bind s.A fun x => bind (s.B ⬝ x) fun y =>
    ⟨s.B ⬝ x,s.snd (s.pair x y),y⟩

def sumEta (i j : Nat) :=
  sumLaw i j fun s => bind s.ty fun z =>
    ⟨s.ty,s.pair (s.fst z) (s.snd z),z⟩

def sole (i : Nat) := bind (unit i) fun x => ⟨unit i,x,star i⟩

def boolEq (i : Nat) (b : Bool) :=
  bind (bool ⟶ U i) fun P => bind (P ⬝ yes) fun x => bind (P ⬝ no) fun y =>
    let test := if b then yes else no
    ⟨P ⬝ test,C (.cases i) ⬝ P ⬝ x ⬝ y ⬝ test,if b then x else y⟩

def pathEq (i j : Nat) :=
  bind (U i) fun A => bind A fun x => bind (motive i j A x) fun P =>
    bind (P ⬝ x ⬝ refl i A x) fun r =>
      ⟨P ⬝ x ⬝ refl i A x,C (.path i j) ⬝ A ⬝ x ⬝ P ⬝ r ⬝ x ⬝ refl i A x,r⟩

def over (r : Levels) (k : Params → Law) := match r.shape with
  | .plain => bind (U r.j) fun O => k ⟨r,unit 0,O⟩
  | .indexed i => bind (U i) fun I => bind (I ⟶ U r.j) fun O => k ⟨r,I,O⟩

def Params.ixLaw (p : Params) (k : Term → Law) := match p.r.shape with
  | .plain => k (star 0)
  | .indexed _ => bind p.I k

def Params.mapLaw (p : Params) (A : Term) (k : Term → Law) := match p.r.shape with
  | .plain => k (lam fun _ => star 0)
  | .indexed _ => bind (A ⟶ p.I) k

end Write

end IIR

/-! The three equations for signature elimination and the two judgemental β-rules for
data operations that apply without inspecting the signature. -/
namespace IIR

namespace Write

def signatureLaw (r : Levels) (l : Nat)
    (k : Params → Term → Term → Term → Term → Law) :=
  over r fun p => bind (p.sig ⟶ U l) fun P =>
  bind (p.stopCase P) fun i => bind (p.argCase P) fun s =>
  bind (p.recCase P) fun d => k p P i s d

def stopEq (r : Levels) (l : Nat) :=
  signatureLaw r l fun p P i s d =>
  p.ixLaw fun z => bind (p.output z) fun o =>
    let t := p.stop z o
    ⟨P ⬝ t,p.fold l P i s d ⬝ t,p.atIndex i z ⬝ o⟩

def argEq (r : Levels) (l : Nat) :=
  signatureLaw r l fun p P i s d =>
  bind (U r.i) fun A => bind (A ⟶ p.sig) fun S =>
    let t := p.arg A S
    let u := p.fold l P i s d
    ⟨P ⬝ t,u ⬝ t,s ⬝ A ⬝ S ⬝ lam (fun a => u ⬝ (S ⬝ a))⟩

def recEq (r : Levels) (l : Nat) :=
  signatureLaw r l fun p P i s d =>
  bind (U r.i) fun A => p.mapLaw A fun idx => bind (p.results A idx ⟶ p.sig) fun S =>
    let t := p.recField A idx S
    let u := p.fold l P i s d
    ⟨P ⬝ t,u ⬝ t,p.atIndex (d ⬝ A) idx ⬝ S ⬝ lam (fun f => u ⬝ (S ⬝ f))⟩

def outEq (r : Levels) :=
  over r fun p => bind p.sig fun S => p.ixLaw fun z => bind (p.input S z) fun x =>
    let out := p.atIndex (p.out S) z
    let F := p.F (p.family S) (p.out S) S
    ⟨p.output z,out ⬝ p.intro S z x,p.atIndex F z ⬝ x⟩

def elimEq (r : Levels) (l : Nat) :=
  over r fun p => bind p.sig fun S => bind (p.predType l (p.family S)) fun P =>
  bind (p.algebra l S P) fun h => p.ixLaw fun z => bind (p.input S z) fun x =>
    let t := p.intro S z x
    let g := p.elim l S P h
    let m := p.mapIH l (p.family S) (p.out S) S P g
    ⟨p.atIndex P z ⬝ t,p.atIndex g z ⬝ t,p.atIndex h z ⬝ x ⬝ (p.atIndex m z ⬝ x)⟩

end Write

inductive Rule where
  | proj₁ (i j : Nat)
  | proj₂ (i j : Nat)
  | surjective (i j : Nat)
  | singleton (i : Nat)
  | boolean (i : Nat) (b : Bool)
  | transport (i j : Nat)
  | stop (r : Levels) (l : Nat)
  | arg (r : Levels) (l : Nat)
  | recField (r : Levels) (l : Nat)
  | out (r : Levels)
  | elim (r : Levels) (l : Nat)
  deriving Repr, DecidableEq

open Write

def Rule.law : Rule → Law
  | .proj₁ i j => leftEq i j
  | .proj₂ i j => rightEq i j
  | .surjective i j => sumEta i j
  | .singleton i => sole i
  | .boolean i b => boolEq i b
  | .transport i j => pathEq i j
  | .stop r l => stopEq r l
  | .arg r l => argEq r l
  | .recField r l => recEq r l
  | .out r => outEq r
  | .elim r l => elimEq r l

end IIR

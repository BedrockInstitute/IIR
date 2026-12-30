import IIR.Terms.Part04

set_option autoImplicit false

section
/-! 索引终点在原指标与目标指标间携带提升的 Id，原解码沿其第一投影运输。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def leaf (r : Levels) (I O y z : Obj X) : Obj X :=
  fun x => (spec r I O x).lastTy (y x) (z x)

theorem Scheme.leafType (p : Scheme E r I O) (s : TermAt E y I) (t : TermAt E z I) :
    Form E (leaf r I O y z) r.data := by
  rcases r with ⟨_|k,i,j⟩
  · exact one E i
  · exact (timesForm (idForm p.ty s t) (one _ i)).level (Nat.max_comm k i)

theorem Scheme.transport (p : Scheme E r I O) (s : TermAt E y I)
    (o : TermAt E f (ix r O y)) (t : TermAt E z I) (e : TermAt E g (leaf r I O y z)) :
    TermAt E (fun x => (spec r I O x).lastValue (y x) (f x) (z x) (g x)) (ix r O z) := by
  rcases r with ⟨_|k,i,j⟩
  · exact o
  · exact move p.ty p.outputs s t (project (idForm p.ty s t) (one E i) e) o

def indices (r : Levels) (D : Family X) : Obj X := optionalLam r (fun _ => star 0) D

theorem Index.abstract {D : Family X} (p : Index E r I) (h : Form p.ty.bind D i) :
    TermAt E (indices r D) (familyAt r I i) :=
  p.binder.intro (univ _ i) h

theorem Index.compute {D : Family X} (p : Index E r I) (h : Form p.ty.bind D i)
    (s : TermAt E z I) :
    Same E (ix r (indices r D) z) (fill D z) i :=
  p.binder.beta (univ _ i) h s

theorem Index.applyEq {l} (p : Index E r I) (e : EqAt E f g (familyAt r I l))
    (s : TermAt E z I) : Same E (ix r f z) (ix r g z) l :=
  p.binder.congr (univ _ l) e s

end Script

end IIR

end

section
/-! 同一构造同时处理普通字段和递归字段。依赖余项在真实分枝域的扩张语境里判型。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def toFamily (r : Levels) (I : Obj X) : Obj X := familyAt r I r.data
def batch (r : Levels) (I : Obj X) := simple (toFamily r I)

theorem Index.range (h : Index E r I) : Form E (toFamily r I) (r.data+1) :=
  (h.family r.data).level (familyLevel r)

theorem Scheme.batch (p : Scheme E r I O) :
    TermAt E (Script.batch r I) (overSig r I O (r.data+1)) :=
  constant p.sig p.range

theorem Scheme.reduceResult (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    Same E (act (Script.batch r I) S) (toFamily r I) (r.data+1) :=
  constBeta p.sig s p.range

theorem Scheme.plainFamily (p : Scheme E r I O) (h : Form E a i)
    (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (m : TermAt E g (through a (Script.batch r I) S)) :
    TermAt E g (fun x => a x ⟶ toFamily r I x) := by
  let q := p.pull h.drop
  let u := use (h.wk h.drop) q.sig (s.pull h.drop) h.var
  exact m.conv (piEq h h.same (q.reduceResult u))

def choosePair (r : Levels) (i : Nat) (a : Obj X) (D : Family X) (z : Obj X) :=
  fun x => SumTy.mk i r.data (a x)
    (lam fun v => ix r D (z ∘ Prod.fst) (x,v))

variable {D : Family X}

theorem Index.residual (p : Index E r I) (h : Form E a i)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I) :
    TermAt E (fun x => (choosePair r i a D z x).B) (fun x => a x ⟶ U r.data) :=
  chooseType h ((p.pull h.drop).read d (s.pull h.drop))

theorem Index.payload (p : Index E r I) (h : Form E a i)
    (k : max i r.data = r.data) (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst)))
    (s : TermAt E z I) : Form E (fun x => (choosePair r i a D z x).ty) r.data :=
  (sumForm h (p.residual h d s)).level k

def selected (r : Levels) (i : Nat) (a : Obj X) (D : Family X) : Obj X :=
  indices r fun q => (choosePair r i (a ∘ Prod.fst)
    (fun v => D (v.1.1,v.2)) Prod.snd q).ty

theorem Index.selected (p : Index E r I) (h : Form E a i)
    (k : max i r.data = r.data) (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst))) :
    TermAt E (Script.selected r i a D) (toFamily r I) :=
  p.abstract ((p.pull p.ty.drop).payload (h.wk p.ty.drop) k
    (d.pull (p.ty.drop.pair h)) p.ty.var)

end Script

end IIR

end

section
/-! 用通用方法实现论文的 E。其类型由指标与字段层确定，即使解码值所在层任意高。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def extension (r : Levels) (I O T v : Obj X) : Branches X where
  base x y _ :=
    let p := spec r I O x
    p.lamIx fun z => p.lastTy y z
  arg x A _ h :=
    let p := spec r I O x
    p.lamIx fun z => SumTy.ty ⟨r.i,r.data,A,lam fun a => p.atIndex (h ⬝ a) z⟩
  step x A u _ h :=
    let p := spec r I O x
    p.lamIx fun z => SumTy.ty ⟨r.data,r.data,p.field (T x) A u,
      lam fun f => p.atIndex (h ⬝ p.values (v x) u f) z⟩

def forms (r : Levels) (I O T v S : Obj X) : Obj X :=
  fun x => (spec r I O x).E (T x) (v x) (S x)

theorem Decoder.extension (p : Decoder E r I O T v) :
    Action E r I O (Script.batch r I) (Script.extension r I O T v) (r.data+1) := by
  refine ⟨p.batch,?_,?_,?_⟩
  · intro Y F m j o w s t
    let q := p.pull w
    let l := q.ty.drop
    let b := q.abstract ((q.pull l).leafType (s.pull l) q.ty.var)
    exact b.conv (q.reduceResult (q.stop s t)).rev
  · intro Y F m a S h w b s u
    let q := p.pull w
    let d := q.plainFamily b s u
    let t := use (b.wk b.drop) ((q.pull b.drop).range) (d.pull b.drop) b.var
    exact (q.selected b (fieldLevel r) t).conv (q.reduceResult (q.arg b s)).rev
  · intro Y F m a u S h w b z s t
    let q := p.pull w
    let d := q.plainFamily (q.results b z) s t
    let e := q.fields b z
    let k := q.pull e.drop
    let v := k.values (b.wk e.drop) (z.pull e.drop) e.var
    let m := use ((q.results b z).wk e.drop) k.range (d.pull e.drop) v
    exact (q.selected e (Nat.max_self _) m).conv (q.reduceResult (q.recField b z s)).rev

theorem Decoder.forms (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O)) :
    TermAt E (Script.forms r I O T v S) (toFamily r I) :=
  (p.extension.run p.toScheme s).conv (p.reduceResult s)

theorem Decoder.payload (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O))
    (w : TermAt E z I) :
    Form E (fun x => (spec r I O x).shapeType (T x) (v x) (S x) (z x)) r.data :=
  p.read (p.forms s) w

end Script

end IIR

end

section
/-! 载荷的指标应用以及余项逐点变换，均为判断等式。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {D W : Family X}

theorem Same.level (v : Same E a b i) (e : i = j) : Same E a b j := e ▸ v

theorem Index.openPair (p : Index E r I) (h : Form E a i) (k : max i r.data = r.data)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I) :
    Same E (ix r (Script.selected r i a D) z)
      (fun x => (choosePair r i a D z x).ty) r.data :=
  p.compute ((p.pull p.ty.drop).payload (h.wk p.ty.drop) k
    (d.pull (p.ty.drop.pair h)) p.ty.var) s

theorem Index.samePair (p : Index E r I) (h : Form E a i) (k : max i r.data = r.data)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst)))
    (e : EqAt h.bind D W (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I) :
    Same E (fun x => (choosePair r i a D z x).ty)
      (fun x => (choosePair r i a W z x).ty) r.data := by
  have u := (p.pull h.drop).applyEq e (s.pull h.drop)
  exact Same.level (sumRight h (p.residual h d s) (lamEq h (univ _ r.data) u)) k

theorem Index.selectBeta (p : Index E r I) (h : Form E a i) (k : max i r.data = r.data)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst)))
    (e : EqAt h.bind D W (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I)
    (t : EqAt E f (Script.selected r i a D) (toFamily r I)) :
    Same E (ix r f z) (fun x => (choosePair r i a W z x).ty) r.data :=
  ((p.applyEq t s).thenEq (p.openPair h k d s)).thenEq (p.samePair h k d e s)

end Script

end IIR

end

section
/-! 把原签名折叠的三条计算式分别化到末端及两种依赖和。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def shapeAt (r : Levels) (I O T v S z : Obj X) : Obj X :=
  fun x => (spec r I O x).shapeType (T x) (v x) (S x) (z x)

def extendBy (r : Levels) (I O T v S : Obj X) :=
  continued ((extension r I O T v).run (r.data+1) r I O (batch r I)) S

variable (p : Decoder E r I O T v)
include p

theorem Decoder.branchEq (h : Form E a i)
    (s : TermAt E S (fun x => a x ⟶ sigTy r I O x)) (t : TermAt E g a) :
    EqAt E (act (extendBy r I O T v S) g) (Script.forms r I O T v (act S g))
      (toFamily r I) := by
  let q := p.pull h.drop
  let w := use (h.wk h.drop) q.sig (s.pull h.drop) h.var
  exact beta h (p.range.wk h.drop) (q.forms w) t

theorem Decoder.endEq (j : TermAt E y I) (o : TermAt E f (ix r O y))
    (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (f x)) z)
      (leaf r I O y z) r.data := by
  have c := (p.extension.atStop p.toScheme j o).conv (p.reduceResult (p.stop j o))
  have b := (p.pull p.ty.drop).leafType (j.pull p.ty.drop) p.ty.var
  exact (p.applyEq c s).thenEq (p.compute b s)

theorem Decoder.argEq (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)
      (fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).ty) r.data := by
  let e := (p.extension.atArg p.toScheme h t).conv (p.reduceResult (p.arg h t))
  let q := p.pull h.drop
  let b := q.branchEq (h.wk h.drop) (t.pull h.drop) h.var
  let c := q.forms (use (h.wk h.drop) q.sig (t.pull h.drop) h.var)
  let d := EqAt.right q.range c b.rev
  exact p.selectBeta h (fieldLevel r) d b s e

theorem Decoder.recEq (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)
      (fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).ty) r.data := by
  let k := p.results h g
  let a₀ := p.fields h g
  let e := (p.extension.atRec p.toScheme h g t).conv (p.reduceResult (p.recField h g t))
  let q := p.pull a₀.drop
  let v₀ := q.values (h.wk a₀.drop) (g.pull a₀.drop) a₀.var
  let b := q.branchEq (k.wk a₀.drop) (t.pull a₀.drop) v₀
  let c := q.forms (use (k.wk a₀.drop) q.sig (t.pull a₀.drop) v₀)
  let d := EqAt.right q.range c b.rev
  exact p.selectBeta a₀ (Nat.max_self _) d b s e

end Script

end IIR

end

section
/-! 给出原生数据族与解码的常项声明。族的形成不假定已经给出解码。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def atFamily (r : Levels) (I O S : Obj X) : Obj X := fun x => (spec r I O x).family (S x)
def atOutput (r : Levels) (I O S : Obj X) : Obj X := fun x => (spec r I O x).out (S x)
def familyPlan (p : Params) := slot p.sig fun _ => endAt (p.bindIx fun _ => U p.r.data)

theorem familyHead (E : Base X) (r : Levels) :
    Head E (.fam r) (fun _ => parameters r familyPlan) := by
  apply fromConst
  · apply beginHead
    intro Y F I O p
    exact next p.sig (final (p.range.wk p.sig.drop))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.bindIx,Params.atIndex,Params.sig,
        Params.tag,Write.run,parameters,familyPlan,slot,endAt,top,rest,arity,
        Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.carrier (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    TermAt E (atFamily r I O S) (toFamily r I) :=
  (p.tag (familyHead E r)).finish s

def outPlan (p : Params) := slot p.sig fun S =>
  endAt (p.bindIx fun z => p.atIndex (p.family S) z ⟶ p.output z)

theorem outHead (E : Base X) (r : Levels) :
    Head E (.out r) (fun _ => parameters r outPlan) := by
  apply fromConst
  · apply beginHead
    intro Y F I O p
    let q := p.pull p.sig.drop
    exact next p.sig (final (q.atRootType (q.carrier p.sig.var)))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.bindIx,Params.atIndex,Params.sig,
        Params.tag,Params.family,Params.output,Write.run,parameters,outPlan,slot,endAt,
        top,rest,arity,Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.decoder (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    Decoder E r I O (atFamily r I O S) (atOutput r I O S) :=
  ⟨p,p.carrier s,(p.tag (outHead E r)).finish s⟩

end Script

end IIR

end

section
/-! 给出引入常项本身的形成推导。入参使用原 E 的展开，不另设载荷公理。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def incoming (r : Levels) (I O S z : Obj X) : Obj X :=
  fun x => (spec r I O x).input (S x) (z x)

def familySlot (r : Levels) (I O S z : Obj X) := ix r (atFamily r I O S) z
def familyNode (r : Levels) (I O S z f : Obj X) : Obj X :=
  fun x => (spec r I O x).intro (S x) (z x) (f x)

theorem Scheme.input (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) (t : TermAt E z I) :
    Form E (incoming r I O S z) r.data :=
  (p.decoder s).payload s t

theorem Scheme.famAt (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) (t : TermAt E z I) :
    Form E (familySlot r I O S z) r.data :=
  p.read (p.carrier s) t

def newNode (r : Levels) (I O S z : Obj X) : Obj X :=
  fun x => incoming r I O S z x ⟶ familySlot r I O S z x

theorem Scheme.nodeType (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) : Form E (newNode r I O S z) r.data :=
  (funSpace (p.input s t) (p.famAt s t)).level (Nat.max_self _)

def nodePlan (p : Params) := slot p.sig fun S =>
  endAt (p.bindIx fun z => p.input S z ⟶ p.atIndex (p.family S) z)

theorem checkedHead {n : Nat} {s : Symbol} {w : Tele n} (v : Valid E (fun _ => w))
    (e : Tele.write w = s.schema) (t : ∀ d, s.schema d = s.schema 0) :
    Head E s (fun _ => w) := fromConst v fun _ d => by rw [e]; exact t d

set_option maxHeartbeats 1400000 in
theorem nodeHead (E : Base X) (r : Levels) :
    Head E (.intro r) (fun _ => parameters r nodePlan) := by
  apply checkedHead
  · apply beginHead
    intro Y F I O p
    let q := p.pull p.sig.drop
    let u := q.ty.drop
    exact next p.sig (final (q.binder.form ((q.pull u).nodeType (p.sig.var.pull u) q.ty.var)))
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 140000}) [Symbol.schema,params,Params.sig,Params.input,
        Params.shapeType,Params.E,Params.fold,Params.lamIx,Params.lamMap,Params.atIndex,Params.bindIx,
        Params.lastTy,Params.field,Params.values,Params.tag,Params.out,Params.family,
        Write.lift,times,ident,SumTy.ty,Write.unit,Write.app,Write.C,pi,arrow,lam,bound,U,Nat.add_assoc]

theorem Scheme.intro (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) (e : TermAt E f (incoming r I O S z)) :
    TermAt E (familyNode r I O S z f) (familySlot r I O S z) := by
  let b := (p.tag (nodeHead E r)).finish s
  let u := p.ty.drop
  have w := p.binder.apply ((p.pull u).nodeType (s.pull u) p.ty.var) b t
  exact use (p.input s t) (p.famAt s t) w e

end Script

end IIR

end

section
/-! 通用动机依赖整份签名、指标及实际载荷。解码、归纳假设和递归映射共用。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

abbrev Desired (X : Type) := X → Term → Term → Term → Term
def deliver (D : Desired X) (S z t : Obj X) : Obj X := fun x => D x (S x) (z x) (t x)

structure Task (E : Base X) (r : Levels) (I O T v : Obj X) (D : Desired X) (l : Nat) : Prop where
  request : ∀ {Y : Type} {F : Base Y} {m : Y → X} {S z t}, Arrow F E m →
    TermAt F S (sigTy r (I ∘ m) (O ∘ m)) → TermAt F z (I ∘ m) →
    TermAt F t (shapeAt r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) S z) →
    Form F (deliver (D ∘ m) S z t) l

def fiberJob (r : Levels) (I O T v : Obj X) (D : Desired X) (S z : Obj X) : Obj X :=
  fun x => pi (shapeAt r I O T v S z x) fun t => D x (S x) (z x) t

def job (r : Levels) (I O T v : Obj X) (D : Desired X) (S : Obj X) : Obj X :=
  optional r I (fun _ => star 0) (fiberJob r (I ∘ Prod.fst) (O ∘ Prod.fst)
    (T ∘ Prod.fst) (v ∘ Prod.fst) (D ∘ Prod.fst) (S ∘ Prod.fst) Prod.snd)

def plan (r : Levels) (I O T v : Obj X) (D : Desired X) : Obj X :=
  abs (job r (I ∘ Prod.fst) (O ∘ Prod.fst) (T ∘ Prod.fst)
    (v ∘ Prod.fst) (D ∘ Prod.fst) Prod.snd)

variable {D : Desired X} {l : Nat}
theorem Task.pull {m : Y → X} (h : Task E r I O T v D l) (p : Arrow F E m) :
    Task F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) (D ∘ m) l :=
  ⟨fun q => h.request (p.comp q)⟩

theorem Task.fiber (h : Task E r I O T v D l) (p : Decoder E r I O T v)
    (s : TermAt E S (sigTy r I O)) (u : TermAt E z I) :
    Form E (fiberJob r I O T v D S z) (max r.data l) := by
  let b := p.payload s u
  exact makePi b (h.request b.drop (s.pull b.drop) (u.pull b.drop) b.var)

theorem Task.complete (h : Task E r I O T v D l) (p : Decoder E r I O T v)
    (s : TermAt E S (sigTy r I O)) :
    Form E (job r I O T v D S) (max r.data l) := by
  let w := p.ty.drop
  exact (p.binder.form ((h.pull w).fiber (p.pull w) (s.pull w) p.ty.var)).level (cutoff ..)

theorem Task.motive (h : Task E r I O T v D l) (p : Decoder E r I O T v) :
    TermAt E (plan r I O T v D) (overSig r I O (max r.data l)) :=
  chooseType p.sig ((h.pull p.sig.drop).complete (p.pull p.sig.drop) p.sig.var)

theorem Task.expand (h : Task E r I O T v D l) (p : Decoder E r I O T v)
    (s : TermAt E S (sigTy r I O)) :
    Same E (act (plan r I O T v D) S) (job r I O T v D S) (max r.data l) :=
  letType p.sig ((h.pull p.sig.drop).complete (p.pull p.sig.drop) p.sig.var) s

end Script

end IIR

end

section
/-! 在一个指定指标和一份有效载荷上使用方法及其判断等式。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def serve (r : Levels) (H z t : Obj X) := act (ix r H z) t

variable {D : Desired X} {l : Nat}
variable (h : Task E r I O T v D l) (p : Decoder E r I O T v)
variable (s : TermAt E S (sigTy r I O)) (u₀ : TermAt E z I)
variable (t₀ : TermAt E f (shapeAt r I O T v S z))

include h p s u₀ t₀

theorem Task.call (m : TermAt E g (job r I O T v D S)) :
    TermAt E (serve r g z f) (deliver D S z f) := by
  let b := p.payload s u₀
  let a := h.request b.drop (s.pull b.drop) (u₀.pull b.drop) b.var
  let w := p.ty.drop
  let k := (h.pull w).fiber (p.pull w) (s.pull w) p.ty.var
  exact applyTerm b a (p.binder.apply k m u₀) t₀

theorem Task.same (m : EqAt E g w (job r I O T v D S)) :
    EqAt E (serve r g z f) (serve r w z f) (deliver D S z f) := by
  let b := p.payload s u₀
  let a := h.request b.drop (s.pull b.drop) (u₀.pull b.drop) b.var
  let j := p.ty.drop
  let k := (h.pull j).fiber (p.pull j) (s.pull j) p.ty.var
  exact applyEq b a (p.binder.congr k m u₀) t₀ t₀.same

omit s t₀ in
theorem Task.again (b : Form E a i)
    (r₀ : TermAt E R (fun x => a x ⟶ sigTy r I O x))
    (m : TermAt E g (through a (plan r I O T v D) R))
    (v₀ : TermAt E w a)
    (t₁ : TermAt E f (shapeAt r I O T v (act R w) z)) :
    TermAt E (serve r (act g w) z f) (deliver D (act R w) z f) := by
  let q := p.pull b.drop
  let k := b.wk b.drop
  let j := use k q.sig (r₀.pull b.drop) b.var
  let y := use b p.sig r₀ v₀
  let d := applyTerm b (q.readSig ((h.pull b.drop).motive q) j) m v₀
  exact h.call p y u₀ t₁ (d.conv (h.expand p y))

end Script

end IIR

end

section
/-! 给出分枝上逐个载荷的算法，由原语法得到 λ 及其在任意实参处的计算。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

abbrev Procedure (X : Type) := X → Term → Term → Term

def method (r : Levels) (u : Procedure X) : Obj X :=
  indices r (fun q => lam (u q.1 q.2))

def program (r : Levels) (I O T v S : Obj X) (D : Desired X) (u : Procedure X) : Body X :=
  .opt r I (fun _ => star 0) (.param
    (shapeAt r (I ∘ Prod.fst) (O ∘ Prod.fst) (T ∘ Prod.fst) (v ∘ Prod.fst) (S ∘ Prod.fst) Prod.snd)
    (.ret (fun q => D q.1.1 (S q.1.1) q.1.2 q.2) (fun q => u q.1.1 q.1.2 q.2)))

def Designed (E : Base X) (r : Levels) (I O T v S : Obj X) (D : Desired X) (u : Procedure X) :=
  (program r I O T v S D u).Ready E

variable {D : Desired X} {l : Nat}
variable (h : Task E r I O T v D l) (p : Decoder E r I O T v)
variable (s : TermAt E S (sigTy r I O)) (u₀ : TermAt E z I)
variable (t₀ : TermAt E f (shapeAt r I O T v S z))

variable {B : Procedure X}
include h p s

theorem Task.abstract
    (q : ∀ {Y : Type} {F : Base Y} {m : Y → X} {z t}, Arrow F E m →
      TermAt F z (I ∘ m) →
      TermAt F t (shapeAt r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) (S ∘ m) z) →
      TermAt F (fun x => B (m x) (z x) (t x)) (deliver (D ∘ m) (S ∘ m) z t)) :
    Designed E r I O T v S D B := by
  let a := p.ty
  let g := (p.pull a.drop).payload (s.pull a.drop) a.var
  let j := a.drop.comp g.drop
  let k := a.var.pull g.drop
  exact Body.atOpt p.flex (Body.atParam g
    (Body.give (h.request j (s.pull j) k g.var) (q j k g.var)))

theorem Task.written (c : Designed E r I O T v S D B) :
    TermAt E (method r B) (act (plan r I O T v D) S) :=
  (Body.Ready.has c).conv (h.expand p s).rev

include u₀ t₀ in
theorem Task.runBeta (c : Designed E r I O T v S D B)
    (e : EqAt E g (method r B) (act (plan r I O T v D) S)) :
    EqAt E (serve r g z f) (fun x => B x (z x) (f x)) (deliver D S z f) := by
  have b := h.same p s u₀ t₀ (e.conv (h.expand p s))
  exact b.thenEq (((Body.Ready.identity c).index u₀).arg t₀).equal

end Script

end IIR

end

section
/-! 把每种载荷的计算合为对原一等签名的消去。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Commands (X : Type) where
  base : X → Term → Term → Term → Term → Term
  arg : X → Term → Term → Term → Term → Term → Term
  step : X → Term → Term → Term → Term → Term → Term → Term

def code (r : Levels) (k : Term → Term → Term) : Term :=
  match r.shape with
  | .plain => lam (k (star 0))
  | .indexed _ => lam fun z => lam (k z)

def Commands.package (c : Commands X) (r : Levels) : Branches X :=
  ⟨fun x y o => code r (c.base x y o),
   fun x A S h => code r (c.arg x A S h),
   fun x A u S h => code r (c.step x A u S h)⟩

def Commands.fold (c : Commands X) (l : Nat) (r : Levels) (I O T v : Obj X)
    (D : Desired X) :=
  (c.package r).run (max r.data l) r I O (plan r I O T v D)

structure Works (E : Base X) (r : Levels) (I O T v : Obj X)
    (D : Desired X) (l : Nat) (c : Commands X) : Prop where
  task : Task E r I O T v D l
  base : ∀ {Y : Type} {F : Base Y} {m : Y → X} {y o}, Arrow F E m →
    TermAt F y (I ∘ m) → TermAt F o (ix r (O ∘ m) y) →
    Designed F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m)
      (fun t => (spec r I O (m t)).stop (y t) (o t)) (D ∘ m)
      (fun t => c.base (m t) (y t) (o t))
  arg : ∀ {Y : Type} {F : Base Y} {m : Y → X} {a S h}, Arrow F E m →
    Form F a r.i → TermAt F S (fun t => a t ⟶ sigTy r I O (m t)) →
    TermAt F h (through a (plan r I O T v D ∘ m) S) →
    Designed F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m)
      (fun t => (spec r I O (m t)).arg (a t) (S t)) (D ∘ m)
      (fun t => c.arg (m t) (a t) (S t) (h t))
  step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {a u S h}, Arrow F E m →
    Form F a r.i → TermAt F u (fun t => a t ⟶ I (m t)) →
    TermAt F S (fun t => (spec r I O (m t)).results (a t) (u t) ⟶ sigTy r I O (m t)) →
    TermAt F h (through (branchOut r (I ∘ m) (O ∘ m) a u) (plan r I O T v D ∘ m) S) →
    Designed F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m)
      (fun t => (spec r I O (m t)).recField (a t) (u t) (S t)) (D ∘ m)
      (fun t => c.step (m t) (a t) (u t) (S t) (h t))

variable {c : Commands X} {l : Nat} {D : Desired X}
variable (w₀ : Works E r I O T v D l c) (p : Decoder E r I O T v)

include w₀ p

theorem Works.action :
    Action E r I O (plan r I O T v D) (c.package r) (max r.data l) := by
  refine ⟨w₀.task.motive p, ?_, ?_, ?_⟩
  · intro Y F m y o e a b
    exact (w₀.task.pull e).written (p.pull e) ((p.pull e).stop a b) (w₀.base e a b)
  · intro Y F m A S h e a b d
    exact (w₀.task.pull e).written (p.pull e) ((p.pull e).arg a b) (w₀.arg e a b d)
  · intro Y F m A u S h e a b f d
    exact (w₀.task.pull e).written (p.pull e) ((p.pull e).recField a b f)
      (w₀.step e a b f d)

theorem Works.result (s : TermAt E S (sigTy r I O)) :
    TermAt E (act (c.fold l r I O T v D) S) (job r I O T v D S) :=
  ((w₀.action p).run p.toScheme s).conv (w₀.task.expand p s)

end Script

end IIR

end

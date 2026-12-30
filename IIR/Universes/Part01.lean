import IIR.Terms.Part05

set_option autoImplicit false

section
/-! 把任意合法载荷的投影送往实际续签名，递归支先解码全部递归位置。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def firstOf (r : Levels) (I O T v a S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).fst (f x)
def restOf (r : Levels) (I O T v a S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).snd (f x)
def children (r : Levels) (I O T v a u S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).fst (f x)
def remains (r : Levels) (I O T v a u S z f : Obj X) : Obj X :=
  fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).snd (f x)

variable (p : Decoder E r I O T v) (h : Form E a r.i) (q : TermAt E z I)
include p h q

theorem Decoder.argParts (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    TermAt E (firstOf r I O T v a S z f) a ∧
    TermAt E (restOf r I O T v a S z f)
      (shapeAt r I O T v (act S (firstOf r I O T v a S z f)) z) := by
  let d := p.pull h.drop
  let k := use (h.wk h.drop) d.sig (s.pull h.drop) h.var
  let b := d.payload k (q.pull h.drop)
  let m := chooseType h b
  let c := t.conv (p.argEq h s q)
  let x := proj₁ h m c
  exact ⟨x,(proj₂ h m c).conv (letType h b x)⟩

theorem Decoder.recParts (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    TermAt E (children r I O T v a u S z f) (branches r T a u) ∧
    TermAt E (remains r I O T v a u S z f)
      (shapeAt r I O T v (act S (decoded r v u (children r I O T v a u S z f))) z) := by
  let l := p.fields h m
  let d := p.pull l.drop
  let os := d.values (h.wk l.drop) (m.pull l.drop) l.var
  let k := use ((p.results h m).wk l.drop) d.sig (s.pull l.drop) os
  let b := d.payload k (q.pull l.drop)
  let j := chooseType l b
  let c := t.conv (p.recEq h m s q)
  let x := proj₁ l j c
  exact ⟨x,(proj₂ l j c).conv (letType l b x)⟩

end Script

end IIR

end

section
/-! 穿过正常参数的回调和穿过整个递归族的回调在同一签名消去里都有类型。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def reply (r : Levels) (I O T v : Term) (A S h z t : Term) :=
  let p := Params.mk r I O
  let b := p.normalPair T v A S z
  p.atIndex (h ⬝ b.fst t) z ⬝ b.snd t

def follow (r : Levels) (I O T v : Term) (A u S h z t : Term) :=
  let p := Params.mk r I O
  let b := p.recPair T v A u S z
  p.atIndex (h ⬝ p.values v u (b.fst t)) z ⬝ b.snd t

variable {D : Desired X} {l : Nat}
variable (w₀ : Task E r I O T v D l) (p : Decoder E r I O T v) (h : Form E a r.i)
    (q : TermAt E z I)
include w₀ p h q

theorem Task.transfer (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (b : TermAt E g (through a (plan r I O T v D) S))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    TermAt E (fun x => reply r (I x) (O x) (T x) (v x) (a x) (S x) (g x) (z x) (f x))
      (deliver D (act S (firstOf r I O T v a S z f)) z (restOf r I O T v a S z f)) := by
  let u₀ := p.argParts h q s t
  exact w₀.again p q h s b u₀.1 u₀.2

theorem Task.recurse (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (b : TermAt E g (through (branchOut r I O a u) (plan r I O T v D) S))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    TermAt E (fun x => follow r (I x) (O x) (T x) (v x) (a x) (u x) (S x) (g x) (z x) (f x))
      (deliver D (act S (decoded r v u (children r I O T v a u S z f))) z
        (remains r I O T v a u S z f)) := by
  let u₀ := p.recParts h q m s t
  exact w₀.again p q (p.results h m) s b (p.values h m u₀.1) u₀.2

end Script

end IIR

end

section
/-! F 的三个分支及任意未归约签名上的完整判型。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def producing (r : Levels) (I O : Obj X) : Desired X :=
  fun x _ z _ => (spec r I O x).output z

def computeOut (r : Levels) (I O T v : Obj X) : Commands X :=
  ⟨fun x => (spec r I O x).lastValue,
   fun x => reply r (I x) (O x) (T x) (v x),
   fun x => follow r (I x) (O x) (T x) (v x)⟩

variable (p : Decoder E r I O T v)
include p

theorem Decoder.target : Task E r I O T v (producing r I O) r.j :=
  ⟨fun e _ a _ => (p.pull e).output a⟩

theorem Decoder.extract : Works E r I O T v (producing r I O) r.j
    (computeOut r I O T v) := by
  refine ⟨p.target, ?_, ?_, ?_⟩
  · intro Y F m y o e a b
    let d := p.pull e
    apply d.target.abstract d (d.stop a b)
    intro Z G n z t w j u
    let c := d.pull w
    exact c.transport (a.pull w) (b.pull w) j (u.conv (c.endEq (a.pull w) (b.pull w) j))
  · intro Y F m A S g e a b c
    let d := p.pull e
    apply d.target.abstract d (d.arg a b)
    intro Z G n z t w j u
    exact (d.pull w).target.transfer (d.pull w) (a.wk w) j (b.pull w) (c.pull w) u
  · intro Y F m A v S g e a b f c
    let d := p.pull e
    apply d.target.abstract d (d.recField a b f)
    intro Z G n z t w j u
    exact (d.pull w).target.recurse (d.pull w) (a.wk w) j (b.pull w) (f.pull w) (c.pull w) u

theorem Decoder.foldValue (s : TermAt E S (sigTy r I O)) :
    TermAt E (fun x => (spec r I O x).F (T x) (v x) (S x))
      (job r I O T v (producing r I O) S) :=
  p.extract.result p s

theorem Decoder.evaluate (s : TermAt E S (sigTy r I O))
    (j : TermAt E z I) (t : TermAt E f (shapeAt r I O T v S z)) :
    TermAt E (fun x => (spec r I O x).atIndex ((spec r I O x).F (T x) (v x) (S x)) (z x)
      ⬝ f x) (ix r O z) := p.target.call p s j t (p.foldValue s)

end Script

end IIR

end

section
/-! 在真实族与解码上核对原输出等式两端，再推出开放项上带参计算。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def outputAt (p : Params) (S z : Term) :=
  each (p.input S z) fun x => claim (p.output z)
    (p.atIndex (p.out S) z ⬝ p.intro S z x)
    (p.atIndex (p.F (p.family S) (p.out S) S) z ⬝ x)
def outputPlan (r : Levels) (p : Params) :=
  each p.sig fun S => admitted r p.I (star 0) (outputAt p S)

theorem outputEnds (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (j : TermAt E z I) :
    Checks E (fun x => outputAt (spec r I O x) (S x) (z x)) := by
  let b := p.input s j
  let q := p.pull b.drop
  let h := s.pull b.drop
  let k := j.pull b.drop
  let d := q.decoder h
  exact more b (ends (q.output k)
    (use (d.fiber k) (d.output k) (d.inspect k) (q.intro h k b.var))
    (d.evaluate h k b.var))

set_option maxHeartbeats 3200000 in
theorem outputLaw (E : Base X) (r : Levels) :
    Equation E (.out r) (parameterLaw r (outputPlan r)) := by
  apply originalEq
  · apply beginLaw
    intro Y F I O p
    let q := p.pull p.sig.drop
    let j := q.ty.drop
    exact more p.sig (q.binder.more (D := fun u =>
      outputAt (spec r I O u.1.1) u.1.2 u.2)
      (outputEnds (q.pull j) (p.sig.var.pull j) q.ty.var))
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 300000}) [outEq,Rule.law,over,Params.ixLaw,leftSide,rightSide,typeSide,
        Params.sig,Params.input,Params.output,Params.shapeType,Params.intro,
        Params.F,Params.normalPair,Params.recPair,Params.lastValue,SumTy.fst,SumTy.snd,
        transport,Params.E,Params.fold,Params.lamIx,Params.lamMap,Params.atIndex,Params.bindIx,
        Params.lastTy,Params.field,Params.values,Params.tag,Params.out,Params.family,
        Write.lift,times,ident,SumTy.ty,Write.unit,Write.app,Write.C,pi,arrow,lam,bound,U,Nat.add_assoc]

theorem Scheme.outLaw (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (j : TermAt E z I) (t : TermAt E f (incoming r I O S z)) :
    EqAt E (serve r (atOutput r I O S) z (familyNode r I O S z f))
      (serve r (fun x => (spec r I O x).F (atFamily r I O S x)
        (atOutput r I O S x) (S x)) z f) (ix r O z) := by
  rcases r with ⟨_|k,i,j'⟩
  · exact (((p.begin (outputLaw E _)).arg s).arg t).eq
  · exact ((((p.begin (outputLaw E _)).arg s).arg j).arg t).eq

end Script

end IIR

end

section
/-! 对任意经核准的三支算法，在原推导内给出索引和载荷都已代入的判断等式。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {c : Commands X} {l : Nat} {D : Desired X}
variable (w₀ : Works E r I O T v D l c) (p : Decoder E r I O T v)
variable (j : TermAt E z I)
include w₀ p j

theorem Works.atStop (s : TermAt E y I) (o : TermAt E w (ix r O y))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (w x)) z)) :
    let i := fun x => (spec r I O x).stop (y x) (w x)
    EqAt E (serve r (act (c.fold l r I O T v D) i) z f)
      (fun x => c.base x (y x) (w x) (z x) (f x)) (deliver D i z f) :=
  w₀.task.runBeta p (p.stop s o) j t (w₀.base (Arrow.refl E) s o)
    ((w₀.action p).atStop p.toScheme s o)

theorem Works.atArg (h : Form E a r.i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    let i := fun x => (spec r I O x).arg (a x) (S x)
    let H := continued (c.fold l r I O T v D) S
    EqAt E (serve r (act (c.fold l r I O T v D) i) z f)
      (fun x => c.arg x (a x) (S x) (H x) (z x) (f x)) (deliver D i z f) := by
  let m := w₀.action p
  let k := mapped p.toScheme (m.algebra p.toScheme) h s
  exact w₀.task.runBeta p (p.arg h s) j t (w₀.arg (Arrow.refl E) h s k)
    (m.atArg p.toScheme h s)

theorem Works.atRec (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    let i := fun x => (spec r I O x).recField (a x) (u x) (S x)
    let H := continued (c.fold l r I O T v D) S
    EqAt E (serve r (act (c.fold l r I O T v D) i) z f)
      (fun x => c.step x (a x) (u x) (S x) (H x) (z x) (f x)) (deliver D i z f) := by
  let b := w₀.action p
  let k := mapped p.toScheme (b.algebra p.toScheme) (p.results h m) s
  exact w₀.task.runBeta p (p.recField h m s) j t (w₀.step (Arrow.refl E) h m s k)
    (b.atRec p.toScheme h m s)

theorem Works.after (h : Form E a i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (k : TermAt E g a) (t : TermAt E f (shapeAt r I O T v (act S g) z)) :
    let R := c.fold l r I O T v D
    EqAt E (serve r (act (continued R S) g) z f)
      (serve r (act R (act S g)) z f) (deliver D (act S g) z f) := by
  let b := use h p.sig s k
  let q := p.pull h.drop
  let n := use (h.wk h.drop) q.sig (s.pull h.drop) h.var
  let e := (w₀.action p).pull h.drop
  have y := beta h (q.readSig e.motive n) (e.run q.toScheme n) k
  exact w₀.task.same p b j t (y.conv (w₀.task.expand p b))

end Script

end IIR

end

section
/-! 任意外层 i 固定原语法的普通 IR，输出取 U i 本身。交易保留载荷、实际 F 计算和签名转换的导出式。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def level (i : Nat) : Levels := ⟨.plain,i,i+1⟩
abbrev hold (t : Term) : Obj X := fun _ => t
abbrev line (a b : Obj X) : Obj X := fun z => a z ⟶ b z

end IIR.Mahlo

end

section
/-! 普通参数与递归参数各自带给定载荷。用依赖和的两条投影规则消去这一个真实前缀。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def family (i : Nat) (A : Obj X) := line A (hold (U i))
def answers (D x : Obj X) : Obj X := fun q => lam fun v => D q ⬝ (x q ⬝ v)

theorem trivialMap (h : Form E A i) : TermAt E (hold (lam fun _ => star 0))
    (line A (hold (unit 0))) :=
  funLam h (one E 0) (Script.sole _ 0)

end IIR.Mahlo

end

section
/-! 二选一签名仅需原布尔消去。用带单位的依赖和把标签送入 i 层。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

def flag (i : Nat) : Obj X := hold (Write.lift 0 i Write.bool).ty
def key (i : Nat) (b : Bool) : Obj X :=
  hold ((Write.lift 0 i Write.bool).pair (if b then yes else no) (star i))

theorem flagType (E : Base X) (i : Nat) : Form E (flag i) i :=
  (timesForm (bit E) (one E i)).level (Nat.zero_max i)
theorem keyType (E : Base X) (i : Nat) (b : Bool) : TermAt E (key i b) (flag i) := by
  cases b
  · exact pairOf (bit E) (one E i) (falseBit E) (Script.sole E i)
  · exact pairOf (bit E) (one E i) (trueBit E) (Script.sole E i)

end IIR.Mahlo

end

section
/-! 一次读取一个已造码，或读取依赖于解码的整族码。任一带参后缀均可直接接回原计算。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Q : Family X}

theorem famTy (h : Form E A i) : Form E (family i A) (i+1) :=
  (funSpace h (univ E i)).level (Nat.max_eq_right (Nat.le_succ _))

def only (i : Nat) (Q : Family X) : Family X := fun q => Q (q.1,q.2 ⬝ star i)

theorem along {m : Y → X} {w : Obj Y} (r : Arrow L E m)
    (h : Form E A i) (t₀ : TermAt L w (A ∘ m)) :
    Arrow L h.bind (fun y => (m y,w y)) where
  pt b := ⟨r.pt b,fun l => t₀.has (l.extend b),
    fun l g => t₀.sub (L.proj (l.extend b) g)⟩
  link b :=
    ⟨⟨r.pt (L.fst b),fun l => t₀.has (l.extend (L.fst b)),
       fun l k => t₀.sub (L.proj (l.extend (L.fst b)) k)⟩,
     ⟨r.pt (L.snd b),fun l => t₀.has (l.extend (L.snd b)),
       fun l k => t₀.sub (L.proj (l.extend (L.snd b)) k)⟩,
      r.link b,t₀.sub b⟩

end IIR.Mahlo

end

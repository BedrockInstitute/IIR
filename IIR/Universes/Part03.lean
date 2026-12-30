import IIR.Universes.Part02

set_option autoImplicit false

section
/-! 每一张小表里，全体已编码后不动谓词的并仍是后不动谓词。这个并的像也已合格。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q J F C : Obj X}

theorem Able.paired (p : Form E P i) (q : Form E Q i)
    (r : Able E P) (s : Able E Q) : Able E (meet i P Q) := by
  obtain ⟨_,x₀⟩ := r
  obtain ⟨_,y₀⟩ := s
  exact ⟨_,pairOf p q x₀ y₀⟩

end IIR.Mahlo

end

section
/-! 在一张表中按真实解码 D a 合并一族已登记谓词。地址族 d 可读绑定的分枝变量。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

def relabel (d : Family X) (m : Y → X) : Family Y := fun q => d (m q.1,q.2)

end IIR.Mahlo

end

section
/-! 动机与依赖截面。递归分枝在一整个位置族上逐点求归纳假设。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def property (r : Levels) (l : Nat) (I O T : Obj X) : Obj X :=
  fun x => (spec r I O x).predType l (T x)
def sections (r : Levels) (I O T P : Obj X) : Obj X :=
  fun x => (spec r I O x).sectionType (T x) (P x)
def premises (r : Levels) (I O P a u f : Obj X) : Obj X :=
  fun x => (spec r I O x).branchIH (P x) (a x) (u x) (f x)

structure Motive (E : Base X) (r : Levels) (I O T v P : Obj X)
    (l : Nat) : Prop extends Decoder E r I O T v where
  pred : TermAt E P (property r l I O T)

variable {l : Nat}
theorem Decoder.propertyAt (p : Decoder E r I O T v) (l : Nat) (t : TermAt E z I) :
    Form E (fun x => ix r T z x ⟶ U l) (max r.data (l+1)) :=
  funSpace (p.fiber t) (univ E l)

theorem Decoder.propertyForm (p : Decoder E r I O T v) (l : Nat) :
    Form E (property r l I O T) (max r.data (l+1)) :=
  (p.binder.form ((p.pull p.ty.drop).propertyAt l p.ty.var)).level (cutoff ..)

namespace Motive
variable (p : Motive E r I O T v P l)
include p

theorem pull {m : Y → X} (e : Arrow F E m) :
    Motive F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) (P ∘ m) l :=
  ⟨p.toDecoder.pull e,p.pred.pull e⟩

theorem readAt (t : TermAt E z I) :
    TermAt E (ix r P z) (fun x => ix r T z x ⟶ U l) :=
  p.binder.apply ((p.toDecoder.pull p.ty.drop).propertyAt l p.ty.var) p.pred t

theorem test (t : TermAt E z I) (s : TermAt E f (ix r T z)) :
    Form E (serve r P z f) l :=
  mapType (p.fiber t) (p.readAt t) s

theorem over (t : TermAt E z I) :
    Form E (sectionFn (ix r T z) (ix r P z)) (max r.data l) :=
  sectionForm (p.fiber t) (p.readAt t)

theorem sectionSpace : Form E (sections r I O T P) (max r.data l) :=
  (p.binder.form ((p.pull p.ty.drop).over p.ty.var)).level (cutoff ..)

theorem get (h : TermAt E g (sections r I O T P)) (t : TermAt E z I)
    (s : TermAt E f (ix r T z)) :
    TermAt E (serve r g z f) (serve r P z f) :=
  atSection (p.fiber t) (p.readAt t)
    (p.binder.apply ((p.pull p.ty.drop).over p.ty.var) h t) s

theorem eachBranch (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (c : TermAt E f (branches r T a u)) :
    Form E (premises r I O P a u f) (r.ih l) := by
  let d := p.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let s := d.child (h.wk h.drop) (m.pull h.drop) (c.pull h.drop) h.var
  exact makePi h (d.test i s)

theorem applyBranches (g₀ : TermAt E g (sections r I O T P))
    (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (c : TermAt E f (branches r T a u)) :
    TermAt E (decoded r g u f) (premises r I O P a u f) := by
  let d := p.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let s := d.child (h.wk h.drop) (m.pull h.drop) (c.pull h.drop) h.var
  exact lambda h (d.test i s) (d.get (g₀.pull h.drop) i s)

end Motive

end Script

end IIR

end

section
/-! 按原签名折叠形成 IH，递归位置保留完整依赖函数并与续签名要求配对。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def toUniverse (l : Nat) : Desired X := fun _ _ _ _ => U l

def determine (r : Levels) (l : Nat) (I O T v P : Obj X) : Commands X :=
  ⟨fun _ _ _ _ _ => unit (r.ih l),
   fun x => reply r (I x) (O x) (T x) (v x),
   fun x A u S h z t =>
    let p := spec r I O x
    let f := (p.recPair (T x) (v x) A u S z).fst t
    (times (r.ih l) (r.ih l) (p.branchIH (P x) A u f)
      (follow r (I x) (O x) (T x) (v x) A u S h z t)).ty⟩

def require (r : Levels) (l : Nat) (I O T v P : Obj X) : Desired X :=
  fun x S z t => (spec r I O x).hypotheses l (T x) (v x) S (P x) z t

variable {l : Nat}
namespace Motive
variable (p : Motive E r I O T v P l)
include p

omit p in
theorem askIH (_p : Motive E r I O T v P l) : Task E r I O T v (toUniverse (r.ih l)) (r.ih l+1) :=
  ⟨fun _ _ _ _ => univ _ _⟩

theorem induction : Works E r I O T v (toUniverse (r.ih l)) (r.ih l+1)
    (determine r l I O T v P) := by
  refine ⟨p.askIH, ?_, ?_, ?_⟩
  · intro Y F m y o e a b
    let d := p.pull e
    exact d.askIH.abstract d.toDecoder (d.stop a b) (fun _ _ _ => one _ _)
  · intro Y F m A S g e a b c
    let d := p.pull e
    apply d.askIH.abstract d.toDecoder (d.arg a b)
    intro Z G n z t w j u
    let q := d.pull w
    exact q.askIH.transfer q.toDecoder (a.wk w) j (b.pull w) (c.pull w) u
  · intro Y F m A v S g e a b f c
    let d := p.pull e
    apply d.askIH.abstract d.toDecoder (d.recField a b f)
    intro Z G n z t w j u
    let q := d.pull w
    let y := q.recParts (a.wk w) j (b.pull w) (f.pull w) u
    let x := q.eachBranch (a.wk w) (b.pull w) y.1
    let t₀ := q.askIH.recurse q.toDecoder (a.wk w) j (b.pull w) (f.pull w) (c.pull w) u
    exact (timesForm x t₀).level (Nat.max_self _)

theorem ihForm (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) (b : TermAt E f (shapeAt r I O T v S z)) :
    Form E (deliver (require r l I O T v P) S z f) (r.ih l) :=
  p.askIH.call p.toDecoder s t b (p.induction.result p.toDecoder s)

theorem goals : Task E r I O T v (require r l I O T v P) (r.ih l) :=
  ⟨fun w s t b => (p.pull w).ihForm s t b⟩

end Motive

end Script

end IIR

end

section
/-! 从原折叠的判断等式得到 IH 的三条归约，后一支同时依赖位置族和所有已解码输出。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem timesEq (h : Form E a i) (b₀ : Form E b j) (e : Same E b f j) :
    Same E (fun x => (times i j (a x) (b x)).ty) (fun x => (times i j (a x) (f x)).ty)
      (max i j) :=
  sumRight h (constant h b₀) (lamEq h (univ _ j) (e.pull h.drop))

variable {l : Nat}
def IHAt (r : Levels) (l : Nat) (I O T v P S z f : Obj X) : Obj X :=
  deliver (require r l I O T v P) S z f

def furtherIH (r : Levels) (l : Nat) (I O T v P a u S z f : Obj X) :=
  let k := children r I O T v a u S z f
  let y := remains r I O T v a u S z f
  IHAt r l I O T v P (act S (decoded r v u k)) z y

namespace Motive
variable (p : Motive E r I O T v P l) (q : TermAt E z I)
include p q

theorem ihEnd (s : TermAt E y I) (o : TermAt E w (ix r O y))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (w x)) z)) :
    Same E (IHAt r l I O T v P (fun x => (spec r I O x).stop (y x) (w x)) z f)
      (fun _ => unit (r.ih l)) (r.ih l) :=
  p.induction.atStop p.toDecoder q s o t

theorem ihArg (h : Form E a r.i) (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)) :
    Same E (IHAt r l I O T v P (fun x => (spec r I O x).arg (a x) (S x)) z f)
      (IHAt r l I O T v P (act S (firstOf r I O T v a S z f)) z (restOf r I O T v a S z f))
      (r.ih l) := by
  let c := p.argParts h q s t
  exact (p.induction.atArg p.toDecoder q h s t).thenEq
    (p.induction.after p.toDecoder q h s c.1 c.2)

theorem ihRec (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
    (s : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x))
    (t : TermAt E f (shapeAt r I O T v
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)) :
    let k := children r I O T v a u S z f
    let H := premises r I O P a u k
    let R := furtherIH r l I O T v P a u S z f
    Same E (IHAt r l I O T v P
      (fun x => (spec r I O x).recField (a x) (u x) (S x)) z f)
      (fun x => (times (r.ih l) (r.ih l) (H x) (R x)).ty) (r.ih l) := by
  let c := p.recParts h q m s t
  let g := p.values h m c.1
  let b := p.results h m
  let w := p.induction.after p.toDecoder q b s g c.2
  let d := p.ihForm (use b p.sig s g) q c.2
  let l₀ := timesEq (p.eachBranch h m c.1) d w.rev
  exact (p.induction.atRec p.toDecoder q h m s t).thenEq (Same.level l₀.rev (Nat.max_self _))

end Motive

end Script

end IIR

end

section
/-! 在合格载荷上，按原语法把一条依赖截面作用在所有递归位置，得到原 IH 的元素。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def implement (r : Levels) (l : Nat) (I O T v P g : Obj X) : Commands X :=
  ⟨fun _ _ _ _ _ => star (r.ih l),
   fun x => reply r (I x) (O x) (T x) (v x),
   fun x A u S h z t =>
    let p := spec r I O x
    let b := p.recPair (T x) (v x) A u S z
    let f := b.fst t
    let R := p.hypotheses l (T x) (v x) (S ⬝ p.values (v x) u f) (P x) z (b.snd t)
    let pair := times (r.ih l) (r.ih l) (p.branchIH (P x) A u f) R
    pair.pair (p.values (g x) u f) (follow r (I x) (O x) (T x) (v x) A u S h z t)⟩

def mappedIH (r : Levels) (l : Nat) (I O T v P g S : Obj X) : Obj X :=
  fun x => (spec r I O x).mapIH l (T x) (v x) (S x) (P x) (g x)

namespace Motive
variable {l : Nat} (p : Motive E r I O T v P l) (b₀ : TermAt E g (sections r I O T P))
include p b₀

theorem mapping : Works E r I O T v (require r l I O T v P) (r.ih l)
    (implement r l I O T v P g) := by
  refine ⟨p.goals, ?_, ?_, ?_⟩
  · intro Y F m y o e a b
    let d := p.pull e
    apply d.goals.abstract d.toDecoder (d.stop a b)
    intro Z G n z t w j u
    exact (sole G (r.ih l)).conv ((d.pull w).ihEnd j (a.pull w) (b.pull w) u).rev
  · intro Y F m A S k e a b c
    let d := p.pull e
    apply d.goals.abstract d.toDecoder (d.arg a b)
    intro Z G n z t w j u
    let q := d.pull w
    let y := q.goals.transfer q.toDecoder (a.wk w) j (b.pull w) (c.pull w) u
    exact y.conv (q.ihArg j (a.wk w) (b.pull w) u).rev
  · intro Y F m A v S k e a b f c
    let d := p.pull e
    apply d.goals.abstract d.toDecoder (d.recField a b f)
    intro Z G n z t w j u
    let q := d.pull w
    let y := q.recParts (a.wk w) j (b.pull w) (f.pull w) u
    let x := q.eachBranch (a.wk w) (b.pull w) y.1
    let i := q.applyBranches (b₀.pull (e.comp w)) (a.wk w) (b.pull w) y.1
    let os := q.values (a.wk w) (b.pull w) y.1
    let z₀ := use (q.results (a.wk w) (b.pull w)) q.sig (f.pull w) os
    let s := q.ihForm z₀ j y.2
    let s₀ := q.goals.recurse q.toDecoder (a.wk w) j (b.pull w) (f.pull w) (c.pull w) u
    exact (pairOf x s i s₀).conv (q.ihRec j (a.wk w) (b.pull w) (f.pull w) u).rev

theorem map (s : TermAt E S (sigTy r I O))
    (t : TermAt E z I) (b : TermAt E f (shapeAt r I O T v S z)) :
    TermAt E (serve r (mappedIH r l I O T v P g S) z f)
      (IHAt r l I O T v P S z f) :=
  p.goals.call p.toDecoder s t b ((p.mapping b₀).result p.toDecoder s)

end Motive

end Script

end IIR

end

section
/-! 依赖消去方法对原始载荷及相应 IH 的元素取值，目标是引入项上的动机。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Induction (E : Base X) (r : Levels) (I O S P : Obj X) (l : Nat) : Prop
    extends Motive E r I O (atFamily r I O S) (atOutput r I O S) P l where
  signature : TermAt E S (sigTy r I O)

def required (r : Levels) (l : Nat) (I O S P z f : Obj X) :=
  IHAt r l I O (atFamily r I O S) (atOutput r I O S) P S z f

def conclude (r : Levels) (I O S P z f : Obj X) := serve r P z (familyNode r I O S z f)

def support (r : Levels) (l : Nat) (I O S P z f : Obj X) : Obj X :=
  fun x => required r l I O S P z f x ⟶ conclude r I O S P z f x

def inductiveCase (r : Levels) (l : Nat) (I O S P z : Obj X) : Obj X :=
  prod (incoming r I O S z) (support r l (I ∘ Prod.fst) (O ∘ Prod.fst)
    (S ∘ Prod.fst) (P ∘ Prod.fst) (z ∘ Prod.fst) Prod.snd)
def provesStep (r : Levels) (l : Nat) (I O S P : Obj X) : Obj X :=
  fun x => (spec r I O x).algebra l (S x) (P x)
def byInduction (r : Levels) (l : Nat) (I O S P g : Obj X) : Obj X :=
  fun x => (spec r I O x).elim l (S x) (P x) (g x)

variable {l : Nat}
theorem Scheme.byMotive (p : Scheme E r I O) (s : TermAt E S (sigTy r I O))
    (t : TermAt E P (property r l I O (atFamily r I O S))) :
    Induction E r I O S P l := ⟨⟨p.decoder s,t⟩,s⟩

namespace Induction
variable (p : Induction E r I O S P l)
include p

theorem pull {m : Y → X} (u : Arrow F E m) :
    Induction F r (I ∘ m) (O ∘ m) (S ∘ m) (P ∘ m) l :=
  ⟨p.toMotive.pull u,p.signature.pull u⟩

theorem methodType (t : TermAt E z I) (b : TermAt E f (incoming r I O S z)) :
    Form E (support r l I O S P z f) (r.ih l) := by
  let h := p.ihForm p.signature t b
  let w := p.test t (p.intro p.signature t b)
  exact (funSpace h w).level (Nat.max_eq_left (Nat.le_max_right ..))

theorem caseType (t : TermAt E z I) :
    Form E (inductiveCase r l I O S P z) (max r.data (r.ih l)) := by
  let h := p.input p.signature t
  exact makePi h ((p.pull h.drop).methodType (t.pull h.drop) h.var)

theorem algebraType : Form E (provesStep r l I O S P) (max r.data (r.ih l)) :=
  (p.binder.form ((p.pull p.ty.drop).caseType p.ty.var)).level (cutoff ..)

theorem step (k : TermAt E g (provesStep r l I O S P))
    (t : TermAt E z I) (b : TermAt E f (incoming r I O S z))
    (ih : TermAt E d (required r l I O S P z f)) :
    TermAt E (act (serve r g z f) d) (conclude r I O S P z f) := by
  let h := p.input p.signature t
  let m := p.binder.apply ((p.pull p.ty.drop).caseType p.ty.var) k t
  let n := applyTerm h ((p.pull h.drop).methodType (t.pull h.drop) h.var) m b
  exact use (p.ihForm p.signature t b) (p.test t (p.intro p.signature t b)) n ih

end Induction

end Script

end IIR

end

section
/-! 依赖消去常项的原声明可形成，代入任意动机及方法后得到指定截面。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def elimPlan (l : Nat) (p : Params) :=
  slot p.sig fun S => slot (p.predType l (p.family S)) fun P =>
    slot (p.algebra l S P) fun _ => endAt (p.sectionType (p.family S) P)

theorem planElim (p : Scheme E r I O) (l : Nat) :
    Valid E (fun x => elimPlan l (spec r I O x)) := by
  let q := p.pull p.sig.drop
  let b := (q.decoder p.sig.var).propertyForm l
  let m := (q.pull b.drop).byMotive (p.sig.var.pull b.drop) b.var
  exact next p.sig (next b (next m.algebraType (final (m.sectionSpace.wk m.algebraType.drop))))

set_option maxHeartbeats 3700000 in
theorem elimHead (E : Base X) (r : Levels) (l : Nat) :
    Head E (.elim r l) (fun _ => parameters r (elimPlan l)) := by
  apply checkedHead
  · apply beginHead
    intro Y F I O p
    exact planElim p l
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 350000}) [Symbol.schema,params,Params.elimType,
        Params.sig,Params.predType,Params.sectionType,Params.algebra,
        Params.input,Params.intro,Params.hypotheses,Params.IH,Params.normalPair,Params.recPair,
        Params.branchIH,Params.shapeType,SumTy.fst,SumTy.snd,Params.E,Params.fold,Params.lamIx,Params.lamMap,Params.atIndex,Params.bindIx,
        Params.lastTy,Params.field,Params.values,Params.tag,Params.out,Params.family,
        Write.lift,times,ident,SumTy.ty,Write.unit,Write.app,Write.C,pi,arrow,lam,bound,U,Nat.add_assoc]

variable {l : Nat}
theorem Induction.eliminate (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P)) :
    TermAt E (byInduction r l I O S P g) (sections r I O (atFamily r I O S) P) :=
  (((p.tag (elimHead E r l)).app p.signature).app p.pred).finish k

end Script

end IIR

end

section
/-! 对未归约的签名构造消去计算式的整个上下文及两端的原推导。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def elimAt (l : Nat) (p : Params) (S P h z : Term) :=
  each (p.input S z) fun x =>
    let t := p.intro S z x
    let g := p.elim l S P h
    let m := p.mapIH l (p.family S) (p.out S) S P g
    claim (p.atIndex P z ⬝ t) (p.atIndex g z ⬝ t)
      (p.atIndex h z ⬝ x ⬝ (p.atIndex m z ⬝ x))
def reductionPlan (r : Levels) (l : Nat) (p : Params) :=
  each p.sig fun S => each (p.predType l (p.family S)) fun P =>
    each (p.algebra l S P) fun h => admitted r p.I (star 0) (elimAt l p S P h)

variable {l : Nat}
theorem elimEnds (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P)) (t : TermAt E z I) :
    Checks E (fun x => elimAt l (spec r I O x) (S x) (P x) (g x) (z x)) := by
  let b := p.input p.signature t
  let q := p.pull b.drop
  let w := (p.eliminate k).pull b.drop
  let i₀ := t.pull b.drop
  let c := q.intro q.signature i₀ b.var
  let d := q.map w q.signature i₀ b.var
  exact more b (ends (q.test i₀ c) (q.get w i₀ c) (q.step (k.pull b.drop) i₀ b.var d))

theorem elimCheck (p : Scheme E r I O) (l : Nat) :
    Checks E (fun x => reductionPlan r l (spec r I O x)) := by
  let q := p.pull p.sig.drop
  let b := (q.decoder p.sig.var).propertyForm l
  let m := (q.pull b.drop).byMotive (p.sig.var.pull b.drop) b.var
  let h := m.algebraType
  let a := m.pull h.drop
  let u := a.ty.drop
  exact more p.sig (more b (more h (a.binder.more (D := fun t =>
    elimAt l (spec r I O t.1.1.1.1) t.1.1.1.2 t.1.1.2 t.1.2 t.2)
    (elimEnds (a.pull u) (h.var.pull u) a.ty.var))))

end Script

end IIR

end

section
/-! 消去的判断计算允许中性签名，不对签名作额外分解。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

set_option maxHeartbeats 6500000 in
theorem eliminationLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.elim r l) (parameterLaw r (reductionPlan r l)) := by
  apply originalEq
  · apply beginLaw
    intro Y F I O p
    exact elimCheck p l
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 620000}) [Rule.law,elimEq,over,Params.ixLaw,
        leftSide,rightSide,typeSide,Params.mapIH,Params.elim,SumTy.pair,star,
        Params.sig,Params.predType,Params.algebra,
        Params.input,Params.intro,Params.hypotheses,Params.IH,Params.normalPair,Params.recPair,
        Params.branchIH,Params.shapeType,SumTy.fst,SumTy.snd,Params.E,Params.fold,Params.lamIx,Params.lamMap,Params.atIndex,Params.bindIx,
        Params.lastTy,Params.field,Params.values,Params.tag,Params.out,Params.family,
        Write.lift,times,ident,SumTy.ty,Write.unit,Write.app,Write.C,pi,arrow,lam,bound,U,Nat.add_assoc]

variable {l : Nat}

def returned (r : Levels) (l : Nat) (I O S P g z f : Obj X) :=
  let h := byInduction r l I O S P g
  serve r (mappedIH r l I O (atFamily r I O S) (atOutput r I O S) P h S) z f

theorem Induction.compute (p : Induction E r I O S P l)
    (k : TermAt E g (provesStep r l I O S P)) (t : TermAt E z I)
    (s : TermAt E f (incoming r I O S z)) :
    EqAt E (serve r (byInduction r l I O S P g) z (familyNode r I O S z f))
      (act (serve r g z f) (returned r l I O S P g z f))
      (conclude r I O S P z f) := by
  have b := (((p.begin (eliminationLaw E r l)).arg p.signature).arg p.pred).arg k
  rcases r with ⟨_|m,i,j⟩
  · exact (b.arg s).eq
  · exact ((b.arg t).arg s).eq

end Script

end IIR

end

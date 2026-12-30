import IIR.Terms.Part02

set_option autoImplicit false

section
/-! 两个任意层接口都有一等签名，末端指标允许读完字段后才选取。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def sigTy (r : Levels) (I O : Obj X) : Obj X := fun x => (spec r I O x).sig

def sigPlan (r : Levels) := parameters r fun _ => endAt (U r.sig)

theorem sigHead (E : Base X) (r : Levels) :
    Head E (.sig r) (fun _ => sigPlan r) := by
  apply fromConst
  · apply beginHead E r (fun _ => endAt (U r.sig))
    intro Y F I O _
    exact final (univ F _)
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Write.run,parameters,sigPlan,slot,endAt,
        top,rest,arity,Tele.write,pi,arrow,bound,U]

theorem Scheme.sig (p : Scheme E r I O) : Form E (sigTy r I O) r.sig :=
  (p.tag (t := fun _ => endAt (U r.sig)) (sigHead E r)).typing

def endTail (p : Params) (z : Term) := slot (p.output z) fun _ => endAt p.sig
def endPlan (r : Levels) (p : Params) := accepted r p.I (star 0) (endTail p)

theorem endHead (E : Base X) (r : Levels) :
    Head E (.stop r) (fun _ => parameters r (endPlan r)) := by
  apply fromConst
  · apply beginHead
    intro Y F I O h
    let q := h.pull h.ty.drop
    let d := q.output h.ty.var
    exact h.binder.next (D := fun x => endTail (spec r I O x.1) x.2)
      (next d (final (q.sig.wk d.drop)))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.stopType,Params.bindIx,Params.output,
        Params.atIndex,Params.sig,Params.tag,Write.run,parameters,accepted,endPlan,endTail,
        slot,endAt,top,rest,arity,Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.stop (p : Scheme E r I O) (g : TermAt E z I)
    (t : TermAt E v (ix r O z)) :
    TermAt E (fun x => (spec r I O x).stop (z x) (v x)) (sigTy r I O) := by
  have w := p.binder.take (fun x => endTail (spec r I O x)) (p.tag (endHead E r)) g
    (fun e _ => by unfold endTail Params.output Params.atIndex; simp only [spec,e])
  exact w.finish t

end Script

end IIR

end

section
/-! 普通字段直接接到一等签名。递归字段读取整族输出，输出层独立。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def argPlan (p : Params) :=
  slot (U p.r.i) fun A => slot (A ⟶ p.sig) fun _ => endAt p.sig

theorem argHead (E : Base X) (r : Levels) :
    Head E (.arg r) (fun _ => parameters r argPlan) := by
  apply fromConst
  · apply beginHead
    intro Y F I O h
    let a := univ F r.i
    let d := funSpace a.var (h.sig.wk a.drop)
    exact next a (next d (final (h.sig.wk (a.drop.comp d.drop))))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.argType,Params.atIndex,Params.sig,
        Params.tag,Write.run,parameters,argPlan,slot,endAt,top,rest,arity,
        Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.arg (p : Scheme E r I O) (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ (spec r I O x).sig)) :
    TermAt E (fun x => (spec r I O x).arg (a x) (S x)) (sigTy r I O) :=
  ((p.tag (argHead E r)).app h).finish t

def branchOut (r : Levels) (I O a u : Obj X) : Obj X :=
  fun x => (spec r I O x).results (a x) (u x)

theorem Scheme.results (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x)) :
    Form E (branchOut r I O a u) (max r.i r.j) := by
  let q := p.pull h.drop
  exact makePi h (q.output (use (h.wk h.drop) q.ty (m.pull h.drop) h.var))

def recTail (p : Params) (A idx : Term) :=
  slot (p.results A idx ⟶ p.sig) fun _ => endAt p.sig

def recPlan (r : Levels) (p : Params) :=
  slot (U r.i) fun A => accepted r (A ⟶ p.I) (lam fun _ => star 0) (recTail p A)

theorem checkRec (p : Scheme E r I O) (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x)) :
    Valid E (fun x => recTail (spec r I O x) (a x) (u x)) := by
  let d := funSpace (p.results h m) p.sig
  exact next d (final (p.sig.wk d.drop))

end Script

end IIR

end

section
/-! 允许递归位的指标随分枝变化，后续签名由实际输出函数选取。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem recHead (E : Base X) (r : Levels) :
    Head E (.recField r) (fun _ => parameters r (recPlan r)) := by
  apply fromConst
  · apply beginHead
    intro Y F I O h
    let t := univ F r.i
    let p := h.pull t.drop
    let a : Form t.bind Prod.snd r.i := t.var
    let v := p.mapper a
    refine next t (v.next (D := fun u => recTail (spec r I O u.1.1) u.1.2 u.2) ?_)
    exact checkRec (p.pull v.domain.drop) (a.wk v.domain.drop) v.domain.var
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.recType,Params.bindMap,Params.output,
        Params.results,Params.atIndex,Params.sig,Params.tag,Write.run,parameters,
        accepted,recPlan,recTail,slot,endAt,top,rest,arity,
        Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.recField (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    TermAt E (fun x => (spec r I O x).recField (a x) (u x) (S x)) (sigTy r I O) := by
  have w := (p.mapper h).take (fun x => recTail (spec r I O x) (a x))
    ((p.tag (recHead E r)).app h) m (fun e _ => by
      unfold recTail Params.results Params.output Params.atIndex
      simp only [spec,e])
  exact w.finish t

end Script

end IIR

end

section
/-! 签名折叠中的归纳假设是整批续签名的依赖积。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def overSig (r : Levels) (I O : Obj X) (l : Nat) : Obj X :=
  fun x => sigTy r I O x ⟶ U l

def through (a P S : Obj X) : Obj X :=
  fun x => pi (a x) fun z => P x ⬝ (S x ⬝ z)

variable {l : Nat}

theorem Scheme.readSig (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (t : TermAt E S (sigTy r I O)) : Form E (act P S) l :=
  mapType p.sig m t

theorem Scheme.allSig (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    Form E (through a P S) (max i l) := by
  let q := p.pull h.drop
  exact makePi h (q.readSig (m.pull h.drop)
    (use (h.wk h.drop) q.sig (t.pull h.drop) h.var))

def stopLevel (r : Levels) (l : Nat) := capped r (ixLevel r) (max r.j l)
def stopStep (r : Levels) (I O P z : Obj X) : Obj X :=
  fun x => pi (ix r O z x) fun t => P x ⬝ (spec r I O x).stop (z x) t

theorem Scheme.stopStepType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (s : TermAt E z I) : Form E (stopStep r I O P z) (max r.j l) := by
  let a := p.output s
  let q := p.pull a.drop
  exact makePi a (q.readSig (m.pull a.drop) (q.stop (s.pull a.drop) a.var))

theorem Scheme.stopCase (p : Scheme E r I O) (m : TermAt E P (overSig r I O l)) :
    Form E (fun x => (spec r I O x).stopCase (P x)) (stopLevel r l) :=
  p.binder.form ((p.pull p.ty.drop).stopStepType (m.pull p.ty.drop) p.ty.var)

def argLevel (r : Levels) (l : Nat) := max (r.i+1) (max (max r.i r.sig) (max (max r.i l) l))
def argStep (p : Params) (P A S : Term) :=
  (pi A fun x => P ⬝ (S ⬝ x)) ⟶ P ⬝ p.arg A S

theorem Scheme.argCase (p : Scheme E r I O) (m : TermAt E P (overSig r I O l)) :
    Form E (fun x => (spec r I O x).argCase (P x)) (argLevel r l) := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let u := funSpace a (p.sig.wk h.drop)
  let r₀ := h.drop.comp u.drop
  let q := p.pull r₀
  let v := m.pull r₀
  exact makePi h (makePi u (funSpace (q.allSig v (a.wk u.drop) u.var)
    (q.readSig v (q.arg (a.wk u.drop) u.var))))

end Script

end IIR

end

section
/-! 折叠的递归子句可对所有结果取值。动机层与各字段的层保持独立。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}

def endLevel (r : Levels) (l : Nat) := max (max (max r.i r.j) r.sig) (max (max (max r.i r.j) l) l)
def recLevel (r : Levels) (l : Nat) := max (r.i+1) (capped r (max r.i (ixLevel r)) (endLevel r l))

def recStep (p : Params) (P A idx : Term) :=
  pi (p.results A idx ⟶ p.sig) fun S =>
    (pi (p.results A idx) fun a => P ⬝ (S ⬝ a)) ⟶ P ⬝ p.recField A idx S

theorem Scheme.recStepType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) (s : TermAt E u (fun x => a x ⟶ I x)) :
    Form E (fun x => recStep (spec r I O x) (P x) (a x) (u x)) (endLevel r l) := by
  let d := p.results h s
  let t := funSpace d p.sig
  let q := p.pull t.drop
  let v := m.pull t.drop
  exact makePi t (funSpace (q.allSig v (d.wk t.drop) t.var)
    (q.readSig v (q.recField (h.wk t.drop) (s.pull t.drop) t.var)))

theorem Scheme.recCase (p : Scheme E r I O) (m : TermAt E P (overSig r I O l)) :
    Form E (fun x => (spec r I O x).recCase (P x)) (recLevel r l) := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let v := (p.pull h.drop).mapper a
  let b := v.domain
  let w := h.drop.comp b.drop
  exact makePi h (v.form ((p.pull w).recStepType (m.pull w) (a.wk b.drop) b.var))

def sectionFn (a P : Obj X) : Obj X :=
  fun x => pi (a x) fun z => P x ⬝ z

theorem sectionForm (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U l)) :
    Form E (sectionFn a P) (max i l) :=
  makePi h (mapType (h.wk h.drop) (p.pull h.drop) h.var)

theorem atSection (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U l))
    (s : TermAt E S (sectionFn a P)) (m : TermAt E f a) :
    TermAt E (act S f) (act P f) :=
  applyTerm h (mapType (h.wk h.drop) (p.pull h.drop) h.var) s m

end Script

end IIR

end

section
/-! 签名的依赖折叠本身的完整对象类型，可任意部分应用。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def foldPlan (l : Nat) (p : Params) :=
  slot (p.sig ⟶ U l) fun P => slot (p.stopCase P) fun _ => slot (p.argCase P) fun _ =>
  slot (p.recCase P) fun _ => slot p.sig fun S => endAt (P ⬝ S)

theorem planFold (p : Scheme E r I O) (l : Nat) :
    Valid E (fun x => foldPlan l (spec r I O x)) := by
  let h := funSpace p.sig (univ _ l)
  let q := p.pull h.drop
  let d := q.stopCase h.var
  let a := (q.argCase h.var).wk d.drop
  let t := (q.recCase h.var).wk (d.drop.comp a.drop)
  let s := (d.drop.comp a.drop).comp t.drop
  let e := q.sig.wk s
  let v := s.comp e.drop
  exact next h (next d (next a (next t (next e (final
    ((q.pull v).readSig (h.var.pull v) e.var))))))

set_option maxHeartbeats 1500000 in
theorem foldHead (E : Base X) (r : Levels) (l : Nat) :
    Head E (.fold r l) (fun _ => parameters r (foldPlan l)) := by
  apply fromConst
  · exact beginHead E r (foldPlan l) fun p => planFold p l
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.foldType,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,
        Write.run,parameters,foldPlan,slot,endAt,top,rest,arity,Tele.write,
        pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

structure Algebra (E : Base X) (r : Levels) (I O P z y d : Obj X) (l : Nat) : Prop where
  pred : TermAt E P (overSig r I O l)
  done : TermAt E z (fun x => (spec r I O x).stopCase (P x))
  arg : TermAt E y (fun x => (spec r I O x).argCase (P x))
  later : TermAt E d (fun x => (spec r I O x).recCase (P x))

variable {l : Nat}

theorem Algebra.pull {m : Y → X} (h : Algebra E r I O P z y d l) (p : Arrow F E m) :
    Algebra F r (I ∘ m) (O ∘ m) (P ∘ m) (z ∘ m) (y ∘ m) (d ∘ m) l :=
  ⟨h.pred.pull p,h.done.pull p,h.arg.pull p,h.later.pull p⟩

def runFold (r : Levels) (l : Nat) (I O P z y d : Obj X) : Obj X :=
  fun x => (spec r I O x).fold l (P x) (z x) (y x) (d x)

theorem Scheme.fold (p : Scheme E r I O) (m : Algebra E r I O P z y d l) :
    TermAt E (runFold r l I O P z y d) (sectionFn (sigTy r I O) P) :=
  (((((p.tag (foldHead E r l)).app m.pred).app m.done).app m.arg).app m.later).typing

end Script

end IIR

end

section
/-! 将三条签名计算规则共有的动机及三个方法作为对象参数引入。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {n l : Nat}
def methods (p : Params) (l : Nat) (k : Term → Term → Term → Term → Cases n) :=
  each (p.sig ⟶ U l) fun P => each (p.stopCase P) fun i => each (p.argCase P) fun s =>
    each (p.recCase P) fun d => k P i s d

def underFold (r : Levels) (l : Nat) (k : Params → Term → Term → Term → Term → Cases n) :=
  parameterLaw r fun p => methods p l (k p)

theorem beginFold (E : Base X) (r : Levels) (l : Nat)
    (t : Params → Term → Term → Term → Term → Cases n)
    (valid : ∀ {Y : Type} {F : Base Y} {I O P z y d}, Scheme F r I O →
      Algebra F r I O P z y d l →
      Checks F (fun x => t (spec r I O x) (P x) (z x) (y x) (d x))) :
    Checks E (fun _ => underFold r l t) := by
  apply beginLaw
  intro Y F I O p
  let h := funSpace p.sig (univ _ l)
  let q := p.pull h.drop
  let a := q.stopCase h.var
  let b := (q.argCase h.var).wk a.drop
  let c := (q.recCase h.var).wk (a.drop.comp b.drop)
  let v := b.drop.comp c.drop
  let u := a.drop.comp v
  refine more h (more a (more b (more c ?_)))
  exact valid (q.pull u) ⟨h.var.pull u,a.var.pull v,b.var.pull c.drop,c.var⟩

theorem Algebra.start (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    {s : Rule} {t : Params → Term → Term → Term → Term → Cases n}
    (c : Equation E s (underFold r l t)) :
    LawAt E (fun x => t (spec r I O x) (P x) (z x) (y x) (d x)) :=
  ((((p.begin c).arg m.pred).arg m.done).arg m.arg).arg m.later

def FixedLaw (t : Law) := ∀ d, t.lhs 0 = t.lhs d ∧ t.rhs 0 = t.rhs d ∧ t.ty 0 = t.ty d

theorem originalEq {v : Cases n} (r : Rule) (u : Checks E (fun _ => v))
    (a : r.law = state v) (c : FixedLaw r.law) : Equation E r v := by
  apply constLaw r u
  rw [← a]
  exact c

end Script

end IIR

end

section
/-! 普通字段子句及真正的递归函数实参。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}
def argLawPlan (l : Nat) (p : Params) (P i s d : Term) :=
  each (U p.r.i) fun A => each (A ⟶ p.sig) fun S =>
    let t := p.arg A S
    let u := p.fold l P i s d
    claim (P ⬝ t) (u ⬝ t) (s ⬝ A ⬝ S ⬝ lam fun a => u ⬝ (S ⬝ a))

def continued (u S : Obj X) : Obj X :=
  fun x => lam fun v => u x ⬝ (S x ⬝ v)

theorem mapped (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    TermAt E (continued (runFold r l I O P z y d) S) (through a P S) := by
  let w := p.pull h.drop
  let v := use (h.wk h.drop) w.sig (t.pull h.drop) h.var
  let b := m.pull h.drop
  exact lambda h (w.readSig b.pred v) (atSection w.sig b.pred (w.fold b) v)

theorem argAt (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    Form E (fun x => argStep (spec r I O x) (P x) (a x) (S x)) (max (max r.i l) l) :=
  funSpace (p.allSig m h t) (p.readSig m (p.arg h t))

theorem argAtType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) :
    Form E (fun x => pi (a x ⟶ sigTy r I O x) fun S =>
      argStep (spec r I O x) (P x) (a x) S) (max (max r.i r.sig) (max (max r.i l) l)) := by
  let s := funSpace h p.sig
  exact makePi s (argAt (p.pull s.drop) (m.pull s.drop) (h.wk s.drop) s.var)

theorem argResult (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    TermAt E (act (act (act y a) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).arg (a x) (S x))) := by
  let b := univ E r.i
  let v := applyTerm b (argAtType (p.pull b.drop) (m.pred.pull b.drop) b.var) m.arg h
  let s := funSpace h p.sig
  let w := applyTerm s (argAt (p.pull s.drop) (m.pred.pull s.drop) (h.wk s.drop) s.var) v t
  exact use (p.allSig m.pred h t) (p.readSig m.pred (p.arg h t)) w (mapped p m h t)

end Script

end IIR

end

section
/-! 递归子句读取所有结果而非仅来自树的结果。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}

def deltaCase (p : Params) (P A u S : Term) :=
  (pi (p.results A u) fun v => P ⬝ (S ⬝ v)) ⟶ P ⬝ p.recField A u S

theorem deltaType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    Form E (fun x => deltaCase (spec r I O x) (P x) (a x) (u x) (S x))
      (max (max (max r.i r.j) l) l) :=
  funSpace (p.allSig m (p.results h g) t) (p.readSig m (p.recField h g t))

theorem afterDelta (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) :
    Form E (fun x => (spec r I O x).bindMap (a x) fun idx =>
      recStep (spec r I O x) (P x) (a x) idx)
      (capped r (max r.i (ixLevel r)) (endLevel r l)) := by
  let e := p.mapper h
  let s := e.domain.drop
  exact e.form ((p.pull s).recStepType (m.pull s) (h.wk s) e.domain.var)

theorem deltaResult (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    TermAt E (act (act (ix r (act d a) u) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).recField (a x) (u x) (S x))) := by
  let b := univ E r.i
  let z := applyTerm b (afterDelta (p.pull b.drop) (m.pred.pull b.drop) b.var) m.later h
  let e := p.mapper h
  let s := e.domain.drop
  let v := e.apply ((p.pull s).recStepType (m.pred.pull s) (h.wk s) e.domain.var) z g
  let w := funSpace (p.results h g) p.sig
  let q := w.drop
  let k := applyTerm w (deltaType (p.pull q) (m.pred.pull q) (h.wk q) (g.pull q) w.var) v t
  exact use (p.allSig m.pred (p.results h g) t) (p.readSig m.pred (p.recField h g t))
    k (mapped p m (p.results h g) t)

end Script

end IIR

end

section
/-! 先投影闭方程，可避免每个绑定子都重复遍历其余两支。 -/
set_option autoImplicit false
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem leftSide (a : Term) (k : Term → Law) :
    (Write.bind a k).lhs = lam fun x => (k x).lhs := rfl

theorem rightSide (a : Term) (k : Term → Law) :
    (Write.bind a k).rhs = lam fun x => (k x).rhs := rfl

theorem typeSide (a : Term) (k : Term → Law) :
    (Write.bind a k).ty = pi a fun x => (k x).ty := rfl

end Script

end IIR

/-! 签名终结子句。依赖目标下的两个成员都在主张该等式前取得判型。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}

def stopLawAt (l : Nat) (p : Params) (P i s d z : Term) :=
  each (p.output z) fun o =>
    let t := p.stop z o
    claim (P ⬝ t) (p.fold l P i s d ⬝ t) (p.atIndex i z ⬝ o)

def stopLawPlan (r : Levels) (l : Nat) (p : Params) (P i s d : Term) :=
  admitted r p.I (star 0) (stopLawAt l p P i s d)

theorem checkStop (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (s : TermAt E u I) :
    Checks E (fun x => stopLawAt l (spec r I O x) (P x) (z x) (y x) (d x) (u x)) := by
  let a := p.output s
  let q := p.pull a.drop
  let h := m.pull a.drop
  let t := s.pull a.drop
  let w := q.stop t a.var
  let b := p.binder.apply ((p.pull p.ty.drop).stopStepType (m.pred.pull p.ty.drop)
    p.ty.var) m.done s
  let c := q.readSig h.pred (q.stop t a.var)
  exact more a (ends c (atSection q.sig h.pred (q.fold h) w)
    (applyTerm (a.wk a.drop) ((q.pull (a.wk a.drop).drop).readSig
      (h.pred.pull (a.wk a.drop).drop)
      ((q.pull (a.wk a.drop).drop).stop (t.pull (a.wk a.drop).drop) (a.wk a.drop).var))
      (b.pull a.drop) a.var))

set_option maxHeartbeats 1200000 in
theorem stopLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.stop r l) (underFold r l (stopLawPlan r l)) := by
  apply originalEq
  · apply beginFold
    intro Y F I O P z y d p m
    exact p.binder.more (D := fun q => stopLawAt l (spec r I O q.1) (P q.1) (z q.1)
      (y q.1) (d q.1) q.2)
      (checkStop (p.pull p.ty.drop) (m.pull p.ty.drop) p.ty.var)
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 100000}) [stopEq,Params.ixLaw,Rule.law,signatureLaw,over,leftSide,rightSide,typeSide,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,Params.fold,pi,arrow,lam,bound,U,Write.C,Write.app,Nat.add_assoc]

end Script

end IIR

end

section
/-! 任意层签名上的普通字段判断式及其开放实例。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}
set_option maxHeartbeats 1600000 in
theorem argLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.arg r l) (underFold r l (argLawPlan l)) := by
  apply originalEq
  · apply beginFold
    intro Y F I O P z y d p m
    let b := univ F r.i
    let a : Form b.bind Prod.snd r.i := b.var
    let t := funSpace a (p.sig.wk b.drop)
    let u := b.drop.comp t.drop
    let q := p.pull u
    let v := m.pull u
    let e := q.arg (a.wk t.drop) t.var
    exact more b (more t (ends (q.readSig v.pred e)
      (atSection q.sig v.pred (q.fold v) e) (argResult q v (a.wk t.drop) t.var)))
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 100000}) [argEq,Rule.law,signatureLaw,over,leftSide,rightSide,typeSide,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,Params.fold,pi,arrow,lam,bound,U,Write.C,Write.app,Nat.add_assoc]

theorem Algebra.argBeta (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    EqAt E (act (runFold r l I O P z y d) (fun x => (spec r I O x).arg (a x) (S x)))
      (act (act (act y a) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).arg (a x) (S x))) :=
  (((m.start p (argLaw E r l)).arg h).arg t).eq

theorem Algebra.endBeta (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    (g : TermAt E a I) (t : TermAt E b (ix r O a)) :
    EqAt E (act (runFold r l I O P z y d) (fun x => (spec r I O x).stop (a x) (b x)))
      (act (ix r z a) b) (act P (fun x => (spec r I O x).stop (a x) (b x))) := by
  rcases r with ⟨_|k,i,j⟩
  · exact ((m.start p (stopLaw E _ l)).arg t).eq
  · exact (((m.start p (stopLaw E _ l)).arg g).arg t).eq

end Script

end IIR

end

section
/-! 任意指标输入函数下的递归字段 β。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}
def deltaAt (l : Nat) (p : Params) (P i s d A u : Term) :=
  each (p.results A u ⟶ p.sig) fun S =>
    let t := p.recField A u S
    let f := p.fold l P i s d
    claim (P ⬝ t) (f ⬝ t) (p.atIndex (d ⬝ A) u ⬝ S ⬝ lam fun v => f ⬝ (S ⬝ v))

def deltaPlan (r : Levels) (l : Nat) (p : Params) (P i s d : Term) :=
  each (U r.i) fun A => admitted r (A ⟶ p.I) (lam fun _ => star 0) (deltaAt l p P i s d A)

theorem deltaEnds (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x)) :
    Checks E (fun x => deltaAt l (spec r I O x) (P x) (z x) (y x) (d x) (a x) (u x)) := by
  let k := funSpace (p.results h g) p.sig
  let q := p.pull k.drop
  let v := m.pull k.drop
  let e := q.recField (h.wk k.drop) (g.pull k.drop) k.var
  exact more k (ends (q.readSig v.pred e) (atSection q.sig v.pred (q.fold v) e)
    (deltaResult q v (h.wk k.drop) (g.pull k.drop) k.var))

set_option maxHeartbeats 1600000 in
theorem deltaLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.recField r l) (underFold r l (deltaPlan r l)) := by
  apply originalEq
  · apply beginFold
    intro Y F I O P z y d p m
    let b := univ F r.i
    let a : Form b.bind Prod.snd r.i := b.var
    let u := (p.pull b.drop).mapper a
    let w := b.drop.comp u.domain.drop
    exact more b (u.more (D := fun q => deltaAt l (spec r I O q.1.1) (P q.1.1)
      (z q.1.1) (y q.1.1) (d q.1.1) q.1.2 q.2)
      (deltaEnds (p.pull w) (m.pull w) (a.wk u.domain.drop) u.domain.var))
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 100000}) [recEq,Params.mapLaw,Rule.law,signatureLaw,over,leftSide,rightSide,typeSide,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,Params.fold,pi,arrow,lam,bound,U,Write.C,Write.app,Nat.add_assoc]

end Script

end IIR

end

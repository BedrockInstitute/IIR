module

public import IIR.Audit.Signatures

@[expose] public section

set_option autoImplicit false

section
namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

theorem Task.specify (h : Task E r I O T v D l) (s : TermAt E S (sigTy r I O))
    (u : TermAt E z I) (b : TermAt E g (shapeAt r I O T v S z)) :
    Form E (deliver D S z g) l := h.request (Arrow.refl E) s u b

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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
  · intro X E
    apply beginLaw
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

theorem dataTypes (r : Levels) :
    Declared (.fam r) ∧ Declared (.intro r) ∧ Declared (.out r) ∧ Computed (.out r) :=
  ⟨(familyHead point r).declare,(nodeHead point r).declare,(outHead point r).declare,
    (outputLaw point r).check⟩

end Script

end IIR.Audited

end

section
namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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

end IIR.Audited

namespace IIR.Audited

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
  · intro X E
    apply beginLaw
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

theorem elimTypes (r : Levels) (l : Nat) :
    Declared (.elim r l) ∧ Computed (.elim r l) :=
  ⟨(elimHead point r l).declare,(eliminationLaw point r l).check⟩

end Script

end IIR.Audited

end

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem allTypes (s : Symbol) : Declared s := by
  cases s with
  | sig r => exact (sigTypes r 0).1
  | stop r => exact (sigTypes r 0).2.1
  | arg r => exact (sigTypes r 0).2.2.1
  | recField r => exact (sigTypes r 0).2.2.2.1
  | fold r l => exact (sigTypes r l).2.2.2.2
  | fam r => exact (dataTypes r).1
  | intro r => exact (dataTypes r).2.1
  | out r => exact (dataTypes r).2.2.1
  | elim r l => exact (elimTypes r l).1
  | _ => exact ordinaryTypes _ trivial

theorem allLaws (e : Rule) : Computed e := by
  cases e with
  | stop r l => exact (sigLaws r l).1
  | arg r l => exact (sigLaws r l).2.1
  | recField r l => exact (sigLaws r l).2.2
  | out r => exact (dataTypes r).2.2.2
  | elim r l => exact (elimTypes r l).2
  | _ => exact ordinaryLaws _ trivial

theorem declarations (h : Checked (.ctx Γ Γ)) (s : Symbol) :
    ∃ i, Checked (.ty Γ s.type i) :=
  (allTypes s).type h

theorem equations (h : Checked (.ctx Γ Γ)) (r : Rule) :
    ∃ i, Checked (.ty Γ (run r.law.ty) i) ∧
      Checked (.has Γ (run r.law.lhs) (run r.law.ty)) ∧
      Checked (.has Γ (run r.law.rhs) (run r.law.ty)) :=
  (allLaws r).typed h

theorem substitution (h : Checked (.ctx Γ Γ)) (d : Checked (.ctx Δ Δ))
    (k : Checked (.mor Γ σ Δ)) (r : Rule) :
    ∃ i, Checked (.tm Γ ((run r.law.ty).sub σ) (run r.law.ty) (.U i)) ∧
      Checked (.tm Γ ((run r.law.lhs).sub σ) (run r.law.lhs) (run r.law.ty)) ∧
      Checked (.tm Γ ((run r.law.rhs).sub σ) (run r.law.rhs) (run r.law.ty)) :=
  (allLaws r).natural h d k

end Script

end IIR.Audited

import IIR.Tower.Part01

set_option autoImplicit false

section
/-! 在原场使用已经取得的全答域作为收集集，外发一条仅有界的回复。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Estate
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech

def response (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (P : Code (k+2)) (x : Obj X) (ρ : Fin k → Obj X) :=
  someAt c.room (candidates i M)
    (Bounded.openAt i (i+1) (localNames i M) c.room G (Tax.small P) (SetLogic.cons x ρ))

theorem out (s : Interpretation E i M a π c G) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (x₀ : TermAt E x (candidates i M))
    (w₀ : Here E c.room w)
    (h : Has E (demand i M c G (branch P) (SetLogic.cons x ρ)) w) :
    Has E (response i M c G P x ρ) w := by
  let k₀ := (Bounded.semantics s.names (Tax.small P)).scope (e.more x₀)
  refine Coexist.extract s (branch P) easy (e.more x₀) w₀ h
    (k₀.dataAt.anyRow s.positions.site) ?_
  intro Y L m v W V A C r v₀ d u
  refine (k₀.dataAt.pull r).witness (s.positions.site.pull r) v₀ u.domain.typed ?_
  rw [Bounded.shiftOpen,Bounded.consChange,Bounded.entry]
  let z := s.names.pull r
  let p := e.pull r
  let t := u.domain.typed
  refine (readColumn z ((p.more (x₀.pull r)).more t) v₀ P SetLogic.shift₂ 1 0).mpr ?_
  refine retract z P p (x₀.pull r) t v₀ (u.domain.contains (Arrow.refl L) v₀ 0)
    u.domain.transitive ?_
  have f := u.answers
  rw [Bounded.binaryChange,Bounded.consChange] at f
  exact f

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把守卫分支的全称存在与原有界收集的后件一起搬运。子域只取已登记的旧名。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Estate
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech

theorem liftResult (s : Speech.Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (x₀ : TermAt E x (candidates i M))
    (w₀ : Here E N w)
    (h : AllSolved E (i+1) j F N D (Bounded.binary (i+1) j F N D P (Bounded.image V ρ))
      (act V x) (residence i (localNames i M) F t V) w) :
    Has E (someAt N (candidates i M) (inScope i j F N D V (Tax.small P) (SetLogic.cons x ρ))) w := by
  let t₀ := (s.shape.occupants s.lit).code
  have r := enlarge s.shape.target P (e.imageAt s.shape) (s.shape.map x₀) t₀ w₀ h
  rw [← Bounded.imageCons] at r
  let b := s.path.every (testAt s (branch P) (e.more x₀)) (Nat.le_refl _)
  let c₀ := s.path.someRow (checkMoves s (Tax.small P) (e.more x₀)) (Nat.le_refl _)
  let q := s.path.imply b c₀
  refine s.shape.target.site.arrive b.after c₀.after w₀
    (q.liftAt s.path.toView w₀ ?_) (tested s (branch P) (e.more x₀) w₀ r)
  refine s.path.source.produce b.before c₀.before (s.path.maps (Arrow.refl E) w₀) ?_
  intro Y L m v g v₀ _ t₁
  change Has L (demand i M c G (branch P) (SetLogic.cons x ρ) ∘ m) v at t₁
  rw [Outer.demandMove,Bounded.consChange] at t₁
  change Has L (someAt (c.room.to m) (candidates i (M.to m))
    (Bounded.openAt i (i+1) (localNames i M) c.room G (Tax.small P) (SetLogic.cons x ρ) ∘ m)) v
  rw [Bounded.shiftOpen,Bounded.consChange]
  exact out (s.seen.pull g) P (e.pull g) (x₀.pull g) v₀ t₁

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 每个已取像的实输入都能在域中给出收集的相对存在。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Estate
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech

theorem received (s : Speech.Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (x₀ : TermAt E x (candidates i M))
    (w₀ : Here E N w)
    (h : AllSolved E (i+1) j F N D (Bounded.binary (i+1) j F N D P (Bounded.image V ρ))
      (act V x) (residence i (localNames i M) F t V) w) :
    Meant E (i+1) j F N D (Tax.store P)
      (SetLogic.cons (act V x) (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image V ρ))) w := by
  let z := (s.based e w₀).more (s.shape.map x₀) (s.shape.enter s.lit x₀ w₀)
  apply (Tax.answer z (Tax.small P)).mpr
  let u := (checkMoves s (Tax.small P) (e.more x₀)).second
  refine u.obtainSome z.s.site (Meant.valid z.s z.env _) w₀ (liftResult s P e x₀ w₀ h) ?_
  intro Y L m v y r v₀ d y₀ a
  rw [Bounded.shiftVal]
  let j₀ := z.jump r v₀ d
  let f := s.shape.pull r
  refine Meant.item j₀.s j₀.env v₀ (f.map y₀) (f.enter (s.lit.pull r) y₀ v₀) ?_
  rw [Meant,rewire,SetLogic.cons_up,Bounded.consChange,Bounded.consChange,Bounded.imageChange,SetLogic.cons_up]
  rw [moveScope,Speech.checkAt,Bounded.consChange,Bounded.imageCons] at a
  exact a

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把外层收集前件在目标域裁开，成员的成员仍在域中，从而取得实输入可用的精确一行。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Estate
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech

theorem rowAt (s : Speech.Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (x₀ : TermAt E x (candidates i M))
    (w₀ : Here E N w) :
    Meant E (i+1) j F N D (Tax.row P)
      (SetLogic.cons (act V x) (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image V ρ))) w := by
  let q := s.based e w₀
  refine Meant.intro q.s (q.env.more (s.shape.map x₀)) w₀ ?_
  intro Y L m v r v₀ _ h
  rw [Bounded.consChange,Bounded.consChange,Bounded.imageChange] at h ⊢
  let d := s.pull r
  let b := d.based (e.pull r) v₀
  let c := d.shape.map (x₀.pull r)
  let f := d.shape.enter d.lit (x₀.pull r) v₀
  let θ := SetLogic.cons (act (V ∘ m) (x ∘ m))
    (SetLogic.cons (residence i (localNames i (M.to m)) (F ∘ m) (t ∘ m) (V ∘ m))
      (Bounded.image (V ∘ m) (change ρ m)))
  let u : Relativized.Based L (i+1) j (F ∘ m) (N.to m) (D ∘ m)
      (Fin.succ 0) SetLogic.shift₂ θ v := ⟨b.s,b.env.more c,v₀,b.down,b.stored⟩
  let l := Tax.recastPrior (x₁:=0) u P f h
  exact received d P (e.pull r) (x₀.pull r) v₀
    ((readColumn u.s u.env v₀ P SetLogic.shift₂ 0 (Fin.succ 0)).mp l)

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 先从字面旧名归纳至任意相对成员，再关闭全部参数。矩阵可为任意标准有界语法。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Estate
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech

theorem openRow (s : Speech.Display E i j M a π c G F N D σ A V t) (P : Code (k+2)) :
    Parameters E i j F M N D V t (Recite.relabel (Recite.swap k) (Tax.row P)) := by
  intro Y L m v θ r v₀ e
  let a₀ := θ 0
  let b₀ := θ ∘ Fin.succ
  have z : θ = SetLogic.cons a₀ b₀ := by
    funext a
    cases a using Fin.cases <;> rfl
  rw [z,Bounded.imageCons,Meant,rewire,swapAt]
  exact rowAt (s.pull r) P (ρ:=b₀) (fun i => e i.succ) (e 0) v₀

theorem collects (s : Speech.Display E i j M a π c G F N D σ A V t) (P : Code (k+2)) (w₀ : Here E N w) :
    Meant E (i+1) j F N D (Tax.exactCode P)
      (unitEnv (residence i (localNames i M) F t V)) w := by
  refine Speech.fold s (P:=Tax.clause P) ?_ w₀
  intro Y L m v θ r v₀ e
  let d := s.pull r
  let b := d.based e v₀
  refine Meant.all b.s b.env b.here ?_
  intro Z K n l y g l₀ _ y₀ y₁
  let u := d.pull g
  have h := Speech.one u (openRow u P) (e.pull g) y₀ y₁ l₀
  rw [Meant,rewire,swapAt] at h
  rw [Meant,Bounded.consChange,Bounded.imageChange]
  exact h

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 不改变对象语法，直接在原塔读回单个实际名字和完整的有界核心。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Estate
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech

theorem truth (u : Site E j N) (w₀ : Here E N w) (z : (point u w₀).D)
    {p : Code 1} {B : SetLogic.F 1} (q : Bounded.formula p = B)
    (h : Meant E j j (family j N.pt) N (words N) p (unitEnv z.val) w) :
    Tower.At (point u w₀) (fun _ => z) B := by
  rw [← q]
  apply (Tower.matrixAt (Tower.blank Tower.flat) _ _ p).mpr
  have e : Tower.values (point u w₀) (fun _ : Fin 1 => z) = unitEnv z.val := by
    funext t
    have u : t = 0 := by omega
    subst t
    rfl
  unfold Tower.reads Tower.test
  rw [e]
  exact h

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 上一层稳定谓词先逐行编码，再经原演算的抽象与原子守卫成为下一册有类型的语法。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Intake
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate

open Place.Registry (quoted)

def atomCode (i : Nat) (M : Room X) (G : Grid X) (x : Obj X) :=
  atomic i (family i M.pt) (bright i) (act (quoted G) x)

def lead (i : Nat) (M : Room X) (G : Grid X) : Obj X :=
  abs (atomCode i (M.to Prod.fst) (G ∘ Prod.fst) Prod.snd)

theorem atomTyped (s : Site E i M) (b : Batch E M i i F G) (x₀ : TermAt E x F) :
    TermAt E (atomCode i M G x) (localNames i M) :=
  atomAt (localWords s).syntaxTy (alwaysOn s).typed
    (use b.size (famTy s.points) (Place.Registry.quoteAt s b) x₀)

theorem leadTyped (s : Site E i M) (b : Batch E M i i F G) :
    TermAt E (lead i M G) (line F (localNames i M)) :=
  funLam b.size (localWords s).namesTy
    (atomTyped (s.pull b.size.drop) (b.pull b.size.drop) b.size.var)

theorem atomCodeMove (i : Nat) (M : Room X) (G : Grid X) (x : Obj X) (m : Y → X) :
    atomCode i M G x ∘ m = atomCode i (M.to m) (G ∘ m) (x ∘ m) := by
  unfold atomCode atomic
  rw [negateMove, counterMove]
  rfl

theorem leadMove (i : Nat) (M : Room X) (G : Grid X) (m : Y → X) :
    lead i M G ∘ m = lead i (M.to m) (G ∘ m) :=
  congrArg abs (atomCodeMove i (M.to Prod.fst) (G ∘ Prod.fst) Prod.snd
    (fun q : Y × Term => (m q.1,q.2)))

theorem leadBeta (s : Site E i M) (b : Batch E M i i F G) (x₀ : TermAt E x F) :
    EqAt E (act (lead i M G) x) (atomCode i M G x) (localNames i M) := by
  have e : fill (atomCode i (M.to Prod.fst) (G ∘ Prod.fst) Prod.snd) x = atomCode i M G x :=
    atomCodeMove i (M.to Prod.fst) (G ∘ Prod.fst) Prod.snd (fun q => (q,x q))
  rw [← e]
  exact Script.beta b.size ((localWords s).namesTy.wk b.size.drop)
    (atomTyped (s.pull b.size.drop) (b.pull b.size.drop) b.size.var) x₀

end Intake
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任意投影重读抽象守卫，等价于源场已报价的稳定命题。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Intake
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate

theorem leadRead (u : View E i i M N π) (h : Batch E M i i F G)
    (x₀ : TermAt E x F) (w₀ : Here E N w) :
    Has E (meaning i M N π (act (lead i M G) x)) w ↔
      Has E (Place.reading N π (Place.right (words M) (act (Place.Registry.quoted G) x))) w := by
  let d := Guard.read u
  let e := d.guardEq (use h.size d.syntaxTy (leadTyped u.source h) x₀)
    (atomTyped u.source h x₀) (leadBeta u.source h x₀) w₀
  refine Iff.trans ⟨fun p => p.byEq e, fun p => p.byEq e.rev⟩ ?_
  exact Guard.atom (Guard.along u) (litAlong u)
    (use h.size (famTy u.source.points) (Place.Registry.quoteAt u.source h) x₀) w₀

end Intake
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 已报价的谓词族换场后带实际原语义保真证明。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Intake
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate

def across (i : Nat) (M N : Room X) (π : Place.Row X) :=
  values i (family i M.pt) N (forwards N π (words M))

theorem keptLead (u : View E i i M N π) (h : Batch E M i i F G) (x₀ : TermAt E x F) :
    Kept E M N π i i (Place.right G x)
      (Place.right (across i M N π) (act (lead i M G) x)) := by
  let t := use h.size (famTy u.source.points) (Place.Registry.quoteAt u.source h) x₀
  let l := (localWords u.source).light (Arrow.refl _) t
  let q := (Guard.read u).light (Arrow.refl _)
    (use h.size (Guard.read u).syntaxTy (leadTyped u.source h) x₀)
  refine u.revise (u.kept l) (h.part x₀) q ?_ ?_
  · intro Y L m w r w₀
    exact Place.Registry.sameRow (u.source.pull r) (h.pull r) (x₀.pull r) w₀
  · intro Y L m w r w₀
    change _ ↔ Has L (meaning i M N π (act (lead i M G) x) ∘ m) w
    rw [meaningMove]
    change _ ↔ Has L _ w
    have e : act (lead i M G) x ∘ m = act (lead i (M.to m) (G ∘ m)) (x ∘ m) :=
      congrArg (fun z => act z (x ∘ m)) (leadMove i M G m)
    rw [e]
    exact (leadRead (u.pull r) (h.pull r) (x₀.pull r) w₀).symm

end Intake
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 取首次已实例化的现场真值作低场，单步转入可再用的原子语法。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Intake
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate

theorem acrossMove (i : Nat) (M N : Room X) (π : Place.Row X) (m : Y → X) :
    across i M N π ∘ m = across i (M.to m) (N.to m) (π ∘ m) :=
  valueMove i (family i M.pt) N (forwards N π (words M)) m

def slide (i : Nat) (F : Obj X) (M : Room X) (G : Grid X) :=
  embed i F (localNames (i+1) M) (lead (i+1) M G)

end Intake
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 一项不会先行付款的请求需在每个投影上都被拒绝。常值否定真式是其实例。参考负责人外场初始请求。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Launch
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake

structure Quiet (E : Base X) (i : Nat) (M : Room X) (f : Obj X) : Prop where
  call : TermAt E f (queries i M)
  denied : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y}
      {x w : Obj Y}, Arrow L E m → View L i i (M.to m) N π →
      TermAt L x (candidates i (M.to m)) → Here L N w →
      Has L (meaning i (M.to m) N π (act (f ∘ m) x)) w → Halt L N w

theorem silence (s : Site E i M) :
    Quiet E i M (abs (next (blank i M))) := by
  let q := (seated s).toView
  let u := (Guard.read q).namesTy
  let j := (localWords s).namesTy
  let a₀ := blankAt q
  refine ⟨funLam u j (a₀.pull u.drop),?_⟩
  intro Y L m N π x w r p x₀ w₀ h
  let a := (Guard.read p).namesTy
  let b := (localWords p.source).namesTy
  let v := blankAt p
  let q₀ := Script.beta a (b.wk a.drop) (v.pull a.drop) x₀
  let k := (Guard.read p).guardEq (use a b (funLam a b (v.pull a.drop)) x₀) v q₀ w₀
  have e : blank i M ∘ m = blank i (M.to m) := by
    unfold blank
    rw [negateMove,emptyMove]
    rfl
  change Has L (meaning i (M.to m) N π (act (abs (next (blank i M ∘ m))) x)) w at h
  rw [e] at h
  exact blankNo p w₀ (h.byEq k)

end Launch
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 实名单允许任意小宽度。对每个实际分量在其出现的换参中拒绝应答。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Launch
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake

theorem Quiet.rejects (q : Quiet E i M f) (u : View E i i M N π)
    (h : Ready E i (candidates i M) x) (w₀ : Here E N w) :
    Has E (reject i M N π (candidates i M) f x) w := by
  let t := (Guard.read u).namesTy
  apply Registering.introduce u t q.call h w₀
  intro Y L m v r v₀
  let p := u.pull r
  let y₀ := itemAt (t.wk r) (h.pull r) v₀
  let d := (Guard.read p).light (Arrow.refl _)
    (use (t.wk r) (Guard.read p).syntaxTy (q.call.pull r) y₀)
  refine p.target.dismiss d.typed (w₀.pull r) ?_
  intro Z K n z l z₀ _ a
  exact q.denied (r.comp l) (p.pull l) (y₀.pull l) z₀
    (by rw [meaningMove] at a; exact a)

end Launch
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 先从预约的终止证读出实际延伸和小名单，再到该延伸的具体旧点复问。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Launch
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake

theorem Quiet.finish (q : Quiet E i M p.prior) (s : Valid E i M a π p)
    (z : Stop E i M π p) (x₀ : Here E p.field.room x) (j : Has E p.test x) :
    Halt E p.field.room x := by
  let r := Arrow.refl E
  let t := s.localSite
  let a₀ := Link.unit t.toInOrder
  obtain ⟨d,b,f,g,e,y,y₀,k⟩ := z r t a₀
  let v := e.back.start.maps r x₀
  let l := Link.unit b.toInOrder
  let u := l.obeys.view.maps r v
  let n := a₀.obeys.view.maps r (e.link.obeys.view.maps r u)
  let h := s.rising r x₀ n (begins e x₀) j
  let π₀ := ((s.view.compose a₀.obeys.view).compose e.link.obeys.view).compose l.obeys.view
  exact e.back.start.finish r x₀ (k r b l r v h (q.rejects π₀ y₀ v))

end Launch
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 对任意覆盖链把实际入口登记为恰在标点以上，终结由专门的空请求处理。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Launch
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake

def key (d : Field X) (M : Room X) (f w y : Obj X) : World X :=
  ⟨d,f,w,Place.raw (eval f) (Place.right M.rel w),y⟩

theorem keyValid {d₀ : Cases X} (u : Ground E i d)
    (b : Link E i ⟨M,d₀⟩ d f) (w₀ : Here E M w) (j : Quiet E i M y) :
    Valid E i M ⟨M,d₀⟩ (Place.direct X) (key d M f w y) := by
  let s : Site E i M := b.obeys.src.site
  refine ⟨(seated s).toView,u,b,w₀,?_,?_,?_,j.call⟩
  · intro Y L m z r z₀
    exact s.passage r (w₀.pull r) (b.obeys.view.maps r z₀)
  · intro Y L m x z r x₀ z₀ h t
    exact s.chain r (w₀.pull r) (b.obeys.view.maps r x₀) (b.obeys.view.maps r z₀)
      t (b.obeys.view.future r x₀ z₀ h)
  · intro Y L m z r z₀ h
    exact h

end Launch
end VTree.Guard.Outer

end IIR.Mahlo

end

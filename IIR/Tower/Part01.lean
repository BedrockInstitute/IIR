import IIR.Transfer.Part10

set_option autoImplicit false

section
/-! 封闭参数的归纳命题先限于旧名的像。相对存在与外延代换承担每一步开放取参。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Speech
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized

def Parameters (E : Base X) (i j : Nat) (F : Obj X) (M N : Room X) (D : Grid X)
    (V t : Obj X) (P : Code (k+1)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {ρ : Fin k → Obj Y},
    Arrow L E m → Here L (N.to m) v → Env L i (localNames i (M.to m)) ρ →
    Meant L (i+1) j (F ∘ m) (N.to m) (D ∘ m) P
      (SetLogic.cons (residence i (localNames i M) F t V ∘ m) (Bounded.image (V ∘ m) ρ)) v

theorem one (s : Display E i j M a π c G F N D σ A V t) {P : Code (k+2)}
    (h : Parameters E i j F M N D V t P)
    (e : Env E i (localNames i M) ρ) (x₀ : TermAt E x (Name (i+1) F))
    (b : Has E (VTree.member (i+1) j F N D x (residence i (localNames i M) F t V)) w)
    (w₀ : Here E N w) :
    Meant E (i+1) j F N D P
      (SetLogic.cons (residence i (localNames i M) F t V) (SetLogic.cons x (Bounded.image V ρ))) w := by
  let ty := (s.shape.occupants s.lit).code
  let m₀ := e.imageAt s.shape
  let c₀ := (m₀.more x₀).more ty
  refine s.shape.caseAt s.lit x₀ w₀ (Meant.valid s.shape.target c₀ _) b ?_
  intro Y L m v y r v₀ _ y₀ q
  let u := s.shape.pull r
  let d := (m₀.pull r).more (u.map y₀)
  have a₀ := h r v₀ ((e.pull r).more y₀)
  rw [Bounded.imageCons] at a₀
  rw [Bounded.shiftVal,Bounded.consChange,Bounded.consChange]
  refine (Bounded.semantics s.shape.target P).cohere r (d.more (ty.pull r))
    (((m₀.pull r).more (x₀.pull r)).more (ty.pull r)) v₀ ?_ a₀
  have h₀ := ((m₀.pull r).align u.target v₀).more q
  exact (h₀.symm u.target ((m₀.pull r).more (x₀.pull r)) d v₀).more (u.target.self (ty.pull r) v₀)

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 一次封参只消去此时所给成员的相对见证，迭代到全部对象参数。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Speech
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized

theorem step (s : Display E i j M a π c G F N D σ A V t) {P : Code (k+2)}
    (h : Parameters E i j F M N D V t P) :
    Parameters E i j F M N D V t (Recite.wrap P) := by
  intro Y L m v ρ r v₀ e
  let u := s.pull r
  refine Meant.all u.shape.target ((e.imageAt u.shape).more (u.shape.occupants u.lit).code) v₀ ?_
  intro Z K n w x b w₀ _ x₀ x₁
  rw [Meant,Bounded.consChange,Bounded.imageChange,rewire,swapAt]
  exact one (u.pull b) (P:=P) (fun c => h ((r.comp b).comp c)) (e.pull b) x₀ x₁ w₀

theorem fold (s : Display E i j M a π c G F N D σ A V t) {P : Code (k+1)}
    (h : Parameters E i j F M N D V t P) (w₀ : Here E N w) :
    Meant E (i+1) j F N D (foldCode P) (unitEnv (residence i (localNames i M) F t V)) w := by
  induction k with
  | zero =>
    have y := h (Arrow.refl E) (ρ:=Fin.elim0) w₀ (fun j => Fin.elim0 j)
    have e : Bounded.image (V ∘ id) (Fin.elim0 : Fin 0 → Obj X) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    rw [e] at y
    exact y
  | succ k ih => exact ih (step s h)

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任一保守目标上的展示域，满足原二段反射句的全参数限制式。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Speech
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized

theorem display (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) c.room N σ) :
    Display E i (i+1) M a π c G (family (i+1) N.pt) N (words N) σ
      (Place.Registry.quoted (forwards N σ G)) (translate i N σ G (localNames i M)) (bright (i+1)) :=
  ⟨s,shiftAt s.names r.toView (Nat.le_refl _),r,alwaysOn r.target⟩

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把有界式读数交回原塔的纯句解释。目标位置可以就是大场原位。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Speech
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized

def point (u : Site E j N) (w₀ : Here E N w) : Tower.World := ⟨X,E,j,N,u,w,w₀⟩

theorem belong (u : Site E j N) (w₀ : Here E N w) (z : (point u w₀).D)
    {p : Code 1} {B : SetLogic.F 0} (q : Bounded.formula p = Tower.limit B)
    (h : Meant E j j (family j N.pt) N (words N) p (unitEnv z.val) w) :
    Tower.Real (point u w₀) z Fin.elim0 B := by
  unfold Tower.Real
  rw [← q]
  apply (Tower.matrixAt (Tower.blank Tower.flat) _ _ p).mpr
  have e : Tower.values (point u w₀) (SetLogic.cons z (Fin.elim0 : Fin 0 → (point u w₀).D)) =
      unitEnv z.val := by
    funext t
    cases t using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  unfold Tower.reads Tower.test
  rw [e]
  exact h

theorem seated (u : Site E j N) : Reserved E j j N N (direct X) :=
  ⟨⟨u,u,fun _ x => x,fun _ _ _ h => h,fun _ _ h => h⟩,Nat.le_refl _,Place.Registry.unchanged u⟩

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同一座受限域载有固定七表和任意标准二段原矩阵的整条反射句。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Speech
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized

def universeAt (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) c.room N σ) (w₀ : Here E N w) :
    (point r.target w₀).D :=
  let d := display s r
  ⟨_,(d.shape.occupants d.lit).code⟩

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在原场任取一位置，询问恒真的二段题，每个变量可用品名自身回答。 -/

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

def easy : Code 2 := Recite.into (.mem 0 1) (.mem 0 1)

theorem eachEasy (s : Interpretation E i M a π c G) (w₀ : Here E c.room w) :
    Has E (demand i M c G easy Fin.elim0) w := by
  have e : Env E i (localNames i M) Fin.elim0 := fun j => Fin.elim0 j
  let t := s.questions easy e
  apply (t.typed s.positions).bring w₀
  intro Y L m x r x₀
  let p := t.replies r x₀
  refine p.rows.witness (s.positions.site.pull r) (w₀.pull r) x₀ ?_
  change Has L (holds (Bounded.binary i (i+1) (localNames i M) c.room G easy Fin.elim0 ∘ m) x x) _
  rw [Bounded.binaryChange,Bounded.binaryAt]
  exact Meant.intro (s.names.pull r) (((e.pull r).more x₀).more x₀)
    (w₀.pull r) fun _ _ _ h => h

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 取得一个真实局域的姓名登记，供原场配对、并集和分离操作逐项问答。 -/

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

theorem settings (s : Interpretation E i M a π c G) (w₀ : Here E c.room w) :
    ∃ W V A C, Setting E i (i+1) M c.room G W V A C := by
  have e : Env E i (localNames i M) Fin.elim0 := fun j => Fin.elim0 j
  let v := s.positions.actual w₀
  have h : All E i M a π (c.entry w) (candidates i M) (script i M easy Fin.elim0) := (s.total easy e w₀).mpr (eachEasy s w₀)
  let k := singleAt s.names.namesTy (emptyAt s.names.syntaxTy)
  obtain ⟨_,_,_,W,V,A,C,_,a₀,_,_⟩ := matrixAtlas v easy e h k
  let b := v.origin.source
  exact ⟨W,V,A,C,b,Model.outer b s,s.lit b,a₀.names.toBranches⟩

theorem claim (s : Interpretation E i M a π c G)
    {u : Imprint.Act k} (q : Imprint.Method u) {P : Code (k+1)} (b : Reliable P u)
    (e : Env E i (localNames i M) ρ) (w₀ : Here E c.room w) :
    TermAt E (u i M ρ) (candidates i M) ∧
    Meant E i (i+1) (localNames i M) c.room G P (SetLogic.cons (u i M ρ) ρ) w := by
  obtain ⟨_,_,_,_,h⟩ := settings s w₀
  exact ⟨q.checked h.base e,b h e w₀⟩

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 旧名上的可验证操作在新位置逐一个实参元组送出，目标域限定为这些旧名的像。 -/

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

theorem route (s : Speech.Display E i j M a π c G F N D σ A V t) {u : Imprint.Act k} (q : Imprint.Method u)
    {P : Code (k+1)} (b : Reliable P u) (e : Env E i (localNames i M) ρ)
    (w₀ : Here E N w) :
    Meant E (i+1) j F N D (Relativized.output P)
      (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image V ρ)) w := by
  let h := s.based e w₀
  obtain ⟨x₀,x₁⟩ := claim s.seen q b e (s.path.maps (Arrow.refl E) w₀)
  refine outputOf h.s (h.env 0) h.down P (e.imageAt s.shape) w₀ h.stored
    (s.shape.map x₀) (s.shape.enter s.lit x₀ w₀) ?_
  let r := Bounded.portable i (i+1) j P s.shape s.path (e.more x₀)
  rw [Bounded.imageCons] at r
  exact r.liftAt s.path.toView w₀ x₁

theorem supply (s : Speech.Display E i j M a π c G F N D σ A V t) {u : Imprint.Act k} (q : Imprint.Method u)
    {P : Code (k+1)} (b : Reliable P u) (w₀ : Here E N w) :
    Meant E (i+1) j F N D (envelope P)
      (unitEnv (residence i (localNames i M) F t V)) w := by
  refine Speech.fold s (P:=Relativized.output P) ?_ w₀
  intro Y L m v θ r v₀ e
  exact route (s.pull r) q b e v₀

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 无穷名称先在旧域构造，再连同无穷谓词提升。换位时只保留实用参数。 -/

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

def omegaName (i : Nat) (M : Room X) :=
  Infinite.forever i (localNames i M) (topGate i M)

theorem omegaHere (s : Interpretation E i M a π c G) (w₀ : Here E c.room w) :
    TermAt E (omegaName i M) (candidates i M) ∧
    Meant E i (i+1) (localNames i M) c.room G (infinite 0) (unitEnv (omegaName i M)) w := by
  let u := s.lit (s.positions.actual w₀).origin.source
  let d := (Infinite.full s.names u).code
  let e := unitAt d
  exact ⟨d,(Relativized.joined s.names e w₀ _ _).mpr
    ⟨starts s.names u e 0 rfl w₀,progresses s.names u e 0 rfl w₀⟩⟩

theorem atZero (x y : Obj X) :
    Bounded.val i j F N D (infinite 0) (SetLogic.cons x (unitEnv y)) =
    Bounded.val i j F N D (infinite 0) (unitEnv x) := by
  let r : SetLogic.Ren 1 2 := fun _ => 0
  have p : SetLogic.cons x (unitEnv y) ∘ r = unitEnv x := by
    funext a
    have e : a = 0 := by omega
    subst a
    rfl
  have z := rewire (i:=i) (j:=j) (F:=F) (M:=N) (D₁:=D) (infinite 0) r (SetLogic.cons x (unitEnv y))
  rw [p] at z
  exact z

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 旧域全名的像为传递域，包含上一步的无穷名称。 -/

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

theorem initial (s : Speech.Display E i j M a π c G F N D σ A V t) (w₀ : Here E N w) :
    Meant E (i+1) j F N D (basic 0)
      (unitEnv (residence i (localNames i M) F t V)) w := by
  let a := s.shape.target
  let z₀ := (s.shape.occupants s.lit).code
  let h := unitAt z₀
  refine (Relativized.joined a h w₀ _ _).mpr ⟨?_,?_⟩
  · refine Meant.all a h w₀ ?_
    intro Y L m v x r v₀ _ x₀ x₁
    refine Meant.all (a.pull r) ((h.pull r).more x₀) v₀ ?_
    intro Z K n u y b u₀ j₀ y₀ y₁
    let d := r.comp b
    let z := ((a.pull r).memberAt x₀ (z₀.pull r)).move b
      (v₀.pull b) u₀ j₀ (x₁.pull b)
    exact (s.shape.pull d).transitive (s.lit.pull d) (x₀.pull b) y₀ u₀ z y₁
  · obtain ⟨x₀,p⟩ := omegaHere s.seen (s.path.maps (Arrow.refl E) w₀)
    refine Meant.item a h w₀ (s.shape.map x₀) (s.shape.enter s.lit x₀ w₀) ?_
    let g := Bounded.portable i (i+1) j (infinite 0) s.shape s.path (unitAt x₀)
    have v : Bounded.image V (unitEnv (omegaName i M)) = unitEnv (act V (omegaName i M)) := by
      funext a
      cases a using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
    rw [v] at g
    rw [Meant,atZero]
    exact g.liftAt s.path.toView w₀ p

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把一列实输入上的有界全答改写成对所有域内输入提出同一个有守卫的有界问题。 -/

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

def branch (P : Code (k+2)) : Code (k+3) :=
  Recite.into (.mem 1 2) (Recite.relabel (SetLogic.up (SetLogic.up Fin.succ)) P)

theorem branchAt (P : Code (k+2)) (x a b : Obj X) (ρ : Fin k → Obj X) :
    holds (Bounded.binary i j F N D (branch P) (SetLogic.cons x ρ)) a b =
    arrowTo j N (VTree.member i j F N D a x)
      (holds (Bounded.binary i j F N D P ρ) a b) := by
  rw [Bounded.binaryAt,Bounded.binaryAt]
  simp only [branch, Recite.into,Bounded.val,rewire,SetLogic.cons_up]
  rfl

theorem distinguish (s : Site E i N) (p : Fixed E N j P) (q : Fixed E N k Q)
    (w₀ : Here E N w)
    (hit : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
        Here L (N.to m) v → Way L (N.to m) (w ∘ m) v → Has L (P ∘ m) v → Has L (Q ∘ m) v)
    (away : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
        Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
        Has L (no (N.to m) (P ∘ m)) v → Has L (Q ∘ m) v) :
    Has E Q w := by
  refine q.extract w₀ (s.dismiss (s.fitsNo q.typed) w₀ ?_)
  intro Y L m v r v₀ d f
  let a := s.pull r
  refine a.against (q.typed.pull r) v₀ f (away r v₀ d (a.dismiss (p.typed.pull r) v₀ ?_))
  intro Z K n u b u₀ g t
  let k := r.comp b
  exact (a.pull b).refute (q.typed.pull k) (v₀.pull b) (f.pull b) u₀ g
    (hit k u₀ (s.chain k (w₀.pull k) (v₀.pull b) u₀ (d.pull b) g) t)

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 域满足实输入、实参和带守卫的二段全答时，移除守卫并保留同一个答域。 -/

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

theorem retract (s : Sense E i j F N D) (P : Code (k+2)) (e : Env E i F ρ)
    (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
    (a : Has E (member i j F N D x z) w) (q : Transmits E i j F N D z)
    (h : AllSolved E i j F N D (Bounded.binary i j F N D (branch P) (SetLogic.cons x ρ)) z z w) :
    AllSolved E i j F N D (Bounded.binary i j F N D P ρ) x z w := by
  let p := Bounded.regular s P e
  let r := Bounded.regular s (branch P) (e.more x₀)
  intro Y L m v u b v₀ d u₀ t
  let f := (s.memberAt x₀ z₀).move b (w₀.pull b) v₀ d (a.pull b)
  let h₀ := h b v₀ d u₀ (q b v₀ u₀ (x₀.pull b) f t)
  refine (r.pull b).useChoice u₀ (z₀.pull b) v₀ h₀
    ((p.pull b).answered u₀ (z₀.pull b)) ?_
  intro Z K n w y c w₁ g y₀ y₁ t₁
  let a₁ := s.pull (b.comp c)
  let p₁ := p.pull (b.comp c)
  let d₁ := ((s.pull b).memberAt u₀ (x₀.pull b)).move c (v₀.pull c) w₁ g (t.pull c)
  refine p₁.place (u₀.pull c) (z₀.pull (b.comp c)) w₁ y₀ y₁ ?_
  rw [Bounded.binaryChange,Bounded.consChange,Bounded.binaryChange,Bounded.consChange,
    branchAt] at t₁
  apply a₁.site.arrive (a₁.memberAt (u₀.pull c) (x₀.pull (b.comp c)))
    (p₁.atPoint (u₀.pull c) y₀) w₁ _ d₁
  change Has K (arrowTo j (N.to (m ∘ n)) _
    (holds (Bounded.binary i j F N D P ρ ∘ (m ∘ n)) (u ∘ n) y)) w
  rw [Bounded.binaryChange]
  exact t₁

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 真命中时复用原答。当前输入在本场被拒绝时，输入本身就是含蕴题允许的输出。 -/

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

theorem localStep (s : Sense E i j F N D) (P : Code (k+2)) (e : Env E i F ρ)
    (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
    (y₀ : TermAt E y (Name i F)) (t₀ : Has E (member i j F N D y z) w)
    (h : AllSolved E i j F N D (Bounded.binary i j F N D P ρ) x z w) :
    Has E (solves i j F N D (Bounded.binary i j F N D (branch P) (SetLogic.cons x ρ)) y z) w := by
  let p := Bounded.regular s P e
  let r := Bounded.regular s (branch P) (e.more x₀)
  let u := s.memberAt y₀ x₀
  let v := r.answered y₀ z₀
  refine distinguish s.site u v w₀ ?_ ?_
  · intro Y L m b a b₀ d t
    refine (p.pull a).useChoice (y₀.pull a) (z₀.pull a) b₀ (h a b₀ d (y₀.pull a) t)
      (v.pull a) ?_
    intro Z K n l v c l₀ _ v₀ u₀ q
    let j₀ := a.comp c
    refine (r.pull j₀).place (y₀.pull j₀) (z₀.pull j₀) l₀ v₀ u₀ ?_
    rw [Bounded.binaryChange,Bounded.consChange,branchAt]
    rw [Bounded.binaryChange,Bounded.binaryChange] at q
    let g := Bounded.regular (s.pull j₀) P (e.pull j₀)
    let f := g.atPoint (y₀.pull j₀) v₀
    exact (s.site.pull j₀).produce (u.pull j₀) f l₀
      fun b a t _ => f.move b (l₀.pull b) a t (q.pull b)
  · intro Y L m b a b₀ d t
    let k := y₀.pull a
    refine (r.pull a).place k (z₀.pull a) b₀ k
      ((s.memberAt y₀ z₀).move a (w₀.pull a) b₀ d (t₀.pull a)) ?_
    rw [Bounded.binaryChange,Bounded.consChange,branchAt]
    let g := Bounded.regular (s.pull a) P (e.pull a)
    let f := g.atPoint k k
    refine (s.site.pull a).produce (u.pull a) f b₀ ?_
    intro Z K n l c l₀ t₁ m₀
    let p := s.site.pull (a.comp c)
    exact (f.pull c).crash p l₀
      (p.refute (u.typed.pull (a.comp c)) (b₀.pull c) (t.pull c) l₀ t₁ m₀)

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 循环前提的扩张在任意位置后继都有效，原输入限于 x，新全答限于 z。 -/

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

theorem enlarge (s : Sense E i j F N D) (P : Code (k+2)) (e : Env E i F ρ)
    (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
    (h : AllSolved E i j F N D (Bounded.binary i j F N D P ρ) x z w) :
    AllSolved E i j F N D (Bounded.binary i j F N D (branch P) (SetLogic.cons x ρ)) z z w := by
  intro Y L m v u b v₀ d u₀ a
  rw [Bounded.binaryChange,Bounded.consChange]
  refine localStep (s.pull b) P (e.pull b) (x₀.pull b) (z₀.pull b) v₀ u₀ a ?_
  rw [← Bounded.binaryChange]
  intro Z K n y t f y₀ g t₀ j₀
  exact h (b.comp f) y₀
    (s.site.chain (b.comp f) (w₀.pull (b.comp f)) (v₀.pull f) y₀ (d.pull f) g) t₀ j₀

end Estate
end VTree.Guard.Outer

end IIR.Mahlo

end

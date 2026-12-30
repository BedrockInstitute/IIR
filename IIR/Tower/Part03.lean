import IIR.Tower.Part02

set_option autoImplicit false

section
/-! 无需扩张点型。用原对象上的判断相等给现成的双投影装配一张对角表。 -/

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

def samePoint (M : Room X) : CheckAt X :=
  fun L m x y => EqAt L x y (M.pt ∘ m)

theorem diagonal (s : Site E i M) :
    Survey.Matrix E i M.pt M.pt (samePoint M) M.pt unitRow unitRow := by
  refine ⟨s.points,fun _ t => t,fun _ t => t,fun _ t => t.same,?_⟩
  intro Y L m u v r u₀ _ p
  exact ⟨_,u₀,u₀.same,p⟩

theorem openPoint (s : Site E i M) : CanLift E M M (samePoint M) := by
  intro Y L m x y z r x₀ y₀ e z₀ h
  let k := stepTo (s.pull r) y₀ y₀ x₀ (s.stay r y₀) e
  exact ⟨z,z₀,s.chain r y₀ x₀ z₀ k h,z₀.same⟩

theorem frame (s : Site E i M) :
    ∃ f g, Terrain.Fields E i M.pt f g ∧
      OpenMap E i M (Terrain.build M.pt f g) unitRow := by
  obtain ⟨f,g,t⟩ := middle s s (diagonal s)
  exact ⟨_,_,t.fields,t.openAt (openPoint s)⟩

end Launch
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 守卫只在原有实点生效。登记的是该条声明所用的覆盖，无须它在场中处处成立。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

def Mark (E : Base X) (i : Nat) (M : Room X) (d : Cases X) (x w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y}
    {σ : Place.Row Y} {v : Obj Y}, Arrow L E m → Ground L i b →
      Projection L i (Field.to ⟨M,d⟩ m) b σ → Here L b.room v →
      Way L (M.to m) (w ∘ m) (atW σ v) →
      Has L (meaning i (M.to m) b.room σ (x ∘ m)) v

theorem sign (s : Site E i M) (w₀ : Here E M w) (x₀ : TermAt E x (localNames i M))
    (h : Has E (meaning i M M (Place.direct X) x) w) :
    ∃ d : Cases X, InOrder E i ⟨M,d⟩ ∧ Mark E i M d x w := by
  let q := (seated s).toView
  obtain ⟨d,k,z,l⟩ := Guard.register q x₀
  refine ⟨d,⟨s,k,z⟩,?_⟩
  intro Y L m b σ v r g p v₀ e
  let u := p.view
  let j := l r g u p.passage
  have a : Fixed E M i (meaning i M M (Place.direct X) x) :=
    (Guard.read q).light (Arrow.refl _) x₀
  have t := a.move r (w₀.pull r) (u.maps (Arrow.refl _) v₀) e (h.pull r)
  rw [meaningMove] at t
  exact j.liftAt u v₀ t

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 初始应答在任一登记代表点上给原有守卫的真值及由代表点回传的停证。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

theorem Mark.live (h : Mark E i M D₁ x p.anchor)
    (s : Valid E i M ⟨M,D₁⟩ (Place.direct X) p) :
    Live E i M (Place.direct X) p x := by
  intro Y L m b σ v r g t v₀ u
  exact h r g ((s.connect.pull r).obeys.compose t) v₀
    (s.above r (t.view.maps (Arrow.refl _) v₀) u)

theorem witnessAt (s : Interpretation E i M ⟨M,D₁⟩ (Place.direct X) c G)
    (q : Quiet E i M p.prior) (h : Valid E i M ⟨M,D₁⟩ (Place.direct X) p)
    (w₀ : Here E p.field.room w) (y : Has E p.test w)
    (x₀ : TermAt E x (localNames i M)) (t : Mark E i M D₁ x p.anchor) :
    ∃ v, Here E c.room v ∧ (Halt E c.room v → Halt E p.field.room w) ∧
      Force E i M ⟨M,D₁⟩ (Place.direct X) (c.entry v) x := by
  obtain ⟨v,v₀,k,l⟩ := s.positions.table.place (Arrow.refl E) h
  let b := s.positions.actual v₀
  exact ⟨v,v₀,fun z => q.finish h (l ((s.positions.stopAt v₀).mp z)) w₀ y,
    liveForce b x₀ (k.preserve h b x₀ (t.live h))⟩

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 对给定守卫一次完成覆盖选择、初始场构造及点的搬运。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

theorem echo (s : Site E i M) (w₀ : Here E M w) (x₀ : TermAt E x (localNames i M))
    (h : Has E (meaning i M M (Place.direct X) x) w) :
    ∃ d c G, Interpretation E i M ⟨M,d⟩ (Place.direct X) c G ∧
      ∃ v, Here E c.room v ∧ (Halt E c.room v → Halt E M w) ∧
        Force E i M ⟨M,d⟩ (Place.direct X) (c.entry v) x := by
  obtain ⟨d,u,l⟩ := sign s w₀ x₀ h
  let m := (seated s).toView
  obtain ⟨c,G,z⟩ := interpret m u
  obtain ⟨f,g,k,t⟩ := frame s
  obtain ⟨b,j,b₀⟩ := t.adopt ⟨_,_,_,k,rfl⟩ u.quoted u.dense
  let p : Projection E i ⟨M,d⟩ ⟨Terrain.build M.pt f g,b⟩ unitRow :=
    ⟨u,j.toInOrder,t.toView,b₀⟩
  let r := Arrow.refl E
  let w₁ : Here E (Terrain.build M.pt f g) w := w₀
  let e := stepTo s w₀ w₀ (p.asLink.obeys.view.maps r w₁) (s.stay r w₀)
    (expandGraph s t.target t.maps r w₁)
  let q := silence s
  obtain ⟨v,v₀,e₀,a₀⟩ :=
    witnessAt z q (keyValid j p.asLink w₀ q) w₁ e x₀ l
  exact ⟨d,c,G,z,v,v₀,fun o => t.reflect r w₁ (e₀ o),a₀⟩

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 原有界判断只在给定旧位置读真时，可连同原环境带入下一场。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

theorem convey (s : Site E i M) (w₀ : Here E M w) (P : Code k)
    (e : Env E i (localNames i M) ρ)
    (h : Meant E i i (localNames i M) M (Intake.across i M M (Place.direct X)) P ρ w) :
    ∃ d c G, Interpretation E i M ⟨M,d⟩ (Place.direct X) c G ∧
      ∃ v, Here E c.room v ∧ (Halt E c.room v → Halt E M w) ∧
        Meant E i (i+1) (localNames i M) c.room G P ρ v := by
  let h₀ := (localMeaning (seated s).toView P e w₀).mpr h
  obtain ⟨d,c,G,z,v,v₀,l,o⟩ := echo s w₀ (codeTyped s P e) h₀
  exact ⟨d,c,G,z,v,v₀,l,(z.matrix P e v₀).mp o⟩

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 一项外部旧问沿任意有限新域同时带入。语境、项变量和原停止结论都固定。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

def Visit (E : Base X) (i : Nat) (P : Code k) (τ : Prop) :=
  ∃ (M : Room X) (a : Field X) (π : Place.Row X) (c : Table X) (G : Grid X)
    (w : Obj X) (ρ : Fin k → Obj X),
    Interpretation E i M a π c G ∧ Here E c.room w ∧ (Halt E c.room w → τ) ∧
      Env E i (localNames i M) ρ ∧ Meant E i (i+1) (localNames i M) c.room G P ρ w

theorem visit (s : Site E i M) (w₀ : Here E M w) (P : Code k)
    (e : Env E i (localNames i M) ρ)
    (h : Meant E i i (localNames i M) M (Intake.across i M M (Place.direct X)) P ρ w)
    {τ : Prop} (back : Halt E M w → τ) : Visit E i P τ := by
  obtain ⟨_,_,_,d,_,v₀,u,a₀⟩ := convey s w₀ P e h
  exact ⟨_,_,_,_,_,_,_,d,v₀,fun p => back (u p),e,a₀⟩

theorem passOn (s : Speech.Display E i j M a π c G F N D σ A V t)
    (w₀ : Here E N w) (P : Code k) (e : Env E i (localNames i M) ρ)
    (h : Meant E i (i+1) (localNames i M) c.room G P ρ (atW σ w)) :
    Meant E (i+1) j F N D P (Bounded.image V ρ) w :=
  (Bounded.portable i (i+1) j P s.shape s.path e).liftAt s.path.toView w₀ h

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 沿实际到达的有限元问题归纳。旧问和旧域同时交给一次后继，域层数按外部自然数增长。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

variable {τ₀ : Prop} {B : Code k} {R₁ : Code 1}

theorem tailCons {T : Type} (η : Fin (k+1) → T) :
    SetLogic.cons (η 0) (η ∘ Fin.succ) = η := by
  funext t
  cases t using Fin.cases <;> rfl

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在高一层稳定谓词语法中直接表达任意低层保真投影。原谓词先经投影再按原子守卫呈交。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

def raised (i : Nat) (N : Room X) (π : Place.Row X) (G : Grid X) :=
  lead (i+1) N (forwards N π G)

theorem crosses (s : Sense E i i F M G) (u : View E i (i+1) M N π)
    (x₀ : TermAt E x F) :
    Kept E M N π i (i+1) (Place.right G x)
      (Place.right (Intake.across (i+1) N N (Place.direct X)) (act (raised i N π G) x)) := by
  let f := forwardsAt s u (Nat.le_succ i)
  let a₀ := s.light (Arrow.refl E) x₀
  let q := keptLead (seated u.target).toView f x₀
  refine ⟨a₀,q.after,?_⟩
  intro Y L m v r v₀
  exact ((q.before.pull r).reflectAt (u.target.pull r) v₀).symm.trans (q.agrees r v₀)

theorem forward (s : Sense E i i F M G) (u : View E i (i+1) M N π) :
    Shift E i i (i+1) F (localNames (i+1) N) M N G
      (Intake.across (i+1) N N (Place.direct X)) π (raised i N π G)
      (slide i F N (forwards N π G)) := by
  let b := forwardsAt s u (Nat.le_succ i)
  let q := leadTyped u.target b
  let d := Guard.read (seated u.target).toView
  refine ⟨s,d,u,q,?_,embedding s.syntaxTy d.syntaxTy q,?_⟩
  · intro Y L m f r f₀
    unfold raised
    rw [acrossMove,leadMove]
    exact crosses (s.pull r) (u.pull r) f₀
  · intro Y L m J f g r
    unfold slide raised
    rw [embedAlong]
    exact embedNode (s.syntaxTy.wk r) (d.syntaxTy.wk r) (q.pull r)

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 旧塔上任意给定小公式的局部实例直接进入新场。只约束原实点以后实际使用的守卫。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Trail
open Survey.Dates.Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Bounded (image)
open Relativized Speech Estate Intake Launch

theorem startProbe (w : Tower.World) (ρ : w.args k) (P : Code k) (h : Tower.reads w P ρ) :
    Visit w.base (w.height+1) P w.endAt := by
  let r := Inner.reserved w.site
  let f := Inner.store w.site
  let s := forward (localWords w.site) r.toView
  let e := Tower.valuesAt w ρ
  let d := Bounded.portable _ _ _ P s r e
  let v := f.firstAt w.here
  let t := d.before.move (Arrow.refl _) w.here (r.maps (Arrow.refl _) v)
    (f.going w.here) h
  let η := Bounded.image (slide w.height w.F (Inner.stage w.height w.room)
    (forwards (Inner.stage w.height w.room) (Inner.projectAt w.height w.room)
      (words w.room))) (Tower.values w ρ)
  have e' : Env w.base (w.height+1)
      (localNames (w.height+1) (Inner.stage w.height w.room)) η := fun a => s.map (e a)
  exact visit r.target v P e' (d.liftAt r.toView v t) (f.freeStop w.here)

end Trail
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 将失效场打包成单条有界式。其第二项是局部拒绝，在同一点和同一实参下读回。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Segment.Probe
open Guard.Outer Trail Intake

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

def blocked (A : F k) (C : F (k+1)) := F.and (ren Fin.succ A) (neg C)

theorem bounded (a : SetLogic.Matrix A) (b : SetLogic.Matrix C) :
    SetLogic.Matrix (blocked A C) := .both (matrixRen a Fin.succ) (matrixNeg b)

end Segment.Probe
end VTree.Tower

end IIR.Mahlo

end

section
/-! 有界量词和实参替换逐次保真。层数为外部给定的标准自然数。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Segment.Matching
open Guard.Outer

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

theorem closeOff (A : F 0) (w : World) (ρ : w.args 1) :
    At w ρ (SetLogic.restrict 0 (SetLogic.embed A)) ↔ Real w (ρ 0) Fin.elim0 A := by
  have e : @Fin.elim0 (Fin 1) = Fin.succ := funext fun j => Fin.elim0 j
  have f : cons (ρ 0) (Fin.elim0 : Fin 0 → w.D) = ρ := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  unfold Real limit SetLogic.wk SetLogic.embed
  rw [e, f]

end Segment.Matching
end VTree.Tower

end IIR.Mahlo

end

section
/-! 后继位置上的任意元素都判断相等于用其唯一递归分枝生成的载荷。 -/
namespace IIR

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}

namespace Arithmetic
open Counting
variable {x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {l : Nat}

def reconstruct (b f : Obj X) : Obj X := root (tag b f)

theorem itemForm (E : Base X) : Form E (K choices.ty) 0 := sumForm (bit E) (inputFamily E)

theorem toRecord (s : TermAt E f (K (entry no))) : Record E f := s.conv (atNext E)

theorem expandRecord (s : Record E f) :
    EqAt E (recordStep (lookup f)) f (K Counting.step.ty) := by
  let h := functions E
  let k := constant h (one _ 0)
  let p := proj₁ h k s
  let q := (proj₂ h k s).conv (constBeta h p (one _ 0))
  let v := singletonEta (nat E) p
  let u := ((unique E 0).arg q).eq
  exact (pairChange h (one E 0) p q v.rev u).rev.thenEq
    ((((etaLaw E 0 0).arg h).arg k).arg s).eq

theorem assemble (s : Bit E b) (t : TermAt E f (Input b)) : Num E (reconstruct b f) :=
  roll (toTag s t)

theorem atInput (w : Bit E b) (s : TermAt E f (Input b)) (t : TermAt E g (Input b))
    (e : EqAt E f g (Input b)) : EqAt E (reconstruct b f) (reconstruct b g) (K ℕᵢ) := by
  let u := input w
  exact sameBody u (nat _) (assemble (w.pull u.drop) u.var) s t e

theorem readZero (s : TermAt E f (K (entry yes))) :
    EqAt E (reconstruct (K yes) f) (K Counting.zero) (K ℕᵢ) :=
  atInput (trueBit E) s (startTag E)
    ((((unique E 0).arg (s.conv (atZero E))).eq).conv (atZero E).rev)

theorem readNext (s : TermAt E f (K (entry no))) :
    EqAt E (reconstruct (K no) f) (succ (lookup f)) (K ℕᵢ) :=
  atInput (falseBit E) s (nextTag (getChild (toRecord s)))
    ((expandRecord (toRecord s)).rev.conv (atNext E).rev)

theorem readBack (s : Tagged E f) :
    EqAt E (reconstruct (marked f) (payloadOf f)) (root f) (K ℕᵢ) := by
  let u := itemForm E
  exact sameBody u (nat _) (roll u.var) (toTag (markedBit s) (contents s)) s (restore s)

theorem readSucc (s : Num E n) : EqAt E (lookup (recordStep n)) n (K ℕᵢ) := by
  let u := one E 0
  let h := functions E
  let k := constant h u
  let w := keep u (nat E) s
  let t := (sole E 0).conv (constBeta h w u).rev
  exact (arrowEq u (nat E) (firstBeta h k w t) (sole E 0) (sole E 0).same).thenEq
    (unchanged u (nat E) s (sole E 0))

end Arithmetic

end Script

end IIR

end

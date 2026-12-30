import IIR.Transfer.Part05

set_option autoImplicit false

section
/-! 若一切传递子域都失败，则在每个实际后继，任意含参数的登记表均不能同时给出域内所有答复。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem pullInscribed (h : Inscribed E i M W A ρ) (r : Arrow L E m) :
    Inscribed L i (M.to m) (W ∘ m) (A ∘ m) (change ρ m) := by
  intro v
  obtain ⟨_,j,k⟩ := h v
  exact ⟨_,j.pull r,k.pull r⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 若反射在所有后继失败，便逐项排除所有已登记答复。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem Step.all (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : All E i M a π p I f) :
    All E i M a π q I f := by
  intro Y L m t τ y r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 对任何稳定结论，按需提取带参传递域和同一有界矩阵全部域内答复。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem demandMove (i : Nat) (M : Room X) (c : Table X) (G : Grid X)
    (B : Code (k+2)) (ρ : Fin k → Obj X) (m : Y → X) :
    demand i M c G B ρ ∘ m =
      demand i (M.to m) (c.to m) (G ∘ m) B (change ρ m) := by
  change gather (candidates i (M.to m)) (solutions (c.room.to m) (candidates i (M.to m))
    (Bounded.binary i (i+1) (localNames i M) c.room G B ρ ∘ m)) = _
  rw [Bounded.binaryChange]
  rfl

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 具体析取函数满足原登记表所需的任意换场读回，及对象层两次 β。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem sound (i : Nat) (M : Room X) : SoundChoice E i M (Outer.join i M) := by
  intro Y L m N π x y r v x₀ y₀
  exact joinReads v x₀ y₀

theorem joinBeta (s : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (y₀ : TermAt E y (localNames i M)) :
    EqAt E (act (act (Outer.join i M) x) y) (eitherGuard i M x y) (localNames i M) := by
  let a := (localWords s.source).namesTy
  let l := (funSpace a a).level (Nat.max_self _)
  let r := a.wk a.drop
  let k := (eitherAt (s.pull (a.drop.comp r.drop)) (a.var.pull r.drop) r.var).code
  have h := Script.beta a (l.wk a.drop) (funLam r r k) x₀
  have h₁ := (eitherAt (s.pull a.drop) (x₀.pull a.drop) a.var).code
  intro _ _ z
  exact (applyEq a r h y₀ y₀.same z).trans (Script.beta a r h₁ y₀ z)

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 已登记的原矩阵与旧拒绝可在真实问题中按原判断相并。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem extension (s : View E i i M N π)
    (h : TermAt E f (line (candidates i M) (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x (candidates i M)) (y₀ : TermAt E y (candidates i M)) :
    EqAt E (act (act (extended i M f g) x) y)
      (eitherGuard i M (act (act f x) y) (act g y)) (localNames i M) := by
  let a := (Guard.read s).namesTy
  let c := (localWords s.source).namesTy
  let u := use a (queryType s.source) h x₀
  let p := use (a.wk a.drop) (c.wk a.drop) (u.pull a.drop) a.var
  let q := use (a.wk a.drop) (c.wk a.drop) (v.pull a.drop) a.var
  let j := extendedBeta s a h v x₀
  intro _ _ z
  exact (applyEq a (c.wk a.drop) j y₀ y₀.same z).trans
    (Script.beta a (c.wk a.drop) (eitherAt (s.pull a.drop) p q).code y₀ z)

theorem scopedAt (s : View E i i M N π)
    (h : Survey.Dates.Inputs E i M g f (Outer.join i M) t)
    (r : Loaded E i M W A C g f (Outer.join i M) t)
    (x₀ : TermAt E x (candidates i M)) (x₁ : Hull.Has E (candidates i M) W A x)
    (y₀ : TermAt E y (candidates i M)) (y₁ : Hull.Has E (candidates i M) W A y) :
    Hull.Has E (localNames i M) W C (act (act (extended i M f g) x) y) := by
  let a := (Guard.read s).namesTy
  let c := (localWords s.source).namesTy
  let u := use a c (use a (queryType s.source) h.ask x₀) y₀
  let v := use a c h.old y₀
  have p := r.ask (.refl _) x₀ x₁ (.refl _) y₀ y₁
  have q := r.old (.refl _) y₀ y₁
  have d := r.join (.refl _) u p (.refl _) v q
  exact Survey.Dates.transfer d
    ((joinBeta s u v).thenEq (extension s h.ask h.old x₀ y₀).rev)

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把实际任务的扩充式作为名单量词收取。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def recordBook (i : Nat) (M : Room X) (π : Place.Row X) (p : World X) (f T : Obj X)
    (b₀ : Field (X × Term)) (o : Family X) (W V A C D : Obj X) :=
  clerk M p.field (p.route π) (asked i M π p f) T b₀ o W V A C D

theorem scope (s : View E i i M N π)
    (h : Survey.Dates.Inputs E i M g f (Outer.join i M) t)
    (r : Loaded E i M W A C g f (Outer.join i M) t) :
    ScopedPair E i M W A A C (candidates i M) (candidates i M) (extended i M f g) := by
  intro Y L m x j x₀ x₁ Z K n y l y₀ y₁
  let k := j.comp l
  have h₁ := h.pull k
  have r₁ := r.pull k
  have c : Outer.join i M ∘ (m ∘ n) = Outer.join i (M.to (m ∘ n)) := rfl
  rw [c] at h₁ r₁
  obtain ⟨u,u₀,e⟩ := x₁
  rw [actMove, show (extended i M f g ∘ m) ∘ n = extended i M f g ∘ (m ∘ n) from rfl, extendMove]
  exact scopedAt (s.pull k) h₁ r₁ (x₀.pull l) ⟨_,u₀.pull l,e.pull l⟩ y₀ y₁

theorem plan (s : Valid E i M a π p)
    (h : Survey.Dates.Inputs E i M p.prior f (Outer.join i M) t)
    (r : Loaded E i M W A C p.prior f (Outer.join i M) t) :
    Banner.Tasks E i (recordBook i M π p f T b₀ o W V A C D₀) p.test
      (extended i M f p.prior) := by
  refine ⟨extendedAt s.view (read s.view).namesTy h.ask s.prompt,?_,s.small,s.rising,rfl⟩
  exact scope s.view h r

theorem allSlots (h : Built E i b) :
    Survey.Dates.Entries E i b.width b.names (candidates i b.base) (Banner.sheet i b) :=
  ⟨Banner.sheetAt h,fun j => Banner.sheetSlots h j⟩

theorem owe (g : Banner.Stands E i b d π H (extended i b.base f y)) :
    Owed E i b.base d π H b.width b.names f y (Banner.sheet i b) := by
  intro Y L m x r x₀ Z K n a σ w j a₀ q w₀ h e
  exact g r x₀ j a₀ q w₀ h e

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 原补证和收集证书在同一守卫上合取。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def receipt (i : Nat) (M : Room X) (W A : Obj X) (B : Code (l+2)) :=
  Recite.insight i M (Outer.domain i M W A) (Recite.certificate B)

def bound (i : Nat) (M : Room X) (W A f y : Obj X) (B : Code (l+2)) :=
  meetName i M (serves i M W A f y) (receipt i M W A B)

theorem receiptAt (s : View E i i M N π)
    (b : Branches E i W V A C (localNames i M)) (B : Code (l+2)) :
    TermAt E (receipt i M W A B) (localNames i M) :=
  Recite.insightTyped s.source
    (make (localWords s.source).namesTy b.base.small
      (ignoreAt b.base.small (localWords s.source).namesTy (emptyAt (localWords s.source).syntaxTy))
      b.names)
    (Recite.certificate B)

theorem together (s : View E i i M d.room π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (b : Condition E i M d π H g t x)
    (r : Recite.Secured E i M d π y) :
    Condition E i M d π H g t (meetName i M x y) := by
  intro Y L m a σ w z a₀ u w₀ h n
  rw [meetMove]
  apply (readMeet ((s.pull z).compose u.view) (x₀.pull z) (y₀.pull z) w₀).mpr
  constructor
  · exact b z a₀ u w₀ h n
  · exact r z a₀ u (.refl _) w₀

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同一保守扩张上的带条件全答与域内收集。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def Prepaid (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X)
    (p : World X) (W A f : Obj X) (B : Code (l+2)) :=
  ∃ e σ τ y, Ground E i e ∧ Enlarges E i p.field e σ τ ∧
    Survey.Dates.Entries E i W A (candidates i M) y ∧
    Condition E i M e (Place.raw σ (p.route π)) (Place.raw σ p.test)
      p.prior y (bound i M W A f y B)

variable {B : Code (l+2)}
theorem prepaid (s : Valid E i M a π p)
    (h : Survey.Dates.Inputs E i M p.prior f (Outer.join i M) t)
    (j : Loaded E i M W A C p.prior f (Outer.join i M) t)
    (v : Assembled E i (recordBook i M π p f T b₀ o W V A C D₀) c₁ D₁ σ)
    (u : let b := recordBook i M π p f T b₀ o W V A C D₀
         EveryInstance E i i (localNames i M) c₁.room (tableValues i b c₁) B
           (Recite.rosterName i b)) :
    Prepaid E i M π p W A f B := by
  let b := recordBook i M π p f T b₀ o W V A C D₀
  let k := v.lamp.ready.booklet
  let r := k.book.names.toBranches
  let w := r.base.small
  let z := allSlots k
  obtain ⟨e,d,q,t,u₀⟩ := Banner.joint v u (plan s h j)
  let g := q.down
  let x := s.view.compose g.view
  have l : Owed E i M e (Place.raw c₁.home (p.route π)) (Place.raw c₁.home p.test)
      W A f p.prior (Banner.sheet i b) := owe (b:=b) (f:=f) (y:=p.prior) u₀
  refine ⟨e,c₁.home,_,_,d,q,z,?_⟩
  exact together x (servesAt x w r.names h.ask z.typed) (receiptAt x r B)
    (Owed.full l x w r.names h.ask h.old z.typed (rawGrows g.view s.rising)) t

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 原场的真实全答同时得到带参域和一项域内收集的凭据。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem allocate (s : Valid E i M a π p) (P : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : All E i M a π p (candidates i M) (script i M P ρ))
    (v : Ready E i (candidates i M) t) (B : Code (l+2)) :
    ∃ W V A C, Branches E i W V A C (localNames i M) ∧
      Recorded E i W V A (candidates i M) t ∧
      Prepaid E i M π p W A (script i M P ρ) B := by
  let k := inputs s P h
  obtain ⟨T,b,o,W,V,A,C,D,d,e,g,r,j,t₀,z⟩ :=
    everyReal s.localSite s.view v (All.team u s (Guard.read s.view).namesTy k.ask)
      k (sound i M) B
  refine ⟨_,_,_,_,r.names.toBranches,t₀,?_⟩
  exact prepaid (V:=V) (T:=T) (b₀:=b) (o:=o) (D₀:=D) s k j z.1 z.2

theorem reserve (s : Valid E i M a π p) (P : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : All E i M a π p (candidates i M) (script i M P ρ)) (B : Code (l+2)) :
    ∃ W V A C, Branches E i W V A C (localNames i M) ∧
      Inscribed E i M W A ρ ∧
      Prepaid E i M π p W A (script i M P ρ) B := by
  let d := (Guard.read s.view).namesTy
  obtain ⟨q,q₀⟩ := emptyReply d
  obtain ⟨y,y₀,_,k⟩ := arguments d q₀ h
  obtain ⟨W,V,A,C,b,t,g⟩ := allocate s P h u y₀ B
  exact ⟨_,_,_,_,b,fun v => (k v).register t,g⟩

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 一处真实外场同时出现的域、全答、收集证书。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem boundMove (i : Nat) (M : Room X) (W A f y : Obj X) (B : Code (l+2)) (m : Y → X) :
    bound i M W A f y B ∘ m =
      bound i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) B := by
  unfold bound receipt
  rw [meetMove,servesMove,Recite.insightMove,domainMove]

theorem splitMeet (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (c : Live E i M π p (meetName i M x y)) :
    Live E i M π p x ∧ Live E i M π p y := by
  constructor
  · intro Y L m d σ w r d₀ h w₀ z
    have t := c r d₀ h w₀ z
    rw [meetMove] at t
    exact ((readMeet ((s.view.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).1
  · intro Y L m d σ w r d₀ h w₀ z
    have t := c r d₀ h w₀ z
    rw [meetMove] at t
    exact ((readMeet ((s.view.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).2

structure Actual (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Grid X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Code (l+2)) (w W V A C : Obj X) : Prop where
  shape : Branches E i W V A C (localNames i M)
  args : Inscribed E i M W A ρ
  domain : TransitiveDomain E i (i+1) (localNames i M) N G (Outer.domain i M W A) ρ
  answers : AllSolved E i (i+1) (localNames i M) N G R
    (Outer.domain i M W A) (Outer.domain i M W A) w
  collected : Recite.Meant E i (i+1) (localNames i M) N G
    (Recite.certificate B) (Recite.unitEnv (Outer.domain i M W A)) w

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在实际代表位置上把两个现场读数分别还原为原句。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {B : Code (l+2)}
theorem actualAt (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E c.room w)
    (b : Valid E i M a π p) (e : Step E i M a π p (c.entry w) σ)
    (z : Live E i M π p (bound i M W A f y B)) :
    Actual E i M c.room G R ρ B w W V A C := by
  let m := s.positions.actual w₀
  let x₀ := servesAt b.view v.base.small v.names h y₀.typed
  let t₀ := receiptAt b.view v B
  obtain ⟨hx,ht⟩ := splitMeet b x₀ t₀ z
  have d : TransitiveDomain E i (i+1) (localNames i M) c.room G (Outer.domain i M W A) ρ :=
    House.bundle s.names (s.lit b.origin.source) v h₀ g
  refine ⟨v,g,d,s.closed v h y₀ q₀ p₀ w₀ (e.force b m (liveForce b x₀ hx)),?_⟩
  exact (s.matrix (Recite.certificate B) (Recite.unitAt d.typed) w₀).mp
    (e.force b m (liveForce b t₀ ht))

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把拒绝所有共同解的假设用于任何已抵达的外场解。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def Blocked (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Grid X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Code (l+2)) (w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
    Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      Actual L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B v W V A C →
      Halt L (N.to m) v

variable {B : Code (l+2)}
theorem Blocked.pull (b : Blocked E i M N G R ρ B w) (r : Arrow L E m) :
    Blocked L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B (w ∘ m) :=
  fun u => b (r.comp u)

theorem Blocked.impossible (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E c.room w)
    (z : Blocked E i M c.room G R ρ B w)
    (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u : Live E i M π p (bound i M W A f y B)) : Stop E i M π p := by
  obtain ⟨t,t₀,r,j,l⟩ := s.positions.advance w₀ b e
  apply l
  exact z (.refl _) t₀ r (actualAt s v h y₀ q₀ p₀ h₀ g t₀ b j u)

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 只在到达的位置调用带收集标记的拒绝。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Coexist

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {B : Code (l+2)}
theorem Blocked.refute (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E c.room w) (z : Blocked E i M c.room G R ρ B w)
    (b : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ) :
    Refute E i M a π p (bound i M W A f y B) := by
  intro Y L m t τ r d k u
  rw [boundMove] at u
  exact Blocked.impossible (s.pull r) (v.pull r) (h.pull r) (y₀.pull r) (q₀.pull r)
    (p₀.pull r) (h₀.pull r) (pullInscribed g r) (w₀.pull r) (Blocked.pull z r)
    d ((e.pull r).compose k ((s.positions.actual w₀).pull r) (b.pull r) d) u

end Coexist
end VTree.Guard.Outer

end IIR.Mahlo

end

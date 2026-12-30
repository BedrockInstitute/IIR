import IIR.Transfer.Part08

set_option autoImplicit false

section
/-! 每条先选定的标准分离实例均在同一个域中成立，参数在域形成后取。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Relativized
open Recite

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

theorem sliceWorks (p : Code (k+1)) : Reliable (subset p) (Imprint.slice p) := by
  intro X E i j M N D ρ w W V A C s e w₀
  let η := ρ ∘ Fin.succ
  let y := ρ 0
  have h : Env E i (localNames i M) η := fun t => e t.succ
  have z : ρ = SetLogic.cons y η := by
    funext t
    cases t using Fin.cases <;> rfl
  rw [z]
  exact sliceRow s p h (e 0) w₀

theorem sliceActual {S : List Imprint.Index}
    (h : Setting E i j M N D W V A C) (t : Imprint.Intact E i M W A S) (w₀ : Here E N w)
    (p : Code (k+1)) (a : (⟨k,p⟩ : Imprint.Index) ∈ S) :
    Meant E i j (localNames i M) N D (envelope (subset p)) (unitEnv (domain i M W A)) w :=
  grant h (Imprint.sliceMethod p) (t.filters ⟨k,p⟩ a) (sliceWorks p) w₀

end Relativized
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 子域限制后的纯存在式，同其原矩阵在一次实域内有解等价。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def search (d : Fin l) (r : SetLogic.Ren k l) (b : Code (k+1)) :=
  Code.seek d (clip d.succ (SetLogic.up r) b)

theorem searchOf (d : Fin l) (r : SetLogic.Ren k l) (b : Code (k+1)) :
    Bounded.formula (search d r b) =
      SetLogic.restrict d (SetLogic.ren r (.ex (Bounded.formula b))) := by
  rw [search,Bounded.formula,clipOf]
  rfl

theorem answer (h : Based E i j F N D d₁ g₁ η w) (b : Code (k+1)) :
    Meant E i j F N D (search d₁ g₁ b) η w ↔
      Meant E i j F N D (.seek d₁ (Recite.relabel (SetLogic.up g₁) b)) η w := by
  let s := h.s
  constructor
  · intro z
    refine z.choose s h.env h.here (Meant.valid s h.env _) ?_
    intro Y L m v x r v₀ e x₀ u q
    rw [Bounded.shiftVal]
    let t := h.jump r v₀ e
    refine Meant.item t.s t.env v₀ x₀ u ?_
    rw [Meant,rewire,SetLogic.cons_up]
    exact (apart t b (exactClip b) x₀ u).mp q
  · intro z
    refine z.choose s h.env h.here (Meant.valid s h.env _) ?_
    intro Y L m v x r v₀ e x₀ u q
    rw [Bounded.shiftVal]
    let t := h.jump r v₀ e
    rw [Meant,rewire,SetLogic.cons_up] at q
    refine Meant.item t.s t.env v₀ x₀ u ?_
    exact (apart t b (exactClip b) x₀ u).mpr q

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同域全答的原式编码。两个全答变量在主体内前置，以下各参数沿用原位置。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def ask (d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :=
  Recite.each d (search d.succ (SetLogic.up r) P)

theorem askOf (d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :
    Bounded.formula (ask d r P) =
      SetLogic.restrict d (SetLogic.ren r (.all (.ex (Bounded.formula P)))) := by
  rw [ask,formulaAll,searchOf]
  rfl

theorem asked (h : Based E i j F N D d₁ g₁ η w) (P : Code (k+2)) :
    Meant E i j F N D (ask d₁ g₁ P) η w ↔
      AllSolved E i j F N D (Bounded.binary i j F N D P (η ∘ g₁)) (η d₁) (η d₁) w := by
  rw [← readColumn h.s h.env h.here P g₁ d₁ d₁]
  constructor
  · intro u
    refine Meant.all h.s h.env h.here ?_
    intro Y L m v x r v₀ g x₀ x₁
    let t := h.jump r v₀ g
    let q := (u.push h.s h.env h.here r v₀ g).member t.s t.env t.here x₀ x₁
    exact (answer (t.more x₀ x₁) P).mp q
  · intro u
    refine Meant.all h.s h.env h.here ?_
    intro Y L m v x r v₀ g x₀ x₁
    let t := h.jump r v₀ g
    let q := (u.push h.s h.env h.here r v₀ g).member t.s t.env t.here x₀ x₁
    exact (answer (t.more x₀ x₁) P).mpr q

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 将域内收集的前件交给同原来的域内全答。唯一增加的限制由 x 是域中成员和传递性消去。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def prior (x d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :=
  Recite.each d (Recite.into (.mem 0 x.succ) (search d.succ (SetLogic.up r) P))

theorem priorOf (x d : Fin l) (r : SetLogic.Ren k l) (P : Code (k+2)) :
    Bounded.formula (prior x d r P) =
      SetLogic.restrict d (SetLogic.ball x (.ex (SetLogic.ren (SetLogic.up (SetLogic.up r)) (Bounded.formula P)))) := by
  rw [prior,formulaAll,formulaInto,searchOf]
  rfl

theorem recastPrior (h : Based E i j F N D d₁ g₁ η w) (P : Code (k+2))
    (e : Has E (member i j F N D (η x₁) (η d₁)) w)
    (z : Meant E i j F N D (prior x₁ d₁ g₁ P) η w) :
    Meant E i j F N D (Recite.column P g₁ x₁ d₁) η w := by
  refine Meant.all h.s h.env h.here ?_
  intro Y L m v y r v₀ g y₀ y₁
  let t := h.jump r v₀ g
  let u := (h.s.memberAt (h.env x₁) (h.env d₁)).move r (h.here.pull r) v₀ g (e.pull r)
  let a := h.down r v₀ y₀ (t.env x₁) u y₁
  let b := (z.push h.s h.env h.here r v₀ g).member t.s t.env v₀ y₀ a
  exact (answer (t.more y₀ a) P).mp (b.mp t.s (t.env.more y₀) v₀ y₁)

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 见证集合 y 中的每个答复原式已受 y 限制。外层只需再一次限量存在。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

theorem rewriteTwice {n : Nat} (f : SetLogic.Ren l n) (r : SetLogic.Ren k l) (P : Code k) :
    Recite.relabel f (Recite.relabel r P) = Recite.relabel (f ∘ r) P := by
  induction P generalizing l n with
  | mem => rfl
  | deny _ h => simp only [Recite.relabel,h]
  | meet _ _ a b => simp only [Recite.relabel,a,b]
  | seek _ p h =>
    simp only [Recite.relabel,h,SetLogic.up_comp]
    rfl

def small (P : Code (k+2)) :=
  Recite.column P SetLogic.shift₂ (Fin.succ 0) 0

def store (P : Code (k+2)) :=
  search (l:=k+2) (Fin.succ 0) (SetLogic.up Fin.succ) (small P)

theorem storeOf (P : Code (k+2)) :
    Bounded.formula (store P) =
      SetLogic.restrict (Fin.succ 0)
        (SetLogic.ren (SetLogic.up Fin.succ) (.ex
          (SetLogic.ball 1 (SetLogic.bex 1 (SetLogic.ren (SetLogic.up (SetLogic.up SetLogic.shift₂)) (Bounded.formula P)))))) := by
  rw [store,searchOf,small,Recite.column,formulaAll,Bounded.formula,Recite.slot,Relativized.renamed]
  rfl

theorem unpack (P : Code (k+2)) :
    Recite.relabel (SetLogic.up (SetLogic.up Fin.succ)) (small P) = Recite.found P := by
  unfold small Recite.found Recite.column Recite.each Recite.slot
  simp only [Recite.relabel,rewriteTwice,SetLogic.up_comp]
  rfl

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 原 SetLogic.collect 的且仅其限制版句法，含全称闭包。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def trigger (P : Code (k+2)) :=
  prior (l:=k+2) 0 (Fin.succ 0) SetLogic.shift₂ P

def row (P : Code (k+2)) := Recite.into (trigger P) (store P)
def clause (P : Code (k+2)) := Recite.each 0 (row P)
def exactCode (P : Code (k+2)) := foldCode (clause P)

def before (A : SetLogic.F (k+2)) :=
  SetLogic.ball (n:=k+1) 0 (.ex (SetLogic.ren (SetLogic.up (SetLogic.up Fin.succ)) A))

def after (A : SetLogic.F (k+2)) :=
  SetLogic.F.ex (n:=k+1) (SetLogic.ball 1 (SetLogic.bex 1 (SetLogic.ren (SetLogic.up (SetLogic.up SetLogic.shift₂)) A)))

theorem triggerOf (P : Code (k+2)) :
    Bounded.formula (trigger P) =
      SetLogic.restrict (Fin.succ 0) (SetLogic.ren (SetLogic.up Fin.succ) (before (Bounded.formula P))) := by
  rw [trigger,priorOf]
  unfold before
  rw [SetLogic.ball,SetLogic.ball,SetLogic.ren,SetLogic.ren,SetLogic.ren,SetLogic.ren,SetLogic.ren_comp,
    SetLogic.up_comp,SetLogic.up_comp]
  rfl

theorem rowOf (P : Code (k+2)) :
    Bounded.formula (row P) =
      SetLogic.restrict (Fin.succ 0) (SetLogic.ren (SetLogic.up Fin.succ)
        (SetLogic.imp (before (Bounded.formula P)) (after (Bounded.formula P)))) := by
  rw [row,formulaInto,triggerOf,storeOf,SetLogic.imp,SetLogic.imp,SetLogic.ren,SetLogic.ren_neg,
    SetLogic.restrict,restrictNo]
  rfl

theorem clauseOf (P : Code (k+2)) :
    Bounded.formula (clause P) = Tower.limit (SetLogic.collect (Bounded.formula P)) := by
  rw [clause,formulaAll,rowOf]
  rfl

theorem exactCodeOf (P : Code (k+2)) :
    Bounded.formula (exactCode P) =
      SetLogic.restrict 0 (SetLogic.embed (SetLogic.close (SetLogic.collect (Bounded.formula P)))) := by
  rw [exactCode,foldOf _ (clauseOf P)]
  have e : (Fin.succ : SetLogic.Ren 0 1) = Fin.elim0 := by funext x;exact Fin.elim0 x
  unfold Tower.limit SetLogic.wk
  rw [e]
  rfl

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同一账上从收集证书换至原收集闭句。输入集合 x 只作实际相对成员，不要求其实地址。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

theorem shift (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2))
    (e : Env E i F ρ) (w₀ : Here E N w) (a : TogetherIn E i j F N D z ρ w)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x z) w)
    (q : Meant E i j F N D (Recite.account P) (SetLogic.cons x (SetLogic.cons z ρ)) w)
    (v : Meant E i j F N D (trigger P) (SetLogic.cons x (SetLogic.cons z ρ)) w) :
    Meant E i j F N D (store P) (SetLogic.cons x (SetLogic.cons z ρ)) w := by
  let b := (e.more z₀).more x₀
  have u : Based E i j F N D (Fin.succ 0) SetLogic.shift₂
      (SetLogic.cons x (SetLogic.cons z ρ)) w := ⟨s,b,w₀,h,a⟩
  have m := recastPrior (x₁:=0) u P x₁ v
  have n := q.mp s b w₀ m
  have r : Based E i j F N D (0 : Fin (k+1)) (Fin.succ : SetLogic.Ren k (k+1))
      (SetLogic.cons z ρ) w := ⟨s,e.more z₀,w₀,h,a⟩
  apply (answer (r.more x₀ x₁) (small P)).mpr
  rw [unpack]
  exact n

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 对每个输入 x 和其后每次前件的成功，在同一域执行原式。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

theorem fromRecord (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2))
    (e : Env E i F ρ) (w₀ : Here E N w) (p : TogetherIn E i j F N D z ρ w)
    (q : Meant E i j F N D (Recite.ledger P) (SetLogic.cons z ρ) w) :
    Meant E i j F N D (clause P) (SetLogic.cons z ρ) w := by
  refine Meant.all s (e.more z₀) w₀ ?_
  intro Y L m v x r v₀ t x₀ x₁
  have b := (q.push s (e.more z₀) w₀ r v₀ t).member
    (s.pull r) ((e.more z₀).pull r) v₀ x₀ x₁
  rw [Bounded.consChange] at b ⊢
  let u := ((e.pull r).more (z₀.pull r)).more x₀
  refine Meant.intro (s.pull r) u v₀ ?_
  intro Z K n y a y₀ g d
  let k := r.comp a
  let f := s.site.chain k (w₀.pull k) (v₀.pull a) y₀ (t.pull a) g
  let x₂ := ((s.pull r).memberAt x₀ (z₀.pull r)).move a (v₀.pull a) y₀ g (x₁.pull a)
  have c := b.push (s.pull r) u v₀ a y₀ g
  rw [Bounded.consChange,Bounded.consChange] at c d ⊢
  exact shift (s.pull k) (z₀.pull k) (fun q => h (k.comp q)) P (e.pull k) y₀
    (p.later s e z₀ w₀ k y₀ f) (x₀.pull a) x₂ c d

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 同一处的全称闭包可按真实成员参数逐个下传。步骤只诉诸其后继，不要求全场先成立。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def Reissue (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X)
    (z : Obj X) (C B : Code (k+1)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {η : Fin k → Obj Y},
    Arrow L E m → Here L (N.to m) v → Env L i (F ∘ m) η →
      TogetherIn L i j (F ∘ m) (N.to m) (D ∘ m) (z ∘ m) η v →
      Meant L i j (F ∘ m) (N.to m) (D ∘ m) C (SetLogic.cons (z ∘ m) η) v →
      Meant L i j (F ∘ m) (N.to m) (D ∘ m) B (SetLogic.cons (z ∘ m) η) v

theorem up {C B : Code (k+2)} (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Reissue E i j F N D z C B) :
    Reissue E i j F N D z (Recite.wrap C) (Recite.wrap B) := by
  intro Y L m v θ r v₀ p d q
  let e := p.more (z₀.pull r)
  refine Meant.all (s.pull r) e v₀ ?_
  intro Z K n u y a u₀ g y₀ j₀
  have t := (q.push (s.pull r) e v₀ a u₀ g).member (s.pull (r.comp a))
    (e.pull a) u₀ y₀ j₀
  rw [Meant,Bounded.consChange,rewire,swapAt] at t ⊢
  let x := d.later (s.pull r) p (z₀.pull r) v₀ a u₀ g
  exact h (r.comp a) u₀ ((p.pull a).more y₀) (TogetherIn.more x j₀) t

theorem reissue {C B : Code (k+1)} (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E N w) (h : Reissue E i j F N D z C B)
    (v : Meant E i j F N D (foldCode C) (unitEnv z) w) :
    Meant E i j F N D (foldCode B) (unitEnv z) w := by
  induction k with
  | zero =>
    exact h (.refl E) (η:=Fin.elim0) w₀ (fun z => Fin.elim0 z) (fun z => Fin.elim0 z) v
  | succ k ih => exact ih (up s z₀ h) v

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在真实储录的同一子域上得到原语法的收集实例。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

theorem certifies (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2)) (w₀ : Here E N w)
    (b : Meant E i j F N D (certificate P) (unitEnv z) w) :
    Meant E i j F N D (exactCode P) (unitEnv z) w := by
  refine reissue s z₀ w₀ ?_ b
  intro Y L m v η r v₀ e a
  exact fromRecord (s.pull r) (z₀.pull r) (fun t => h (r.comp t)) P e v₀ a

theorem fromActual {p₂ : Code (l+2)} (s : Sense E i (i+1) (localNames i M) N D) (w₀ : Here E N w)
    (h : Coexist.Actual E i M N D R ρ p₂ w W V A C) :
    Meant E i (i+1) (localNames i M) N D (exactCode p₂) (unitEnv (domain i M W A)) w :=
  certifies s h.domain.typed h.domain.transitive p₂ w₀ h.collected

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 保持传递域的位置，外加每个参数的真实成员义务。 -/

namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Tax
open Recite Relativized

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}

variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def root (k : Nat) : SetLogic.Ren 1 (k+1) := fun _ => 0

theorem rootAt (z : Obj X) (ρ : Fin k → Obj X) :
    SetLogic.cons z ρ ∘ root k = unitEnv z := by
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ v => exact Fin.elim0 v

theorem insideRoot (k : Nat) (L : SetLogic.Fragment) :
    SetLogic.ren (root k) (SetLogic.inside 0 L) = SetLogic.inside 0 L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [SetLogic.inside,SetLogic.inside,SetLogic.ren,renRestrict,SetLogic.ren_embed,ih]
    rfl

def retain : {k : Nat} → SetLogic.Ren k l → Fin l → Code l → Code l
  | 0, _, _, q => q
  | _+1, r, d, q => .meet (.mem (r 0) d) (retain (r ∘ Fin.succ) d q)

theorem retainOf (r : SetLogic.Ren k l) (d : Fin l) (q : Code l) :
    Bounded.formula (retain r d q) = SetLogic.parameters r d (Bounded.formula q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [retain,Bounded.formula,ih,SetLogic.parameters]
    rfl

theorem sticks (s : Sense E i j F N D) (e : Env E i F η)
    (w₀ : Here E N w) (r : SetLogic.Ren k l) (d : Fin l)
    (q : Code l) (t : TogetherIn E i j F N D (η d) (η ∘ r) w)
    (p : Meant E i j F N D q η w) :
    Meant E i j F N D (retain r d q) η w := by
  induction k with
  | zero => exact p
  | succ k ih =>
    refine (Relativized.joined s e w₀ _ _).mpr ⟨t 0,?_⟩
    exact ih (r ∘ Fin.succ) (fun b => t b.succ)

end Tax
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任意保守投影上的一级展示，把所有旧名的像登记为一座真实传递域。 -/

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

structure Display (E : Base X) (i j : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (c : Table X) (G : Grid X) (F : Obj X) (N : Room X) (D : Grid X)
    (σ : Place.Row X) (A V t : Obj X) : Prop where
  seen : Interpretation E i M a π c G
  shape : Shift E i (i+1) j (localNames i M) F c.room N G D σ A V
  path : Reserved E (i+1) j c.room N σ
  lit : Lit E F N D t

namespace Display
variable (s : Display E i j M a π c G F N D σ A V t)
include s

theorem pull (r : Arrow L E m) :
    Display L i j (M.to m) (a.to m) (π ∘ m) (c.to m) (G ∘ m) (F ∘ m)
      (N.to m) (D ∘ m) (σ ∘ m) (A ∘ m) (V ∘ m) (t ∘ m) :=
  ⟨s.seen.pull r,s.shape.pull r,s.path.pull r,s.lit.pull r⟩

theorem based (e : Env E i (localNames i M) ρ) (w₀ : Here E N w) :
    Relativized.Based E (i+1) j F N D 0 Fin.succ
      (SetLogic.cons (residence i (localNames i M) F t V) (Bounded.image V ρ)) w := by
  refine ⟨s.shape.target,(e.imageAt s.shape).more (s.shape.occupants s.lit).code,w₀,?_,?_⟩
  · intro Y L m v x y r v₀ x₀ y₀ d
    exact (s.shape.pull r).transitive (s.lit.pull r) y₀ x₀ v₀ d
  · intro l
    exact s.shape.enter s.lit (e l) w₀
end Display

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 把目标域中的二段全答限制到旧名的像。全称输入和存在输出都走旧名地址。 -/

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

def testing (N : Room X) (T V : Obj X) (R : Place.Matrix X) : Grid X :=
  fun u x => someAt N T (crossing R V (hold x)) u

theorem testAt (s : Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) :
    Moves E c.room N σ (i+1) (i+1) j (candidates i M)
      (solutions c.room (candidates i M) (Bounded.binary i (i+1) (localNames i M) c.room G P ρ))
      (testing N (candidates i M) V (Bounded.binary (i+1) j F N D P (Bounded.image V ρ))) := by
  let f := Bounded.reflects s.shape s.path P e
  refine ⟨s.seen.names.namesTy,?_⟩
  intro Y L m x r x₀
  exact (s.path.pull r).someRow ((f.pull r).moves x₀) (Nat.le_refl _)

theorem tested (s : Display E i j M a π c G F N D σ A V t) (P : Code (k+2))
    (e : Env E i (localNames i M) ρ) (w₀ : Here E N w)
    (h : AllSolved E (i+1) j F N D (Bounded.binary (i+1) j F N D P (Bounded.image V ρ))
      (residence i (localNames i M) F t V) (residence i (localNames i M) F t V) w) :
    Has E (gather (candidates i M)
      (testing N (candidates i M) V (Bounded.binary (i+1) j F N D P (Bounded.image V ρ)))) w := by
  let f := Bounded.reflects s.shape s.path P e
  apply (testAt s P e).second.bring w₀
  intro Y L m x r x₀
  let v₀ := w₀.pull r
  let d := s.shape.pull r
  exact (f.pull r).candidates x₀ (s.lit.pull r) v₀
    (h r v₀ (s.shape.target.site.stay r v₀) (d.map x₀) (d.enter (s.lit.pull r) x₀ v₀))

end Speech
end VTree.Guard.Outer

end IIR.Mahlo

end

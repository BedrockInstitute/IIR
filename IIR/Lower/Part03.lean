import IIR.Lower.Part02

set_option autoImplicit false

section
/-! 给定高一层的实际旧名域，任一标准分离和收集实例都在同一原点满足。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Circle
open Coexist Imprint Relativized
open Speech Tower.Valid
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem entry (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) c.room N σ) (w₀ : Here E N w)
    (S : List Index) (B : Folio.Data) :
    Paid (point r.target w₀) (universeAt s r w₀) S B := by
  let g := display s r
  let d := universeAt s r w₀
  refine ⟨Estate.truth r.target w₀ d (basicOf 0) (Estate.initial g w₀),
    Estate.truth r.target w₀ d literalPair (Estate.supply g pairMethod pairWorks w₀),
    Estate.truth r.target w₀ d literalUnion (Estate.supply g joinMethod unionWorks w₀),?_,?_⟩
  · rintro ⟨k,P⟩ _
    exact Estate.truth r.target w₀ d (literalSep P)
      (Estate.supply g (sliceMethod P) (sliceWorks P) w₀)
  · rintro ⟨k,P⟩ _
    exact Estate.truth r.target w₀ d (Tax.exactCodeOf P) (Estate.collects g P w₀)

def Complete (v : Tower.World) (d : v.D) :=
  Tower.At v (fun _ : Fin 1 => d) (SetLogic.inside 0 []) ∧
    ∀ {H}, RecursiveMahlo.KPM H → WithinAxiom v d H

theorem complete (s : Interpretation E i M a π c G)
    (r : Reserved E (i+1) (i+1) c.room N σ) (w₀ : Here E N w) :
    Complete (point r.target w₀) (universeAt s r w₀) := by
  refine ⟨(entry s r w₀ [] []).basic,?_⟩
  intro H h
  cases h with
  | base h =>
    obtain ⟨S,B,t⟩ := Tower.Valid.one h
    exact t (entry s r w₀ S B)
  | reflect L B h =>
    exact (Tower.Segment.Matching.closeOff _ _ _).mpr (Column.reflects s r w₀ L h)

end Circle
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 一次升域带走指定有界式的全体实参。在新点上，每个实参都是同一座满足全 KPM 的实域的成员。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Circle
open Coexist Imprint Relativized
open Speech Tower.Valid
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Trail
theorem reach (v : Tower.World) {B : SetLogic.F k} (g : SetLogic.Matrix B)
    (ρ : v.args k) (q : Tower.At v ρ B) :
    ∃ (u : Tower.World) (z : u.D) (η : u.args k),
      u.height = v.height + 2 ∧ (u.endAt → v.endAt) ∧
      Complete u z ∧ Tower.Within u z η ∧ Tower.At u η B := by
  obtain ⟨Q,rfl⟩ := Bounded.reify g
  obtain ⟨M,_,_,c,_,_,δ,s,w₀,r,e,h⟩ :=
    startProbe v ρ Q ((Tower.matrixAt (Tower.blank Tower.flat) v ρ Q).mp q)
  let d := display s (seated s.positions.site)
  let u := point s.positions.site w₀
  let η : u.args k := fun j => ⟨_,d.shape.map (e j)⟩
  refine ⟨u,universeAt s (seated s.positions.site) w₀,η,rfl,r,
    complete s (seated s.positions.site) w₀,?_,?_⟩
  · exact fun j => d.shape.enter d.lit (e j) w₀
  · exact (Tower.matrixAt (Tower.blank Tower.flat) u η Q).mpr (passOn d w₀ Q e h)

end Circle
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 任意一座完整域同时给出每一张有限 KPM 表。相邻层附带真实的成员。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

theorem principal (t : Complete w d) (S : Part) :
    At w (fun _ : Fin 1 => d) (insidePart 0 S) := by
  induction S with
  | nil => exact t.1
  | cons x S h =>
    rw [insidePart,atBoth]
    exact ⟨t.2 x.property,h⟩

theorem level (S : Part) (n : Nat) : Matrix (many S n) := by
  induction n with
  | zero => exact RecursiveMahlo.bounded _ _
  | succ n h => exact .both (RecursiveMahlo.bounded _ _) (.some (h.rename _))

theorem keepBelow (d : w.D) (P : SetLogic.F 1) (x : w.D)
    (h : At w (fun _ => x) P) (p : inside w x d) :
    At w (fun _ : Fin 1 => d) (bex 0 (ren (fun _ => 0) P)) := by
  rw [atBex]
  intro v r t
  refine t (.stay _) (send r x) (persist r p) ?_
  rw [atRename]
  exact pushAt (A:=P) (ρ:=fun _ => x) r h

def register (P : F 1) (Q : F k) : F (k+1) :=
  .and (ren (fun _ => 0) P) (ren Fin.succ Q)

theorem registerAt (w : World) (d : w.D) (ρ : w.args k) (P : F 1) (Q : F k) :
    At w (cons d ρ) (register P Q) ↔
      At w (fun _ => d) P ∧ At w ρ Q := by
  rw [register,atBoth,atRename,atRename]
  exact Iff.rfl

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 每次增加两级宇宙，保留旧有界式。在同一个新点得到任意固定有限张 KPM 公理的任意外部有限高度成员链。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

theorem joint (w : World) (a : Matrix A) (ρ : w.args k) (p : At w ρ A)
    (L : Part) (n : Nat) :
    ∃ (u : World) (d : u.D) (η : u.args k),
      u.height = w.height + 2 + 2*n ∧ (u.endAt → w.endAt) ∧
      Complete u d ∧ Within u d η ∧ At u (fun _ => d) (many L n) ∧ At u η A := by
  induction n with
  | zero =>
    obtain ⟨u,d,η,a,b,c,g,t⟩ := Circle.reach w a ρ p
    exact ⟨u,d,η,a,b,c,g,principal c L,t⟩
  | succ n ih =>
    obtain ⟨v,z,θ,e,r,_,_,t,h⟩ := ih
    have m : Matrix (register (many L n) A) := .both ((level L n).rename _) (a.rename _)
    obtain ⟨u,d,η,l,q,b,f,j⟩ := Circle.reach v m (cons z θ) ((registerAt ..).mpr ⟨t,h⟩)
    have i : u.height = w.height + 2 + 2 * (n+1) := by omega
    rw [← Trail.tailCons η] at j
    obtain ⟨j₀,j₁⟩ := (registerAt ..).mp j
    refine ⟨u,d,η ∘ Fin.succ,i,fun h => r (q h),b,fun t => f t.succ,?_,j₁⟩
    rw [many,atBoth]
    exact ⟨principal b L,keepBelow d (many L n) (η 0) j₀ (f 0)⟩

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 只改小深度和缩短表。要求与上层域的成员关系保真，不需已选取一条实见证链。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

def Current (w : World) (d : w.D) (L : Part) :=
  At w (fun _ : Fin 1 => d) (SetLogic.inside 0 []) ∧
    ∀ a ∈ L, Valid.WithinAxiom w d a.val

theorem listed (w : World) (d : w.D) (L : Part) :
    At w (fun _ : Fin 1 => d) (insidePart 0 L) ↔ Current w d L := by
  induction L with
  | nil =>
    rw [insidePart,Current]
    exact ⟨fun h => ⟨h,fun _ z => False.elim (List.not_mem_nil z)⟩,fun h => h.1⟩
  | cons a L ih =>
    rw [insidePart,atBoth,ih]
    constructor
    · rintro ⟨q,u,f⟩
      refine ⟨u,?_⟩
      intro b g
      obtain rfl|z := List.mem_cons.mp g
      · exact q
      · exact f b z
    · rintro ⟨u,f⟩
      exact ⟨f a (.head _),u,fun b g => f b (.tail _ g)⟩

theorem inheritHere (L : Part) (n : Nat) (h : At w (fun _ => d) (many L n)) :
    Current w d L := by
  apply (listed w d L).mp
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem project {L S : Part} (a : S ⊆ L) (e : l ≤ n)
    (h : At w (fun _ => d) (many L n)) :
    At w (fun _ => d) (many S l) := by
  induction l generalizing n w with
  | zero =>
    obtain ⟨b,r⟩ := inheritHere L n h
    exact (listed w d S).mpr ⟨b,fun v t => r v (a t)⟩
  | succ l ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ e)
    | succ n =>
      obtain ⟨b,r⟩ := inheritHere L (n+1) h
      rw [many,atBoth]
      refine ⟨(listed w d S).mpr ⟨b,fun v t => r v (a t)⟩,?_⟩
      rw [many,atBoth,atBex] at h
      rw [atBex]
      intro v f g
      refine h.2 f ?_
      intro u j x z t
      refine g j x z ?_
      rw [atRename]
      rw [atRename] at t
      exact ih (w:=u) (d:=x) (Nat.le_of_succ_le_succ e) t

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 在最外一座全 KPM 域内恢复每条较短的指定链要求。存在式采用实际拒绝。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

def Universal (C : F 0) :=
  ∀ {v : World} {u z : v.D}, Complete v z → inside v u z → ∀ η : v.args 0, Real v z η C

theorem basis {C : F 0} (k : KPM C) : Universal C := by
  intro v u z a _ η
  have t : η = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [t]
  exact (Segment.Matching.closeOff _ _ _).mp (a.2 k)

def Deploy (L : Part) (n : Nat) : SetLogic.AxSet := fun A =>
  Universal A ∨ ∃ S : Part, S ⊆ L ∧ ∃ k, k ≤ n ∧ A = RecursiveMahlo.demand k S

theorem spend {L : Part} (a : Complete w d)
    (h : At w (fun _ => d) (many L (n+1))) (ρ : w.args 0) :
    Real w d ρ (RecursiveMahlo.demand n L) := by
  have b : Hereditary w d := (tranAt (fun _ : Fin 1 => d) 0).mp a.1.1
  rw [many,atBoth,atBex] at h
  rw [RecursiveMahlo.demand,realEx]
  intro v r f
  refine h.2 r ?_
  intro u j x z t
  refine f j x z ((matrixAbsolute (level L n) (b.sendOn (.comp r j)) ?_).mpr ?_)
  · intro i
    cases i using Fin.cases with
    | zero => exact z
    | succ i => exact Fin.elim0 i
  rw [atRename] at t
  have e : (cons x (move j (move r (fun _ : Fin 1 => d)))) ∘ (fun _ : Fin 1 => (0 : Fin 2)) =
      cons x (move j (move r ρ)) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [e] at t
  exact t

def witness {L : Part} (a : Complete w d) (h : At w (fun _ => d) (many L (n+1)))
    (e : inside w x d) : Segment.Point (Deploy L n) where
  fieldAt := w
  domain := d
  trans := (tranAt (fun _ : Fin 1 => d) 0).mp a.1.1
  existsAt := x
  hasElement := e
  here := by
    intro C c η
    rcases c with k|⟨S,p,l,f,rfl⟩
    · exact k a e η
    · exact spend a (project p (Nat.succ_le_succ f) h) η

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 在实际登记的域内应用原推导。全称所取的名字必须是该域的真成员。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

open Segment

theorem applies (s : Point T)
    (p : SetLogic.Provable T (SetLogic.close (imp A (.all C))))
    (a : Matrix A) (b : Matrix C) (ρ : s.fieldAt.args k) (x : s.fieldAt.D)
    (g : Within s.fieldAt s.domain ρ) (f : inside s.fieldAt x s.domain)
    (t : At s.fieldAt ρ A) : At s.fieldAt (cons x ρ) C := by
  let η : s.EnvAt k := fun j => ⟨_,g j⟩
  let y : s.ObjAt := ⟨_,f⟩
  have h : (model T).Holds (w:=s) η (imp A (.all C)) :=
    Diagram.openAll (d:=model T) (A:=imp A (.all C)) (w:=s)
      (Diagram.transfer (w:=s) (honors T) p Fin.elim0) η
  have u : (model T).Holds (w:=s) η A :=
    (correct T A s η).mpr ((matrixAbsolute a s.trans g).mpr t)
  have v : (model T).Holds (w:=s) η (.all C) :=
    Diagram.applyAt (d:=model T) (w:=s) (ρ:=η) (A:=A) (B:=.all C) h u
  have q : (model T).Holds (w:=s) (cons y η) C :=
    Diagram.allAt (d:=model T) (w:=s) (ρ:=η) (B:=C) v y
  apply (matrixAbsolute b s.trans (g.more f)).mp
  have z := (correct T C s _).mp q
  have e : forget (cons y η) = cons x ρ := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [e] at z
  exact z

theorem clash {L : Part} (a : Complete w d)
    (h : At w (fun _ => d) (many L (n+1)))
    (p : SetLogic.Provable (Deploy L n) (SetLogic.close (imp A (.all C))))
    (g : Matrix A) (b : Matrix C) (η : w.args (k+1))
    (l : Within w d η) (t : At w η (Probe.blocked A C)) : w.endAt := by
  obtain ⟨u,v⟩ := (atBoth w η _ _).mp t
  let z := (atRename w η Fin.succ A).mp u
  have e : At w (cons (η 0) (η ∘ Fin.succ)) C :=
    applies (witness a h (l 0)) p g b _ _ (fun i => l i.succ) (l 0) z
  rw [Trail.tailCons] at e
  exact (atNeg w η C).mp v (.stay _) e

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 从世界中的有界反例取得足够深的实际域，在原点稳定收回结论。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

theorem tested {L : Part}
    (p : SetLogic.Provable (Deploy L n) (SetLogic.close (imp A (.all C))))
    (a : Matrix A) (b : Matrix C)
    (w : World) (ρ : w.args k) (x : w.D) (e : At w ρ A) :
    At w (cons x ρ) C := by
  apply (localDiagram.val C).stable (w:=w) (ρ:=cons x ρ)
  intro v r k₀
  let η := move r (cons x ρ)
  have e' : At v (η ∘ Fin.succ) A := pushAt (A:=A) (ρ:=ρ) r e
  have no : At v η (neg C) := (atNeg _ _ _).mpr k₀
  let f := (atBoth v η (ren Fin.succ A) (neg C)).mpr
    ⟨(atRename v η Fin.succ A).mpr e',no⟩
  obtain ⟨u,d,θ,_,q,y,g,m,t⟩ := joint v (Segment.Probe.bounded a b) η f L (n+1)
  exact q (clash y m p a b θ g t)

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 由实际推导合并所有有限表和最高需求层。母理论允许每座实取的 KPM 域都能答复的闭句。 -/

namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)
namespace Account
open Guard.Outer Circle RecursiveMahlo
open SetLogic (Matrix)

variable {w v u : World} {k n l : Nat} {d x y z : w.D} {T : SetLogic.AxSet}
variable {ρ σ : w.args k} {A B : SetLogic.F k} {P : SetLogic.F 1} {C : SetLogic.F (k+1)}

variable {Γ : SetLogic.Seq k}

theorem grow {L S : Part} (h : S ⊆ L) (e : l ≤ n)
    (p : SetLogic.Deriv (Deploy S l) Γ) : SetLogic.Deriv (Deploy L n) Γ := by
  apply p.replace
  intro H g
  apply SetLogic.ax_theorem
  rcases g with a|⟨R,b,i,c,t⟩
  · exact Or.inl a
  · exact Or.inr ⟨R,List.Subset.trans b h,i,Nat.le_trans c e,t⟩

def Allowed (T : SetLogic.AxSet) := ∀ C, T C → Universal C ∨ ∃ (L : Part) (n : Nat),
  C = RecursiveMahlo.demand n L

theorem finite (a : Allowed T) (p : SetLogic.Deriv T Γ) :
    ∃ (L : Part) (n : Nat), SetLogic.Deriv (Deploy L n) Γ := by
  induction p with
  | init A => exact ⟨[],0,.init A⟩
  | ax r =>
    rcases a _ r with t|⟨L,n,e⟩
    · exact ⟨[],0,.ax (Or.inl t)⟩
    · exact ⟨L,n,.ax (Or.inr ⟨L,by simp,n,Nat.le_refl _,e⟩)⟩
  | sub e _ h =>
    obtain ⟨L,i,t⟩ := h
    exact ⟨L,i,.sub e t⟩
  | cut A _ _ h j =>
    obtain ⟨L,i,t⟩ := h
    obtain ⟨S,l,u⟩ := j
    exact ⟨L++S,max i l,.cut A (grow (List.subset_append_left L S) (Nat.le_max_left i l) t)
      (grow (List.subset_append_right L S) (Nat.le_max_right i l) u)⟩
  | and _ _ h j =>
    obtain ⟨L,i,t⟩ := h
    obtain ⟨S,l,u⟩ := j
    exact ⟨L++S,max i l,.and (grow (List.subset_append_left L S) (Nat.le_max_left i l) t)
      (grow (List.subset_append_right L S) (Nat.le_max_right i l) u)⟩
  | or _ h =>
    obtain ⟨L,i,t⟩ := h
    exact ⟨L,i,.or t⟩
  | all _ h =>
    obtain ⟨L,i,t⟩ := h
    exact ⟨L,i,.all t⟩
  | ex A x _ h =>
    obtain ⟨L,i,t⟩ := h
    exact ⟨L,i,.ex A x t⟩
  | fresh _ h =>
    obtain ⟨L,i,t⟩ := h
    exact ⟨L,i,.fresh t⟩

theorem externalAllowed : Allowed RecursiveMahlo.external := by
  rintro C ⟨n,h⟩
  cases h with
  | base t => exact .inl (basis (.base t))
  | levels L => exact .inr ⟨L,n,rfl⟩

end Account
end VTree.Tower

end IIR.Mahlo

end

section
/-! 带任意标准 KPM 子表及层数的实际推导导出的 WF 对同一二元原始递归程序提供标准 IIR 推导。
    名字、数图、成员上的测试与终端抽取取自 NamesModel 及 Endpoint。 -/
namespace IIR.Mahlo
open Write Script Script.Arithmetic Script.Arithmetic.Path VTree
open SetLogic (PR)
open Beth Beth.Frame
open NamesModel
open Endpoint (GraphData start)
open SetLogic.PR.Arith (v₁ TI mTI)
namespace Direct
variable {q : PR 2}

theorem atGraph {T : SetLogic.AxSet} (h : Tower.Account.Allowed T) (p : SetLogic.Provable T (PR.WF q))
    (a : GraphData q (basis q)) : Proves q := by
  obtain ⟨L,n,d⟩ := Tower.Account.finite h p
  let w := ground q start
  let C := TI (Fin.succ 0) (Fin.succ v₁) (0 : Fin (PR.Arith.count q + 3))
  have t : Tower.At w (SetLogic.cons a.test a.inputs) C :=
    Tower.Account.tested (A := PR.Good q) (C := C) d (PR.matrix_good q)
      mTI w a.inputs a.test ((localAt q _ start a.inputs).mp a.ready)
  have f : HoldsAt q start (SetLogic.cons a.test a.inputs) C :=
    (localAt q C start (SetLogic.cons a.test a.inputs)).mpr t
  exact Endpoint.read (a.probe.recover f)

theorem forSystem {T : SetLogic.AxSet} (h : Tower.Account.Allowed T)
    (p : SetLogic.Provable T (PR.WF q)) : Proves q := by
  obtain ⟨a⟩ := NamesModel.realized q
  exact atGraph h p a

open RecursiveMahlo

theorem fromExternal (p : SetLogic.Provable external (PR.WF q)) : Proves q :=
  forSystem Tower.Account.externalAllowed p

end Direct

end IIR.Mahlo

end

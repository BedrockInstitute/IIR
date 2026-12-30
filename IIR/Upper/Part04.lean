import IIR.Upper.Part03

set_option autoImplicit false

section
/-! 把普通类型的发码和逐项解码接到签名与载体使用的同一有界算子。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

theorem Seen.addition (h : Seen v s x) :
    Seen v s (fun t => Additional m (x t)) := by
  unfold Additional mark
  check_arithmetic

theorem Local.basic {r : Rules A} (g : Local v r) : Local v (base m r) where
  valid := by
    intro X s T k t n
    simp only [base,arrow,Table.sum,path,mark]
    repeat' first | apply g.valid | apply Seen.ready | apply Seen.rel | apply Seen.badge | apply Seen.addition | arithmetic_fact
  rel := by
    intro X s T k x y h i a b
    simp only [base,arrow,Table.sum,path,mark,Apart,Boolean,Identity]
    repeat' first | apply g.rel | apply Seen.product | apply Seen.sum | apply Seen.rel | apply Seen.addition | arithmetic_fact
  more := g.more

end
end Arithmetic

end IIR

end

section
/-! 局部收集只问内域中有界可表达的检验，允许它不单调。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic

def Algorithm {A : Type} (m : Machine A) (P : A → Predicate A → Prop) :=
  ∀ {D : Type} {M : Model D} {w : D} (v : View m M w), Select v P

structure Limit (r : Run M w m) (a : D) : Prop where
  ordinal : Origin.Ordinal M a
  some : ∃ i, M.mem i a
  rise : ∀ {i}, M.mem i a → ∃ j, M.mem j a ∧ M.mem i j
  collect : ∀ {H : Digits M w → Predicate (Digits M w) → Prop}, Algorithm m H →
    (∀ x, ∃ i, M.mem i a ∧ H x (r.state i)) →
    ∃ j, M.mem j a ∧ ∀ x, ∃ i, M.mem i j ∧ H x (r.state i)

variable (f : Frame M w)
variable (r : Run M w (Numeric.machine f)) (t : Transitive M d) (h : M.mem w d)
    (k₀ : KPRules (onDomain M d))

def localView (f : Frame M w) {d : D} (t : Transitive M d) (h : M.mem w d)
    (k₀ : KPRules (onDomain M d)) :=
  Arithmetic.within f t h (localFrame t h f k₀)

theorem fullLimit (v : Check (localView f t h k₀) (step (Numeric.machine f) r.rules r.seed))
    (u : Basic (localView f t h k₀) r.seed) : Limit r (height f d) where
  ordinal := ordinal_height f t
  some := by
    refine ⟨f.zero.val,(mem_height f).mpr ⟨t h f.zero.property,?_,?_⟩⟩
    · exact fun _ p => False.elim (f.emp _ p)
    exact fun _ p => False.elim (f.emp _ p)
  rise := by
    intro i p
    obtain ⟨g,e⟩ := (mem_height f).mp p
    obtain ⟨b,o,l,q⟩ := advance f.ext t k₀ g e
    exact ⟨b,(mem_height f).mpr ⟨o,l⟩,q⟩
  collect := by
    intro H alg ready
    let G x S := H x (join r.seed S)
    have b : Select (localView f t h k₀) G := by
      intro X s R i n p
      exact alg _ n ((u.any s).unite p)
    have c := gatherDigits t h f k₀ (child f t h _ v) (subject f t h _ b) h (fun _ j => j)
    obtain ⟨j,l,q,s⟩ := c (by
      intro x _
      obtain ⟨i,g,hit⟩ := ready x
      exact ⟨i,((mem_height f).mp g).1,((mem_height f).mp g).2,hit⟩)
    exact ⟨j,(mem_height f).mpr ⟨l,q⟩,fun x => s x x.property⟩

end
end Table

end IIR

end

section
/-! 任意内数关系的可及算子在子 KP 域的序数高达到进步集。收集覆盖所有内数。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

def required (R : A → A → Prop) (P : A → Prop) (x : A) := ∀ y, R y x → P y

variable {R : Digits M w → Digits M w → Prop} (f : Frame M w)
variable (t : Transitive M d) (h : M.mem w d) (k : KPRules (onDomain M d))

include f k

theorem close (v : Bounded M w (required R))
    (b : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h (required R)))
    (ask : ∀ x, Screen (onDomain M d) ⟨w,h⟩
      (inScreen t h (fun y P => R y x → P y))) (x : Digits M w)
    (step : required R (U M (required R) (height f d)) x) :
    U M (required R) (height f d) x := by
  have e := ordinal_height f t
  have atTop := v.top f t k
  rw [← atTop] at step
  have p (y : Digits M w) (_ : M.mem y.val w) :
      ∃ a, M.mem a d ∧ Origin.Ordinal M a ∧ (R y x → U M (required R) a y) := by
    by_cases l : R y x
    · obtain ⟨a,m,g,q⟩ := step y l
      exact ⟨a,m,g,fun _ => q⟩
    refine ⟨f.zero.val,t h f.zero.property,⟨?_,?_⟩,fun r => False.elim (l r)⟩
    · exact fun _ g => False.elim (f.emp _ g)
    exact fun _ g => False.elim (f.emp _ g)
  obtain ⟨j,g,z,l⟩ := gatherDigits t h f k b (ask x) h (fun _ u => u) p
  refine (v.stage f e _).mpr ⟨j,(mem_height f).mpr ⟨g,z⟩,?_⟩
  intro y r
  obtain ⟨a,m,n⟩ := l y y.property
  exact v.later f z m (n r)

end
end Access

end IIR

end

section
/-! 二段反射只有一个参数位。以下将两个参数合并为一个有序对，
原矩阵仅增加四个有界存在量词和一次显式换名。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Arith
variable {n : Nat}

def unpack : Ren (n+4) (n+7) :=
  cons 4 (cons 5 (cons 2 (cons 0 (fun i => i.succ.succ.succ.succ.succ.succ.succ))))

def compress (A : F (n+4)) : F (n+3) :=
  bex 2 (bex 0 (bex 4 (bex 0 (.and (PairOf 2 0 6) (ren unpack A)))))

theorem mat_compress {A : F (n+4)} (m : Matrix A) :
    Matrix (compress A) :=
  .some (.some (.some (.some (.both mPairOf (m.rename _)))))

theorem unpacked (a b p r s x y : D) (ρ : Fin n → D) :
    cons b (cons s (cons a (cons r (cons y (cons x (cons p ρ)))))) ∘ unpack =
      cons y (cons x (cons a (cons b ρ))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl

theorem sat_compress (f : Frame M w) (A : F (n+4)) (a b x y : D) (ρ : Fin n → D) :
    Sat M (cons y (cons x (cons (f.pair a b) ρ))) (compress A) ↔
      Sat M (cons y (cons x (cons a (cons b ρ)))) A := by
  simp only [compress,sat_bex,Sat,satPairOf,sat_ren,unpacked]
  constructor
  · rintro ⟨r,_,a',_,s,_,b',_,p,t⟩
    change Seven.Graph.ordered M.mem (f.pair a b) a' b' at p
    obtain ⟨rfl,rfl⟩ := f.inject (f.pair_iff.mp p)
    exact t
  · intro l
    obtain ⟨r,m,u⟩ := f.left_part a b
    obtain ⟨s,o,v⟩ := f.last_part a b
    exact ⟨r,m,a,u,s,o,b,v,f.paired a b,l⟩

theorem sub_pair {a b d : D} (f : Frame M w) (t : Transitive M d)
    (m : M.mem (f.pair a b) d) : M.mem a d ∧ M.mem b d := by
  obtain ⟨_,e,g⟩ := f.left_part a b
  obtain ⟨_,l,u⟩ := f.last_part a b
  exact ⟨t (t m e) g,t (t m l) u⟩

end
end IIR.Epoch

end

section
/-! 每个固定有限元组都可作为一条二段任务的参数。
压缩时不扩大公理表；在反射所得的传递域中将原参数全部拆回。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {n : Nat} (f : Frame M w)

/-- 只请求每一原有界三元矩阵及同一张七项表。 -/
def Reflects {D : Type} (M : Model D) : Prop :=
  ∀ {B : F 3} (m : Matrix B), TrueIn M (Basis.rule ⟨Seven.table,B,m⟩)

theorem reflects_one (r : Reflects M) {A : F 3} (m : Matrix A)
    (p : D) (q : ∀ x, ∃ y, Sat M (cons y (cons x (one p))) A) :
    ∃ d, Interior M d Seven.table ∧ M.mem p d ∧
      ∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x (one p))) A := by
  let b : Basis := ⟨Seven.table,A,m⟩
  obtain ⟨d,u⟩ := (Seven.sat_action b).mp (r m) p q
  obtain ⟨l,t,a⟩ := (Seven.sat_conclusion b).mp u
  refine ⟨d,t,l,?_⟩
  intro x e
  obtain ⟨y,c⟩ := a ⟨x,e⟩
  refine ⟨y.val,y.property,?_⟩
  have z := (matrix_same m t.1
    (cons y (cons ⟨x,e⟩ (one ⟨p,l⟩)))).mp c
  have j : Subtype.val ∘ (Fin.elim0 : Fin 0 → Digits M d) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  simp only [one,Horn.cons_map,j] at z
  exact z

include f in
theorem reflects_many (r : Reflects M) {A : F (n+3)} (m : Matrix A)
    (ρ : Fin (n+1) → D) (q : ∀ x, ∃ y, Sat M (cons y (cons x ρ)) A) :
    ∃ d, Interior M d Seven.table ∧ Members M d ρ ∧
      ∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x ρ)) A := by
  induction n with
  | zero =>
    have e : ρ = one (ρ 0) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [e] at q ⊢
    obtain ⟨d,t,v,a⟩ := reflects_one r m (ρ 0) q
    exact ⟨d,t,Members.extend (fun i => Fin.elim0 i) v,a⟩
  | succ n ih =>
    let a := ρ 0
    let b := ρ 1
    let τ := fun i : Fin n => ρ i.succ.succ
    have e : ρ = cons a (cons b τ) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [e] at q ⊢
    obtain ⟨d,t,z,u⟩ := ih (mat_compress m) (cons (f.pair a b) τ)
      (fun x => (exists_congr (fun y => sat_compress f A a b x y τ)).mpr (q x))
    obtain ⟨j,k⟩ := sub_pair f t.1 (show M.mem (f.pair a b) d from z 0)
    have z' : Members M d τ := fun i => z i.succ
    refine ⟨d,t,(z'.extend k).extend j,?_⟩
    intro x l
    obtain ⟨y,h,b'⟩ := u _ l
    exact ⟨y,h,(sat_compress f A a b x y τ).mp b'⟩

end
end IIR.Epoch

end

section
/-! 对任一实际有界二元公式做一次带参反射。取参数向量时只需收集
实际公式读到的常参数。另一个指定元素 p 无论是否出现都收入新域。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Classical
variable {P : D → D → Prop}

theorem add_parameter
    (a : Express M .bounded ((Scope.one id).extend id) (fun x => P x.1 x.2)) (p : D) :
    ∃ n, ∃ ρ : Fin n → D, ∃ B : F (n+3), Matrix B ∧
      ∀ x y, Sat M (cons y (cons x (cons p ρ))) B ↔ P x y := by
  obtain ⟨n,u,g,A,m,q⟩ := a.pop p
  let ρ (i : Fin n) := u i p
  let j (i : Fin n) : Fin (n+2) := if u i = id then 0 else i.succ.succ
  refine ⟨n,ρ,ren (up j) A,Matrix.rename m _,?_⟩
  intro x y
  have eq : cons y (cons x (cons p ρ)) ∘ up j = cons y (fun i => u i x) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Function.comp_apply,up,cons_succ,j]
      by_cases h : u i = id
      · rw [ite_eq_left h,h]
        rfl
      · rw [ite_eq_right h]
        obtain ⟨v,_,r⟩ := (g i).resolve_left h
        exact (r p).trans (r x).symm
  rw [sat_ren,eq]
  exact q (x,y)

theorem reflect_binary (f : Frame M w) (r : Reflects M)
    (a : Express M .bounded ((Scope.one id).extend id) (fun x => P x.1 x.2))
    (p : D) (q : ∀ x, ∃ y, P x y) :
    ∃ d, Interior M d Seven.table ∧ M.mem p d ∧
      ∀ x, M.mem x d → ∃ y, M.mem y d ∧ P x y := by
  obtain ⟨_,ρ,_,m,h⟩ := add_parameter a p
  obtain ⟨d,t,l,b⟩ := reflects_many f r m (cons p ρ)
    (fun x => (exists_congr (h x)).mpr (q x))
  exact ⟨d,t,l 0,fun x v => (b x v).imp fun y c => ⟨c.1,(h x y).mp c.2⟩⟩

end
end IIR.Epoch

end

section
/-! 每次成功的反射请求同时带回两个旧履历及下一阶段的序数。
即使检验不随阶段保持，也能读到原行上逐字成立的结论。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {F : Operator (Digits M w)}
variable {P : (Digits M w → Prop) → (Digits M w → Prop) → Prop}

def Challenge (M : Model D) {w : D} (F : Operator (Digits M w))
    (P : (Digits M w → Prop) → (Digits M w → Prop) → Prop) (i y : D) :=
  Origin.Ordinal M i → ∃ j, M.mem j y ∧ Origin.Ordinal M j ∧ ∃ u, M.mem u y ∧
    ∃ R, M.mem R u ∧ Record M F R i ∧ ∃ S, M.mem S u ∧ Record M F S j ∧
      P (Prior M R i) (Prior M S j)

theorem challengeE (e : Extensional M) (h : Bounded M w F) (g : Condition M w P)
    {i y : X → D} (u : s.available i) (v : s.available y) :
    Express M .bounded s (fun x => Challenge M F P (i x) (y x)) := by
  letI : Nonempty D := ⟨w⟩
  unfold Challenge
  apply Express.imp (ordinalE e u)
  apply Express.some v
  apply Express.and (ordinalE e (Scope.extend_last _ _))
  apply Express.some (Scope.extend_prev _ v)
  apply Express.some (Scope.extend_last _ _)
  apply Express.and
  · exact recordE e h (Scope.extend_last _ _)
      (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ u)))
  apply Express.some (Scope.extend_prev _ (Scope.extend_last _ _))
  apply Express.and
  · exact recordE e h (Scope.extend_last _ _)
      (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))))
  · apply g
    · apply priorE e
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ u)))
    · apply priorE e
      · exact Scope.extend_last _ _
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _)))

def Serves (M : Model D) {w : D} (F : Operator (Digits M w))
    (P : (Digits M w → Prop) → (Digits M w → Prop) → Prop) (d : D) :=
  ∀ i, M.mem i d → Origin.Ordinal M i →
    ∃ j, M.mem j d ∧ Origin.Ordinal M j ∧ P (U M F i) (U M F j)

def Complete (M : Model D) {w : D} (F : Operator (Digits M w))
    (P : (Digits M w → Prop) → (Digits M w → Prop) → Prop) :=
  ∀ i, Origin.Ordinal M i → ∃ j, Origin.Ordinal M j ∧ P (U M F i) (U M F j)

variable (f : Frame M w)
include f
theorem Bounded.challenge (h : Bounded M w F) (c : Complete M F P) :
    ∀ i, ∃ y, Challenge M F P i y := by
  intro i
  by_cases z : Origin.Ordinal M i
  · obtain ⟨j,u,q⟩ := c i z
    obtain ⟨R,r⟩ := h.records f i z
    obtain ⟨S,s⟩ := h.records f j u
    obtain ⟨a,m,n⟩ := f.kp.pair R S
    obtain ⟨y,k,l⟩ := f.kp.pair j a
    rw [← r.prior f z,← s.prior f u] at q
    exact ⟨y,fun _ => ⟨j,k,u,a,l,R,m,r,S,n,s,q⟩⟩
  · exact ⟨i,fun v => (z v).elim⟩

theorem Bounded.reflect (h : Bounded M w F) (g : Condition M w P)
    (r : Reflects M) (p : D) (c : Complete M F P) :
    ∃ d, Interior M d Seven.table ∧ M.mem p d ∧ Serves M F P d := by
  have a : Express M .bounded ((Scope.one id).extend id)
      (fun x => Challenge M F P x.1 x.2) :=
    challengeE f.ext h g (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
  obtain ⟨d,t,l,b⟩ := reflect_binary f r a p (h.challenge f c)
  refine ⟨d,t,l,?_⟩
  intro i m e
  obtain ⟨y,u,s⟩ := b i m
  obtain ⟨j,v,o,_,_,R,_,q,S,_,w,z⟩ := s e
  rw [q.prior f e,w.prior f o] at z
  exact ⟨j,t.1 u v,o,z⟩

end
end IIR.Epoch

end

section
/-! 在 d 内反射时，输入的算子和二表条件按 d 内公式表示。
取得 a∈d 后，结论仍用母域计算的 U，不要求母域的其他参数属于 d。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {d p : D} (t : Transitive M d) (h : M.mem w d)
variable (f : Frame M w) (k : KPRules (onDomain M d))
variable {F : Operator (Digits M w)}
variable {P : (Digits M w → Prop) → (Digits M w → Prop) → Prop}

include t in
theorem interior_out {L : Fragment} {a : Digits M d}
    (b : Interior (onDomain M d) a L) : Interior M a.val L := by
  have v := matrix_same (A := inside 0 L) (matrix_inside 0 L) t (cons a Fin.elim0)
  rw [sat_inside,sat_inside] at v
  exact v.mp b

include f k in
theorem Serves.inside (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (c : Serves M F P d) :
    Complete (onDomain M d) (toInner t h F) (inCondition t h P) := by
  intro i e
  have o := (ord_inside f.ext t i).mp e
  obtain ⟨j,u,b,q⟩ := c _ i.property o
  refine ⟨⟨j,u⟩,(ord_inside f.ext t _).mpr b,?_⟩
  unfold inCondition
  rw [sameStage t h f k v i o,sameStage t h f k v _ b]
  exact q

include f k in
theorem reflectInside (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (g : Condition (onDomain M d) ⟨w,h⟩ (inCondition t h P))
    (r : Reflects (onDomain M d)) (l : M.mem p d) (c : Serves M F P d) :
    ∃ a, M.mem a d ∧ Interior M a Seven.table ∧ M.mem p a ∧ Serves M F P a := by
  obtain ⟨a,i,q,u⟩ := v.reflect (localFrame t h f k) g r ⟨p,l⟩ (c.inside t h f k v)
  refine ⟨a.val,a.property,interior_out t i,q,?_⟩
  intro j b o
  let x : Digits M d := ⟨j,t a.property b⟩
  obtain ⟨y,m,e,z⟩ := u x b ((ord_inside f.ext t _).mpr o)
  have yord := (ord_inside f.ext t y).mp e
  unfold inCondition at z
  rw [sameStage t h f k v x o,sameStage t h f k v y yord] at z
  exact ⟨y.val,m,yord,z⟩

end
end IIR.Epoch

end

section
/-! 压低到 a 后，a 的序数高和该处的实际数字表同时属于 d。
这里只要求在 d 内表达算子及二表检验。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

open Seven.Graph
variable {a d p : D} (t : Transitive M d) (h : M.mem w d)
variable (f : Frame M w) (k : KPRules (onDomain M d))
variable {F : Operator (Digits M w)}
variable {P : (Digits M w → Prop) → (Digits M w → Prop) → Prop}

theorem sameHeight (x : Digits M d) :
    (height (localFrame t h f k) x).val = height f x.val := by
  let u := localFrame t h f k
  let y := height u x
  apply f.ext
  intro j
  rw [mem_height]
  constructor
  · intro r
    let i : Digits M d := ⟨j,t y.property r⟩
    have e := (mem_height u (a := i) (d := x)).mp r
    exact ⟨e.1,(ord_inside f.ext t i).mp e.2⟩
  · rintro ⟨r,e⟩
    let i : Digits M d := ⟨j,t x.property r⟩
    exact (mem_height u (a := i) (d := x)).mpr ⟨r,(ord_inside f.ext t i).mpr e⟩

include f k in
theorem tableInside (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (m : M.mem a d) (e : Origin.Ordinal M a) :
    ∃ B, M.mem B d ∧ sub M.mem B w ∧
       ∀ z : Digits M w, M.mem z.val B ↔ U M F a z := by
  let i : Digits M d := ⟨a,m⟩
  obtain ⟨B,u,r⟩ := v.actual (localFrame t h f k) ((ord_inside f.ext t i).mpr e)
  refine ⟨B.val,B.property,fun x l => u ⟨x,t B.property l⟩ l,?_⟩
  change ∀ z : Digits M w, M.mem z.val B.val ↔ U M F i.val z
  rw [← sameStage t h f k v i e]
  exact fun z => r (down t h z)

include f k in
theorem topInside (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (m : M.mem a d) (i : Interior M a Seven.table) :
    During M F a = U M F (height f a) := by
  let u := localFrame t h f k
  let x : Digits M d := ⟨a,m⟩
  have e := ordinal_height f i.1
  have l : M.mem (height f a) d :=
    sameHeight t h f k x ▸ (height u x).property
  obtain ⟨R,r⟩ := v.records u ⟨_,l⟩ ((ord_inside f.ext t _).mpr e)
  have b : Record M F R.val (height f a) := r.outside t h
  have g := (kp_rules _).mp (Seven.all_KP f.kp f.ext i)
  funext z
  rw [← b.prior f e]
  apply propext
  constructor
  · rintro ⟨j,n,o,q⟩
    have c := (mem_height f).mpr ⟨n,o⟩
    rw [← (b.below e c).prior f o] at q
    obtain ⟨y,s,z'⟩ := q
    exact ⟨y,e.1 j c y s,z'⟩
  · rintro ⟨j,n,o⟩
    obtain ⟨y,s,a',r'⟩ := advance f.ext i.1 g ((mem_height f).mp n).1 (e.lower n)
    refine ⟨y,s,a',?_⟩
    rw [← (b.below e ((mem_height f).mpr ⟨s,a'⟩)).prior f a']
    exact ⟨j,r',o⟩

structure Lower (M : Model D) {w : D} (f : Frame M w) (F : Operator (Digits M w))
    (P : (Digits M w → Prop) → (Digits M w → Prop) → Prop) (p a d : D) : Prop where
  inner : M.mem a d
  rules : Interior M a Seven.table
  carries : M.mem p a
  ok : Serves M F P a
  earlier : M.mem (height f a) (height f d)
  same : During M F a = U M F (height f a)
  dataIn : ∃ B, M.mem B d ∧ sub M.mem B w ∧
       ∀ z : Digits M w, M.mem z.val B ↔ U M F (height f a) z

theorem Lower.steps (b : Lower M f F P p a d) :
    ∀ i, M.mem i (height f a) →
      ∃ j, M.mem j (height f a) ∧ P (U M F i) (U M F j) := by
  intro i m
  obtain ⟨z,q⟩ := (mem_height f).mp m
  obtain ⟨j,u,e,r⟩ := b.ok i z q
  exact ⟨j,(mem_height f).mpr ⟨u,e⟩,r⟩

include k in
theorem reflectCut (v : Bounded (onDomain M d) ⟨w,h⟩ (toInner t h F))
    (g : Condition (onDomain M d) ⟨w,h⟩ (inCondition t h P))
    (r : Reflects (onDomain M d)) (l : M.mem p d) (c : Serves M F P d) :
    ∃ a, Lower M f F P p a d := by
  obtain ⟨a,m,i,q,b⟩ := reflectInside t h f k v g r l c
  let x : Digits M d := ⟨a,m⟩
  have e := ordinal_height f i.1
  have z : M.mem (height f a) d :=
    sameHeight t h f k x ▸ (height (localFrame t h f k) x).property
  exact ⟨a,m,i,q,b,(mem_height f).mpr ⟨z,e⟩,topInside t h f k v m i,
    tableInside t h f k v z e⟩

end
end IIR.Epoch

end

section
/-! 在模型内按内数行展开数字载荷。后继必须真的调用所存函数。
所需的低证只有一笔，可直接从较早行重新登记。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

def digitsStep {A : Type} (m : Machine A) (P : A → Prop) (z : A) :=
    z = m.pair m.zero (m.pair m.zero m.zero) ∨
    ∃ n i g y,
      z = m.pair i (m.pair (m.succ m.zero) (m.pair g m.zero)) ∧
      m.ap m.next n = some i ∧ m.ap g m.zero = some y ∧ P (m.pair n y)

theorem digits_seen {A X : Type} {m : Machine A} {v : View m M w} {s : Scope D X}
    {P : X → A → Prop} {z : X → A} (u : Seen v s P) (b : Seen v s z) :
    Seen v s (fun x => digitsStep m (P x) (z x)) := by
  unfold digitsStep
  check_arithmetic

abbrev numeralStep := digitsStep (machine f)

theorem numeral_step : Visible f (numeralStep f) := by
  intro X s R i z hR hi hz
  have Z : Seen (actual f) s z := ⟨hz⟩
  have H : Seen (actual f) s (fun x => Earlier f (R x) (i x)) := by
    apply Seen.lam
    intro Y t π a j r
    exact ⟨visibleEarlier f (a hR) (fun {_ _ _} k => hi (Scope.chain a k)) r.ok⟩
  exact (digits_seen H Z).atFact

def numeralBook : D :=
  (Visible.build (f := f) (F := numeralStep f) (numeral_step f)).choose

theorem numeral_full : Full f (numeralStep f) (numeralBook f) :=
  (Visible.build (f := f) (F := numeralStep f) (numeral_step f)).choose_spec

theorem numeral_fixed (z : Digits M w) :
    Done f (numeralBook f) z ↔ numeralStep f (Done f (numeralBook f)) z := by
  constructor
  · rintro ⟨i,p⟩
    rcases (numeral_full f i z).mp p with q|⟨n,l,g,y,e,a,b,j,_,u⟩
    · exact .inl q
    exact .inr ⟨n,l,g,y,e,a,b,j,u⟩
  rintro (q|⟨n,l,g,y,e,a,b,j,u⟩)
  · exact ⟨f.zero,(numeral_full f _ _).mpr (.inl q)⟩
  exact ⟨f.succ j,(numeral_full f _ _).mpr (.inr ⟨n,l,g,y,e,a,b,j,(f.follows j).1,u⟩)⟩

def Num (n x : Digits M w) := Done f (numeralBook f) ((machine f).pair n x)

theorem num_basic : Basic (actual f) (Num f) := by
  apply Seen.lam
  intro X s π _ n p
  apply Seen.lam
  intro Y t κ a x r
  exact ⟨visibleDone f (numeralBook f) (((p.map a).pair r).atAtom)⟩

end
end IIR.Counting

end

section
/-! 后继载荷只记录函数码。由载荷可唯一恢复数字，
同一数字则允许由不同函数见证。在内部数字上作归纳。 -/
namespace IIR.Counting
open SetLogic SetLogic.PR Numeric Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} (f : Frame M w)

variable {n x : Digits M w}

theorem num_zero : Num f (machine f).zero x ↔ x = (machine f).pair (machine f).zero (machine f).zero := by
  rw [Num,numeral_fixed]
  constructor
  · rintro (e|⟨a,i,g,y,e,h,u,t⟩)
    · exact ((machine f).pair_inj e).2
    have p := Option.some.inj (((machine f).inc a).symm.trans h)
    exact False.elim ((machine f).nonzero _ (p.trans ((machine f).pair_inj e).1.symm))
  rintro rfl
  exact .inl rfl

theorem num_next : Num f ((machine f).succ n) x ↔
    ∃ g y, x = (machine f).pair ((machine f).succ (machine f).zero) ((machine f).pair g (machine f).zero) ∧
      (machine f).ap g (machine f).zero = some y ∧ Num f n y := by
  rw [Num,numeral_fixed]
  constructor
  · rintro (e|⟨a,i,g,y,e,h,u,t⟩)
    · exact False.elim ((machine f).nonzero _ ((machine f).pair_inj e).1)
    have p := Option.some.inj (((machine f).inc a).symm.trans h)
    obtain rfl := f.succ_inj (i := n) (j := a) (((machine f).pair_inj e).1.trans p.symm)
    exact ⟨g,y,((machine f).pair_inj e).2,u,t⟩
  rintro ⟨g,y,rfl,h,t⟩
  exact .inr ⟨n,_,g,y,rfl,(machine f).inc _,h,t⟩

theorem num_induction {P : Digits M w → Prop} (b : Basic (actual f) P)
    (h : P (machine f).zero) (k : ∀ i, P i → P ((machine f).succ i)) : ∀ n, P n := by
  refine f.induction (c := .bounded) ?_ h k
  have u : Seen (actual f) (Scope.one Subtype.val) (id : Digits M w → Digits M w) :=
    by
      constructor
      show Named (Scope.one Subtype.val) (id : Digits M w → Digits M w)
      apply Named.of_var f.ext
      exact Scope.only _
  exact ((b.any _).use u).atFact

theorem num_total : ∀ n, ∃ x, Num f n x := by
  refine num_induction f (P := fun n => ∃ x, Num f n x) ?_ ?_ ?_
  · apply Seen.lam
    intro X s π _ i hi
    exact ((num_basic f).any _ |>.use hi).existential
  · exact ⟨_,(num_zero f).mpr rfl⟩
  rintro i ⟨x,h⟩
  exact ⟨_,(num_next f).mpr ⟨(machine f).k₁ x,x,rfl,(machine f).kxy ..,h⟩⟩

theorem unique_seen {A : Type} {m : Machine A} {v : View m M w} {N : A → A → Prop}
    (p : Basic v N) : Basic v (fun n => ∀ b x, N n x → N b x → n = b) := by
  apply Seen.lam
  intro X s π t n r
  apply Seen.all
  apply Seen.all
  have l := (p.any _) |>.use r.down.down
  have k := (p.any _) |>.use (Seen.new s v).down
  exact (l.use (Seen.new _ _)).imp ((k.use (Seen.new _ _)).imp (r.down.down.eq (Seen.new s v).down))

theorem num_unique {b : Digits M w} (a : Num f n x) (d : Num f b x) : n = b := by
  suffices ∀ n b x, Num f n x → Num f b x → n = b from this n b x a d
  refine num_induction f (unique_seen (num_basic f)) ?_ ?_
  · intro p x h u
    obtain rfl := (num_zero f).mp h
    rcases f.cases p with rfl|⟨j,rfl⟩
    · rfl
    obtain ⟨g,y,e,_⟩ := (num_next f).mp u
    exact ((machine f).nonzero _ ((machine f).pair_inj e).1.symm).elim
  intro i ih p x h u
  obtain ⟨g,y,rfl,x',q⟩ := (num_next f).mp h
  rcases f.cases p with rfl|⟨j,rfl⟩
  · exact ((machine f).nonzero _ ((machine f).pair_inj ((num_zero f).mp u)).1).elim
  obtain ⟨l,z,e,t,v⟩ := (num_next f).mp u
  obtain rfl := ((machine f).pair_inj ((machine f).pair_inj e).2).1
  obtain rfl := Option.some.inj (x'.symm.trans t)
  exact congrArg (machine f).succ (ih _ _ q v)

end
end IIR.Counting

end

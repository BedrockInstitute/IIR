module

public import IIR.Upper.VisibleObjects

@[expose] public section

set_option autoImplicit false

/-! Two-block reflection has a single parameter slot. Combine two parameters into an
ordered pair by adding just four bounded existential quantifiers and one explicit
renaming to the original matrix. -/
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

/-! Any fixed finite tuple can serve as the parameter of a two-block request. The
compression leaves the axiom table unchanged, and all the original parameters can be
unpacked in the transitive domain obtained by reflection. -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X}
noncomputable section

variable {n : Nat} (f : Frame M w)

/-- Request only the original bounded ternary matrices, always with the same
seven-clause table. -/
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

/-! Reflect one given bounded binary formula with parameters. The parameter vector
need contain only the constants actually read by the formula. Include a further
specified element p in the new domain whether or not it occurs. -/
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

/-! Each successful reflection returns two earlier histories and the ordinal of the
next stage. Even a test that fails to persist across stages can be read exactly at its
original row. -/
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

/-! For reflection inside d express the operator and the two-table condition by
formulas in d. After obtaining a ∈ d, state the conclusion using the ambient U without
requiring the other ambient parameters to belong to d. -/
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

/-! After reflection down to a, both its ordinal height and the numerical table at
that height belong to d. Only the operator and the two-table test need definitions in
d. -/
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

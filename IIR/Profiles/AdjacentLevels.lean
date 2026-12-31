module

public import IIR.Profiles.Queries

@[expose] public section

set_option autoImplicit false

namespace MahloDomains.Mixed

section
open SetLogic SetLogic.PR SetLogic.PR.Arith

section
/-!
# The original graph clauses read in a weak ambient structure

Specialized from SetLogic.GraphBlocks, GraphTotal, GraphSteps and GraphInternal.
No canonical tuple or total arithmetic graph is formed by the host.
-/
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}

theorem allD (_f : Host M w) {P : D → Prop} :
    (∀ x, M.mem x w → P x) ↔ ∀ x : Digits M w, P x.val :=
  ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩

theorem someD (_f : Host M w) {P : D → Prop} :
    (∃ x, M.mem x w ∧ P x) ↔ ∃ x : Digits M w, P x.val :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨x, h⟩ => ⟨x, x.property, h⟩⟩

theorem readBlock {ρ : Fin n → D} {u : Fin n} (f : Host M w) (hw : ρ u = w) (A : F (n+k)) :
    Sat M ρ (block k u A) ↔ ∀ x : Fin k → Digits M w, Sat M (push (values x) ρ) A := by
  induction k with
  | zero => exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [block, ih]
    simp only [sat_ball, push_skip, hw, allD f]
    constructor
    · exact fun h x => h (fun i => x i.succ) (x 0)
    · exact fun h x v => h (cons v x)

def Host.TotalSingle (f : Host M w) (k : Nat) (g : D) : Prop :=
  ∀ x : Fin k → Digits M w, (∃ y, f.At g x y) ∧
    (∀ y z, f.At g x y → f.At g x z → y = z)

variable (f : Host M w) {ρ : Fin n → D} {u : Fin n}

theorem readFunction (hw : ρ u = w) (g : Fin n) :
    Sat M ρ (Function k u g) ↔ f.TotalSingle k (ρ g) := by
  simp only [Function, readBlock f hw, Sat, Total, Single, sat_bex, sat_ball, sat_imp, satEq f.ext,
    look f, v₁, up₂, cons_zero, cons_succ, push_skip, push_front, hw, allD f, someD f]
  unfold Host.TotalSingle
  simp only [Subtype.ext_iff]
  rfl

theorem readTogether (ρ : Fin n → D) (u : Fin n) (hs : Args l n) (xs : Args k n)
    (ys : Args l n) : Sat M ρ (Together u hs xs ys) ↔
    ∀ i, f.read (ρ (hs i)) (fun j => ρ (xs j)) (ρ (ys i)) := by
  induction l with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => (satEq f.ext _ _ _).mpr rfl⟩
  | succ l ih =>
    rw [Together, Sat, look f, ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

theorem readNull (hw : ρ u = w) (g : Fin n) :
    Sat M ρ (NullLaw k u g) ↔
    ∀ (x : Fin k → Digits M w) y, f.At (ρ g) x y → Seven.Graph.empty M.mem y.val := by
  simp only [NullLaw, readBlock f hw, sat_ball, sat_imp, look f, satEmpty, cons_zero,
    cons_succ, push_skip, push_front, hw, allD f]
  rfl

theorem readVar (hw : ρ u = w) (i : Fin k) (g : Fin n) :
    Sat M ρ (VarLaw i u g) ↔
    ∀ (x : Fin k → Digits M w) y, f.At (ρ g) x y → y.val = (x i).val := by
  simp only [VarLaw, readBlock f hw, sat_ball, sat_imp, look f, satEq f.ext, cons_zero,
    cons_succ, push_skip, push_front, hw, allD f]
  rfl

theorem readSuccessor (hw : ρ u = w) (g : Fin n) :
    Sat M ρ (NextLaw u g) ↔
    ∀ (x y : Digits M w), f.At (ρ g) (cons x Fin.elim0) y → Follows M x.val y.val := by
  simp only [NextLaw, sat_ball, sat_imp, look f, satNext f.ext, v₁, up₂, cons_zero,
    cons_succ, hw, allD f]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have eq : (fun i => cons y.val (cons x.val ρ) (cons v₁ Fin.elim0 i)) =
      values (cons x Fin.elim0) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [eq]
  rfl

theorem readComp (hw : ρ u = w) (g r : Fin n) (hs : Args l n) :
    Sat M ρ (CompLaw k u g r hs) ↔
    ∀ (x : Fin k → Digits M w) (y : Fin l → Digits M w),
      (∀ i, f.At (ρ (hs i)) x (y i)) → ∀ z, f.At (ρ r) y z → f.At (ρ g) x z := by
  rw [CompLaw, readBlock f hw]
  apply forall_congr'
  intro x
  have hw' : push (values x) ρ (skip k u) = w := (push_skip ..).trans hw
  rw [readBlock f hw']
  simp only [CompBody, sat_imp, readTogether f, look f, sat_ball, push_skip, push_front,
    cons_zero, cons_succ, hw, allD f]
  rfl

theorem query_iff (g : D) (x : Fin k → Digits M w) (y : Digits M w) :
    f.At g x y ↔ f.read g (values x) y.val := Iff.rfl

theorem readRec (hw : ρ u = w) (g z h : Fin n) :
    Sat M ρ (RecLaw k u g z h) ↔
    ∀ x : Fin k → Digits M w,
      (∀ i : Digits M w, Seven.Graph.empty M.mem i.val →
        ∀ y, f.At (ρ z) x y → f.At (ρ g) (cons i x) y) ∧
      (∀ i j : Digits M w, Follows M i.val j.val →
        ∀ y, f.At (ρ g) (cons i x) y →
          ∀ t, f.At (ρ h) (cons i (cons y x)) t → f.At (ρ g) (cons j x) t) := by
  rw [RecLaw, readBlock f hw]
  simp only [Base, Step, Sat, sat_imp, look f, sat_ball, satEmpty, satNext f.ext, map_cons,
    push_skip, push_front, v₁, v₂, v₃, up₂, up₃, up₄, cons_zero, cons_succ, hw, allD f]
  simp only [query_iff, values_cons]

theorem readCheck (g h : D) (x : Fin k → Digits M w) (i : D) :
    Sat M (cons i (fixed w g h x)) (check k) ↔
    ∀ hi : M.mem i w, ∀ y, f.At g (cons ⟨i, hi⟩ x) y → f.At h (cons ⟨i, hi⟩ x) y := by
  simp only [check, fixed, sat_imp, Sat, sat_ball, look f, v₁, v₃, up₃, up₄, map_cons,
    cons_succ, cons_zero, allD f, query_iff, values_cons]

theorem compareLines (g h : D) (x : Fin k → Digits M w)
    (step : ∀ i : Digits M w,
      (∀ j : Digits M w, M.mem j.val i.val → ∀ z, f.At g (cons j x) z → f.At h (cons j x) z) →
      ∀ y, f.At g (cons i x) y → f.At h (cons i x) y) :
    ∀ i y, f.At g (cons i x) y → f.At h (cons i x) y := by
  have bound := Floor.boundedInduction f.theory (check k) (mCheck k) (fixed w g h x)
  have s : ∀ v, Sat M (cons v (fixed w g h x)) (check k) := by
    apply bound
    intro v ih
    rw [readCheck f]
    intro hv
    exact step ⟨v, hv⟩ (fun j hj => (readCheck f _ _ _ _).mp (ih j hj) j.property)
  exact fun i => (readCheck f _ _ _ i).mp (s i) i.property

end

section
/-!
# Uniqueness of partial graph displays on actual digit tuples

Comparison is directional. There is no assertion about the elements of
a graph which do not represent a digit tuple.
-/
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}
  {f : Host M w} {ρ η : Fin n → D} {u : Fin n}

structure Covers (f : Host M w) (k : Nat) (g h : D) : Prop where
  valid : f.TotalSingle k g
  copy : ∀ (x : Fin k → Digits M w) y, f.At g x y → f.At h x y

theorem copies (gs : Fin l → PR k)
    (ih : ∀ i G, Sat M ρ (Def (gs i) u G) → Sat M η (Def (gs i) u G) →
      Covers f k (ρ (G 0)) (η (G 0)))
    (r : Ren (counts gs) n) (h : Sat M ρ (Defs gs u r)) (e : Sat M η (Defs gs u r)) :
    ∀ i, Covers f k (ρ (roots gs r i)) (η (roots gs r i)) := by
  induction l with
  | zero => exact fun i => Fin.elim0 i
  | succ l rec =>
    intro i
    cases i using Fin.cases with
    | zero => exact ih 0 (first (count (gs 0)+1) r) h.1 e.1
    | succ i =>
      exact rec (fun j => gs j.succ) (fun j => ih j.succ) (rest (count (gs 0)+1) r) h.2 e.2 i

variable (f) (a : ρ u = w) (b : η u = w)
include a b

theorem agrees (q : PR k) (G : Table q n)
    (s : Sat M ρ (Def q u G)) (t : Sat M η (Def q u G)) :
    Covers f k (ρ (G 0)) (η (G 0)) := by
  induction q with
  | null =>
    have fs := (readFunction f a (G 0)).mp s.1
    have ft := (readFunction f b (G 0)).mp t.1
    refine ⟨fs,fun x y h => ?_⟩
    obtain ⟨z,hz⟩ := (ft x).1
    have yz : z = y := Subtype.ext (equalZero f.ext
      ((readNull f (k:=_) b _).mp t.2.1 x z hz) ((readNull f (k:=_) a _).mp s.2.1 x y h))
    exact yz ▸ hz
  | next =>
    have fs := (readFunction f a (G 0)).mp s.1
    have ft := (readFunction f b (G 0)).mp t.1
    refine ⟨fs,fun x y h => ?_⟩
    obtain ⟨z,hz⟩ := (ft x).1
    have e : cons (x 0) Fin.elim0 = x := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    have yz : z = y := Subtype.ext (equalNext f.ext
      ((readSuccessor f b _).mp t.2.1 (x 0) z (e.symm ▸ hz))
      ((readSuccessor f a _).mp s.2.1 (x 0) y (e.symm ▸ h)))
    exact yz ▸ hz
  | var i =>
    have fs := (readFunction f a (G 0)).mp s.1
    have ft := (readFunction f b (G 0)).mp t.1
    refine ⟨fs,fun x y h => ?_⟩
    obtain ⟨z,hz⟩ := (ft x).1
    have yz : z = y := Subtype.ext (((readVar f b i _).mp t.2.1 x z hz).trans
      ((readVar f a i _).mp s.2.1 x y h).symm)
    exact yz ▸ hz
  | comp p gs hp hgs =>
    let r : Ren (count (.comp p gs)) n := fun i => G i.succ
    let fr := first (count p+1) r
    let sr := rest (count p+1) r
    have outer := hp fr s.2.2.1 t.2.2.1
    have inner := copies (f:=f) (ρ:=ρ) (η:=η) (u:=u) gs hgs sr s.2.2.2 t.2.2.2
    have fs := (readFunction f a (G 0)).mp s.1
    refine ⟨fs,fun x y h => ?_⟩
    let z := fun i => Classical.choose (((inner i).valid x).1)
    have vals := fun i => Classical.choose_spec (((inner i).valid x).1)
    obtain ⟨v,hv⟩ := (outer.valid z).1
    have out := (readComp f a (G 0) (fr 0) (roots gs sr)).mp s.2.1 x z vals v hv
    have out' := (readComp f b (G 0) (fr 0) (roots gs sr)).mp t.2.1 x z
      (fun i => (inner i).copy x _ (vals i)) v (outer.copy _ _ hv)
    exact (fs x).2 _ _ out h ▸ out'
  | prec z s' hz hs =>
    let r : Ren (count (.prec z s')) n := fun i => G i.succ
    let fr := first (count z+1) r
    let sr := rest (count z+1) r
    have base := hz fr s.2.2.1 t.2.2.1
    have step := hs sr s.2.2.2 t.2.2.2
    have left := (readRec f a (G 0) (fr 0) (sr 0)).mp s.2.1
    have right := (readRec f b (G 0) (fr 0) (sr 0)).mp t.2.1
    have fs := (readFunction f a (G 0)).mp s.1
    refine ⟨fs,?_⟩
    intro inputs
    rw [← uncons inputs]
    let x := fun i => inputs (Fin.succ i)
    apply compareLines f _ _ x
    intro i ih y h
    rcases f.nat.cases _ i.property with e|⟨j,jm,js⟩
    · obtain ⟨v,hv⟩ := (base.valid x).1
      have out := (left x).1 i e v hv
      have out' := (right x).1 i e v (base.copy _ _ hv)
      exact (fs _).2 _ _ out h ▸ out'
    · let m : Digits M w := ⟨j,f.nat.trans i.property jm⟩
      obtain ⟨u,hu⟩ := (fs (cons m x)).1
      obtain ⟨v,hv⟩ := (step.valid (cons m (cons u x))).1
      have out := (left x).2 m i js u hu v hv
      have out' := (right x).2 m i js u (ih m jm u hu) v (step.copy _ _ hv)
      exact (fs _).2 _ _ out h ▸ out'

end

end

section
/-!
# Relating an arbitrary accepted ambient graph to the old arithmetic

The old frame is used to exhibit *one* graph. Every other valid
display agrees on Holds. The induction test may use new parameters.
-/
open SetLogic SetLogic.PR SetLogic.PR.Arith SetLogic.Seven.Graph
open MahloDomains.Fresh
variable {D : Type} {M : Model D} {n : Nat} {v d : D} {w : Digits M d}

def Shot (f : Host M v) (g x y : D) : Prop :=
  ∃ z, M.mem z v ∧ empty M.mem z ∧ f.read g (args x y) z

theorem readShot (f : Host M v) {ρ : Fin n → D}
    {u g x y : Fin n} (h : ρ u = v) :
    Sat M ρ (Holds u g x y) ↔ Shot f (ρ g) (ρ x) (ρ y) := by
  rw [Holds, sat_bex, h]
  have eq (z : D) : (fun j => cons z ρ (args x.succ y.succ j)) = args (ρ x) (ρ y) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  simp only [Sat, satEmpty, look f, eq, cons_zero, cons_succ]
  rfl

theorem fire (f : Host M v) {g h : D} (l : Covers f 2 g h)
    (x y : Digits M v) : Shot f g x.val y.val → Shot f h x.val y.val := by
  rintro ⟨z,m,e,a⟩
  have eq : args x.val y.val = values (args x y) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
  refine ⟨z,m,e,?_⟩
  rw [eq] at a ⊢
  exact l.copy (args x y) ⟨z,m⟩ a

theorem frameHost (e : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d)
    (f : Frame (onDomain M d) w) : Host M w.val := by
  refine ⟨e,?_,b⟩
  have s := (satNatSet f.ext (one w) 0).mpr f.nat
  have u := (Seven.absolute_expr tr (one w) ⟨NatSet 0,mNatSet⟩).mp s
  exact (satNatSet e (Subtype.val ∘ one w) 0).mp u

theorem oldShot (f : Frame (onDomain M d) w) (t : Host M w.val) (tr : Transitive M d)
    {q : PR 2} {G : Digits M d} (h : f.Displays G (f.arithmetic.run q))
    (x y : Num M w) : Shot t G.val (see x) (see y) ↔ f.arithmetic.rel q x y := by
  let ρ := cons w (cons G (args x.val y.val))
  have a := holdsAt f f.correct (ρ:=ρ) (g:=1) (i:=0) (x:=2) (y:=3)
    (u:=x) (v:=y) rfl rfl rfl
  have z := (Seven.absolute_expr tr ρ ⟨Holds 0 1 2 3,mHolds⟩)
  exact (readShot t (ρ:=Subtype.val ∘ ρ) (g:=1) (u:=0) (x:=2) (y:=3) rfl).symm.trans
    (z.symm.trans (a.trans (h _ _)))

theorem align (f : Frame (onDomain M d) w) (t : Host M w.val) (tr : Transitive M d)
    {q : PR 2} {ρ : Fin (count q + 2) → D} (g : Sat M ρ (Good q))
    (x y : Num M w) : Shot t (ρ v₁) (see x) (see y) ↔ f.arithmetic.rel q x y := by
  obtain ⟨η,a,h⟩ := good_realized f.correct q
  have z : Sat M (Subtype.val ∘ η) (Good q) :=
    (Seven.absolute_expr tr η ⟨Good q,matrix_good q⟩).mp h
  have m : (Subtype.val ∘ η) 0 = w.val := congrArg Subtype.val a
  have r := t.unique (good_natural t.ext g)
  have h₁ := agrees t r m q Fin.succ g.2 z.2
  have h₂ := agrees t m r q Fin.succ z.2 g.2
  refine Iff.trans ?_ (oldShot f t tr (good_root f.correct a h) x y)
  exact ⟨fire t h₁ (outside x) (outside y),fire t h₂ (outside x) (outside y)⟩

end

section
/-!
# The original closed well-foundedness test

Membership in a new test set is preserved in the outer structure.
The natural numbers and the interpretation of the program come from
any one arithmetic frame in the designated transitive member.
-/
open SetLogic SetLogic.PR SetLogic.PR.Arith SetLogic.Seven.Graph SetLogic.Formula
open MahloDomains.Fresh IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D} {w : Digits M d}

def Against (f : Frame (onDomain M d) w) (q : PR 2) :=
  ∀ X, sub M.mem X w.val →
    (∀ x : Num M w, (∀ y, f.arithmetic.rel q y x → M.mem (see y) X) → M.mem (see x) X) →
    ∀ x : Num M w, M.mem (see x) X

theorem allOld (tr : Transitive M d) {P : D → Prop} :
    (∀ x, M.mem x w.val → P x) ↔ ∀ x : Num M w, P (see x) :=
  ⟨fun h x => h _ x.property, fun h x hx => h (inside tr ⟨x, hx⟩)⟩

theorem granted {q : PR 2} (f : Frame (onDomain M d) w) (t : Host M w.val)
    (tr : Transitive M d) {ρ : Fin (count q + 2) → D} (g : Sat M ρ (Good q)) :
    Sat M ρ (SetTI 0 v₁) ↔ Against f q := by
  have m := t.unique (good_natural t.ext g)
  simp only [SetTI, TI, Progress, Sat, sat_imp, sat_subeq, sat_ball, cons_zero, cons_succ,
    m, allOld tr (w:=w), Against, sub]
  apply forall_congr'
  intro X
  refine imp_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  refine forall_congr' (fun x => imp_congr ?_ Iff.rfl)
  refine forall_congr' (fun y => imp_congr ?_ Iff.rfl)
  exact (readShot t (ρ:=cons (see y) (cons (see x) (cons X ρ)))
    (g:=up₂ v₁.succ) (u:=up₂ (Fin.succ (0 : Fin (count q + 2))))
    (x:=0) (y:=v₁) m).trans (align f t tr g y x)

theorem exact (e : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d)
    (f : Frame (onDomain M d) w) (q : PR 2) :
    TrueIn M (WF q) ↔ Against f q := by
  let t := frameHost e b tr f
  rw [WF, sat_close]
  constructor
  · intro h
    obtain ⟨η,_,hη⟩ := good_realized f.correct q
    have z : Sat M (Subtype.val ∘ η) (Good q) :=
      (Seven.absolute_expr tr η ⟨Good q,matrix_good q⟩).mp hη
    exact (granted f t tr z).mp ((sat_imp M _ _ _).mp (h _) z)
  · exact fun h ρ => (sat_imp M _ _ _).mpr fun g => (granted f t tr g).mpr h

theorem realize (e : Extensional M) (b : Models M Floor.Theory)
    (old : supports M d Fstar) (f : Frame (onDomain M d) w) (q : PR 2)
    (h : ∀ (P : Num M w → Prop), TestAt M w P →
      (∀ x, (∀ y, f.arithmetic.rel q y x → P y) → P x) → ∀ x, P x) :
    TrueIn M (WF q) :=
  (exact e b ((Floor.atModel b).mp old).1 f q).mpr
    (fun X _ => h (fun x => M.mem (see x) X) (Express.mem (Scope.only _) (Scope.const _ _)))

theorem uniform (C : F 0) {q : PR 2} (st : q = Increment.order C) (e : Extensional M) (b : Models M Floor.Theory)
    (old : supports M d Fstar) (f : Frame (onDomain M d) w)
    (validateHeader : ∀ k t, Line.header (Increment.approval C) f.ops k t →
      Scoped M d (Algebra.single (see k)) Action.L) :
    TrueIn M (WF q) := by
  refine realize e b old f q fun P p h => ?_
  have k := Fresh.increment e b old f p C validateHeader
  rw [← st] at k
  exact k h

end

end MahloDomains.Mixed

/-!
# Every internal PR ranking persists across a bounded-induction parent
The inner structure does all arithmetic and all separation.  An arbitrary
external test may appear as a new element of the parent.
-/
namespace MahloDomains.Signed
open SetLogic SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
open IIR IIR.RecursiveMahlo IIR.FiniteTarget IIR.Access IIR.Epoch IIR.Arithmetic IIR.Numeric

noncomputable section
variable {D : Type} {M : Model D} {d a w : D} {q : PR 2}

theorem program (f : Frame M w) (inside : Interior M a Seven.table)
    (ti : SetInduction M w (f.arithmetic.rel q)) :
    ∃ θ R, Origin.Ordinal M θ ∧ Record M (required (f.arithmetic.rel q)) R θ ∧
      ∀ x : Digits M w, Prior M R θ x := by
  obtain ⟨l,v⟩ := holdsDigits f inside.trans
    ((kp_rules _).mp (Seven.all_KP f.kp f.ext inside))
  have root : Bounded M w (required (f.arithmetic.rel q)) :=
    parent f (required_check (Access.real f q))
  have low := Access.inside f inside.trans l q v
  have end₀ : Bounded (onDomain M a) ⟨w,l⟩
      (toInner inside.trans l (required (f.arithmetic.rel q))) :=
    child f inside.trans l v (required_check low)
  have e := ordinal_height f inside.trans
  obtain ⟨R,s⟩ := root.records f _ e
  obtain ⟨Y,i,h⟩ := root.actual f e
  have all : ∀ x : Digits M w, M.mem x.val Y := by
    apply ti Y i
    intro x j
    apply (h x).mpr
    apply Access.close f inside.trans l v.kp root end₀
      (fun z => subject f inside.trans l v (required_screen low z))
    exact fun y p => (h y).mp (j y p)
  exact ⟨_,_,e,s,fun x => (congrFun (s.prior f e) x).mpr ((h x).mp (all x))⟩

theorem transfer (e : Extensional M) (b : Models M Floor.Theory)
    (old : mahlo M d) (pay : TrueIn (onDomain M d) (PR.WF q)) :
    TrueIn M (PR.WF q) := by
  have e' := ext_domain e old.1
  have a : KPRules (onDomain M d) := (kp_rules _).mp fun _ r => old.2 (.base r)
  obtain ⟨w,i⟩ := Origin.has_natural a e'
  let f : Frame (onDomain M d) w := ⟨a,e',i⟩
  have o := (wf_arithmetic a e' q).mp pay w f
  obtain ⟨_,_,j,_⟩ := RecursiveMahlo.reflects_cover e' old.2 w
  obtain ⟨_,_,t,r,s⟩ := program f j o
  exact (Mixed.exact e b old.1 f q).mpr fun E _ => useRecord e b old.1 t r s E

end

end MahloDomains.Signed

namespace MahloDomains.Shift

section
/-!
# A transitive member interprets the next shorter finite theory
Only the extensional and bounded instances of induction hold outside.
-/
open SetLogic SetLogic.PR IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D} {i : Nat} {q : PR 2}

inductive Host (i : Nat) : AxSet where
  | base {C} : Floor.Theory C → Host i C
  | height : Host i (demand i Fstar)

theorem pure {C : F 0} (h : Host i C) : Pure C := by
  cases h with
  | base b => exact Floor.valid b
  | height => exact pure_demand i Fstar

theorem inner (e : Extensional M) (b : Models M Floor.Theory)
    (s : chain M (supports M · Fstar) i d) :
    mahlo M d ∧ Models (onDomain M d) (add KPM i) := by
  have top : supports M d Fstar := by
    cases i with
    | zero => exact s
    | succ _ => exact s.1
  have g := (Floor.atModel b).mp top
  have t := (nested i).mp (chain.map (fun _ => sufficient) s)
  have r : Models (onDomain M d) (compact i) := by
    intro a h
    cases h with
    | base k => exact g.2 (.base k)
    | step => exact (true_domain ..).mpr (capped_inside t).2
  exact ⟨g,(cap_valid i (ext_domain e g.1)).mpr r⟩

theorem lower (p : Provable (add KPM i) (PR.WF q)) :
    Provable (Host i) (PR.WF q) := by
  apply complete_extensional (.base .extensional) (fun _ a => pure a) (pure_wf q)
  intro W N e k
  have u : Models N Floor.Theory := fun _ h => k (.base h)
  obtain ⟨x,t⟩ := (read_demand _ _).mp (k .height)
  obtain ⟨m,h⟩ := inner e u t
  letI : Nonempty {z // N.mem z x} :=
    ((kp_rules (onDomain N x)).mp fun _ h => m.2 (.base h)).nonempty
  exact Signed.transfer e u m (sound h p)

end

section
/-!
# Adjoining one set containing the old structure
Formulas in the ambient pure membership language can be pulled back
uniformly along any fixed pattern of occurrences of the new point.
-/
open SetLogic
variable {D : Type} {M : Model D} {n : Nat}

def extra (M : Model D) : Model (Option D) where
  mem
    | none, _ => False
    | some _, none => True
    | some x, some y => M.mem x y
  ad
    | none => False
    | some x => M.ad x

theorem ext (e : Extensional M) (u : KPRules M) : Extensional (extra M) := by
  rintro (_|x) (_|y) h
  · rfl
  · exact (Origin.no_self u e y ((h (some y)).mp trivial)).elim
  · exact (Origin.no_self u e x ((h (some x)).mpr trivial)).elim
  · exact congrArg some (e x y fun z => h (some z))

def mask (f : Fin n → Bool) (ρ : Fin n → D) : Fin n → Option D :=
  fun i => if f i then some (ρ i) else none

theorem plus (b : Bool) (f : Fin n → Bool) (x : D) (ρ : Fin n → D) :
    mask (cons b f) (cons x ρ) = cons (if b then some x else none) (mask f ρ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem pull [Nonempty D] (M : Model D) {A : F n} (h : Pure A) (f : Fin n → Bool) :
    ∃ B, Pure B ∧ ∀ ρ : Fin n → D,
      Sat M ρ B ↔ Sat (extra M) (mask f ρ) A := by
  induction h with
  | @pos _ x y =>
    by_cases a : f x = true
    · by_cases b : f y = true
      · exact ⟨.mem x y,.pos,fun ρ => by simp [Sat,mask,a,b,extra]⟩
      · exact ⟨.or (.mem x y) (.nmem x y),.join .pos .negative,
          fun ρ => by simp [Sat,mask,a,b,extra,Classical.em]⟩
    · exact ⟨.and (.mem x y) (.nmem x y),.both .pos .negative,
          fun ρ => by simp [Sat,mask,a,extra]⟩
  | @negative _ x y =>
    by_cases a : f x = true
    · by_cases b : f y = true
      · exact ⟨.nmem x y,.negative,fun ρ => by simp [Sat,mask,a,b,extra]⟩
      · exact ⟨.and (.mem x y) (.nmem x y),.both .pos .negative,
          fun ρ => by simp [Sat,mask,a,b,extra]⟩
    · exact ⟨.or (.mem x y) (.nmem x y),.join .pos .negative,
          fun ρ => by simp [Sat,mask,a,extra,Classical.em]⟩
  | both _ _ ih jh =>
    obtain ⟨B,b,t⟩ := ih f
    obtain ⟨C,c,v⟩ := jh f
    exact ⟨.and B C,.both b c,fun ρ => and_congr (t ρ) (v ρ)⟩
  | join _ _ ih jh =>
    obtain ⟨B,b,t⟩ := ih f
    obtain ⟨C,c,v⟩ := jh f
    exact ⟨.or B C,.join b c,fun ρ => or_congr (t ρ) (v ρ)⟩
  | each _ ih =>
    obtain ⟨B,b,t⟩ := ih (cons false f)
    obtain ⟨C,c,v⟩ := ih (cons true f)
    refine ⟨.all (.and B C),.each (.both b c),fun ρ => ?_⟩
    simp only [Sat,t,v,plus,Bool.false_eq_true,↓reduceIte]
    obtain ⟨d⟩ := ‹Nonempty D›
    constructor
    · intro h x
      cases x with
      | none => exact (h d).1
      | some x => exact (h x).2
    · exact fun h x => ⟨h none,h (some x)⟩
  | some _ ih =>
    obtain ⟨B,b,t⟩ := ih (cons false f)
    obtain ⟨C,c,v⟩ := ih (cons true f)
    refine ⟨.ex (.or B C),.some (.join b c),fun ρ => ?_⟩
    simp only [Sat,t,v,plus,Bool.false_eq_true,↓reduceIte]
    obtain ⟨d⟩ := ‹Nonempty D›
    constructor
    · rintro ⟨x,h|h⟩
      · exact ⟨none,h⟩
      · exact ⟨some x,h⟩
    · rintro ⟨_|x,h⟩
      · exact ⟨d,.inl h⟩
      · exact ⟨x,.inr h⟩

end

section
/-!
# Pure set induction holds in the extension
The new point itself is treated only after the old domain is exhausted.
-/
open SetLogic SetLogic.PR IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {A : F (n+1)}

theorem all_ind (k : KPRules M) (u : Pure A) (ρ : Fin n → Option D) :
    SetInd (extra M) (fun x => Sat (extra M) (cons x ρ) A) := by
  letI := k.nonempty
  obtain ⟨d⟩ := k.nonempty
  let c := fun i => (ρ i).getD d
  let f := fun i => (ρ i).isSome
  have r : mask f c = ρ := by
    funext i
    change (if (ρ i).isSome then some ((ρ i).getD d) else none) = ρ i
    cases ρ i <;> rfl
  obtain ⟨B,b,t⟩ := pull M u (cons true f)
  have eq (x : D) : Sat M (cons x c) B ↔ Sat (extra M) (cons (some x) ρ) A := by
    rw [t,plus,r]
    rfl
  intro step
  have old (x : D) : Sat (extra M) (cons (some x) ρ) A := by
    apply (eq x).mp
    apply k.induction B b c _ x
    intro y before
    apply (eq y).mpr
    apply step
    rintro (_|z) h
    · exact False.elim h
    · exact (eq z).mp (before z h)
  rintro (_|x)
  · apply step
    rintro (_|z) h
    · exact False.elim h
    · exact old z
  · exact old x

theorem floor (e : Extensional M) (k : KPRules M) : Models (extra M) Floor.Theory := by
  intro C h
  cases h with
  | extensional => exact (true_ext _).mpr fun x y _ p => (ext e k x y p) ▸ id
  | induction A a => exact (true_ind _ _).mpr (all_ind k a.pure)

abbrev oldType (M : Model D) := {x : Option D // (extra M).mem x none}
abbrev old (M : Model D) := onDomain (extra M) none

def seat (M : Model D) (x : D) : oldType M := ⟨some x,trivial⟩

theorem reached (u : oldType M) : ∃ x, seat M x = u := by
  rcases u with ⟨_|x,m⟩
  · exact False.elim m
  · exact ⟨x,rfl⟩

theorem seated (M : Model D) (x : D) (ρ : Fin n → D) :
    cons (seat M x) (seat M ∘ ρ) = seat M ∘ cons x ρ := by
  funext i
  cases i using Fin.cases <;> rfl

theorem on_old (M : Model D) (A : F n) (ρ : Fin n → D) :
    Sat (old M) (seat M ∘ ρ) A ↔ Sat M ρ A := by
  induction A with
  | mem | nmem | ad | nad => rfl
  | and A B ih jh => exact and_congr (ih ρ) (jh ρ)
  | or A B ih jh => exact or_congr (ih ρ) (jh ρ)
  | all A ih =>
    simp only [Sat]
    constructor
    · exact fun h x => (ih _).mp (seated M x ρ ▸ h _)
    · intro h y
      obtain ⟨x,rfl⟩ := reached y
      rw [seated]
      exact (ih _).mpr (h x)
  | ex A ih =>
    simp only [Sat]
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,rfl⟩ := reached y
      rw [seated] at h
      exact ⟨x,(ih _).mp h⟩
    · rintro ⟨x,h⟩
      exact ⟨seat M x,by rw [seated]; exact (ih _).mpr h⟩

theorem on_sentence (M : Model D) (C : F 0) :
    TrueIn (old M) C ↔ TrueIn M C := by
  have h : seat M ∘ (Fin.elim0 : Fin 0 → D) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have k := on_old M C Fin.elim0
  rw [h] at k
  exact k

end

end MahloDomains.Shift

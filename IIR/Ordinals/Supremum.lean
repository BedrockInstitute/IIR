module

public import IIR.Ordinals.OrderTypes

@[expose] public section

set_option autoImplicit false

/-! Associate each point of a well-order with the segment below it. Points correspond
bijectively to strictly smaller order types. The strict order on all these order types
is itself well founded. -/
namespace SetLogic.Ordinal

def rank (A : WO) (x : A.carrier) : Ord := typeOf (A.seg x)

variable {A : WO} {x y : A.carrier} {α : Ord}

theorem rank_lt_rank : rank A x < rank A y ↔ A.lt x y :=
  ⟨WO.seg_lt, WO.lt_seg⟩

theorem rank_lt (A : WO) (x : A.carrier) : rank A x < typeOf A :=
  lt_type.mpr ⟨x, WO.Same.refl _⟩

theorem realize (p : α < typeOf A) : ∃ x, α = rank A x := by
  obtain ⟨B, rfl⟩ := exists_type α
  obtain ⟨x, e⟩ := lt_type.mp p
  exact ⟨x, eq_type.mpr e⟩

theorem rank_rank (z : (A.seg x).carrier) : rank (A.seg x) z = rank A z.val :=
  eq_type.mpr (A.nested z)

theorem rank_acc (A : WO) (x : A.carrier) : Acc (fun α β : Ord => α < β) (rank A x) := by
  induction x using A.wf.induction with
  | h x ih =>
    apply Acc.intro
    intro β p
    obtain ⟨y, e⟩ := realize (A := A.seg x) p
    rw [e, rank_rank]
    exact ih y.val y.property

theorem wellFounded : WellFounded (fun α β : Ord => α < β) := by
  constructor
  intro α
  obtain ⟨A, rfl⟩ := exists_type α
  apply Acc.intro
  intro β p
  obtain ⟨x, rfl⟩ := realize p
  exact rank_acc A x

end SetLogic.Ordinal

/-! Identify points of a small family of well-orders when their preceding segments are
isomorphic. The quotient stays in the same universe and is ordered by the types of
these segments. Every initial segment below an original point is represented. -/
namespace SetLogic.Ordinal.Merge

variable {I : Type} (W : I → WO)
abbrev Occurrence := Σ i, (W i).carrier

def key (p : Occurrence W) : Ord := rank (W p.1) p.2

def alike : Setoid (Occurrence W) where
  r p q := key W p = key W q
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def Point : Type := Quotient (alike W)

def put (i : I) (x : (W i).carrier) : Point W :=
  Quotient.mk (alike W) ⟨i,x⟩

def val : Point W → Ord :=
  Quotient.lift (s := alike W) (key W) (fun _ _ h => h)

theorem value (i : I) (x : (W i).carrier) : val W (put W i x) = rank (W i) x := rfl

theorem inj {p q : Point W} (e : val W p = val W q) : p = q := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep (s := alike W) p
  obtain ⟨y,rfl⟩ := Quotient.exists_rep (s := alike W) q
  exact Quotient.sound (s := alike W) e

theorem origin (p : Point W) : ∃ i x, p = put W i x := by
  obtain ⟨⟨i,x⟩,rfl⟩ := Quotient.exists_rep (s := alike W) p
  exact ⟨i,x,rfl⟩

def order : WO where
  carrier := Point W
  lt x y := val W x < val W y
  law := by
    refine ⟨fun x => irrefl _, fun h k => lt_trans h k, ?_⟩
    intro x y ne
    rcases trichotomy (val W x) (val W y) with l | e | l
    · exact .inl l
    · exact (ne (inj W e)).elim
    · exact .inr l
  wf := pull_wf wellFounded (val W) (fun h => h)

theorem rising (i : I) : WO.Rises (W i) (order W) (put W i) :=
  fun h => rank_lt_rank.mpr h

theorem initial (i : I) : WO.Down (W i) (order W) (put W i) := by
  intro x y p
  change val W y < typeOf ((W i).seg x) at p
  obtain ⟨z,e⟩ := realize p
  rw [rank_rank] at e
  exact ⟨z.val, inj W e.symm⟩

theorem rank_eq (p : Point W) : rank (order W) p = val W p := by
  obtain ⟨i,x,rfl⟩ := origin W p
  exact eq_type.mpr (WO.restrict_iso (rising W i) (initial W i) x).symm

theorem earlier (α : Ord) : α < typeOf (order W) ↔ ∃ i, α < typeOf (W i) := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := realize h
    obtain ⟨i,x,rfl⟩ := origin W p
    rw [rank_eq, value]
    exact ⟨i,rank_lt _ _⟩
  · rintro ⟨i,h⟩
    exact lt_of_le h (le_type.mpr ⟨_, rising W i⟩)

end SetLogic.Ordinal.Merge

/-! Construct the supremum of any small family, including the empty family. Its strict
predecessors form the union of the strict predecessors of the members, giving the
least upper bound property. -/
namespace SetLogic.Ordinal

variable {I : Type} {α β γ : Ord}

noncomputable def sup (F : I → Ord) : Ord :=
  typeOf (Merge.order (fun i => representative (F i)))

theorem lt_sup {F : I → Ord} : α < sup F ↔ ∃ i, α < F i := by
  unfold sup
  rw [Merge.earlier]
  simp only [represented]

theorem le_sup (F : I → Ord) (i : I) : F i ≤ sup F :=
  le_of_not_gt (fun p => irrefl _ (lt_sup.mpr ⟨i,p⟩))

theorem sup_le {F : I → Ord} (h : ∀ i, F i ≤ α) : sup F ≤ α := by
  apply le_of_not_gt
  intro p
  obtain ⟨i, e⟩ := lt_sup.mp p
  exact lt_not_ge.mp e (h i)

end SetLogic.Ordinal

/-! Verify internal recursion records for fixed base and step functions. The witnesses
are actual rows in a set, so the number domain may be nonstandard. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

variable {r : (Fin n → Digits M w) → Digits M w}
  {g : (Fin (n+2) → Digits M w) → Digits M w}

def TraceLine (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w) (R : D)
    (i : Digits M w) (v : Fin n → Digits M w) (a : Digits M w) :=
  (i = f.zero ∧ r v = a) ∨ ∃ j b, f.succ j = i ∧ f.At R (cons j v) b ∧ g (cons j (cons b v)) = a

def Trace (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w) (R : D) :=
  ∀ i v a, f.At R (cons i v) a → f.TraceLine r g R i v a

def Computes (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w)
    (i : Digits M w) (v : Fin n → Digits M w) (a : Digits M w) :=
  ∃ R, f.Trace r g R ∧ f.At R (cons i v) a

omit f in
theorem cons_avail {i : X → Digits M w} {v : X → Fin n → Digits M w}
    (hi : s.available (fun x => (i x).val)) (hv : ∀ j, s.available (fun x => (v x j).val)) :
    ∀ j, s.available (fun x => (cons (i x) (v x) j).val) := by
  intro j
  cases j using Fin.cases with
  | zero => exact hi
  | succ j => simp only [cons_succ]; exact hv _

theorem atCons {R : X → D} {i a : X → Digits M w} {v : X → Fin n → Digits M w}
    (p : s.available R) (hi : s.available (fun x => (i x).val))
    (hv : ∀ j, s.available (fun x => (v x j).val)) (ha : s.available (fun x => (a x).val)) :
    Express M c s (fun x => f.At (R x) (cons (i x) (v x)) (a x)) :=
  f.at_def (v := fun x => cons (i x) (v x)) (b := a) p (cons_avail hi hv) ha

theorem line_exp (hr : Numeric M w r) (hg : Numeric M w g)
    {R : X → D} {i a : X → Digits M w} {v : X → Fin n → Digits M w}
    (p : s.available R) (hi : s.available (fun x => (i x).val))
    (hv : ∀ j, s.available (fun x => (v x j).val)) (ha : s.available (fun x => (a x).val)) :
    Express M .bounded s (fun x => f.TraceLine r g (R x) (i x) (v x) (a x)) := by
  unfold TraceLine
  apply Express.or
  · exact (f.zero_expr (v := i) hi).and (hr v a hv ha)
  · apply Express.bex
    apply Express.bex
    apply Express.and
    · apply f.succ_expr
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Scope.extend_prev _ (Scope.extend_prev _ hi)
    apply Express.and
    · apply f.atCons
      · exact Scope.extend_prev _ (Scope.extend_prev _ p)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact fun j => Scope.extend_prev _ (Scope.extend_prev _ (hv j))
      · exact Scope.extend_last _ _
    · apply hg
      · apply cons_avail
        · exact Scope.extend_prev _ (Scope.extend_last _ _)
        · apply cons_avail
          · exact Scope.extend_last _ _
          · exact fun j => Scope.extend_prev _ (Scope.extend_prev _ (hv j))
      · exact Scope.extend_prev _ (Scope.extend_prev _ ha)

theorem trace_exp (hr : Numeric M w r) (hg : Numeric M w g)
    {R : X → D} (p : s.available R) :
    Express M .bounded s (fun x => f.Trace r g (R x)) := by
  unfold Trace
  apply Express.ball
  apply Express.everyVec
  apply Express.ball
  apply Express.imp
  · apply f.atCons
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_prev _ p))
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_last _ _))
    · exact fun j => Scope.extend_prev _ (Scope.coordinate _ j)
    · exact Scope.extend_last _ _
  · apply f.line_exp hr hg
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_prev _ p))
    · exact Scope.extend_prev _ ((Scope.before _ _ _ n) (Scope.extend_last _ _))
    · exact fun j => Scope.extend_prev _ (Scope.coordinate _ j)
    · exact Scope.extend_last _ _

theorem computes_exp (hr : Numeric M w r) (hg : Numeric M w g)
    {i a : X → Digits M w} {v : X → Fin n → Digits M w}
    (hi : s.available (fun x => (i x).val))
    (hv : ∀ j, s.available (fun x => (v x j).val)) (ha : s.available (fun x => (a x).val)) :
    Express M .unbounded s (fun x => f.Computes r g (i x) (v x) (a x)) := by
  letI := f.kp.nonempty
  unfold Computes
  apply Express.ex
  apply Express.and
  · exact (f.trace_exp hr hg (Scope.extend_last _ _)).pure
  · apply f.atCons
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ hi
    · exact fun j => Scope.extend_prev _ (hv j)
    · exact Scope.extend_prev _ ha

variable {i j a b : Digits M w} {v : Fin n → Digits M w} {R S : D}

theorem insert_line (hr : f.Trace r g R) (u : f.TraceLine r g R i v a) :
    f.Computes r g i v a := by
  obtain ⟨S,t⟩ := f.plus (f.pack (cons i v) a) R
  have larger {k : Digits M w} {x : Fin n → Digits M w} {y : Digits M w}
      (h : f.TraceLine r g R k x y) : f.TraceLine r g S k x y := by
    rcases h with p|⟨l,z,e,h,q⟩
    · exact .inl p
    · exact .inr ⟨l,z,e,(t _).mpr (.inl h),q⟩
  refine ⟨S,?_,(t _).mpr (.inr rfl)⟩
  intro k x y h
  rcases (t _).mp h with p|p
  · exact larger (hr _ _ _ p)
  · obtain ⟨e,rfl⟩ := f.pack_unique (x := cons k x) (y := y) p
    have ki : k = i := congrFun e 0
    have xv : x = v := funext fun l => by simpa only [cons_succ] using congrFun e l.succ
    rw [ki,xv]
    exact larger u

theorem computes_zero (r : (Fin n → Digits M w) → Digits M w)
    (g : (Fin (n+2) → Digits M w) → Digits M w) (x : Fin n → Digits M w) :
    f.Computes r g f.zero x (r x) :=
  f.insert_line (R := f.zero.val) (fun _ _ _ h => (f.emp _ h).elim) (.inl ⟨rfl,rfl⟩)

theorem computes_step (p : f.Computes r g i v a) :
    f.Computes r g (f.succ i) v (g (cons i (cons a v))) := by
  obtain ⟨R,t,u⟩ := p
  exact f.insert_line t (.inr ⟨_,_,rfl,u,rfl⟩)

theorem computes_total (hr : Numeric M w r) (hg : Numeric M w g)
    (v : Fin n → Digits M w) (i : Digits M w) : ∃ a, f.Computes r g i v a := by
  let P (j : Digits M w) := ∃ a, f.Computes r g j v a
  have d : Express M .unbounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.bex
    apply f.computes_exp hr hg
    · exact Scope.extend_prev _ (Scope.only _)
    · exact fun _ => Scope.const _ _
    · exact Scope.extend_last _ _
  exact f.induction d ⟨_,f.computes_zero r g v⟩
    (fun _ ⟨_,u⟩ => ⟨_,f.computes_step u⟩) i

theorem computes_unique (hr : Numeric M w r) (hg : Numeric M w g)
    (p : f.Computes r g i v a) (q : f.Computes r g i v b) : a = b := by
  let P (j : Digits M w) :=
    ∀ a b, f.Computes r g j v a → f.Computes r g j v b → a = b
  have d : Express M .unbounded (Scope.one Subtype.val) P := by
    unfold P
    apply Express.ball
    apply Express.ball
    apply Express.imp
    · apply f.computes_exp hr hg
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact fun _ => Scope.const _ _
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
    apply Express.imp
    · apply f.computes_exp hr hg
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact fun _ => Scope.const _ _
      · exact Scope.extend_last _ _
    · simp only [Subtype.ext_iff]
      exact Express.eq f.ext (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
  suffices ∀ j, P j from this i a b p q
  apply f.induction d
  · rintro x y ⟨R,r,l⟩ ⟨S,s,j⟩
    rcases r _ _ _ l with ⟨_,u⟩|⟨t,_,e,_⟩
    · rcases s _ _ _ j with ⟨_,k⟩|⟨t,_,e,_⟩
      · exact u.symm.trans k
      · exact (f.succ_ne_zero _ e).elim
    · exact (f.succ_ne_zero _ e).elim
  · rintro j ih x y ⟨R,t,l⟩ ⟨S,s,u⟩
    rcases t _ _ _ l with ⟨e,_⟩|⟨k,p,e,kp,vp⟩
    · exact (f.succ_ne_zero _ e).elim
    rcases s _ _ _ u with ⟨e,_⟩|⟨m,q,e',mq,vq⟩
    · exact (f.succ_ne_zero _ e).elim
    obtain rfl := f.succ_inj e
    obtain rfl := f.succ_inj e'
    have eq := ih p q ⟨_,t,kp⟩ ⟨_,s,mq⟩
    exact vp.symm.trans (eq.symm ▸ vq)

end
end Frame
end SetLogic.PR

/-! Given NatSet in a KP model, bounded records and collection in the ambient domain
supply the numerical graph of every fixed program. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

structure Operation (f : Frame M w) (n : Nat) where
  val : (Fin n → Digits M w) → Digits M w
  spec : Numeric M w val

variable (r : f.Operation n) (s : f.Operation (n+2))
def loop (x : Fin (n+1) → Digits M w) : Digits M w :=
  (f.computes_total r.spec s.spec (fun i => x i.succ) (x 0)).choose

theorem loop_spec (x : Fin (n+1) → Digits M w) :
    f.Computes r.val s.val (x 0) (fun i => x i.succ) (f.loop r s x) :=
  (f.computes_total r.spec s.spec _ _).choose_spec

theorem loop_cons (i : Digits M w) (v : Fin n → Digits M w) :
    f.Computes r.val s.val i v (f.loop r s (cons i v)) := by
  simpa only [cons_zero,cons_succ] using f.loop_spec r s (cons i v)

theorem loop_base (v : Fin n → Digits M w) : f.loop r s (cons f.zero v) = r.val v :=
  f.computes_unique r.spec s.spec (f.loop_cons r s _ _) (f.computes_zero _ _ _)

theorem loop_step (i : Digits M w) (v : Fin n → Digits M w) :
    f.loop r s (cons (f.succ i) v) = s.val (cons i (cons (f.loop r s (cons i v)) v)) :=
  f.computes_unique r.spec s.spec (f.loop_cons r s _ _) (f.computes_step (f.loop_cons r s _ _))

theorem loop_numeric : Numeric M w (f.loop r s) := by
  let P (v : Fin (n+1) → Digits M w) (R : D) := f.Trace r.val s.val R ∧ ∃ y, f.At R v y
  obtain ⟨S,seen⟩ := f.tuple_collection (P := P) (by
    intro X a x b u t
    unfold P
    apply Express.and
    · exact f.trace_exp r.spec s.spec t
    · apply Express.bex
      apply f.at_def
      · exact Scope.extend_prev _ t
      · exact fun i => Scope.extend_prev _ (u i)
      · exact Scope.extend_last _ _) (by
    intro v
    obtain ⟨R,a,g⟩ := f.loop_spec r s v
    rw [vec_eta] at g
    exact ⟨R,a,_,g⟩)
  intro X a x b u t
  have h : Express M .bounded a (fun z => ∃ R : Digits M S,
      f.Trace r.val s.val R.val ∧ f.At R.val (x z) (b z)) := by
    apply Express.bex
    apply Express.and
    · exact f.trace_exp r.spec s.spec (Scope.extend_last _ _)
    · apply f.at_def
      · exact Scope.extend_last _ _
      · exact fun i => Scope.extend_prev _ (u i)
      · exact Scope.extend_prev _ t
  have uniq (z : X) (y : Digits M w) (R : D) (p : f.Trace r.val s.val R)
      (v : f.At R (x z) y) : f.loop r s (x z) = y :=
    f.computes_unique r.spec s.spec (f.loop_spec r s (x z)) ⟨R,p,by rw [vec_eta]; exact v⟩
  refine h.transport ?_
  intro z
  constructor
  · rintro ⟨R,p,v⟩
    exact uniq z _ _ p v
  · intro e
    obtain ⟨R,k,p,y,v⟩ := seen (x z)
    have eq := (uniq z y R p v).symm.trans e
    exact ⟨⟨R,k⟩,p,eq ▸ v⟩

def calculate : {n : Nat} → PR n → f.Operation n
  | _, .null => ⟨fun _ => f.zero, by
      intro X a x b _ t
      exact (f.zero_expr (v := b) t).transport fun _ => eq_comm⟩
  | _, .next => ⟨fun x => f.succ (x 0), by
      intro X a x b u t
      exact f.succ_expr (v := fun z => x z 0) (t := b) (u 0) t⟩
  | _, .var i => ⟨fun x => x i, by
      intro X a x b u t
      exact (Express.eq f.ext (u i) t).transport fun _ => Subtype.ext_iff.symm⟩
  | _, .comp p q => ⟨fun x => (calculate p).val (fun i => (calculate (q i)).val x),
      numeric_comp (calculate p).spec (fun i => (calculate (q i)).spec)⟩
  | _, .prec z s => ⟨_, f.loop_numeric (calculate z) (calculate s)⟩

def arithmetic : Algebra (Digits M w) where
  zero := f.zero
  succ := f.succ
  run q := (f.calculate q).val
  null _ := rfl
  next _ := rfl
  var _ _ := rfl
  comp _ _ _ := rfl
  base z s x := f.loop_base (f.calculate z) (f.calculate s) x
  step z s i x := f.loop_step (f.calculate z) (f.calculate s) i x

theorem correct : f.Correct f.arithmetic :=
  ⟨f.emp,f.follows,fun q => f.numeric_iff.mp (f.calculate q).spec⟩

theorem possible : ∃ a, f.Correct a := ⟨_,f.correct⟩

end
end Frame
end SetLogic.PR

/-! Instantiate all graph parameters by the program graphs constructed in KP to
discharge the graph existence requirements. -/
namespace SetLogic.PR
variable {D : Type} {M : Model D}

theorem wf_arithmetic (k : KPRules M) (e : Extensional M) (q : PR 2) :
    TrueIn M (WF q) ↔
      ∀ w, ∀ f : Frame M w, SetInduction M w (f.arithmetic.rel q) :=
  ⟨fun h _ f => use_wf f.correct h,
   fun h => wf_from_one_per_frame k e q (fun w f => ⟨_, f.correct, h w f⟩)⟩

theorem search_arithmetic (k : KPRules M) (e : Extensional M) (q : PR 2) :
    TrueIn M («Π₂» q) ↔ ∀ w, ∀ f : Frame M w, HasWitness f.arithmetic q := by
  refine ⟨fun h _ f => use_search f.correct h, fun h => ?_⟩
  rw [true_search k e (fun _ f => f.possible)]
  intro w f a ha
  unfold HasWitness
  rw [ha.rel_agrees f.correct]
  exact h w f

end SetLogic.PR

/-! The ordinal of a theory is the supremum of the primitive recursive strict linear
orders that are externally well founded and whose WF sentences the theory proves.
Under soundness for these sentences one can range over all such provable linear
orders. -/
namespace SetLogic.Ordinal

def L (S : AxSet) (q : PR 2) : Prop :=
  Line.Strict (PR.holds q) ∧ Provable S (PR.WF q)

def Reliable (S : AxSet) : Prop := ∀ q, L S q → WellFounded (PR.holds q)

def line (q : PR 2) (l : Line.Strict (PR.holds q)) (w : WellFounded (PR.holds q)) : WO :=
  ⟨Nat, PR.holds q, l, w⟩

def lineType (q : PR 2) (l : Line.Strict (PR.holds q)) (w : WellFounded (PR.holds q)) : Ord :=
  typeOf (line q l w)

abbrev Certified (S : AxSet) := {q : PR 2 // L S q ∧ WellFounded (PR.holds q)}

def value (S : AxSet) (c : Certified S) : Ord :=
  lineType c.val c.property.1.1 c.property.2

noncomputable def o (S : AxSet) : Ord := sup (value S)

variable {S : AxSet} {q : PR 2} {α : Ord}

theorem line_le (h : L S q) (w : WellFounded (PR.holds q)) :
    lineType q h.1 w ≤ o S :=
  le_sup (value S) ⟨q,h,w⟩

theorem o_le (p : ∀ q, ∀ h : L S q, ∀ w : WellFounded (PR.holds q), lineType q h.1 w ≤ α) :
    o S ≤ α :=
  sup_le fun c => p c.val c.property.1 c.property.2

end SetLogic.Ordinal

/-! Derive external well-foundedness from induction over internal subsets. Full
separation is used only in the model built in Lean and adds no axiom to the object
theory. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

open PR Ordinal
variable {w : D} {q : PR 2}

theorem extern_well (f : Frame M w)
    (sep : ∀ P, CanSeparate M P) (h : SetInduction M w (f.arithmetic.rel q)) :
    WellFounded (PR.holds q) := by
  let a := f.arithmetic
  let P (x : D) := ∀ i, (a.numeral i).val = x → Acc (PR.holds q) i
  obtain ⟨X,eq⟩ := sep P w
  have subw : sub M.mem X w := fun x hx => ((eq x).mp hx).1
  have prog (x : Digits M w)
      (ih : ∀ y : Digits M w, a.rel q y x → M.mem y.val X) :
      M.mem x.val X := by
    refine (eq _).mpr ⟨x.property,?_⟩
    intro i e
    have d : a.numeral i = x := Subtype.ext e
    subst x
    apply Acc.intro
    intro j hj
    have v := ih (a.numeral j) ((f.correct.holds_numerals q j i).mpr hj)
    exact ((eq _).mp v).2 j rfl
  exact ⟨fun i => ((eq _).mp (h X subw prog (a.numeral i))).2 i rfl⟩

theorem well_founded (q : PR 2) (p : Provable T (PR.WF q)) :
    WellFounded (PR.holds q) := by
  letI := kp.nonempty
  obtain ⟨w,nat⟩ := Origin.has_natural kp extensional
  let f : Frame model w := ⟨kp,extensional,nat⟩
  exact extern_well f separation ((wf_arithmetic kp extensional q).mp (sound models p) w f)

theorem reliable : Reliable T := fun q h => well_founded q h.2

end
end SetLogic.HC

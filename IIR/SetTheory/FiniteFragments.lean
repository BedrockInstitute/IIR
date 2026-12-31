module

public import IIR.Recursion.Programs

@[expose] public section

set_option autoImplicit false

/-! Use separate bounded tests for being an output and for containing all outputs.
When parameters range over members of the preceding page, collection gives a bound and
bounded separation removes the excess. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

def Covers (M : Model D) (P : D → Prop) (a : D) := ∀ y, P y → M.mem y a
def Exact (M : Model D) (P : D → Prop) (a : D) :=
  Covers M P a ∧ ∀ y, M.mem y a → P y

structure Page (M : Model D) (s : Scope D X) (P : X → D → Prop) : Prop where
  elem : Express M .bounded (s.extend id) (fun p => P p.1 p.2)
  full : Express M .bounded (s.extend id) (fun p => Covers M (P p.1) p.2)
  cap : ∀ x, ∃ a, Covers M (P x) a

theorem shift {π : Y → X} {v : Y → D} (a : s.map t π) (b : t.available v) :
    (s.extend id).map t (fun y => (π y,v y)) := by
  rintro u (rfl|⟨r,h,e⟩)
  · exact b
  · rw [show u = fun x => r x.1 from funext e]
    exact a h

theorem fixed (s : Scope D X) (t : Scope D Y) (x : X) :
    s.map t (fun _ => x) := fun {u} _ => t.const (u x)

theorem Exact.iff_mem {P : D → Prop} {a : D} (h : Exact M P a) (x : D) :
    M.mem x a ↔ P x := ⟨h.2 x,h.1 x⟩

theorem Exact.unique {P : D → Prop} {a b : D} (e : Extensional M)
    (u : Exact M P a) (v : Exact M P b) : a = b :=
  e a b fun x => (u.iff_mem x).trans (v.iff_mem x).symm

namespace Page
variable {P Q : X → D → Prop}

theorem test (p : Page M s P) [Nonempty D] :
    Express M .bounded (s.extend id) (fun u => Exact M (P u.1) u.2) := by
  apply Express.and p.full
  apply Express.every (s.extend_last id)
  exact p.elem.reindex (shift (Scope.chain (s.pull _ _) ((s.extend id).pull _ _))
    ((s.extend id).extend_last id))

theorem produced (p : Page M s P) (k : KPRules M) (x : X) :
    ∃ a, Exact M (P x) a := by
  obtain ⟨b,cap⟩ := p.cap x
  have u : Express M .bounded (Scope.one Subtype.val) (fun a : Digits M b => P x a.val) :=
    p.elem.reindex (shift (fixed _ _ x) (Scope.only _))
  obtain ⟨a,suba,ha⟩ := u.sep k
  exact ⟨a,fun y h => (ha ⟨y,cap y h⟩).mpr h,fun y h => (ha ⟨y,suba y h⟩).mp h⟩

theorem input [Nonempty D] {v : X → D} (h : s.available v) :
    Page M s (fun x y => M.mem y (v x)) := by
  refine ⟨Express.mem (s.extend_last id) (Scope.extend_prev _ h),?_,
    fun x => ⟨v x,fun _ a => a⟩⟩
  unfold Covers
  apply Express.every (Scope.extend_prev _ h)
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (s.extend_last id))

theorem one (k : KPRules M) (vis : Express M .bounded (s.extend id) (fun x => P x.1 x.2))
    (total : ∀ x, ∃ y, P x y)
    (uniq : ∀ x a b, P x a → P x b → a = b) : Page M s P := by
  letI := k.nonempty
  refine ⟨vis,?_,?_⟩
  · have h : Express M .bounded (s.extend id)
        (fun x => ∃ y, M.mem y x.2 ∧ P x.1 y) :=
      Express.some (s.extend_last id)
        (vis.reindex (shift (Scope.chain (s.pull _ _) ((s.extend id).pull _ _))
          ((s.extend id).extend_last id)))
    refine h.transport ?_
    intro x
    constructor
    · rintro ⟨a,g,u⟩ b v
      exact uniq x.1 a b u v ▸ g
    · intro f
      obtain ⟨a,g⟩ := total x.1
      exact ⟨a,f a g,g⟩
  · intro x
    obtain ⟨a,g⟩ := total x
    obtain ⟨b,h,_⟩ := k.pair a a
    exact ⟨b,fun y v => uniq x a y g v ▸ h⟩

theorem either (k : KPRules M) (p : Page M s P) (q : Page M s Q) :
    Page M s (fun x y => P x y ∨ Q x y) := by
  refine ⟨p.elem.or q.elem,(p.full.and q.full).transport ?_,?_⟩
  · exact fun _ => ⟨fun h y v => v.elim (h.1 y) (h.2 y),
      fun h => ⟨fun y v => h y (.inl v),fun y v => h y (.inr v)⟩⟩
  · intro x
    obtain ⟨a,ha⟩ := p.cap x
    obtain ⟨b,hb⟩ := q.cap x
    obtain ⟨r,g,d⟩ := k.pair a b
    obtain ⟨c,h⟩ := k.union r
    exact ⟨c,fun y v => v.elim (fun e => h a g y (ha y e)) (fun e => h b d y (hb y e))⟩

theorem gather (k : KPRules M) {R : (X × D) → D → Prop} {v : X → D}
    (a : s.available v) (p : Page M (s.extend id) R) :
    Page M s (fun x y => ∃ z, M.mem z (v x) ∧ R (x,z) y) := by
  letI := k.nonempty
  have swap : ((s.extend id).extend id).map ((s.extend id).extend id)
      (fun u => ((u.1.1,u.2),u.1.2)) :=
    shift (shift (Scope.chain (s.pull _ _) ((s.extend id).pull _ _))
      ((s.extend id).extend_last id)) (Scope.extend_prev _ (s.extend_last id))
  refine ⟨Express.some (Scope.extend_prev _ a) (p.elem.reindex swap),?_,?_⟩
  · have h : Express M .bounded (s.extend id)
        (fun x => ∀ y, M.mem y (v x.1) → Covers M (R (x.1,y)) x.2) :=
      Express.every (Scope.extend_prev _ a) (p.full.reindex swap)
    refine h.transport ?_
    intro x
    constructor
    · rintro h y ⟨z,l,r⟩
      exact h z l y r
    · exact fun h z l y r => h y ⟨z,l,r⟩
  · intro x
    let F (z : Digits M (v x)) (b : D) := Covers M (R (x,z.val)) b
    have g : Express M .bounded ((Scope.one Subtype.val).extend id)
        (fun u => F u.1 u.2) :=
      p.full.reindex (shift (shift (fixed _ _ x) (Scope.extend_prev _ (Scope.only _)))
        (Scope.extend_last _ _))
    obtain ⟨b,h⟩ := Express.collect (p := F) g k (fun z => p.cap (x,z.val))
    obtain ⟨c,t⟩ := k.union b
    refine ⟨c,?_⟩
    rintro y ⟨z,l,r⟩
    obtain ⟨d,o,u⟩ := h ⟨z,l⟩
    exact t d o y (u y r)

end Page
end SetLogic.Thin

/-! The syntactic arity is fixed externally. Parameter values range over the preceding
page inside the model. For each fixed bounded formula, collect the separation results
for all parameters and all base sets at once. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

namespace Page

theorem congr {P Q : X → D → Prop} (p : Page M s P)
    (h : ∀ x y, P x y ↔ Q x y) : Page M s Q :=
  (show P = Q from funext fun x => funext fun y => propext (h x y)) ▸ p

theorem outputs (k : KPRules M) (e : Extensional M)
    {P : X → D → Prop} (p : Page M s P) :
    Page M s (fun x y => Exact M (P x) y) := by
  letI := k.nonempty
  exact one k p.test (p.produced k) fun _ _ _ q r => q.unique e r

theorem point (k : KPRules M) (e : Extensional M) {u : X → D} (v : s.available u) :
    Page M s (fun x y => y = u x) :=
  one k (Express.eq e (s.extend_last _) (Scope.extend_prev _ v))
    (fun _ => ⟨_,rfl⟩) (fun _ _ _ a b => a.trans b.symm)

theorem bindVec (k : KPRules M) {u : X → D} (v : s.available u)
    {R : X → (Fin n → D) → D → Prop}
    (h : ∀ {Y : Type} {t : Scope D Y} (π : Y → X) (ρ : Y → Fin n → D),
      s.map t π → (∀ i, t.available (fun y => ρ y i)) →
      Page M t (fun y => R (π y) (ρ y))) :
    Page M s (fun x b => ∃ ρ, Members M (u x) ρ ∧ R x ρ b) := by
  induction n generalizing X with
  | zero =>
    apply (h id (fun _ => Fin.elim0) s.ident (fun i => Fin.elim0 i)).congr
    intro x b
    constructor
    · exact fun g => ⟨_,fun i => Fin.elim0 i,g⟩
    · rintro ⟨ρ,_,g⟩
      exact (show ρ = Fin.elim0 from funext fun i => Fin.elim0 i) ▸ g
  | succ n ih =>
    let T (x : X × D) (ρ : Fin n → D) := R x.1 (cons x.2 ρ)
    have a : Page M (s.extend id)
        (fun x b => ∃ ρ, Members M (u x.1) ρ ∧ T x ρ b) := by
      apply ih (u := fun x => u x.1) (R := T) (Scope.extend_prev _ v)
      intro Y t π ρ l r
      apply h (fun y => (π y).1) (fun y => cons (π y).2 (ρ y)) (Scope.chain (s.pull _ _) l)
      intro i
      cases i using Fin.cases with
      | zero => exact l (s.extend_last _)
      | succ i => simp only [cons_succ]; exact r i
    apply (gather k v a).congr
    intro x b
    constructor
    · rintro ⟨z,hz,ρ,w,q⟩
      exact ⟨_,w.extend hz,q⟩
    · rintro ⟨ρ,r,q⟩
      refine ⟨ρ 0,r 0,(fun i => ρ i.succ),fun i => r i.succ,?_⟩
      unfold T
      rwa [vec_eta]

end Page

def Slice (M : Model D) (A : F (n+1)) (r : D) (ρ : Fin n → D) (y : D) :=
  M.mem y r ∧ Sat M (cons y ρ) A

def Cuts (M : Model D) (A : F (n+1)) (a b : D) :=
  ∃ r, M.mem r a ∧ ∃ ρ, Members M a ρ ∧ Exact M (Slice M A r ρ) b

theorem slice_exp (k : KPRules M) {A : F (n+1)} (h : Matrix A)
    {r : X → D} {ρ : X → Fin n → D} (u : s.available r)
    (q : ∀ i, s.available (fun x => ρ x i)) :
    Page M s (fun x => Slice M A (r x) (ρ x)) := by
  letI := k.nonempty
  have test : Express M .bounded (s.extend id)
      (fun p => Sat M (cons p.2 (ρ p.1)) A) := by
    refine ⟨_,fun i p => cons p.2 (ρ p.1) i,?_,A,h,fun _ => Iff.rfl⟩
    intro i
    cases i using Fin.cases with
    | zero => exact s.extend_last _
    | succ i => simp only [cons_succ]; exact Scope.extend_prev _ (q i)
  refine ⟨(Express.mem (s.extend_last _) (Scope.extend_prev _ u)).and test,?_,
    fun x => ⟨_,fun _ h => h.1⟩⟩
  have g : Express M .bounded (s.extend id)
      (fun p => ∀ y, M.mem y (r p.1) → Sat M (cons y (ρ p.1)) A → M.mem y p.2) := by
    apply Express.every (Scope.extend_prev _ u)
    apply Express.imp
    · exact test.reindex <| shift (Scope.chain (s.pull _ _) ((s.extend id).pull _ _))
        ((s.extend id).extend_last id)
    · exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (s.extend_last id))
  exact g.transport fun _ => ⟨fun h y u => h y u.1 u.2,fun h y u v => h y ⟨u,v⟩⟩

theorem cuts_page (k : KPRules M) (e : Extensional M) {u : X → D}
    (v : s.available u) {A : F (n+1)} (h : Matrix A) :
    Page M s (fun x => Cuts M A (u x)) := by
  unfold Cuts
  apply Page.gather (R := fun z b =>
    ∃ ρ, Members M (u z.1) ρ ∧ Exact M (Slice M A z.2 ρ) b) k v
  apply Page.bindVec (R := fun z ρ b => Exact M (Slice M A z.2 ρ) b) k
    (Scope.extend_prev _ v)
  intro Y t π ρ l r
  exact Page.outputs k e (slice_exp k h (l (s.extend_last _)) r)

end SetLogic.Thin

/-! One simultaneous step includes the preceding page, the members of its members,
exact pairs and unions, and all separation results for the selected formulas. Iterate
only these operations, without adding collection to the inner domain. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

abbrev Cut := Σ n : Nat, Seven.Expr (n+1)

def Base (M : Model D) (a b : D) :=
  M.mem b a ∨
  (∃ p, M.mem p a ∧ M.mem b p) ∨
  (∃ x, M.mem x a ∧ ∃ y, M.mem y a ∧ Exact M (fun z => z = x ∨ z = y) b) ∨
  (∃ x, M.mem x a ∧ Exact M (fun z => ∃ y, M.mem y x ∧ M.mem z y) b)

def Next (M : Model D) : List Cut → D → D → Prop
  | [], a, b => Base M a b
  | c :: L, a, b => Cuts M c.2.form a b ∨ Next M L a b

def Step (M : Model D) (L : List Cut) (a b : D) :=
  Exact M (Next M L a) b

theorem base_page (k : KPRules M) (e : Extensional M) {u : X → D} (v : s.available u) :
    Page M s (fun x => Base M (u x)) := by
  letI := k.nonempty
  let t := s.extend (id : D → D)
  have left := Page.point k e (Scope.extend_prev (id : D → D) (s.extend_last (id : D → D)))
  have right := Page.point k e (t.extend_last (id : D → D))
  have pair := Page.outputs k e (Page.either k left right)
  have big := Page.gather k (s.extend_last (id : D → D)) (Page.input (M := M)
      (t.extend_last (id : D → D)))
  exact Page.either k (Page.input v) <| Page.either k
    (Page.gather k v (Page.input (s.extend_last id))) <| Page.either k
    (Page.gather k v (Page.gather k (Scope.extend_prev _ v) pair))
    (Page.gather k v (Page.outputs k e big))

theorem next_page (k : KPRules M) (e : Extensional M) (L : List Cut)
    {u : X → D} (v : s.available u) : Page M s (fun x => Next M L (u x)) := by
  induction L with
  | nil => exact base_page k e v
  | cons c _ ih => exact Page.either k (cuts_page k e v c.2.cert) ih

theorem step_exp (k : KPRules M) (e : Extensional M) (L : List Cut)
    {u v : X → D} (p : s.available u) (q : s.available v) :
    Express M .bounded s (fun x => Step M L (u x) (v x)) := by
  letI := k.nonempty
  exact (next_page k e L p).test.reindex (shift s.ident q)

theorem step_total (k : KPRules M) (e : Extensional M) (L : List Cut) (a : D) :
    ∃ b, Step M L a b :=
  (next_page k e L (Scope.only (id : D → D))).produced k a

theorem lift_base {a x : D} (L : List Cut) (h : Base M a x) : Next M L a x := by
  induction L with
  | nil => exact h
  | cons _ _ ih => exact .inr ih

theorem lift_cut {a x : D} {L : List Cut} {c : Cut} (o : c ∈ L)
    (h : Cuts M c.2.form a x) : Next M L a x := by
  induction L with
  | nil => exact (List.not_mem_nil o).elim
  | cons t L ih =>
    rcases List.mem_cons.mp o with rfl|v
    · exact .inl h
    · exact .inr (ih v)

theorem Step.extends_page {L : List Cut} {a b : D} (h : Step M L a b) : sub M.mem a b :=
  fun x hx => h.1 x (lift_base L (.inl hx))

end SetLogic.Thin

/-! Record a stage and its whole page by a Kuratowski pair in the ambient model. A
successor row need only refer to one predecessor row. The second coordinate bounds
quantification over values without a prior range for all stages. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

variable (f : Frame M w)

def Row (R : D) (i : Digits M w) (b : D) :=
  M.mem (f.pair i.val b) R

def Hit (R : D) (i : Digits M w) (P : D → Prop) :=
  ∃ b, Row f R i b ∧ P b

theorem row_exp {R : X → D} {i : X → Digits M w} {v : X → D}
    (p : s.available R) (q : s.available (fun x => (i x).val)) (a : s.available v) :
    Express M .bounded s (fun x => Row f (R x) (i x) (v x)) := by
  letI := f.kp.nonempty
  have h : Express M .bounded s (fun x => ∃ r, M.mem r (R x) ∧
      ordered M.mem r (i x).val (v x)) :=
    Express.some p (Express.ord f.ext (s.extend_last _)
      (Scope.extend_prev _ q) (Scope.extend_prev _ a))
  refine h.transport ?_
  intro x
  constructor
  · rintro ⟨r,u,g⟩
    rw [f.pair_iff.mp g] at u
    exact u
  · exact fun u => ⟨_,u,f.paired _ _⟩

theorem hit_exp {R : X → D} {i : X → Digits M w} {P : X → D → Prop}
    (p : s.available R) (q : s.available (fun x => (i x).val))
    (g : Express M .bounded (s.extend id) (fun t => P t.1 t.2)) :
    Express M .bounded s (fun x => Hit f (R x) (i x) (P x)) := by
  letI := f.kp.nonempty
  have h : Express M .bounded s (fun x => ∃ r, M.mem r (R x) ∧
      ∃ y, M.mem y r ∧ ∃ b, M.mem b y ∧ ordered M.mem r (i x).val b ∧ P x b) := by
    apply Express.some p
    apply Express.some (Scope.extend_last _ _)
    apply Express.some (Scope.extend_last _ _)
    apply Express.and
    · exact Express.ord f.ext (Scope.extend_prev _ (Scope.extend_prev _ (s.extend_last _)))
        (Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ q)))
        (Scope.extend_last _ _)
    · exact g.reindex (shift
        (Scope.chain (Scope.chain (s.pull _ _) ((s.extend id).pull _ _))
          (((s.extend id).extend id).pull _ _)) (Scope.extend_last _ _))
  refine h.transport ?_
  intro x
  constructor
  · rintro ⟨r,u,_,_,a,_,b,c⟩
    rw [f.pair_iff.mp b] at u
    exact ⟨a,u,c⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨r,g,h⟩ := f.last_part (i x).val a
    exact ⟨_,b,r,g,a,h,f.paired _ _,c⟩

variable (L : List Cut) (seed : D)

def Line (R : D) (i : Digits M w) (b : D) :=
  (i = f.zero ∧ b = seed) ∨
  ∃ j, f.succ j = i ∧ Hit f R j (fun a => Step M L a b)

def Record (R : D) := ∀ i b, Row f R i b → Line f L seed R i b

def AtIndex (R : D) (i : Digits M w) := ∃ b, Row f R i b

theorem line_exp {R : X → D} {i : X → Digits M w} {b : X → D}
    (p : s.available R) (q : s.available (fun x => (i x).val)) (a : s.available b) :
    Express M .bounded s (fun x => Line f L seed (R x) (i x) (b x)) := by
  unfold Line
  apply Express.or
  · exact (f.zero_expr (v := i) q).and (Express.eq f.ext a (s.const _))
  apply Express.bex
  apply Express.and
  · apply f.succ_expr
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ q
  apply hit_exp f
  · exact Scope.extend_prev _ p
  · exact Scope.extend_last _ _
  · exact step_exp f.kp f.ext L (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_prev _ a))

theorem record_exp {R : X → D} (p : s.available R) :
    Express M .bounded s (fun x => Record f L seed (R x)) := by
  have t : Express M .bounded s (fun x => ∀ i,
      ¬Hit f (R x) i (fun b => ¬Line f L seed (R x) i b)) := by
    apply Express.ball
    apply Express.not
    apply hit_exp f
    · exact Scope.extend_prev _ p
    · exact Scope.extend_last _ _
    apply Express.not
    apply line_exp f
    · exact Scope.extend_prev _ (Scope.extend_prev _ p)
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Scope.extend_last _ _
  refine t.transport ?_
  intro x
  constructor
  · exact fun h i a r => Classical.byContradiction fun no => h i ⟨a,r,no⟩
  · exact fun h i ⟨a,r,no⟩ => no (h i a r)

theorem index_exp {R : X → D} {i : X → Digits M w}
    (p : s.available R) (q : s.available (fun x => (i x).val)) :
    Express M .bounded s (fun x => AtIndex f (R x) (i x)) := by
  have v : Express M .bounded s
      (fun x => Hit f (R x) (i x) (fun b => b = b)) := by
    apply hit_exp f p q
    exact Express.eq f.ext (Scope.extend_last _ _) (Scope.extend_last _ _)
  exact v.transport fun _ => ⟨fun ⟨a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b,rfl⟩⟩

end SetLogic.Thin

/-! First prove that each internal natural number has a verifiable record. Bounded
collection in the ambient model supplies a common bound. Discard extraneous objects by
bounded verification. The union of the valid records remains verifiable row by row. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

variable {f : Frame M w} {L : List Cut} {seed R S a b : D} {i j : Digits M w}

theorem Line.larger (h : Line f L seed R i b) (inc : sub M.mem R S) :
    Line f L seed S i b := by
  rcases h with v|⟨j,p,a,r,q⟩
  · exact .inl v
  · exact .inr ⟨j,p,a,inc _ r,q⟩

theorem Record.insert (h : Record f L seed R) (v : Line f L seed R i b) :
    ∃ S, Record f L seed S ∧ AtIndex f S i := by
  obtain ⟨S,u⟩ := f.plus (f.pair i.val b) R
  have inc : sub M.mem R S := fun x a => (u x).mpr (.inl a)
  refine ⟨S,?_,b,(u _).mpr (.inr rfl)⟩
  intro j a ha
  rcases (u _).mp ha with g|g
  · exact (h j a g).larger inc
  · obtain ⟨e,rfl⟩ := f.inject g
    obtain rfl := Subtype.ext e
    exact v.larger inc

theorem Record.base (h : Record f L seed R) (g : Row f R f.zero b) :
    b = seed := by
  rcases h _ _ g with a|⟨j,p,_⟩
  · exact a.2
  · exact (f.succ_ne_zero j p).elim

theorem Record.lower (h : Record f L seed R) (g : Row f R (f.succ i) b) :
    Hit f R i (fun a => Step M L a b) := by
  rcases h _ _ g with a|⟨j,p,e⟩
  · exact (f.succ_ne_zero i a.1).elim
  · obtain rfl := f.succ_inj p
    exact e

variable (f L seed)

def Ready (i : Digits M w) (R : D) := Record f L seed R ∧ AtIndex f R i

theorem ready_exp {i : X → Digits M w} {R : X → D}
    (u : s.available (fun x => (i x).val)) (p : s.available R) :
    Express M .bounded s (fun x => Ready f L seed (i x) (R x)) :=
  (record_exp f L seed p).and (index_exp f (i := i) p u)

theorem per_index : ∀ i, ∃ R, Ready f L seed i R := by
  letI := f.kp.nonempty
  have d : Express M .unbounded (Scope.one Subtype.val)
      (fun i => ∃ R, Ready f L seed i R) := by
    apply Express.ex
    exact (ready_exp f L seed (i := Prod.fst)
      (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)).pure
  apply f.induction d
  · have h : Record f L seed f.zero.val := fun _ _ p => (f.emp _ p).elim
    exact h.insert (b := seed) (.inl ⟨rfl,rfl⟩)
  · rintro j ⟨R,h,a,t⟩
    obtain ⟨b,o⟩ := step_total f.kp f.ext L a
    exact h.insert (b := b) (.inr ⟨j,rfl,a,t,o⟩)

theorem united (k : KPRules M) (a : D) :
    ∃ b, ∀ z, M.mem z b ↔ ∃ x, M.mem x a ∧ M.mem z x := by
  letI := k.nonempty
  let t := Scope.one (id : D → D)
  obtain ⟨b,r⟩ := (Page.gather k (Scope.only (id : D → D))
    (Page.input (M := M) (t.extend_last id))).produced k a
  exact ⟨b,r.iff_mem⟩

theorem history : ∃ R, Record f L seed R ∧ ∀ i, AtIndex f R i := by
  have chk : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun p => Ready f L seed p.1 p.2) :=
    ready_exp f L seed (i := Prod.fst) (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
  obtain ⟨B,u⟩ := Express.collect (p := Ready f L seed) chk f.kp (per_index f L seed)
  have ok : Express M .bounded (Scope.one Subtype.val)
      (fun r : Digits M B => Record f L seed r.val) :=
    record_exp f L seed (Scope.only _)
  obtain ⟨A,subA,seen⟩ := ok.sep f.kp
  obtain ⟨R,rr⟩ := united f.kp A
  refine ⟨R,?_,?_⟩
  · intro i a ha
    obtain ⟨r,p,t⟩ := (rr _).mp ha
    have h : Record f L seed r := (seen ⟨r,subA r p⟩).mp p
    exact (h i a t).larger (fun x g => (rr x).mpr ⟨r,p,g⟩)
  · intro i
    obtain ⟨r,g,h,a,t⟩ := u i
    exact ⟨a,(rr _).mpr ⟨r,(seen ⟨r,g⟩).mpr h,t⟩⟩

end SetLogic.Thin

/-! Induction on the internal indices of the combined record gives uniqueness at each
position and inclusion of earlier pages in later ones. Taking the larger index
combines two pages, so parameters of any fixed arity fit on one page. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

variable {f : Frame M w} {L : List Cut} {seed R S a b : D} {i j : Digits M w}

def Increasing (f : Frame M w) (R : D) (i : Digits M w) :=
  ∀ j : Digits M w, (j.val = i.val ∨ M.mem j.val i.val) →
    ∀ a b, Row f R j a → Row f R i b → sub M.mem a b

theorem increasing_exp (f : Frame M w) (R : D) :
    Express M .unbounded (Scope.one Subtype.val) (Increasing f R) := by
  letI := f.kp.nonempty
  unfold Increasing
  apply Express.ball
  apply Express.imp
  · exact (Express.eq f.ext (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))).or
      (Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _)))
  apply Express.all
  apply Express.all
  apply Express.imp
  · apply Express.pure
    apply row_exp f
    · exact Scope.const _ _
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
  apply Express.imp
  · apply Express.pure
    apply row_exp f
    · exact Scope.const _ _
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _)))
    · exact Scope.extend_last _ _
  unfold sub
  apply Express.every (Scope.extend_prev _ (Scope.extend_last _ _))
  exact Express.mem (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))

theorem Increasing.unique (h : Increasing f R i) (g : Row f R i a) (p : Row f R i b) :
    a = b :=
  f.ext a b fun z => ⟨h i (.inl rfl) _ _ g p z,h i (.inl rfl) _ _ p g z⟩

theorem Record.up (h : Record f L seed R) : ∀ i, Increasing f R i := by
  apply f.induction (increasing_exp f R)
  · intro j o a b g p
    rcases o with e|e
    · have eq : j = f.zero := Subtype.ext e
      subst j
      rw [h.base g,h.base p]
      exact fun _ v => v
    · exact (f.emp _ e).elim
  · intro i ih j o a b g p
    obtain ⟨u,r,t⟩ := h.lower p
    rcases o with e|e
    · have eq : j = f.succ i := Subtype.ext e
      subst j
      obtain ⟨v,m,k⟩ := h.lower g
      obtain rfl := ih.unique m r
      obtain rfl := Exact.unique f.ext k t
      exact fun _ v => v
    · have l : j.val = i.val ∨ M.mem j.val i.val := by
        rcases f.below.mp e with q|rfl
        · exact .inr q
        · exact .inl rfl
      exact fun x hx => t.extends_page x (ih j l a u g r x hx)

def Along (f : Frame M w) (R : D) (x : D) :=
  ∃ i, Hit f R i (fun a => M.mem x a)

theorem along_set (f : Frame M w) (R : D) :
    ∃ h, ∀ x, M.mem x h ↔ Along f R x := by
  have d : Express M .bounded (Scope.one id) (Along f R) := by
    unfold Along
    apply Express.bex
    apply hit_exp f
    · exact Scope.const _ _
    · exact Scope.extend_last _ _
    · exact Express.mem (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))) (Scope.extend_last _ _)
  obtain ⟨n,ρ,A,m,v⟩ := d.expose w
  obtain ⟨B,b⟩ := f.kp.union R
  obtain ⟨C,c⟩ := f.kp.union B
  obtain ⟨T,t⟩ := f.kp.union C
  obtain ⟨h,g⟩ := f.kp.sep _ m ρ T
  refine ⟨h,fun x => (g x).trans ?_⟩
  change ∀ x, Sat M (cons x ρ) A ↔ Along f R x at v
  change M.mem x T ∧ Sat M (cons x ρ) A ↔ Along f R x
  rw [v]
  constructor
  · exact And.right
  · intro e
    refine ⟨?_,e⟩
    obtain ⟨i,a,k,p⟩ := e
    obtain ⟨y,u,r⟩ := f.last_part i.val a
    exact t a (c y (b _ k y u) a r) x p

structure Chain (f : Frame M w) (L : List Cut) (seed R h : D) : Prop where
  record : Record f L seed R
  total : ∀ i, AtIndex f R i
  span : ∀ x, M.mem x h ↔ Along f R x

namespace Chain
variable {h : D} (g : Chain f L seed R h)
include g

theorem enter (p : Row f R i a) {x} (v : M.mem x a) : M.mem x h :=
  (g.span x).mpr ⟨i,a,p,v⟩

theorem start : Row f R f.zero seed := by
  obtain ⟨a,u⟩ := g.total f.zero
  exact g.record.base u ▸ u

theorem advance (p : Row f R i a) : ∃ b, Row f R (f.succ i) b ∧ Step M L a b := by
  obtain ⟨b,q⟩ := g.total (f.succ i)
  obtain ⟨c,r,t⟩ := g.record.lower q
  exact ⟨b,q,(g.record.up i).unique r p ▸ t⟩

theorem join (p : Row f R i a) (q : Row f R j b) :
    ∃ k c, Row f R k c ∧ sub M.mem a c ∧ sub M.mem b c := by
  rcases f.nat.linear _ i.property _ j.property with v|v|v
  · exact ⟨j,b,q,g.record.up j i (.inr v) _ _ p q, fun _ x => x⟩
  · exact ⟨j,b,q,g.record.up j i (.inl v) _ _ p q, fun _ x => x⟩
  · exact ⟨i,a,p,fun _ x => x,g.record.up i j (.inr v) _ _ q p⟩

theorem share (x : D) (hx : M.mem x h) (p : Row f R i a) :
    ∃ k c, Row f R k c ∧ M.mem x c ∧ sub M.mem a c := by
  obtain ⟨j,b,q,y⟩ := (g.span x).mp hx
  obtain ⟨k,c,r,t,s⟩ := g.join p q
  exact ⟨k,c,r,s x y,t⟩

theorem bundle {ρ : Fin n → D} (m : Members M h ρ) :
    ∃ k c, Row f R k c ∧ Members M c ρ := by
  induction n with
  | zero => exact ⟨_,_,g.start,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨j,b,p,e⟩ := ih (ρ := fun i => ρ i.succ) (fun i => m i.succ)
    obtain ⟨k,c,r,x,v⟩ := g.share _ (m 0) p
    refine ⟨k,c,r,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact x
    | succ i => exact v _ (e i)

end Chain
end SetLogic.Thin

/-! The internal sequence of pages validates pairing, union and the selected
separation formulas in the relative domain. Apply separation once all parameters are
on one page. Matrix absoluteness compares internal and external truth. -/

namespace SetLogic.Thin
open PR Seven.Graph Formula
variable {D X Y : Type} {M : Model D} {n : Nat}
variable {s : Scope D X} {t : Scope D Y} {w : D}

def entries (L : List Cut) : Fragment :=
  ⟨pair,.pairAx⟩ :: ⟨unionAx,.union⟩ :: L.map fun c => Seven.sepEntry c.2

theorem paired (k : KPRules M) (e : Extensional M) (x y : D) :
    ∃ b, Exact M (fun z => z = x ∨ z = y) b := by
  let s := Scope.fixed D
  exact (Page.either k (Page.point k e (s.const x))
    (Page.point k e (s.const y))).produced k ()

namespace Chain
variable {f : Frame M w} {L : List Cut} {seed R h a x : D} {i : Digits M w}
variable (g : Chain f L seed R h)
include g

theorem closed (p : Row f R i a) (u : Next M L a x) : M.mem x h := by
  obtain ⟨_,t,m⟩ := g.advance p
  exact g.enter t (m.1 x u)

theorem trans : Transitive M h := by
  intro y z v t
  obtain ⟨_,_,p,r⟩ := (g.span y).mp v
  exact g.closed p (lift_base L (.inr (.inl ⟨y,r,t⟩)))

theorem pair_rule : Within M h pair := by
  apply (true_domain _ _ _).mp
  apply (true_pair _).mpr
  intro x y
  obtain ⟨i,a,p,hx⟩ := (g.span x.val).mp x.property
  obtain ⟨j,b,q,hy,suba⟩ := g.share _ y.property p
  obtain ⟨c,e⟩ := paired f.kp f.ext x.val y.val
  have l : Base M b c := .inr (.inr (.inl ⟨_,suba _ hx,_,hy,e⟩))
  exact ⟨⟨c,g.closed q (lift_base L l)⟩,e.1 _ (.inl rfl),e.1 _ (.inr rfl)⟩

theorem union_rule : Within M h unionAx := by
  apply (true_domain _ _ _).mp
  apply (true_union _).mpr
  intro x
  obtain ⟨i,a,p,r⟩ := (g.span x.val).mp x.property
  obtain ⟨b,e⟩ := united f.kp x.val
  have o : Exact M (fun z => ∃ y, M.mem y x.val ∧ M.mem z y) b :=
    ⟨fun y => (e y).mpr,fun y => (e y).mp⟩
  have l : Base M a b := .inr (.inr (.inr ⟨_,r,o⟩))
  exact ⟨⟨b,g.closed p (lift_base L l)⟩,fun y hy z hz => (e z.val).mpr ⟨y.val,hy,hz⟩⟩

theorem separate_rule {c : Cut} (inList : c ∈ L) :
    Within M h (Seven.sepEntry c.2).val := by
  apply (true_domain _ _ _).mp
  apply (true_sep _ c.2.form).mpr
  intro ρ x
  let σ := Subtype.val ∘ ρ
  have m : Members M h σ := fun j => (ρ j).property
  obtain ⟨i,a,p,hσ⟩ := g.bundle m
  obtain ⟨j,b,q,hx,ab⟩ := g.share _ x.property p
  obtain ⟨d,td⟩ := f.kp.sep _ c.2.cert σ x.val
  have o : Exact M (Slice M c.2.form x.val σ) d :=
    ⟨fun y => (td y).mpr,fun y => (td y).mp⟩
  have r : Cuts M c.2.form b d := ⟨_,hx,σ,fun j => ab _ (hσ j),o⟩
  refine ⟨⟨d,g.closed q (lift_cut inList r)⟩,?_⟩
  intro y
  have eq : Subtype.val ∘ cons y ρ = cons y.val σ := by
    funext j
    cases j using Fin.cases <;> rfl
  have sa := sat_domain M h (cons y ρ) c.2.form
  rw [eq] at sa
  have same := sa.trans (c.2.cert.absolute g.trans (m.extend y.property))
  exact (td y.val).trans (and_congr_right fun _ => same.symm)

theorem interior (p : M.mem w seed) : Interior M h (entries L) := by
  have inf : Infinite M w :=
    ⟨⟨_,f.zero.property⟩,fun i hi =>
      ⟨_,(f.succ ⟨i,hi⟩).property,(f.follows ⟨i,hi⟩).1⟩⟩
  refine ⟨g.trans,⟨_,g.enter g.start p,inf⟩,?_⟩
  intro C v
  rcases List.mem_cons.mp v with rfl|v
  · exact g.pair_rule
  rcases List.mem_cons.mp v with rfl|v
  · exact g.union_rule
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp v
  exact g.separate_rule hc

end Chain
end SetLogic.Thin

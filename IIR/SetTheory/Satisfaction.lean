module

public import IIR.SetTheory.HornPrograms

@[expose] public section

set_option autoImplicit false

/-! Expand a standard finite derivation. Each row explicitly stores a rule, finitely
many arguments and a natural number height. The forward construction uses these
heights, while internal verification works with the given membership relation. -/
namespace SetLogic.Horn

structure Ticket where
  c : Clause
  v : Fin c.arity → Word
  height : Nat

def Ticket.result (e : Ticket) := eval e.v e.c.out
def Served (ts : List Ticket) (t : Word) := ∃ e ∈ ts, e.result = t

def Good (P : Program) (ts : List Ticket) : Prop :=
  ∀ e ∈ ts, e.c ∈ P ∧ ∀ p ∈ e.c.args, ∃ k ∈ ts,
    k.result = eval e.v p ∧ k.height < e.height

variable {P : Program} {us vs : List Ticket} {t : Word}

theorem served_up (h : Served us t) (s : us ⊆ vs) : Served vs t := by
  obtain ⟨e,he,rfl⟩ := h
  exact ⟨e,s he,rfl⟩

theorem good_append (x : Good P us) (y : Good P vs) : Good P (us ++ vs) := by
  intro e he
  rcases List.mem_append.mp he with a | b
  · refine ⟨(x e a).1, fun p hp => ?_⟩
    obtain ⟨k,hk,h⟩ := (x e a).2 p hp
    exact ⟨k,List.mem_append.mpr (.inl hk),h⟩
  · refine ⟨(y e b).1, fun p hp => ?_⟩
    obtain ⟨k,hk,h⟩ := (y e b).2 p hp
    exact ⟨k,List.mem_append.mpr (.inr hk),h⟩

theorem good_all {k : Nat} (ps : List (Pat k)) (v : Fin k → Word)
    (step : ∀ p ∈ ps, ∃ ts, Good P ts ∧ Served ts (eval v p)) :
    ∃ ts, Good P ts ∧ ∀ p ∈ ps, Served ts (eval v p) := by
  induction ps with
  | nil => exact ⟨[],by simp [Good], by simp⟩
  | cons p ps ih =>
    obtain ⟨xs,hx,px⟩ := step p List.mem_cons_self
    obtain ⟨ys,hy,py⟩ := ih fun q h => step q (List.mem_cons_of_mem p h)
    refine ⟨xs ++ ys, good_append hx hy, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with e | w
    · subst q
      exact served_up px fun _ h => List.mem_append.mpr (.inl h)
    · exact served_up (py _ w) fun _ h => List.mem_append.mpr (.inr h)

def ceiling : List Ticket → Nat
  | [] => 0
  | a :: ts => max (a.height+1) (ceiling ts)

theorem below {e : Ticket} (h : e ∈ us) : e.height < ceiling us := by
  induction us with
  | nil => contradiction
  | cons a ts ih =>
    rw [ceiling]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht
      omega

theorem ticket_of (g : Generated P t) : ∃ ts, Good P ts ∧ Served ts t := by
  induction g with
  | byRule c hc v _ ih =>
    obtain ⟨ts,good,args⟩ := good_all c.args v ih
    let e : Ticket := ⟨c,v,ceiling ts⟩
    refine ⟨e :: ts, ?_, e,List.mem_cons_self,rfl⟩
    intro a h
    rcases List.mem_cons.mp h with rfl | ha
    · refine ⟨hc, fun p hp => ?_⟩
      obtain ⟨w,hw,eq⟩ := args p hp
      exact ⟨w,List.mem_cons_of_mem _ hw,eq,below hw⟩
    · refine ⟨(good a ha).1, fun p hp => ?_⟩
      obtain ⟨w,hw,h⟩ := (good a ha).2 p hp
      exact ⟨w,List.mem_cons_of_mem _ hw,h⟩

end SetLogic.Horn

/-! Construct finite sets and syntax terms up to mutual inclusion. Representatives are
chosen only in existence proofs. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop}

structure Stock (m : D → D → Prop) where
  ext : LeftSubst m
  finite : List D → D
  contents : ∀ xs x, m x (finite xs) ↔ ∃ y ∈ xs, same m x y

namespace Stock
variable (S : Stock m)

theorem member {x : D} {xs : List D} (h : x ∈ xs) : m x (S.finite xs) :=
  (S.contents xs x).mpr ⟨x,h,.refl ..⟩

theorem void : empty m (S.finite []) := by
  intro x h
  obtain ⟨_,h',_⟩ := (S.contents _ x).mp h
  contradiction

theorem one (x : D) : single m (S.finite [x]) x := by
  refine ⟨S.member List.mem_cons_self, fun w hw => ?_⟩
  obtain ⟨z,hz,h⟩ := (S.contents _ w).mp hw
  simpa [List.mem_singleton.mp hz] using h

theorem two (x y : D) : exactPair m (S.finite [x,y]) x y := by
  refine ⟨S.member List.mem_cons_self, S.member (by simp), fun w hw => ?_⟩
  obtain ⟨z,hz,h⟩ := (S.contents _ w).mp hw
  simp at hz
  rcases hz with rfl | rfl
  · exact .inl h
  · exact .inr h

def mkPair (x y : D) := S.finite [S.finite [x], S.finite [x,y]]

theorem paired (x y : D) : ordered m (S.mkPair x y) x y :=
  ⟨_, (S.two _ _).1, _, (S.two _ _).2.1, S.one _, S.two _ _, S.two _ _⟩

def term : Word → D
  | .var i => Fin.elim0 i
  | .nil => S.finite []
  | .join a b => S.mkPair (term a) (term b)

def positions : Nat → List D
  | 0 => []
  | n+1 => S.finite (positions n) :: positions n

def ordinal (n : Nat) : D := S.finite (S.positions n)

theorem earlier {i j : Nat} (h : i < j) : m (S.ordinal i) (S.ordinal j) := by
  apply S.member
  induction j with
  | zero => omega
  | succ j ih =>
    rw [positions]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih lt)

theorem represented (u : Word) : represents m (S.term u) u := by
  induction u with
  | var i => exact Fin.elim0 i
  | nil => exact S.void
  | join a b ia ib => exact ⟨_,_,S.paired _ _,ia,ib⟩

end Stock
end SetLogic.Horn

/-! The data table includes all conclusions, substitution values and their subterms.
The given certificates supply all bounds. -/

namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop} {k : Nat}

def parts : Word → List Word
  | .var i => Fin.elim0 i
  | .nil => [.nil]
  | .join a b => .join a b :: (parts a ++ parts b)

theorem root_mem (w : Word) : w ∈ parts w := by
  cases w with
  | var i => exact Fin.elim0 i
  | nil | join => exact List.mem_cons_self

theorem sons {a b w : Word} (h : Pat.join a b ∈ parts w) :
    a ∈ parts w ∧ b ∈ parts w := by
  induction w with
  | var i => exact Fin.elim0 i
  | nil => simp [parts] at h
  | join x y ix iy =>
    simp only [parts, List.mem_cons, List.mem_append] at h ⊢
    rcases h with q | l | r
    · cases q
      exact ⟨.inr (.inl (root_mem _)), .inr (.inr (root_mem _))⟩
    · exact ⟨.inr (.inl (ix l).1), .inr (.inl (ix l).2)⟩
    · exact ⟨.inr (.inr (iy r).1), .inr (.inr (iy r).2)⟩

def gather (ts : List Ticket) :=
  ts.flatMap fun e => (e.result :: List.ofFn e.v).flatMap parts

variable {ts : List Ticket}

theorem has_out {e : Ticket} (he : e ∈ ts) : e.result ∈ gather ts :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨e.result,List.mem_cons_self,root_mem _⟩⟩

theorem has_val {e : Ticket} (he : e ∈ ts) (i : Fin e.c.arity) : e.v i ∈ gather ts :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr
    ⟨e.v i, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩), root_mem _⟩⟩

theorem gather_sons {a b : Word} (h : Pat.join a b ∈ gather ts) :
    a ∈ gather ts ∧ b ∈ gather ts := by
  obtain ⟨e,he,h'⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,hs⟩ := List.mem_flatMap.mp h'
  exact ⟨List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨w,hw,(sons hs).1⟩⟩,
         List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨w,hw,(sons hs).2⟩⟩⟩

namespace Stock
variable (S : Stock m)
def shelf (ts : List Ticket) := S.finite ((gather ts).map S.term)

theorem included {w : Word} (h : w ∈ gather ts) : m (S.term w) (S.shelf ts) :=
  S.member (List.mem_map.mpr ⟨w,h,rfl⟩)

theorem shelf_data (ts : List Ticket) : Rel.data m (S.shelf ts) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := (S.contents _ _).mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  cases w with
  | var i => exact Fin.elim0 i
  | nil => exact .inl fun u h => S.void u (e.1 _ h)
  | join a b =>
    obtain ⟨ha,hb⟩ := gather_sons hw
    exact .inr ⟨_,S.included ha,_,S.included hb,
      ordered_congr S.ext (S.paired _ _) e.symm (.refl ..) (.refl ..)⟩

theorem shelf_fit (v : Fin k → Word) (p : Pat k) (h : eval v p ∈ gather ts) :
    fits m (S.shelf ts) (S.term ∘ v) (S.term (eval v p)) p := by
  induction p with
  | var i => exact same.refl _ _
  | nil => exact S.void
  | join a b ia ib =>
    obtain ⟨ha,hb⟩ := gather_sons h
    exact ⟨_,S.included ha,_,S.included hb,S.paired _ _,ia ha,ib hb⟩

end Stock
end SetLogic.Horn

/-! Store any externally given finite table in an arbitrary model using only weak
pairing, weak union and two fixed separation instances of KP. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {M : Model D}

theorem same_iff (x y : D) : same M.mem x y ↔ Same M x y :=
  ⟨fun h _ => h.right, fun h => ⟨fun z => (h z).mp, fun z => (h z).mpr⟩⟩

def insertTest : F 3 := .or (.mem 0 2) (eqv 0 1)

theorem insert_rule (K : KPRules M) (x b : D) :
    ∃ c, ∀ z, M.mem z c ↔ M.mem z b ∨ same M.mem z x := by
  obtain ⟨t,ht,_⟩ := K.pair x x
  obtain ⟨p,bp,tp⟩ := K.pair b t
  obtain ⟨u,un⟩ := K.union p
  have valid : Matrix insertTest := .either .pos (Seven.Expr.same 0 1).cert
  obtain ⟨c,hc⟩ := K.sep insertTest valid (cons x (cons b Fin.elim0)) u
  refine ⟨c, fun z => ?_⟩
  have hz := hc z
  simp only [insertTest, Sat, sat_eqv] at hz
  change M.mem z c ↔ M.mem z u ∧ (M.mem z b ∨ Same M z x) at hz
  rw [hz, same_iff]
  refine and_iff_right_of_imp ?_
  rintro (h | h)
  · exact un _ bp _ h
  · exact K.ext _ _ _ (fun w => (h w).symm) (un _ tp _ ht)

theorem finite_rule (K : KPRules M) (xs : List D) :
    ∃ c, ∀ z, M.mem z c ↔ ∃ y ∈ xs, same M.mem z y := by
  induction xs with
  | nil =>
    obtain ⟨d,_⟩ := K.inf
    obtain ⟨c,hc⟩ := K.sep (n := 0) (.and (.mem 0 0) (.nmem 0 0))
      (.both .pos .negated) Fin.elim0 d
    exact ⟨c, fun z => by simp [hc,Sat]⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := insert_rule K x b
    exact ⟨c, fun z => by simp [hc,hb,or_comm]⟩

noncomputable def modelStock (K : KPRules M) : Stock M.mem where
  ext := model_left ((kp_rules M).mpr K)
  finite xs := Classical.choose (finite_rule K xs)
  contents xs := Classical.choose_spec (finite_rule K xs)

end SetLogic.Horn

/-! Definability certificates compile assertions about relational models into formulas
of set theory. Pure formulas support set induction, and bounded formulas support
separation and collection. Equality is read as Lean equality only on the extensional
quotient. -/

namespace SetLogic
namespace Formula

inductive Class where
  | bounded
  | unbounded

abbrev Rel (n : Nat) := (D : Type) → Model D → (Fin n → D) → Prop
abbrev Val (n : Nat) := (D : Type) → Model D → (Fin n → D) → D
abbrev Body (n : Nat) := (D : Type) → Model D → (Fin n → D) → D → Prop

variable {n k : Nat} {c : Class}

def Good (c : Class) (A : F n) : Prop :=
  match c with
  | .bounded => Matrix A
  | .unbounded => Pure A

structure Defines (c : Class) (P : Rel n) where
  form : F n
  valid : Good c form
  spec : ∀ {D : Type} (M : Model D), Extensional M → ∀ ρ, Sat M ρ form ↔ P D M ρ

structure Index (f : Val n) where
  pos : Fin n
  read : ∀ D M ρ, f D M ρ = ρ pos

def Index.var (i : Fin n) : Index (n := n) (fun _ _ ρ => ρ i) := ⟨i, fun _ _ _ => rfl⟩

def enter (p : Body n) : Rel (n+1) :=
  fun D M ρ => p D M (fun i => ρ i.succ) (ρ 0)

theorem Good.isPure {A : F n} (a : Good c A) : Pure A := by
  cases c with
  | bounded => exact Matrix.pure a
  | unbounded => exact a

namespace Defines
variable {P Q : Rel n} {x y : Val n} {p : Body n}

def weaken (h : Defines .bounded P) : Defines .unbounded P :=
  ⟨h.form, h.valid.isPure, h.spec⟩

def mem (i : Index x) (j : Index y) :
    Defines c (n := n) (fun D M ρ => M.mem (x D M ρ) (y D M ρ)) where
  form := .mem i.pos j.pos
  valid := by cases c <;> constructor
  spec M _ ρ := by rw [i.read, j.read]; rfl

def eq (i : Index x) (j : Index y) :
    Defines c (n := n) (fun D M ρ => x D M ρ = y D M ρ) where
  form := eqv i.pos j.pos
  valid := by
    have a := Matrix.both (matrix_subeq i.pos j.pos) (matrix_subeq j.pos i.pos)
    cases c with
    | bounded => exact a
    | unbounded => exact a.pure
  spec M e ρ := by
    rw [i.read, j.read, sat_eqv]
    exact ⟨e _ _, fun h _ => by rw [h]⟩

def conj (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ ∧ Q D M ρ) where
  form := .and a.form b.form
  valid := by
    cases c with
    | bounded => exact Matrix.both a.valid b.valid
    | unbounded => exact Pure.both a.valid b.valid
  spec M e ρ := by rw [Sat, a.spec M e, b.spec M e]

def disj (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ ∨ Q D M ρ) where
  form := .or a.form b.form
  valid := by
    cases c with
    | bounded => exact Matrix.either a.valid b.valid
    | unbounded => exact Pure.join a.valid b.valid
  spec M e ρ := by rw [Sat, a.spec M e, b.spec M e]

def not (a : Defines c P) :
    Defines c (n := n) (fun D M ρ => ¬ P D M ρ) where
  form := neg a.form
  valid := by
    cases c with
    | bounded => exact Matrix.dual a.valid
    | unbounded => exact Pure.dual a.valid
  spec M e ρ := by rw [sat_neg, a.spec M e]

def implies (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ → Q D M ρ) where
  form := imp a.form b.form
  valid := (a.not.disj b).valid
  spec M e ρ := by rw [sat_imp, a.spec M e, b.spec M e]

def iff (a : Defines c P) (b : Defines c Q) :
    Defines c (n := n) (fun D M ρ => P D M ρ ↔ Q D M ρ) where
  form := .and (imp a.form b.form) (imp b.form a.form)
  valid := ((a.implies b).conj (b.implies a)).valid
  spec M e ρ := by rw [Sat, sat_imp, sat_imp, a.spec M e, b.spec M e]; exact iff_iff_implies_and_implies.symm

def all (a : Defines .unbounded (enter p)) :
    Defines .unbounded (n := n) (fun D M ρ => ∀ z, p D M ρ z) where
  form := .all a.form
  valid := Pure.each a.valid
  spec M e ρ := by simp only [Sat, a.spec M e, enter, cons_zero, cons_succ]

def ex (a : Defines .unbounded (enter p)) :
    Defines .unbounded (n := n) (fun D M ρ => ∃ z, p D M ρ z) where
  form := .ex a.form
  valid := Pure.some a.valid
  spec M e ρ := by simp only [Sat, a.spec M e, enter, cons_zero, cons_succ]

def ball (i : Index x) (a : Defines c (enter p)) :
    Defines c (n := n) (fun D M ρ => ∀ z, M.mem z (x D M ρ) → p D M ρ z) where
  form := SetLogic.ball i.pos a.form
  valid := by
    cases c with
    | bounded => exact Matrix.every a.valid
    | unbounded => exact Pure.each (.join .negative a.valid)
  spec M e ρ := by simp only [sat_ball, a.spec M e, i.read, enter, cons_zero, cons_succ]

def bex (i : Index x) (a : Defines c (enter p)) :
    Defines c (n := n) (fun D M ρ => ∃ z, M.mem z (x D M ρ) ∧ p D M ρ z) where
  form := SetLogic.bex i.pos a.form
  valid := by
    cases c with
    | bounded => exact Matrix.some a.valid
    | unbounded => exact Pure.some (.both .pos a.valid)
  spec M e ρ := by simp only [sat_bex, a.spec M e, i.read, enter, cons_zero, cons_succ]

def change (a : Defines c P) (h : ∀ {D} (M : Model D), Extensional M →
    ∀ ρ, P D M ρ ↔ Q D M ρ) : Defines c Q :=
  ⟨a.form, a.valid, fun M e ρ => (a.spec M e ρ).trans (h M e ρ)⟩

def place (a : Defines c P) (r : Ren n k) :
    Defines c (n := k) (fun D M ρ => P D M (ρ ∘ r)) where
  form := ren r a.form
  valid := by
    cases c with
    | bounded => exact Matrix.rename a.valid r
    | unbounded => exact Pure.rename a.valid r
  spec M e ρ := (sat_ren ..).trans (a.spec M e _)

variable {D : Type} {M : Model D}

theorem induction {Q : Rel (n+1)} (a : Defines c Q)
    (k : KPRules M) (e : Extensional M) (ρ : Fin n → D) :
    SetInd M (fun x => Q D M (cons x ρ)) := by
  have s := k.induction a.form a.valid.isPure ρ
  simpa only [a.spec M e] using s

theorem sep {Q : Rel (n+1)} (a : Defines .bounded Q)
    (k : KPRules M) (e : Extensional M) (ρ : Fin n → D) :
    CanSeparate M (fun x => Q D M (cons x ρ)) := by
  have s := k.sep a.form a.valid ρ
  simpa only [a.spec M e] using s

theorem col {Q : Rel (n+2)} (a : Defines .bounded Q)
    (k : KPRules M) (e : Extensional M) (ρ : Fin n → D) :
    CanCollect M (fun x y => Q D M (cons y (cons x ρ))) := by
  have s := k.col a.form a.valid ρ
  simpa only [a.spec M e] using s

theorem prove {Q : Rel 0} (a : Defines c Q)
    (h : ∀ {D} (M : Model D), Extensional M → Models M T → Q D M Fin.elim0) :
    Provable T a.form := completeT a.valid.isPure fun M e k => (a.spec M e _).mpr (h M e k)
end Defines

end Formula
end SetLogic

/-! Merge records by local checks, carrying the actual witnesses. The universal
quantifier over b retains its original bound. -/

namespace SetLogic.Seven.Graph

variable {D : Type} {m : D → D → Prop} {A A' R R' r : D}

theorem subset_id (m : D → D → Prop) (x : D) : sub m x x := fun _ h => h

theorem some_up {P Q : D → Prop} (h : sub m A A')
    (step : ∀ x, P x → Q x) : someIn m A P → someIn m A' Q := by
  rintro ⟨x, hx, px⟩
  exact ⟨x, h x hx, step x px⟩

theorem tag_up {k : Nat} {x : D} (a : sub m A A') :
    tag m k A x → tag m k A' x := by
  induction k generalizing x with
  | zero => exact id
  | succ k ih =>
    rw [tag, tag]
    exact some_up a fun _ => And.imp id (ih (x := _))

theorem tagged_up {k : Nat} {x y : D} (a : sub m A A') :
    tagged m k A r x y → tagged m k A' r x y :=
  some_up a fun _ => some_up a fun _ => And.imp (tag_up a) id

theorem lookupRow_up {i d x : D} (a : sub m A A') :
    lookupRow m A r i d x → lookupRow m A' r i d x :=
  some_up a fun _ => some_up a fun _ => some_up a fun _ => And.imp (tag_up a) id

theorem truthRow_up {e d : D} (a : sub m A A') :
    truthRow m A r e d → truthRow m A' r e d := tagged_up a

theorem lookup_up {i d x : D} (a : sub m A A') (b : sub m R R') :
    lookup m A R i d x → lookup m A' R' i d x :=
  some_up b fun _ => lookupRow_up a

theorem truth_up {e d : D} (a : sub m A A') (b : sub m R R') :
    truth m A R e d → truth m A' R' e d :=
  some_up b fun _ => truthRow_up a

theorem here_up (a : sub m A A') : here m A r → here m A' r :=
  some_up a fun _ => some_up a fun _ => some_up a fun _ => some_up a fun _ =>
    And.imp (lookupRow_up a) id

theorem there_up (a : sub m A A') (b : sub m R R') : there m A R r → there m A' R' r :=
  some_up a fun _ => some_up a fun _ => some_up a fun _ => some_up a fun _ =>
    some_up a fun _ => some_up a fun _ =>
      And.imp (lookupRow_up a) (And.imp id (And.imp id (lookup_up a b)))

theorem instruction_up {k : Nat} {K K' : D → D → D → Prop} (a : sub m A A')
    (step : ∀ i j d, K i j d → K' i j d) :
    instruction m k A r K → instruction m k A' r K' :=
  some_up a fun _ => some_up a fun i => some_up a fun j => some_up a fun d =>
    And.imp (truthRow_up a) (And.imp (tagged_up a) (step i j d))

theorem pushed_up {e y d : D} (a : sub m A A') (b : sub m R R') :
    pushed m A R e y d → pushed m A' R' e y d :=
  some_up a fun _ => And.imp id (truth_up a b)

theorem pos_up (a : sub m A A') (b : sub m R R') : posRow m A R r → posRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun _ => some_up a fun _ =>
    And.imp (lookup_up a b) (And.imp (lookup_up a b) id)

theorem neg_up (a : sub m A A') (b : sub m R R') : negRow m A R r → negRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun _ => some_up a fun _ =>
    And.imp (lookup_up a b) (And.imp (lookup_up a b) id)

theorem and_up (a : sub m A A') (b : sub m R R') : andRow m A R r → andRow m A' R' r :=
  instruction_up a fun _ _ _ => And.imp (truth_up a b) (truth_up a b)

theorem or_up (a : sub m A A') (b : sub m R R') : orRow m A R r → orRow m A' R' r :=
  instruction_up a fun _ _ _ => Or.imp (truth_up a b) (truth_up a b)

theorem all_up (a : sub m A A') (b : sub m R R') : allRow m A R r → allRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun _ =>
    And.imp (lookup_up a b) (fun old y hy => pushed_up a b (old y hy))

theorem ex_up (a : sub m A A') (b : sub m R R') : exRow m A R r → exRow m A' R' r :=
  instruction_up a fun _ _ _ => some_up a fun x =>
    And.imp (lookup_up a b) (some_up (subset_id m x) fun _ => pushed_up a b)

theorem check_up (a : sub m A A') (b : sub m R R') :
    check m A R r → check m A' R' r :=
  Or.imp (here_up a) (Or.imp (there_up a b)
    (Or.imp (pos_up a b) (Or.imp (neg_up a b)
      (Or.imp (and_up a b) (Or.imp (or_up a b)
        (Or.imp (all_up a b) (ex_up a b)))))))

theorem book_enlarge (a : sub m A A') (h : book m A R) : book m A' R :=
  fun r hr => check_up a (subset_id m R) (h r hr)

variable {W Z R₀ : D}

/-- Take Z to be ⋃⋃W or a larger set supplied by two applications of the bounding
axiom. -/
def covers (m : D → D → Prop) (W Z : D) :=
  ∀ Y, m Y W → ∀ X, m X Y → sub m X Z

def selected (m : D → D → Prop) (W r : D) :=
  ∃ Y, m Y W ∧ ∃ A, m A Y ∧ ∃ R, m R Y ∧ book m A R ∧ m r R

def filtered (m : D → D → Prop) (W Z R₀ : D) :=
  ∀ r, m r R₀ ↔ m r Z ∧ selected m W r

theorem keep_table {Y : D} (u : covers m W Z) (s : filtered m W Z R₀)
    (y : m Y W) (a : m A Y) (b : m R Y) (h : book m A R) :
    sub m R R₀ :=
  fun r hr => (s r).mpr ⟨u Y y R b r hr, Y, y, A, a, R, b, h, hr⟩

/-- Only rows from a valid table survive the filter. Every subsidiary reference from
that table remains available. -/
theorem join_books (u : covers m W Z) (s : filtered m W Z R₀) : book m Z R₀ := by
  intro r hr
  obtain ⟨_, Y, y, A₁, a, R₁, b, h, hr₁⟩ := (s r).mp hr
  exact check_up (u Y y A₁ a) (keep_table u s y a b h) (h r hr₁)

theorem keep_pack {Y e x a : D} (u : covers m W Z) (s : filtered m W Z R₀)
    (y : m Y W) (p : pack m e x a Y) :
    someIn m Z (fun v => ordered m v x a ∧ truth m Z R₀ e v) := by
  obtain ⟨A₁, ha, R₁, hb, v, hv, hvx, h, t⟩ := p
  exact ⟨v, u Y y A₁ ha v hv, hvx, truth_up (u Y y A₁ ha) (keep_table u s y ha hb h) t⟩

theorem simultaneous {X e a : D}
    (u : covers m W Z) (s : filtered m W Z R₀)
    (p : ∀ x, m x X → ∃ Y, m Y W ∧ pack m e x a Y) :
    book m Z R₀ ∧ ∀ x, m x X → someIn m Z (fun v => ordered m v x a ∧ truth m Z R₀ e v) := by
  refine ⟨join_books u s, ?_⟩
  intro x hx
  obtain ⟨_, y, h⟩ := p x hx
  exact keep_pack u s y h

end SetLogic.Seven.Graph

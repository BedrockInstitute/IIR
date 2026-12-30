import IIR.Upper.Part01

set_option autoImplicit false

section
/-! 对内数、公式与函数逐型指定有界表达的判据。函数仅作用于同样有界可表达的实参。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

class Kind (v : View m M w) (B : Type) where
  seen : {X : Type} → Scope D X → (X → B) → Prop
  shift : ∀ {X Y : Type} {s : Scope D X} {t : Scope D Y} {π : Y → X} {b},
    seen s b → s.map t π → seen t (fun y => b (π y))

variable {v : View m M w} {B C : Type}

structure Seen (v : View m M w) [Kind v B] (s : Scope D X) (u : X → B) : Prop where
  ok : Kind.seen (v := v) s u

def Basic (v : View m M w) [Kind v B] (b : B) :=
  Seen v (Scope.fixed D) (fun _ => b)

instance atoms (v : View m M w) : Kind v A where
  seen := Term v
  shift h a := h.change a

instance facts (v : View m M w) : Kind v Prop where
  seen := Express M .bounded
  shift h a := h.reindex a

instance functions (v : View m M w) [Kind v B] [Kind v C] : Kind v (B → C) where
  seen {_} s f := ∀ {Y : Type} {t : Scope D Y} {π}, s.map t π →
    ∀ b : Y → B, Seen v t b → Seen v t (fun y => f (π y) (b y))
  shift h a := fun {_ _ _} g => h (Scope.chain a g)

variable [Kind v B] [Kind v C] {f : X → B → C} {b : X → B}

theorem Seen.map (h : Seen v s b) (a : s.map t π) : Seen v t (fun y => b (π y)) :=
  ⟨Kind.shift (v := v) h.ok a⟩

theorem Seen.use (h : Seen v s f) (g : Seen v s b) : Seen v s (fun x => f x (b x)) :=
  h.ok (π := id) (t := s) (fun a => a) b g

theorem Seen.lam (h : ∀ {Y : Type} {t : Scope D Y} {π}, s.map t π →
    ∀ b : Y → B, Seen v t b → Seen v t (fun y => f (π y) (b y))) :
    Seen v s f := ⟨h⟩

theorem Basic.any {a : B} (h : Basic v a) (s : Scope D X) : Seen v s (fun _ => a) := by
  apply Seen.map (π := fun _ => ()) h
  intro z _
  exact s.const _

theorem Seen.atAtom {b' : X → A} (h : Seen v s b') : Term v s b' := h.ok

theorem Seen.atFact {p : X → Prop} (h : Seen v s p) : Express M .bounded s p := h.ok

theorem Seen.fixed (v : View m M w) (c : A) : Seen v s (fun _ => c) :=
  ⟨Term.const v c⟩

theorem Seen.and {p q : X → Prop} (h : Seen v s p) (k : Seen v s q) :
    Seen v s (fun x => p x ∧ q x) := ⟨h.atFact.and k.atFact⟩

theorem Seen.or {p q : X → Prop} (h : Seen v s p) (k : Seen v s q) :
    Seen v s (fun x => p x ∨ q x) := ⟨h.atFact.or k.atFact⟩

theorem Seen.not {p : X → Prop} (h : Seen v s p) :
    Seen v s (fun x => ¬ p x) := ⟨h.atFact.not⟩

theorem Seen.imp {p q : X → Prop} (h : Seen v s p) (k : Seen v s q) :
    Seen v s (fun x => p x → q x) := ⟨h.atFact.imp k.atFact⟩

theorem Seen.iff {p q : X → Prop} (h : Seen v s p) (k : Seen v s q) :
    Seen v s (fun x => p x ↔ q x) := ⟨h.atFact.iff k.atFact⟩

theorem Seen.eq {a b : X → A} (h : Seen v s a) (g : Seen v s b) :
    Seen v s (fun x => a x = b x) := ⟨Term.equal (v := v) (a := a) (b := b) h.ok g.ok⟩

theorem Seen.pair {a b : X → A} (h : Seen v s a) (g : Seen v s b) :
    Seen v s (fun x => m.pair (a x) (b x)) := ⟨Term.pair (v := v) (a := a) (b := b) h.ok g.ok⟩

theorem Seen.act {a b c : X → A} (h : Seen v s a) (g : Seen v s b) (r : Seen v s c) :
    Seen v s (fun x => m.ap (a x) (b x) = some (c x)) := ⟨Term.apply (v := v) (a := a) (b := b) (c := c) h.ok g.ok r.ok⟩

theorem Seen.truth (v : View m M w) (q : Prop) : Seen v s (fun _ => q) := by
  have e := Seen.eq (s := s) (Seen.fixed v m.zero) (Seen.fixed v m.zero)
  by_cases k : q
  · exact ⟨e.atFact.transport (fun _ => iff_of_true rfl k)⟩
  exact ⟨e.not.atFact.transport (fun _ => iff_of_false (fun h => h rfl) k)⟩

end
end Arithmetic

end IIR

end

section
/-! 一阶数域量词在双射下搬动。二阶表只作有界可表达的外参。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

variable {v : View m M w} {B : Type} [Kind v B]
variable {p : X → A → Prop} {b : X → B}

def newest (v : View m M w) (x : X × Digits M w) := v.read x.2

theorem Seen.new (s : Scope D X) (v : View m M w) :
    Seen v (s.extend Subtype.val) (newest v) := by
  constructor
  show Term v _ _
  unfold Term newest
  simp only [v.forth]
  exact Named.of_var v.frame.ext (Scope.extend_last _ _)

theorem Seen.down (h : Seen v s b) :
    Seen v (s.extend (Subtype.val : Digits M w → D)) (fun x => b x.1) :=
  h.map (s.pull _ _)

theorem Seen.ex (h : Seen v (s.extend (Subtype.val : Digits M w → D))
    (fun x => p x.1 (v.read x.2))) : Seen v s (fun x => ∃ i, p x i) := by
  constructor
  have r := Express.bex (p := fun x y => p x (v.read y)) h.atFact
  apply r.transport
  intro x
  exact ⟨fun ⟨y,k⟩ => ⟨_,k⟩,fun ⟨i,k⟩ => ⟨v.code i,by rw [v.back]; exact k⟩⟩

theorem Seen.all (h : Seen v (s.extend (Subtype.val : Digits M w → D))
    (fun x => p x.1 (v.read x.2))) : Seen v s (fun x => ∀ i, p x i) := by
  constructor
  have r := Express.ball (p := fun x y => p x (v.read y)) h.atFact
  apply r.transport
  intro x
  exact ⟨fun k i => by simpa only [v.back] using k (v.code i),fun k y => k _⟩

theorem Seen.existential (h : Seen v s p) : Seen v s (fun x => ∃ i, p x i) :=
  Seen.ex (h.down.use (Seen.new _ _))

theorem Seen.table {R : X → Digits M w → Prop} (v : View m M w) (h : Epoch.E s R) :
    Seen v s (fun x y => R x (v.code y)) := by
  apply Seen.lam
  intro Y t π a i g
  exact ⟨h a _ g.ok⟩

end
end Arithmetic

end IIR

end

section
/-! 用逻辑联结词和数域量词逐步生成有界表达证明。在已有表的情形仅调用该表的表达式。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

variable {v : View m M w} {R : X → A → Prop} {i : X → A}

theorem Seen.query (h : Seen v s R) (b : Seen v s i) :
    Seen v s (fun x => R x (i x)) := h.use b

theorem Seen.strip {B : Type} [Kind v B]
    {u : X × Digits M w → B}
    (h : ∀ x z, u (x,z) = u (x,v.code m.zero))
    (e : Seen v s (fun x => u (x,v.code m.zero))) :
    Seen v (s.extend Subtype.val) u := by
  have a : u = (fun x => u (x.1,v.code m.zero)) := funext fun x => h x.1 x.2
  exact a.symm ▸ e.down

macro "lift_old" : tactic => `(tactic|
  refine IIR.Arithmetic.Seen.strip (fun _ _ => rfl) ?_)

macro "arithmetic_fact" : tactic => `(tactic|
  first
  | assumption
  | exact IIR.Arithmetic.Seen.new _ _
  | apply IIR.Arithmetic.Seen.fixed
  | apply IIR.Arithmetic.Seen.truth
  | apply IIR.Arithmetic.Seen.and
  | apply IIR.Arithmetic.Seen.or
  | apply IIR.Arithmetic.Seen.not
  | apply IIR.Arithmetic.Seen.iff
  | apply IIR.Arithmetic.Seen.imp
  | apply IIR.Arithmetic.Seen.act
  | apply IIR.Arithmetic.Seen.eq
  | apply IIR.Arithmetic.Seen.pair
  | apply IIR.Arithmetic.Seen.all
  | apply IIR.Arithmetic.Seen.ex
  | lift_old
  | apply IIR.Arithmetic.Seen.query)

macro "check_arithmetic" : tactic => `(tactic| repeat' arithmetic_fact)

end
end Arithmetic

end IIR

end

section
/-! 以模型内的有序对 (i,z) 记 i 行的一个命中数 z。R 中其它对象不参与判断。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable {F : Operator (Digits M w)} {r a : X → D} {i : X → Digits M w}

def Entry (M : Model D) {w : D} (R a : D) (z : Digits M w) :=
  ∃ p, M.mem p R ∧ ordered M.mem p a z.val

def Prior (M : Model D) {w : D} (R a : D) (z : Digits M w) :=
  ∃ b, M.mem b a ∧ Entry M R b z

def Record (M : Model D) {w : D} (F : Operator (Digits M w)) (R a : D) : Prop :=
  ∀ i, M.mem i a → ∀ z, Entry M R i z ↔ F (Prior M R i) z

def U (M : Model D) {w : D} (F : Operator (Digits M w)) (a : D) (z : Digits M w) :=
  ∃ R, Record M F R a ∧ Prior M R a z

theorem entryE (e : Extensional M) (p : s.available r) (q : s.available a) :
    E (M := M) (w := w) s (fun x => Entry M (r x) (a x)) := by
  letI : Nonempty D := ⟨w⟩
  intro Y t π m i n
  apply n.use (P := fun x z => Entry M (r (π x)) (a (π x)) z)
  unfold Entry
  apply Express.some
  · exact Scope.extend_prev _ (m p)
  · exact Express.ord e (Scope.extend_last _ _)
      (Scope.extend_prev _ (Scope.extend_prev _ (m q)))
      (Scope.extend_prev _ (Scope.extend_last _ _))

theorem priorE (e : Extensional M) (p : s.available r) (q : s.available a) :
    E (M := M) (w := w) s (fun x => Prior M (r x) (a x)) := by
  letI : Nonempty D := ⟨w⟩
  intro Y t π m i n
  unfold Prior
  apply Express.some (m q)
  exact E.use (entryE (w := w) e (Scope.extend_prev id (m p)) (Scope.extend_last t id))
    (i := fun x : Y × D => i x.1) (n.under id)

theorem recordE (e : Extensional M) (h : Bounded M w F) (p : s.available r) (q : s.available a) :
    Express M .bounded s (fun x => Record M F (r x) (a x)) := by
  letI : Nonempty D := ⟨w⟩
  unfold Record
  apply Express.every q
  apply Express.ball
  apply Express.iff
  · apply E.use
    · apply entryE e
      · exact Scope.extend_prev _ (Scope.extend_prev _ p)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Named.of_var e (Scope.extend_last _ _)
  · apply h
    · apply priorE e
      · exact Scope.extend_prev _ (Scope.extend_prev _ p)
      · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Named.of_var e (Scope.extend_last _ _)

theorem ordinalE {c : Formula.Class} (e : Extensional M) (p : s.available a) :
    Express M c s (fun x => Origin.Ordinal M (a x)) := by
  apply Express.apply (Origin.dOrdinal c) e (fun _ => a)
  exact fun _ => p

end
end IIR.Epoch

end

section
/-! 在任一传递区间内，履历由本模型的成员归纳逐行唯一，不以外部良基为前提。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable {F : Operator (Digits M w)} {R S a i : D} (f : Frame M w)

theorem prior_eq (p : ∀ j, M.mem j i →
    ∀ z : Digits M w, Entry M R j z ↔ Entry M S j z) :
    Prior M (w := w) R i = Prior M S i := by
  funext z
  exact propext (exists_congr fun j => and_congr_right fun h => p j h z)

theorem Record.view (r : Record M F R a) (p : sub M.mem i a) :
    Record M F R i := fun j u => r j (p j u)

theorem Record.below (r : Record M F R a) (e : Origin.Ordinal M a) (p : M.mem i a) :
    Record M F R i := r.view (e.1 i p)

include f in
theorem Record.agree (r : Record M F R a) (q : Record M F S a) (e : Origin.Ordinal M a) :
    ∀ i, M.mem i a → ∀ z : Digits M w, Entry M R i z ↔ Entry M S i z := by
  let P i := M.mem i a → ∀ z : Digits M w, Entry M R i z ↔ Entry M S i z
  have d : Express M .bounded (Scope.one id) P := by
    unfold P
    apply Express.imp (Express.mem (Scope.only _) (Scope.const _ _))
    apply Express.ball
    apply Express.iff <;> apply E.use
    · apply entryE f.ext
      · exact Scope.const _ _
      · exact Scope.extend_prev _ (Scope.only _)
    · exact Named.of_var f.ext (Scope.extend_last _ _)
    · apply entryE f.ext
      · exact Scope.const _ _
      · exact Scope.extend_prev _ (Scope.only _)
    · exact Named.of_var f.ext (Scope.extend_last _ _)
  apply d.induction f.kp
  intro i ih v z
  rw [r i v z, q i v z, prior_eq (R := R) (S := S) (i := i) (w := w)
    (fun j y => ih j y (e.1 i v j y))]

include f in
theorem Record.prior (r : Record M F R a) (e : Origin.Ordinal M a) :
    Prior M (w := w) R a = U M F a := by
  funext z
  apply propext
  refine ⟨fun t => ⟨R,r,t⟩,?_⟩
  rintro ⟨S,q,t⟩
  rw [prior_eq (q.agree f r e)] at t
  exact t

include f in
theorem Record.row (r : Record M F R a) (e : Origin.Ordinal M a) (p : M.mem i a) :
    ∀ z, Entry M R i z ↔ F (U M F i) z := by
  intro z
  rw [r i p, (r.below e p).prior f (e.lower p)]

end
end IIR.Epoch

end

section
/-! 给每个旧阶段收一份见证，然后取所有真实行的并。对不同见证先逐点比较，再作一步运算。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable {F : Operator (Digits M w)} {R S a i : D} (f : Frame M w)

include f in
theorem table (P : D → Digits M w → Prop)
    (v : ∀ {X : Type} {s : Scope D X} {a : X → D},
      s.available a → E s (fun x => P (a x))) (k : D) :
    ∃ R, ∀ i, M.mem i k → ∀ z, Entry M R i z ↔ P i z := by
  obtain ⟨B,e⟩ := f.pairs k w
  let Good (x : Digits M B) := ∃ j, M.mem j k ∧ ∃ z,
      ordered M.mem x.val j z.val ∧ P j z
  letI := f.kp.nonempty
  have d : Express M .bounded (Scope.one Subtype.val) Good := by
    unfold Good
    apply Express.some (Scope.const _ _)
    apply Express.bex
    apply Express.and
    · exact Express.ord f.ext
        (Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _)))
        (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
    · apply E.use
      · apply v
        exact Scope.extend_prev _ (Scope.extend_last _ _)
      · exact Named.of_var f.ext (Scope.extend_last _ _)
  obtain ⟨T,b,r⟩ := d.sep f.kp
  refine ⟨T,?_⟩
  intro j u z
  constructor
  · rintro ⟨p,h,o⟩
    obtain ⟨l,_,y,m,g⟩ := (r ⟨p,b p h⟩).mp h
    obtain ⟨rfl,q⟩ := f.inject ((f.pair_iff.mp o).symm.trans (f.pair_iff.mp m))
    obtain rfl := (show z = y from Subtype.ext q)
    exact g
  · intro h
    exact ⟨_,(r ⟨_,e j u z.val z.property⟩).mpr ⟨j,u,z,f.paired _ _,h⟩,f.paired _ _⟩

def Select (M : Model D) {w : D} (F : Operator (Digits M w)) (B i : D)
    (z : Digits M w) :=
  ∃ R, M.mem R B ∧ Record M F R i ∧ F (Prior M R i) z

theorem Bounded.selection (e : Extensional M) (h : Bounded M w F) (B : D)
    {k : X → D} (p : s.available k) :
    E s (fun x => Select M F B (k x)) := by
  letI : Nonempty D := ⟨w⟩
  intro Y t π m i n
  unfold Select
  apply Express.some (Scope.const _ B)
  apply Express.and
  · exact recordE e h (Scope.extend_last _ _) (Scope.extend_prev _ (m p))
  · exact h (priorE e (Scope.extend_last _ _) (Scope.extend_prev _ (m p)))
      (i := fun x : Y × D => i x.1) (n.under id)

include f in
theorem Bounded.combine (h : Bounded M w F) (e : Origin.Ordinal M a)
    (B : D) (q : ∀ i, M.mem i a → ∃ R, M.mem R B ∧ Record M F R i) :
    ∃ R, Record M F R a := by
  obtain ⟨T,c⟩ := table f (Select M F B) (fun {_ _ _} => h.selection f.ext B) a
  have actual (j : D) (y : M.mem j a) (z) :
      Entry M T j z ↔ F (U M F j) z := by
    rw [c j y]
    constructor
    · rintro ⟨R,_,r,p⟩
      rw [r.prior f (e.lower y)] at p
      exact p
    · intro p
      obtain ⟨R,d,r⟩ := q _ y
      exact ⟨R,d,r,(r.prior f (e.lower y)).symm ▸ p⟩
  refine ⟨T,?_⟩
  intro i y z
  obtain ⟨R,_,r⟩ := q i y
  have eq : Prior M (w := w) T i = Prior M R i := prior_eq fun j m k =>
    (actual j (e.1 i y j m) k).trans (r.row f (e.lower y) m k).symm
  rw [eq,r.prior f (e.lower y)]
  exact actual i y z

end
end IIR.Epoch

end

section
/-! 对每一模型内序数 a 得到一张完整履历，U(a) 是所有较小行的并。
只用集合归纳、按实际前驱的收集和有界分离。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable (f : Frame M w) {F : Operator (Digits M w)} {a b i R : D}
include f

theorem Bounded.records (h : Bounded M w F) :
    ∀ a, Origin.Ordinal M a → ∃ R, Record M F R a := by
  letI := f.kp.nonempty
  let P a := Origin.Ordinal M a → ∃ R, Record M F R a
  have body : Express M .bounded ((Scope.one id).extend id)
      (fun x => Record M F x.2 x.1) :=
    recordE f.ext h (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))
  have d : Express M .unbounded (Scope.one id) P := by
    unfold P
    exact (ordinalE f.ext (Scope.only id)).imp (Express.ex body.pure)
  apply d.induction f.kp
  intro a ih e
  have l : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun x : Digits M a × D => Record M F x.2 x.1.val) :=
    recordE f.ext h (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))
  obtain ⟨B,q⟩ := Express.collect l f.kp
    (fun i => ih i.val i.property (e.lower i.property))
  exact h.combine f e B fun i m => q ⟨i,m⟩

theorem Bounded.stage (h : Bounded M w F) (e : Origin.Ordinal M a)
    (z : Digits M w) :
    U M F a z ↔ ∃ i, M.mem i a ∧ F (U M F i) z := by
  obtain ⟨R,r⟩ := h.records f a e
  rw [← r.prior f e]
  exact exists_congr fun i => and_congr_right fun b => r.row f e b z

theorem Bounded.mono (h : Bounded M w F) (e : Origin.Ordinal M a) (l : Origin.Ordinal M b)
    (p : sub M.mem a b) {z : Digits M w} (v : U M F a z) : U M F b z := by
  obtain ⟨i,m,q⟩ := (h.stage f e z).mp v
  exact (h.stage f l z).mpr ⟨i,p i m,q⟩

theorem Bounded.later (h : Bounded M w F) (e : Origin.Ordinal M a) (l : M.mem i a)
    {z : Digits M w} (v : U M F i z) : U M F a z := h.mono f (e.lower l) e (e.1 i l) v

theorem Bounded.actual (h : Bounded M w F) (e : Origin.Ordinal M a) :
    ∃ B, sub M.mem B w ∧ ∀ z : Digits M w, M.mem z.val B ↔ U M F a z := by
  obtain ⟨R,r⟩ := h.records f a e
  rw [← r.prior f e]
  apply Express.sep _ f.kp
  apply E.use
  · exact priorE f.ext (Scope.const _ _) (Scope.const _ _)
  · exact Named.of_var f.ext (Scope.only _)

end
end IIR.Epoch

end

section
/-! U 本身可用存在一张履历的纯公式读取，限制在一个序数以下则有界。
以下每条归纳仅使用附有表达式的性质。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable (f : Frame M w) {F : Operator (Digits M w)} {a b i R : D}

include f in
theorem Bounded.within (h : Bounded M w F) (e : Origin.Ordinal M a)
    {α : X → D} (p : s.available α) (q : ∀ x, M.mem (α x) a ∨ α x = a) :
    E s (fun x => U M F (α x)) := by
  obtain ⟨R,r⟩ := h.records f a e
  have eq : (fun x => U M F (α x)) = (fun x => Prior M (w := w) R (α x)) := by
    funext x
    rcases q x with m|m
    · exact ((r.below e m).prior f (e.lower m)).symm
    · rw [m,r.prior f e]
  rw [eq]
  intro Y t π v
  exact priorE (w := w) f.ext (s.const R) p v

include f in
theorem Bounded.induction (h : Bounded M w F)
    (P : D → (Digits M w → Prop) → Prop)
    (showP : ∀ {X : Type} {s : Scope D X} {i : X → D} {R : X → Digits M w → Prop},
      s.available i → E s R → Express M .unbounded s (fun x => P (i x) (R x)))
    (step : ∀ i, Origin.Ordinal M i → (∀ j, M.mem j i → P j (U M F j)) → P i (U M F i)) :
    ∀ i, Origin.Ordinal M i → P i (U M F i) := by
  letI := f.kp.nonempty
  let A i := Origin.Ordinal M i → ∀ R, Record M F R i → P i (Prior M R i)
  have d : Express M .unbounded (Scope.one id) A := by
    unfold A
    apply Express.imp (ordinalE f.ext (Scope.only _))
    apply Express.all
    apply Express.imp
    · exact (recordE f.ext h (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))).pure
    · apply showP
      · exact Scope.extend_prev _ (Scope.only _)
      · exact priorE f.ext (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))
  have real (i) (e : Origin.Ordinal M i) (a : A i) : P i (U M F i) := by
    obtain ⟨R,r⟩ := h.records f i e
    rw [← r.prior f e]
    exact a e R r
  suffices ∀ i, A i from fun i e => real i e (this i)
  apply d.induction f.kp
  intro i ih e R r
  rw [r.prior f e]
  exact step i e fun j m => real j (e.lower m) (ih j m)

end
end IIR.Epoch

end

section
/-! 传递域 d 的高度是 d 中的序数的集合。若 d 满足 KP，任一序数的后继仍在 d，
于是 U(高度) 与在 d 中所有较早的 U 取并逐数相同。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph Seven.Recode
variable (f : Frame M w) {F : Operator (Digits M w)} {a b d : D}

def During (M : Model D) {w : D} (F : Operator (Digits M w)) (d : D) (z : Digits M w) :=
  ∃ a, M.mem a d ∧ Origin.Ordinal M a ∧ U M F a z

def height (f : Frame M w) (d : D) : D :=
  ((Origin.dOrdinal .bounded).sep f.kp f.ext Fin.elim0 d).choose

theorem mem_height : M.mem a (height f d) ↔ M.mem a d ∧ Origin.Ordinal M a :=
  ((Origin.dOrdinal .bounded).sep f.kp f.ext Fin.elim0 d).choose_spec a

theorem ordinal_height (t : Transitive M d) : Origin.Ordinal M (height f d) := by
  constructor
  · intro i h j m
    obtain ⟨u,e⟩ := (mem_height f).mp h
    exact (mem_height f).mpr ⟨t u m,e.lower m⟩
  · intro i h
    exact ((mem_height f).mp h).2.1

theorem ord_inside (e : Extensional M) (t : Transitive M d) (x : Digits M d) :
    Origin.Ordinal (onDomain M d) x ↔ Origin.Ordinal M x.val :=
  Seven.Recode.absolute (Origin.dOrdinal .bounded) e t (cons x Fin.elim0)

theorem successor (k : KPRules M) (e : Extensional M) (x : Origin.Ordinal M a) :
    ∃ b, Origin.Ordinal M b ∧ M.mem a b ∧ ∀ y, M.mem y b → M.mem y a ∨ y = a := by
  obtain ⟨b,p,i,c⟩ := add (kp_valid k) e a a
  refine ⟨b,⟨?_,?_⟩,i,c⟩
  · intro u m z l
    rcases c u m with v|rfl
    · exact p z (x.1 _ v _ l)
    · exact p z l
  · intro u m
    rcases c u m with v|rfl
    · exact x.2 u v
    · exact x.1

theorem advance (e : Extensional M) (t : Transitive M d) (k : KPRules (onDomain M d))
    (u : M.mem a d) (x : Origin.Ordinal M a) :
    ∃ b, M.mem b d ∧ Origin.Ordinal M b ∧ M.mem a b := by
  obtain ⟨b,z,q,_⟩ := successor k (ext_domain e t)
    ((ord_inside e t ⟨a,u⟩).mpr x)
  exact ⟨b.val,b.property,(ord_inside e t b).mp z,q⟩

theorem Bounded.top (h : Bounded M w F) (t : Transitive M d) (k : KPRules (onDomain M d)) :
    During M F d = U M F (height f d) := by
  funext z
  apply propext
  have e := ordinal_height f t
  constructor
  · rintro ⟨i,u,b,g⟩
    exact h.later f e ((mem_height f).mpr ⟨u,b⟩) g
  · intro p
    obtain ⟨i,u,b⟩ := (h.stage f e z).mp p
    obtain ⟨v,g⟩ := (mem_height f).mp u
    obtain ⟨j,m,l,r⟩ := advance f.ext t k v g
    exact ⟨j,m,l,(h.stage f l z).mpr ⟨i,r,b⟩⟩

end
end IIR.Epoch

end

section
/-! 在一个模型中，按任意实际输入集合收齐各自见证。这里只给严格共同上界。
若检验不单调，成功仍断言在各自的早期序数上，非在共同上界上。 -/
namespace IIR.Epoch
open SetLogic SetLogic.PR IIR.Numeric
variable {D X Y : Type} {M : Model D} {w : D} {s : Scope D X} {t : Scope D Y}
noncomputable section

open Seven.Graph
variable (f : Frame M w) {F : Operator (Digits M w)} {a b d I : D}

def Question {D : Type} (M : Model D) (w : D)
    (G : D → (Digits M w → Prop) → Prop) :=
  ∀ {X : Type} {s : Scope D X} {i : X → D} {R : X → Digits M w → Prop},
    s.available i → E s R → Express M .bounded s (fun x => G (i x) (R x))

def Receipt (M : Model D) {w : D} (F : Operator (Digits M w))
    (G : D → (Digits M w → Prop) → Prop) (i y : D) :=
  ∃ a, M.mem a y ∧ Origin.Ordinal M a ∧ ∃ R, M.mem R y ∧
    Record M F R a ∧ G i (Prior M R a)

variable {G : D → (Digits M w → Prop) → Prop}

theorem receiptE (e : Extensional M) (h : Bounded M w F) (g : Question M w G)
    {i y : X → D} (u : s.available i) (v : s.available y) :
    Express M .bounded s (fun x => Receipt M F G (i x) (y x)) := by
  letI : Nonempty D := ⟨w⟩
  unfold Receipt
  apply Express.some v
  apply Express.and (ordinalE e (Scope.extend_last _ _))
  apply Express.some (Scope.extend_prev _ v)
  apply Express.and
  · exact recordE e h (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))
  · apply g (Scope.extend_prev _ (Scope.extend_prev _ u))
    exact priorE e (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.extend_last _ _))

include f

theorem Bounded.receipt (h : Bounded M w F) {i : D}
    (p : ∃ a, Origin.Ordinal M a ∧ G i (U M F a)) : ∃ y, Receipt M F G i y := by
  obtain ⟨a,e,u⟩ := p
  obtain ⟨R,r⟩ := h.records f a e
  obtain ⟨y,m,k⟩ := f.kp.pair a R
  rw [← r.prior f e] at u
  exact ⟨y,a,m,e,R,k,r,u⟩

theorem upper (Y : D) :
    ∃ b, Origin.Ordinal M b ∧ ∀ a, M.mem a Y → Origin.Ordinal M a → M.mem a b := by
  obtain ⟨B,t⟩ := (Origin.dOrdinal .bounded).sep f.kp f.ext Fin.elim0 Y
  obtain ⟨b,p,r⟩ := Origin.ordinal_bound f.kp f.ext B
    (fun a u => ((t a).mp u).2)
  exact ⟨b,p,fun a m e => r _ ((t a).mpr ⟨m,e⟩)⟩

theorem Bounded.gather (h : Bounded M w F) (g : Question M w G)
    (p : ∀ i, M.mem i I → ∃ a, Origin.Ordinal M a ∧ G i (U M F a)) :
    ∃ b, Origin.Ordinal M b ∧ ∀ i, M.mem i I → ∃ a, M.mem a b ∧ G i (U M F a) := by
  letI := f.kp.nonempty
  have r : Express M .bounded ((Scope.one Subtype.val).extend id)
      (fun x : Digits M I × D => Receipt M F G x.1.val x.2) :=
    receiptE f.ext h g (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
  obtain ⟨B,u⟩ := Express.collect r f.kp
    (fun j => h.receipt f (p j.val j.property))
  obtain ⟨Y,k⟩ := f.kp.union B
  obtain ⟨b,v,c⟩ := upper f Y
  refine ⟨b,v,?_⟩
  intro i m
  obtain ⟨y,l,a,o,e,R,_,q,r⟩ := u ⟨i,m⟩
  rw [q.prior f e] at r
  exact ⟨a,c a (k y l a o) e,r⟩

end
end IIR.Epoch

end

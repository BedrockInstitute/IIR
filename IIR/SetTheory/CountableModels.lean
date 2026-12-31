module

public import IIR.SetTheory.Closure

@[expose] public section

set_option autoImplicit false

/-! On standard numbers, the pair code strictly exceeds each coordinate and uniquely
determines both. -/
namespace SetLogic.Test

theorem triangle_big (n : Nat) : n ≤ triangle n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [triangle]; omega

theorem triangle_mono {n m : Nat} (h : n ≤ m) : triangle n ≤ triangle m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [triangle]; omega

theorem join_left (i j : Nat) : i < joinNat i j := by
  unfold joinNat
  have := triangle_big (i+j)
  omega
theorem join_right (i j : Nat) : j < joinNat i j := by
  unfold joinNat
  omega

theorem join_lt {i j k l : Nat} (h : i+j < k+l) : joinNat i j < joinNat k l := by
  have t := triangle_mono (n := (i+j)+1) (m := k+l) h
  rw [triangle] at t
  unfold joinNat
  omega

theorem join_inj {i j k l : Nat} (h : joinNat i j = joinNat k l) : i = k ∧ j = l := by
  have a : ¬ i+j < k+l := fun t => Nat.ne_of_lt (join_lt t) h
  have b : ¬ k+l < i+j := fun t => Nat.ne_of_lt (join_lt t) h.symm
  unfold joinNat at h
  rw [show i+j=k+l by omega] at h
  omega

end SetLogic.Test

/-! Construct the hereditarily countable sets in the Lean metatheory as the
extensional quotient of countably branching well-founded trees. The empty index set
gives a node with no children. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

inductive Tree : Type
  | sup (p : Nat → Prop) (u : {i // p i} → Tree)

def Same : Tree → Tree → Prop
  | .sup _ f, .sup _ g =>
    (∀ i, ∃ j, Same (f i) (g j)) ∧ (∀ j, ∃ i, Same (f i) (g j))

namespace Same
variable {a b c : Tree}

theorem refl (a : Tree) : Same a a := by
  induction a with
  | sup p f ih => exact ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩

theorem symm (e : Same a b) : Same b a := by
  induction a generalizing b with
  | sup p f ih =>
    obtain ⟨q,g⟩ := b
    rw [Same] at e ⊢
    constructor
    · intro j
      obtain ⟨i,u⟩ := e.2 j
      exact ⟨i,ih _ u⟩
    · intro i
      obtain ⟨j,u⟩ := e.1 i
      exact ⟨j,ih _ u⟩

theorem trans (e : Same a b) (v : Same b c) : Same a c := by
  induction a generalizing b c with
  | sup p f ih =>
    obtain ⟨q,g⟩ := b
    obtain ⟨r,h⟩ := c
    rw [Same] at e v ⊢
    constructor
    · intro i
      obtain ⟨j,u⟩ := e.1 i
      obtain ⟨k,t⟩ := v.1 j
      exact ⟨k,ih _ u t⟩
    · intro k
      obtain ⟨j,t⟩ := v.2 k
      obtain ⟨i,u⟩ := e.2 j
      exact ⟨i,ih _ u t⟩
end Same

def relation : Setoid Tree where
  r := Same
  iseqv := ⟨Same.refl,fun p => p.symm,fun p q => p.trans q⟩

def H : Type := Quotient relation
def node (x : Tree) : H := Quotient.mk relation x

theorem sameNode {a b : Tree} : node a = node b ↔ Same a b :=
  ⟨Quotient.exact (s := relation),Quotient.sound (s := relation)⟩

theorem asTree (x : H) : ∃ a, node a = x := Quotient.exists_rep (s := relation) x

def has (x : H) : Tree → Prop
  | .sup _ f => ∃ i, x = node (f i)

theorem has_of_same {x : H} {a b : Tree} (e : Same a b) (g : has x a) : has x b := by
  obtain ⟨p,f⟩ := a
  obtain ⟨q,h⟩ := b
  obtain ⟨i,v⟩ := g
  obtain ⟨j,w⟩ := e.1 i
  exact ⟨j,v.trans (sameNode.mpr w)⟩

def mem (x y : H) : Prop :=
  Quotient.liftOn (s := relation) y (has x) (fun _ _ e =>
    propext ⟨has_of_same e,has_of_same (Same.symm e)⟩)

def model : Model H := ⟨mem,fun _ => False⟩

theorem children (x : H) {p : Nat → Prop} {f : {i // p i} → Tree} :
    model.mem x (node (.sup p f)) ↔ ∃ i, x = node (f i) := Iff.rfl

theorem extensional : Extensional model := by
  intro x y
  obtain ⟨⟨p,f⟩,rfl⟩ := asTree x
  obtain ⟨⟨q,g⟩,rfl⟩ := asTree y
  intro v
  apply sameNode.mpr
  constructor
  · intro i
    obtain ⟨j,e⟩ := (v _).mp ((children _).mpr ⟨i,rfl⟩)
    exact ⟨j,sameNode.mp e⟩
  · intro j
    obtain ⟨i,e⟩ := (v _).mpr ((children _).mpr ⟨j,rfl⟩)
    exact ⟨i,sameNode.mp e.symm⟩

theorem foundation : WellFounded model.mem := by
  constructor
  intro x
  obtain ⟨a,rfl⟩ := asTree x
  induction a with
  | sup p f ih =>
    apply Acc.intro
    intro y m
    obtain ⟨i,rfl⟩ := (children y).mp m
    exact ih _

def Small (X : Type) := ∃ e : X → Nat, Function.Injective e
abbrev Part (x : H) := {y // model.mem y x}

theorem countable (x : H) : Small (Part x) := by
  obtain ⟨⟨p,f⟩,rfl⟩ := asTree x
  let pick (y : Part (node (.sup p f))) := (children y.val |>.mp y.property).choose
  have spec (y) : y.val = node (f (pick y)) := (children y.val |>.mp y.property).choose_spec
  refine ⟨fun y => (pick y).val, ?_⟩
  intro y z e
  have s : pick y = pick z := Subtype.ext e
  exact Subtype.ext ((spec y).trans (s ▸ (spec z).symm))

theorem install (s : Small X) (b : X → H) : ∃ z, ∀ x, model.mem x z ↔ ∃ i, x = b i := by
  obtain ⟨e,inj⟩ := s
  let p (k : Nat) := ∃ i, e i = k
  let a (j : Subtype p) := (asTree (b j.property.choose)).choose
  refine ⟨node (.sup p a),fun x => (children x).trans ?_⟩
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.property.choose,(asTree _).choose_spec⟩
  · rintro ⟨i,rfl⟩
    let j : Subtype p := ⟨e i,i,rfl⟩
    have q : j.property.choose = i := inj j.property.choose_spec
    refine ⟨j, ?_⟩
    exact ((asTree _).choose_spec.trans (congrArg b q)).symm

def range (s : Small X) (b : X → H) := (install s b).choose

theorem element (s : Small X) (b : X → H) (x) :
    model.mem x (range s b) ↔ ∃ i, x = b i := (install s b).choose_spec x

end
end SetLogic.HC

/-! Give a three-number test for each of the two theories. Its inputs are a derivation
code, an arity and a code for the concluding sequent. A singleton sentence yields the
test for Provable and the empty sequent gives the test used in Consistent. -/
namespace SetLogic.Code
open Tree
variable {Ax : AxSet} {n : Nat}

theorem index_val {n i : Nat} {x : Fin n} (h : index n i = some x) :
    x.val = i := by
  unfold index at h
  split at h
  · cases h
    rfl
  · contradiction

theorem write_readF (n : Nat) (p : Tree) (A : F n) :
    readF n p = some A → writeF A = p := by
  fun_induction readF n p <;> intro h
  case case9 => contradiction
  all_goals obtain ⟨a, ha, h'⟩ := Option.bind_eq_some_iff.mp h
  case case1 | case2 =>
    obtain ⟨b, hb, h''⟩ := Option.bind_eq_some_iff.mp h'
    cases h''
    simp [writeF, index_val ha, index_val hb]
  case case3 | case4 =>
    cases h'
    simp [writeF, index_val ha]
  case case5 _ _ _ ih₁ ih₂ | case6 _ _ _ ih₁ ih₂ =>
    obtain ⟨b, hb, h''⟩ := Option.bind_eq_some_iff.mp h'
    cases h''
    simp [writeF, ih₁ a ha, ih₂ b hb]
  case case7 _ _ ih | case8 _ _ ih =>
    cases h'
    simp [writeF, ih a ha]

def quoteF (A : F n) : Nat := pack (writeF A)

def formula (n a : Nat) := (unpack a).bind (readF n)

@[simp] theorem formula_quote (A : F n) : formula n (quoteF A) = some A := by
  simp [formula, quoteF]

theorem formula_iff {k : Nat} {A : F n} :
    formula n k = some A ↔ k = quoteF A := by
  constructor
  · intro h
    obtain ⟨p, hp, ha⟩ := Option.bind_eq_some_iff.mp h
    rw [quoteF, write_readF _ _ _ ha, pack_unpack hp]
  · rintro rfl
    exact formula_quote _

end SetLogic.Code

/-! Basic operations preserving countability. A separate binary encoding of formulas
keeps the witnesses for all formulas countable. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

namespace Small

theorem naturals : Small Nat := ⟨id, fun _ _ h => h⟩
theorem fin (n : Nat) : Small (Fin n) := ⟨Fin.val, fun _ _ h => Fin.ext h⟩

theorem subtype (s : Small X) (P : X → Prop) : Small {x // P x} := by
  obtain ⟨e,inj⟩ := s
  exact ⟨fun x => e x.val, fun _ _ h => Subtype.ext (inj h)⟩

theorem sigma (s : Small X) {Y : X → Type} (t : ∀ x, Small (Y x)) :
    Small ((x : X) × Y x) := by
  obtain ⟨e,inj⟩ := s
  refine ⟨fun u => Test.joinNat (e u.1) ((t u.1).choose u.2),?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨a,b⟩ := Test.join_inj h
  have p : x = y := inj a
  subst y
  have u : i = j := (t x).choose_spec b
  subst j
  rfl

theorem sum (s : Small X) (t : Small Y) : Small (X ⊕ Y) := by
  obtain ⟨e,inj⟩ := s
  obtain ⟨f,uni⟩ := t
  refine ⟨Sum.elim (fun x => 2*e x) (fun y => 2*f y+1),?_⟩
  intro x y h
  cases x <;> cases y <;> simp only [Sum.elim] at h
  · exact congrArg _ (inj (by omega))
  · omega
  · omega
  · exact congrArg _ (uni (by omega))

theorem tuple (s : Small X) (n : Nat) : Small (Fin n → X) := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,inj⟩ := s
    obtain ⟨f,uni⟩ := ih
    refine ⟨fun p => Test.joinNat (e (p 0)) (f (fun i => p i.succ)),?_⟩
    intro p q h
    obtain ⟨a,b⟩ := Test.join_inj h
    funext i
    cases i using Fin.cases with
    | zero => exact inj a
    | succ j => exact congrFun (uni b) j

theorem formula (n : Nat) : Small (F n) := by
  refine ⟨Code.quoteF,?_⟩
  intro A B h
  exact Option.some.inj ((Code.formula_quote A).symm.trans
    (Code.formula_iff.mpr h))

end Small

end
end SetLogic.HC

/-! Build an extensional model of KP in the Lean metatheory. Arbitrary separation and
collection are used only in this model. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

def merge (a b : H) :=
  range ((countable a).sum (countable b)) (Sum.elim Subtype.val Subtype.val)

theorem merged (x a b : H) :
    model.mem x (merge a b) ↔ model.mem x a ∨ model.mem x b := by
  rw [merge, element]
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl u => exact .inl u.property
    | inr u => exact .inr u.property
  · rintro (h|h)
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr ⟨x,h⟩,rfl⟩

def flatten (a : H) :=
  range ((countable a).sigma (Y := fun i => Part i.val) (fun i => countable i.val))
    (fun u => u.2.val)

theorem below {x y a : H} (u : model.mem y a) (v : model.mem x y) :
    model.mem x (flatten a) :=
  (element _ _ x).mpr ⟨⟨⟨y,u⟩,⟨x,v⟩⟩,rfl⟩

def singleton (x : H) := range (Small.fin 1) fun _ => x
theorem in_singleton (x : H) : model.mem x (singleton x) :=
  (element _ _ x).mpr ⟨0,rfl⟩

def zero : H := range (Small.fin 0) Fin.elim0
def chain : Nat → H
  | 0 => zero
  | n+1 => singleton (chain n)

def infinity := range Small.naturals chain

theorem infinite : Infinite model infinity := by
  constructor
  · exact ⟨chain 0,(element _ _ _).mpr ⟨0,rfl⟩⟩
  · intro x u
    obtain ⟨i,rfl⟩ := (element _ _ _).mp u
    exact ⟨chain (i+1),(element _ _ _).mpr ⟨i+1,rfl⟩,in_singleton _⟩

theorem separation (P : H → Prop) : CanSeparate model P := by
  intro a
  refine ⟨range ((countable a).subtype (fun i => P i.val)) (fun i => i.val.val),fun x => ?_⟩
  rw [element]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val.property,i.property⟩
  · rintro ⟨u,v⟩
    exact ⟨⟨⟨x,u⟩,v⟩,rfl⟩

theorem collection (P : H → H → Prop) : CanCollect model P := by
  intro a h
  let f (i : Part a) := (h _ i.property).choose
  refine ⟨range (countable a) f,fun x u => ?_⟩
  exact ⟨_,(element _ _ _).mpr ⟨⟨x,u⟩,rfl⟩,(h x u).choose_spec⟩

theorem kp : KPRules model where
  ext x y _ e h := (extensional x y e) ▸ h
  pair x y := ⟨merge (singleton x) (singleton y),
    (merged _ _ _).mpr (.inl (in_singleton x)),(merged _ _ _).mpr (.inr (in_singleton y))⟩
  union a := ⟨flatten a,fun _ p _ q => below p q⟩
  inf := ⟨infinity,infinite⟩
  induction _ _ _ h x := foundation.induction x h
  sep _ _ _ := separation _
  col _ _ _ := collection _

end
end SetLogic.HC

/-! Choose witnesses among the hereditarily countable sets. In ω steps close under
both membership and witnesses for formulas of every finite arity. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

def select (A : F (n+1)) (ρ : Fin n → H) : H := by
  classical
  exact if h : ∃ y, Sat model (cons y ρ) A then h.choose else zero

theorem selected (A : F (n+1)) (ρ : Fin n → H) (h : ∃ y, Sat model (cons y ρ) A) :
    Sat model (cons (select A ρ) ρ) A := by
  simpa only [select,dite_eq_left h] using h.choose_spec

abbrev Request (a : H) := (n : Nat) × F (n+1) × (Fin n → Part a)

theorem small_request (a : H) : Small (Request a) := by
  apply Small.naturals.sigma
  intro n
  obtain ⟨e,ie⟩ := Small.formula (n+1)
  obtain ⟨f,ifn⟩ := (countable a).tuple n
  refine ⟨fun x => Test.joinNat (e x.1) (f x.2),?_⟩
  intro x y h
  obtain ⟨u,v⟩ := Test.join_inj h
  exact Prod.ext (ie u) (ifn v)

def enlarge (a : H) := merge (merge a (flatten a))
  (range (small_request a) fun q => select q.2.1 (Subtype.val ∘ q.2.2))

theorem advance {a x} (h : model.mem x a) : model.mem x (enlarge a) :=
  (merged ..).mpr (.inl ((merged ..).mpr (.inl h)))

theorem add_child {a x y} (h : model.mem x a) (v : model.mem y x) :
    model.mem y (enlarge a) :=
  (merged ..).mpr (.inl ((merged ..).mpr (.inr (below h v))))

theorem add_value {a ρ} (A : F (n+1)) (h : Members model a ρ) :
    model.mem (select A ρ) (enlarge a) :=
  (merged ..).mpr (.inr ((element ..).mpr ⟨⟨n,A,fun i => ⟨ρ i,h i⟩⟩,rfl⟩))

def stage (a : H) : Nat → H
  | 0 => a
  | i+1 => enlarge (stage a i)

theorem lift_stage {a x} (h : model.mem x (stage a m)) (v : m ≤ n) :
    model.mem x (stage a n) := by
  induction v with
  | refl => exact h
  | step _ ih => exact advance ih

def hull (a : H) :=
  range (Small.naturals.sigma (Y := fun i => Part (stage a i))
    (fun i => countable (stage a i))) (fun t => t.2.val)

theorem in_hull {a x} : model.mem x (hull a) ↔ ∃ i, model.mem x (stage a i) := by
  rw [hull,element]
  constructor
  · rintro ⟨⟨i,v⟩,rfl⟩
    exact ⟨i,v.property⟩
  · rintro ⟨i,h⟩
    exact ⟨⟨i,⟨x,h⟩⟩,rfl⟩

theorem start {a x} (g : model.mem x a) : model.mem x (hull a) := in_hull.mpr ⟨0,g⟩

theorem transitive (a : H) : Transitive model (hull a) := by
  intro x y h v
  obtain ⟨i,p⟩ := in_hull.mp h
  exact in_hull.mpr ⟨i+1,add_child p v⟩

theorem joint {a} {ρ : Fin n → H} (h : Members model (hull a) ρ) :
    ∃ i, Members model (stage a i) ρ := by
  induction n with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨i,u⟩ := in_hull.mp (h 0)
    obtain ⟨k,v⟩ := ih (ρ := fun j => ρ j.succ) (fun j => h _)
    refine ⟨max i k,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => exact lift_stage u (Nat.le_max_left _ _)
    | succ j => exact lift_stage (v j) (Nat.le_max_right _ _)

theorem witness {a ρ} (A : F (n+1)) (h : Members model (hull a) ρ)
    (u : ∃ x, Sat model (cons x ρ) A) :
    ∃ x, model.mem x (hull a) ∧ Sat model (cons x ρ) A := by
  obtain ⟨i,v⟩ := joint h
  exact ⟨_,in_hull.mpr ⟨i+1,add_value A v⟩,selected _ _ u⟩

end
end SetLogic.HC

/-! Take a transitive elementary substructure containing any prescribed finite list of
parameters. This gives a model of T in classical Lean. -/
namespace SetLogic.HC
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

noncomputable section

theorem elementary {a} (A : F n) {ρ : Fin n → H} (h : Members model (hull a) ρ) :
    Scoped model (hull a) ρ A ↔ Sat model ρ A := by
  induction A with
  | mem | nmem | ad | nad => rfl
  | and A B u v => rw [Scoped,Sat,u h,v h]
  | or A B u v => rw [Scoped,Sat,u h,v h]
  | ex A u =>
    rw [Scoped,Sat]
    constructor
    · rintro ⟨x,p,q⟩
      exact ⟨x,(u (h.extend p)).mp q⟩
    · intro g
      obtain ⟨x,p,q⟩ := witness A h g
      exact ⟨x,p,(u (h.extend p)).mpr q⟩
  | all A u =>
    rw [Scoped,Sat]
    constructor
    · intro g x
      apply Classical.byContradiction
      intro f
      obtain ⟨y,p,q⟩ := witness (neg A) h ⟨x,(sat_neg ..).mpr f⟩
      exact (sat_neg ..).mp q ((u (h.extend p)).mp (g y p))
    · exact fun g x p => (u (h.extend p)).mpr (g x)

theorem interior {a} (e : model.mem infinity a) (L : Fragment) :
    Interior model (hull a) L := by
  refine ⟨transitive _,⟨infinity,start e,infinite⟩,fun C _ => ?_⟩
  exact (elementary _ (ρ := Fin.elim0) (fun i => Fin.elim0 i)).mpr ((kp_rules model).mpr kp C.property)

theorem reflects (L : Fragment) (A : F (n+3)) :
    TrueIn model (close (reflection L A)) := by
  rw [sat_close]
  intro ρ
  rw [reflection,sat_imp]
  intro h
  let a := merge (singleton infinity) (range (Small.fin n) ρ)
  have inf : model.mem infinity a := (merged ..).mpr (.inl (in_singleton _))
  have k : Members model (hull a) ρ :=
    fun i => start ((merged ..).mpr (.inr ((element ..).mpr ⟨i,rfl⟩)))
  have s := (elementary _ k).mpr h
  simp only [Sat,sat_inside,sat_parameters,sat_ball,sat_bex,sat_ren,cons_up]
  refine ⟨hull a,interior inf L,k,fun x hx => ?_⟩
  obtain ⟨y,hy,v⟩ := s x hx
  exact ⟨y,hy,fun z hz => (elementary A (((k.extend hx).extend hy).extend hz)).mp (v z hz)⟩

theorem models : Models model T := by
  intro C t
  cases t with
  | base v => exact (kp_rules _).mpr kp v
  | reflect L A _ => exact reflects L A

end
end SetLogic.HC

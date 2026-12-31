module

public import IIR.Layers.Ranges

@[expose] public section

set_option autoImplicit false

/-! At a fixed data level, only branching at that very level together with decoding
above it calls for reflection of arbitrary requests. All other carriers can be
registered without it. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric Arithmetic

def AllKeys {A : Type} (m : Machine A) (S : Predicate A) :=
  ∀ {p : Key A}, Sufficient m S p → ∀ z, Has m S (p.type m z)

def StrongAt {A : Type} (m : Machine A) (T : Predicate A) (i : Nat) :=
  ∃ S, Extends m S T ∧ Q m T (tower m i) = TypeEq m S ∧ AllKeys m S

def Covered {A : Type} (m : Machine A) (T : Predicate A) (n : Nat) (F : Nat → Prop) :=
  ∀ i, i < n → F i → StrongAt m T i

abbrev Resources {A : Type} (m : Machine A) (T : Predicate A) :=
  Allowed (StrongAt m T)

variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {n : Nat} {r : Levels}
variable {I I' O O' x y z z' k : Digits M w} {u₀ : Key (Digits M w)}
variable (s : Track (machine f) (rules (machine f)) n T)

theorem usable {F} (h : Covered (machine f) T n F) (l : r.top < n) (p : Allowed F r) :
    Resources (machine f) T r :=
  p.imp_right (h r.data (Nat.lt_of_le_of_lt (Nat.le_max_left ..) l))

open IIR.Schema IIR.Ordinary IIR.Carrier
include s
theorem issuance (a : Resources (machine f) T r) (l : r.top < n)
    (g : Inputs (machine f) T r I I' O O')
    (q : Authorized (machine f) T (packet (machine f) r I O) u₀)
    (v : Univ (machine f) T r.data u₀.index k) (z) :
    Univ (machine f) T r.data (u₀.type (machine f) z) (u₀.type (machine f) z) := by
  rcases a with cheap|⟨S,e,h,b⟩
  · exact s.formed l g q v cheap z
  unfold Univ at v ⊢
  rw [h] at v ⊢
  have fit : Fits (machine f) T S (packet (machine f) r I O) u₀ := by
    refine ⟨v.1,?_⟩
    intro x y k
    have u := s.subtype (data_le r) (Nat.lt_of_le_of_lt (Nat.le_max_left ..) l) k
    rw [h] at u
    exact u.1
  have w := b (Stage.Table.fill s q e fit) z
  exact ⟨w,w,rfl⟩

theorem low (a : Resources (machine f) T r) (l : r.top < n)
    (g : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z') :
    Univ (machine f) T r.data
      ((key (machine f) r I x).type (machine f) z)
      ((key (machine f) r I' y).type (machine f) z') := by
  have hl := Nat.lt_of_le_of_lt (Nat.le_max_left r.data r.sig) l
  obtain ⟨S,t,e,eq⟩ := s.lower _ hl
  have al := Stage.Carrier.related s l g b
  have v := Stage.Carrier.index_level s l g
  have u := (s.checks.sound ((s.usable _ hl).1)).rev v
  have c := issuance s a l g al.first v z
  have d := issuance s a l g al.reverse.first u z'
  unfold Univ at c d ⊢
  rw [eq] at c d ⊢
  refine ⟨c.1,d.1,?_⟩
  rw [(e.stable c.1).2,(e.stable d.1).2]
  exact (Stage.Table.carrierEq s al k (e.grows c.1) (e.grows d.1)).2.2

theorem basis (a : Resources (machine f) T r) (l : r.top < n)
    (g : Inputs (machine f) T r I I' O O') (b : Codes (machine f) T r I O x y) :
    Basis (machine f) T r I I' O x y := by
  have h := Stage.Carrier.related s l g b
  refine ⟨h,mode fun q => (g.plain q).1,mode fun q => (g.plain q).2.1,
    Stage.Ordinary.decode s (Stage.Carrier.index_level s l g),?_,
    Stage.Table.closedCarrier s _,Stage.Table.arrangement s _,
    Stage.Table.reads s h.first,Stage.Table.samePay s h.first⟩
  intro z z' k
  have w := Stage.Ordinary.decode s (low s a l g b k)
  exact ⟨_,_,rfl,rfl,w,Stage.Table.readCarrier s w.1⟩

end Thin

end IIR

/-! Use the actual data level conditions to derive formation and computation for the
carrier, introduction and output. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
open SetLogic SetLogic.PR Numeric Realize
variable {n d l : Nat} {p : Write.Params} {r : Levels} {S X Z P D₀ : Term}
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Track (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' u u' B B' : Digits M w}

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')
include s cost l₀ a₀ k t t'

theorem Root.inputTrack :
    Form (machine f) T d e e' (p.input S Z) (Clan (machine f) T p.r I x z) :=
  Stage.Table.inputForm s (Thin.basis s cost l₀ a₀.data.args a₀.valid) rfl
    (ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left)
    (ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right)
    a₀.left.now a₀.right.now (fun _ => t.now) (fun _ => t'.now) k

theorem Root.familyTrack :
    Form (machine f) T d e e' (p.atIndex (p.family S) Z) (Clan (machine f) T p.r I x z) := by
  have b := Thin.basis s cost l₀ a₀.data.args a₀.valid
  have l := ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left
  have r := ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨u,h,j⟩ := l.atFam
  obtain ⟨v,h',j'⟩ := r.atFam
  apply Form.intro
  cases sh : p.r.shape with
  | plain =>
    obtain ⟨rfl,rfl⟩ := Stage.Schema.index_unique s a₀.data.args sh k
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh,h.now,h'.now,j,j']
    exact b.domain _ _ k
  | indexed _ =>
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh]
    rw [eval_call (exactMachine f) h.now t.now,eval_call (exactMachine f) h'.now t'.now,j,j']
    exact b.domain _ _ k

end

section
variable (cost : Thin.Resources (machine f) T r)
include s cost

theorem fam_validTrack (l : r.top < n) (Γ : Ctx) :
    (Stage.Ordinary.target s (exactMachine f)).Equal Γ (.const (.fam r)) (.const (.fam r))
      (Symbol.fam r).type := by
  apply Stage.Ordinary.constant s (exactMachine f) (b := .fam r)
    (R := Parameters (machine f) T r (Fams (machine f) T r))
  · intro e e'
    apply Stage.Schema.parameters_form s (exactMachine f) l (k := fun p => p.sig ⟶ p.bindIx fun _ => U p.r.data)
    intro I I' O O' z
    have k := Stage.Carrier.fam_form s (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k ⊢
    exact k
  rcases r with ⟨_ | k,i,j⟩
  · intro O O' u
    rw [Realize.code,Realize.markedFam_plain,Realize.markedFam_plain,lifted]
    intro x y h
    rw [Realize.markedFam_plain_end (exactMachine f),
      Realize.markedFam_plain_end (exactMachine f),lifted]
    have t : Inputs (machine f) T ⟨.plain,i,j⟩ (pt (machine f)) (pt (machine f)) O O' :=
      ⟨rfl,rfl,u⟩
    have p₀ := Stage.Schema.index_zero s t rfl
    have p₁ := Thin.low s (I := pt (machine f)) (I' := pt (machine f))
      (r := ⟨.plain,i,j⟩) (x := x) (y := y) (z := (machine f).zero)
      (z' := (machine f).zero) (O := O) (O' := O') cost l t h p₀
    exact p₁
  intro I I' t
  rw [Realize.code,Realize.markedFam_index,Realize.markedFam_index,lifted]
  intro O O' u
  rw [Realize.markedFam_output,Realize.markedFam_output,lifted]
  intro x y h
  rw [Realize.markedFam_signature (exactMachine f),
    Realize.markedFam_signature (exactMachine f),lifted]
  intro z z' w
  rw [Realize.fam_end (exactMachine f),Realize.fam_end (exactMachine f),lifted]
  exact Thin.low s cost l (r := ⟨.indexed k,i,j⟩) (I := I) (I' := I') (O := O) (O' := O') ⟨t,u⟩ h w

end

section
variable (cost : Thin.Resources (machine f) T p.r)
include s cost

theorem intro_formTrack (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (introduceType p) (Introduce (machine f) T p.r I O) := by
  unfold Introduce introduceType
  apply Form.prod (exactMachine f) s.checks (Stage.Schema.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Stage.Schema.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.inputTrack s cost l k a a')
  intro w w' _
  exact (j.next w w').familyTrack s cost l k (a.next _) (a'.next _)

theorem out_formTrack (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (decodeType p) (Decode (machine f) T p.r I O) := by
  unfold Decode decodeType
  apply Form.prod (exactMachine f) s.checks (Stage.Schema.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Stage.Schema.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.familyTrack s cost l k a a')
  intro w w' _
  exact Stage.Schema.output_form s (j.data.next w w') k (a.next _) (a'.next _)

end

section
variable (cost : Thin.Resources (machine f) T r)
include s cost

theorem intro_validTrack (l : r.top < n) (Γ : Ctx) :
    (Stage.Ordinary.target s (exactMachine f)).Equal Γ (.const (.intro r)) (.const (.intro r))
      (Symbol.intro r).type := by
  apply Stage.Ordinary.constant s (exactMachine f) (b := .intro r)
    (R := Parameters (machine f) T r (Introduce (machine f) T r))
  · intro e e'
    apply Stage.Schema.parameters_form s (exactMachine f) l (k := introduceType)
    intro I I' O O' z
    have k := intro_formTrack s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' _ x y _
  cases sh : r.shape with
  | plain =>
    simp only [sh,intro_plain,lifted,Schema.Indexed]
    intro x y t
    rw [intro_end,intro_end,lifted]
    exact t
  | indexed k =>
    simp only [sh,intro_signature,lifted,Schema.Indexed]
    intro z z' _
    rw [intro_index,intro_index,lifted]
    intro x y t
    rw [intro_end,intro_end,lifted]
    exact t

theorem out_validTrack (l : r.top < n) (Γ : Ctx) :
    (Stage.Ordinary.target s (exactMachine f)).Equal Γ (.const (.out r)) (.const (.out r))
      (Symbol.out r).type := by
  apply Stage.Ordinary.constant s (exactMachine f) (b := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply Stage.Schema.parameters_form s (exactMachine f) l (k := decodeType)
    intro I I' O O' z
    have k := out_formTrack s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' g x y d
  cases sh : r.shape with
  | plain =>
    simp only [sh,out_plain,lifted,Schema.Indexed]
    exact fun _ _ => Stage.Carrier.outputs s l g d
  | indexed k =>
    simp only [sh,out_index,lifted,Schema.Indexed]
    intro z z' _
    rw [out_end,out_end,lifted]
    exact fun _ _ => Stage.Carrier.outputs s l g d

end

section
variable (cost : Thin.Resources (machine f) T p.r)
include s cost

theorem output_formTrack (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (outputTail p).ty (Decode (machine f) T p.r I O) := by
  rw [output_ty]
  unfold Decode outputType
  apply Form.prod (exactMachine f) s.checks (Stage.Schema.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Stage.Schema.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.inputTrack s cost l k a a')
  intro w w' _
  exact Stage.Schema.output_form s (j.data.next w w') k (a.next _) (a'.next _)

end

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')
include s cost l₀ a₀ k t t'

theorem Root.betaTrack (u : Present (machine f) d e X a) (v : Present (machine f) d e' X b)
    (j : Clan (machine f) T p.r I x z a b) :
    LiftRel (Out (machine f) T p.r O z)
      (Eval (machine f) d e (outputBody p S Z X).lhs)
      (Eval (machine f) d e' (outputBody p S Z X).rhs) := by
  have h : (machine f).Exact := exactMachine f
  have r := Thin.basis s cost l₀ a₀.data.args a₀.valid
  have w := ready h a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨F,l,q⟩ := Evaluate.extractF h w r.other a₀.right.now
  have j₀ := left_output h a₀.data.left a₀.left t u
  have i : Eval (machine f) d e' (outputBody p S Z X).rhs =
      runAt (machine f) p.r.shape F y z' b :=
    Evaluate.applicationIx h (p := p) (Z := Z) (z := z') l (fun _ => t'.now) v.now
  have g₀ := Stage.Table.outputAgreement s r (z := z) (z' := z') q k j
  have g₁ : LiftRel (Out (machine f) T p.r O z)
      ((machine f).ap (Realize.D (machine f) x) a)
      (runAt (machine f) p.r.shape F y z' b) := g₀
  exact combine j₀ i g₁

end

section
variable (cost : Thin.Resources (machine f) T p.r)
include s cost

theorem output_relatedTrack (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Decode (machine f) T p.r I O)
      (Eval (machine f) d e (outputTail p).lhs) (Eval (machine f) d e' (outputTail p).rhs) := by
  unfold Decode outputTail
  simp only [Write.bind]
  apply relate_lam (exactMachine f)
  intro x y b
  have a := root (exactMachine f) g b
  apply Stage.Schema.index_related s a.data
  intro i u v t z z' k k' l₁ l₂ w
  dsimp only
  apply relate_lam (exactMachine f)
  intro r r' j
  exact ((a.later k k').next r r').betaTrack s cost l w (l₁.next _) (l₂.next _)
    (Present.last (exactMachine f)) (Present.last (exactMachine f)) j

end

section
variable (cost : Thin.Resources (machine f) T r)
include s cost

theorem out_betaTrack (l : r.top < n) (Γ : Ctx) :
    (Stage.Ordinary.target s (exactMachine f)).trueAt ((Rule.out r).law.goal Γ) := by
  apply Stage.Ordinary.equation s (exactMachine f) (r := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply Stage.Schema.over_form s (exactMachine f) l (k := outputTail)
    intro I I' O O' t
    have v := output_formTrack s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) t)
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := outputTail)
  intro I I' O O' t
  have v := output_relatedTrack s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end

end Carrier

end IIR

/-! Carry the same conditions through the motive, method, induction hypotheses and
dependent elimination. The target level of elimination is unrestricted. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
open SetLogic SetLogic.PR Numeric Realize
variable {n d l : Nat} {p : Write.Params} {r : Levels} {S X Z P D₀ : Term}
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Track (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' u u' B B' : Digits M w}

section
variable (cost : Thin.Resources (machine f) T p.r)
include s cost

theorem Root.predicateTrack (h : p.r.top < n) (i : l < n)
    (t : Root (machine f) T d e e' p I I' O O' S x y) :
    Form (machine f) T d e e' (p.predType l (p.family S)) (Predicates (machine f) T p.r l I x) := by
  unfold Predicates Write.Params.predType
  apply Stage.Schema.bind_index s t.data
  intro j u v Z z z' k k' a a' q
  apply Form.prod (exactMachine f) s.checks ((t.later k k').familyTrack s cost h q a a')
  exact fun _ _ _ => Form.level s.checks i

end

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)
include s cost l₀ t k h h' q q' v₀

theorem Focus.hypothesesTrack :
    Form (machine f) T d e e' (p.hypotheses l (p.family S) (p.out S) S P Z X)
      (Hyp (machine f) T p.r.shape (auxHyp (exactMachine f) p.r I x u) x z a) := by
  have ex : (machine f).Exact := exactMachine f
  have g := t.atRoot.data
  have w := Thin.basis s cost l₀ g.args t.atRoot.valid
  have e := ready ex g.left (fun r => (g.args.plain r).1) t.atRoot.left
  have e' := ready ex g.right (fun r => (g.args.plain r).2.1) t.atRoot.right
  obtain ⟨_,d₀⟩ := e.input
  obtain ⟨_,d₁⟩ := e'.input
  obtain ⟨H,i,l'⟩ := Evaluate.extractH ex d₀ e.decoder t.left l (p.family S) t.atRoot.left.now
  obtain ⟨H',i',r'⟩ := Evaluate.extractH ex d₁ e'.decoder t.right l (p.family S) t.atRoot.right.now
  apply Form.intro
  unfold Write.Params.hypotheses
  rw [Evaluate.applicationIx ex i (fun _ => h.now) q.now,
    Evaluate.applicationIx ex i' (fun _ => h'.now) q'.now]
  exact Stage.Table.hypDescribes s w (Stage.Carrier.respects s w t.pred) l' r'
    (Evaluate.canonical_ok ex ..) (z := z) (z' := z') k v₀

theorem Focus.resultTrack :
    Form (machine f) T d e e' (p.atIndex P Z ⬝ X) (inst (machine f) T p.r u z a) := by
  have w := Thin.basis s cost l₀ t.atRoot.data.args t.atRoot.valid
  apply Form.intro
  rw [applied (exactMachine f) t.left h q,applied (exactMachine f) t.right h' q']
  exact interpreted (Stage.Carrier.respects s w t.pred z z' a b k v₀)

end

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
include s cost l₀ t

theorem Focus.algebraTrack :
    Form (machine f) T d e e' (p.algebra l S P) (Algebras (exactMachine f) T p.r I x u) := by
  unfold Algebras Write.Params.algebra
  apply Stage.Schema.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.inputTrack s cost l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  apply Form.prod ex s.checks (c.hypothesesTrack s cost l₀ h (a.next _) (a'.next _)
    (Present.last ex) (Present.last ex) l)
  intro v v' _
  have q := introduce ex c.atRoot.data.left c.atRoot.left (a.next w) (Present.last ex)
  have q' := introduce ex c.atRoot.data.right c.atRoot.right (a'.next w') (Present.last ex)
  exact (c.next v v').resultTrack s cost l₀ h ((a.next _).next _) ((a'.next _).next _)
    (q.next _) (q'.next _) l

theorem Focus.sectionTypeTrack :
    Form (machine f) T d e e' (p.sectionType (p.family S) P) (Sections (machine f) T p.r I x u) := by
  unfold Sections Write.Params.sectionType
  apply Stage.Schema.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.familyTrack s cost l₀ h a a')
  intro w w' l
  exact (b.next w w').resultTrack s cost l₀ h (a.next _) (a'.next _) (Present.last (exactMachine f))
    (Present.last (exactMachine f)) l

theorem Focus.sectionAtInputTrack :
    Form (machine f) T d e e' (p.bindIx fun z => pi (p.input S z) fun x =>
      p.atIndex P z ⬝ p.intro S z x) (Sections (machine f) T p.r I x u) := by
  unfold Sections
  apply Stage.Schema.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.inputTrack s cost l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  exact c.resultTrack s cost l₀ h (a.next _) (a'.next _)
    (introduce ex c.atRoot.data.left c.atRoot.left (a.next _) (Present.last ex))
    (introduce ex c.atRoot.data.right c.atRoot.right (a'.next _) (Present.last ex)) l

end

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (h : p.r.top < n) (hi : l < n) (z₀ : Data (machine f) T d e e' p I I' O O')
include s cost h hi z₀

theorem both_formsTrack :
    let E := Eliminates (exactMachine f) T p.r l I O
    Form (machine f) T d e e' (p.elimType l) E ∧
      Form (machine f) T d e e' (elimTail l p).ty E := by
  rw [elim_ty]
  unfold Eliminates Write.Params.elimType elimInput
  constructor <;> apply Form.prod (exactMachine f) s.checks (Stage.Schema.sig_form s (supports ..) h z₀) <;>
    intro x y g <;> have q := root (exactMachine f) z₀ g <;>
    apply Form.prod (exactMachine f) s.checks (q.predicateTrack s cost h hi) <;>
    intro u u' o <;> have t := focus (exactMachine f) q o <;>
    apply Form.prod (exactMachine f) s.checks (t.algebraTrack s cost h) <;> intro b b' _
  · exact (t.next b b').sectionTypeTrack s cost h
  exact (t.next b b').sectionAtInputTrack s cost h

end

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
include s cost l₀ t

theorem Focus.methodsTrack (b₀ : Algebras (exactMachine f) T p.r I x u B B') :
    Sections (machine f) T p.r I x u
      (eliminator (machine f) p.r.shape x (handler (machine f) p.r.shape B))
      (eliminator (machine f) p.r.shape y (handler (machine f) p.r.shape B')) := by
  have h := Thin.basis s cost l₀ t.atRoot.data.args t.atRoot.valid
  have ht := Stage.Carrier.together s h ((t.algebraTrack s cost l₀).per s.checks) b₀
  have step (i j a b : Digits M w) (k : Q (machine f) T I i j)
      (v : Clan (machine f) T p.r I x i a b) :
      LiftRel (inst (machine f) T p.r u i a)
        (image (machine f) (G (machine f) x (handler (machine f) p.r.shape B)) i a)
        (image (machine f) (G (machine f) y (handler (machine f) p.r.shape B')) j b) :=
    Stage.Table.sections s h (Stage.Carrier.respects s h t.pred) (Evaluate.canonical_ok (exactMachine f) ..)
      ht (z := i) (z' := j) k v
  have ex : (machine f).Exact := exactMachine f
  cases sh : p.r.shape with
  | plain =>
    simp only [Sections,Schema.Indexed,sh,eliminator]
    intro a b v
    have w := step _ _ _ _ (Stage.Schema.index_zero s t.atRoot.data.args sh) v
    simp only [sh,image,G_at ex,give_some] at w
    exact w
  | indexed l =>
    simp only [Sections,Schema.Indexed,sh,eliminator]
    intro i j k
    rw [G_at ex,G_at ex,lifted]
    intro a b v
    have w := step _ _ _ _ k v
    simp only [sh,image,G_at ex,give_some] at w
    exact w

end

section
variable (cost : Thin.Resources (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)
include s cost l₀ t k h h' q q' v₀

theorem Focus.betaTrack (a₀ : Present (machine f) d e D₀ B)
    (a₁ : Present (machine f) d e' D₀ B')
    (g : Algebras (exactMachine f) T p.r I x u B B') :
    LiftRel (inst (machine f) T p.r u z a)
      (Eval (machine f) d e (elimBody p l S P D₀ Z X).lhs)
      (Eval (machine f) d e' (elimBody p l S P D₀ Z X).rhs) := by
  have ex : (machine f).Exact := exactMachine f
  have r := t.atRoot
  have w := Thin.basis s cost l₀ r.data.args r.valid
  have ht := Stage.Carrier.together s w ((t.algebraTrack s cost l₀).per s.checks) g
  have l₁ := elims ex r.data.left l r.left t.left a₀
  have r₁ := elims ex r.data.right l r.right t.right a₁
  have y₁ := ready ex r.data.right (fun a => (r.data.args.plain a).2.1) r.right
  obtain ⟨_,inp⟩ := y₁.input
  obtain ⟨W,mw,code⟩ := Evaluate.extractMap ex inp y₁.decoder t.right l (p.family S)
    r₁ r.right.now
  have l₂ := apply_elim (p := p) ex l₁ h (introduce ex r.data.left r.left h q)
  have r₂ : Eval (machine f) d e' (elimBody p l S P D₀ Z X).rhs =
      (machine f).call (image (machine f) (handler (machine f) p.r.shape B') z' b)
        (runAt (machine f) p.r.shape W y z' b) := by
    simp only [elimBody]
    rw [Ordinary.eval_app ex,applied ex a₁ h' q',
      Evaluate.applicationIx ex mw (fun _ => h'.now) q'.now]
  have v := Stage.Table.computation s w (Stage.Carrier.respects s w t.pred)
    (Evaluate.canonical_ok ex ..) ht code (z := z) (z' := z') k v₀
  exact combine l₂ r₂ v

end

section
variable (cost : Thin.Resources (machine f) T p.r)
include s cost

theorem elim_relationTrack (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Eliminates (exactMachine f) T p.r l I O
      (elimCore (machine f) p.r.shape) (elimCore (machine f) p.r.shape) := by
  intro x y v
  rw [elim_signature,elim_signature,lifted]
  intro u u' h
  rw [elim_motive,elim_motive,lifted]
  intro b b' k
  rw [actAt (exactMachine f),actAt (exactMachine f),lifted]
  exact (focus (exactMachine f) (root (exactMachine f) g v) h).methodsTrack s cost q k

end

section
variable (cost : Thin.Resources (machine f) T r)
include s cost

theorem elim_validTrack (h : r.top < n) (k : l < n) (Γ : Ctx) :
    (Stage.Ordinary.target s (exactMachine f)).Equal Γ (.const (.elim r l)) (.const (.elim r l))
      (Symbol.elim r l).type := by
  apply Stage.Ordinary.constant s (exactMachine f) (b := .elim r l)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r l))
  · intro e e'
    apply Stage.Schema.parameters_form s (exactMachine f) h (k := fun p => p.elimType l)
    intro I I' O O' z
    have v := (both_formsTrack s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) z)).1
    rw [fields_levels] at v
    exact v
  apply dropped (r := r)
  intro I I' O O' g
  have v := elim_relationTrack s (by rw [fields_levels]; exact cost) (l := l) (by rw [fields_levels]; exact h)
    (data (e := (machine f).zero) (f := (machine f).zero) (exactMachine f) g)
  rw [fields_levels] at v
  exact v

end

section
variable (cost : Thin.Resources (machine f) T p.r)
include s cost

theorem elim_relatedTrack (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Eliminates (exactMachine f) T p.r l I O)
      (Eval (machine f) d e (elimTail l p).lhs) (Eval (machine f) d e' (elimTail l p).rhs) := by
  have ex : (machine f).Exact := exactMachine f
  unfold Eliminates elimTail
  simp only [Write.bind]
  apply relate_lam ex
  intro x y v
  apply relate_lam ex
  intro u u' h
  have t := focus ex (root ex g v) h
  apply relate_lam ex
  intro b b' k
  have r := t.next b b'
  unfold Sections
  apply Stage.Schema.index_related s r.atRoot.data
  intro i e e' Z z z' a a' c c' w
  dsimp only
  apply relate_lam ex
  intro j j' o
  exact ((r.later a a').next j j').betaTrack s cost q w (c.next _) (c'.next _)
    (Present.last ex) (Present.last ex) o
    (((Present.last ex).later a).next j) (((Present.last ex).later a').next j') k

end

section
variable (cost : Thin.Resources (machine f) T r)
include s cost

theorem elim_betaTrack (h : r.top < n) (k : l < n) (Γ : Ctx) :
    (Stage.Ordinary.target s (exactMachine f)).trueAt ((Rule.elim r l).law.goal Γ) := by
  apply Stage.Ordinary.equation s (exactMachine f) (r := .elim r l)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r l))
  · intro e e'
    apply Stage.Schema.over_form s (exactMachine f) h (k := elimTail l)
    intro I I' O O' t
    have v := (both_formsTrack s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) t)).2
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := elimTail l)
  intro I I' O O' t
  have v := elim_relatedTrack s (by rw [fields_levels]; exact cost) (l := l) (by rw [fields_levels]; exact h)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end

end Carrier

end IIR

/-! Combine first-class signatures with the base type theory to interpret each
well-typed judgement along the given list of levels. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric IIR.Carrier IIR.Ordinary IIR.Schema

variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {n : Nat} {F : Nat → Prop}

theorem laws (s : Track (machine f) (rules (machine f)) (n+1) T)
    (cover : Covered (machine f) T (n+1) F) :
    Laws F (Stage.Ordinary.target s (exactMachine f)) n where
  levels _ l := s.level (Nat.lt_succ_of_le l)
  products _ _ l := s.piForm (exactMachine f) _ (Nat.lt_succ_of_le l)
  functions i _ := s.piIntro (exactMachine f) (Realize.code _) i
  symbols b p h Γ := by
    by_cases a : IIR.Ordinary.standard b
    · exact Stage.Ordinary.symbols s (exactMachine f) b a h Γ
    by_cases e : isSymbol b
    · exact Stage.Schema.symbols s (Table.supports ..) b e h Γ
    cases b <;> simp only [IIR.Ordinary.standard,isSymbol,not_true_eq_false] at a e <;> try contradiction
    all_goals simp only [Symbol.cut] at h
    case fam r => exact fam_validTrack s (usable cover (by omega) p) (by omega) Γ
    case intro r => exact intro_validTrack s (usable cover (by omega) p) (by omega) Γ
    case out r => exact out_validTrack s (usable cover (by omega) p) (by omega) Γ
    case elim r l => exact elim_validTrack s (usable cover (by omega) p) (by omega) (by omega) Γ
  equations b p h Γ := by
    by_cases a : computational b
    · exact Stage.Ordinary.equations s (exactMachine f) b a h Γ
    by_cases e : isRule b
    · exact Stage.Schema.equations s (Table.supports ..) b e h Γ
    cases b <;> simp only [computational,isRule,not_true_eq_false] at a e <;> try contradiction
    all_goals simp only [Rule.cut] at h
    case out r => exact out_betaTrack s (usable cover (by omega) p) (by omega) Γ
    case elim r l => exact elim_betaTrack s (usable cover (by omega) p) (by omega) (by omega) Γ

theorem interpret {g} (h : Deriv F g) :
    ∃ k, ∀ {D : Type} {M : Model D} {w : D} {f : Frame M w}
      {T : Predicate (Digits M w)} {m : Nat}
      (s : Track (machine f) (rules (machine f)) (m+1) T),
      k ≤ m → Covered (machine f) T (m+1) F →
        (Stage.Ordinary.target s (exactMachine f)).trueAt g := by
  obtain ⟨k,v⟩ := h.sound
  exact ⟨k,fun s a b => v _ a (laws s b)⟩

end Thin

end IIR

/-! Measure the supremum over actual strict well-orders for any predicate on programs.
This common measure permits program transfers and comparisons using induction at
individual levels. -/
namespace IIR

open SetLogic SetLogic.PR Ordinal FiniteTarget

abbrev LineFor (P : PR 2 → Prop) :=
  {q : PR 2 // (Line.Strict (PR.holds q) ∧ P q) ∧ WellFounded (PR.holds q)}

noncomputable def measured (P : PR 2 → Prop) :=
  sup (fun c : LineFor P => lineType c.val c.property.1.1 c.property.2)

end IIR

/-! In the absence of simultaneous full-width branching and higher decoding, the
second model cover suffices for the same program at every level, with arbitrary
elimination. -/
namespace IIR

namespace Thin

open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table SetLogic.Ordinal
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {F : Nat → Prop} {q : PR 2}

def Proves (F : Nat → Prop) (q : PR 2) := ∃ t, Deriv F (.has [] t (AccAll q))

theorem induction (h : Proves F q) :
    ∃ k, ∀ {D : Type} {M : Model D} {w : D} {f : Frame M w}
      {T : Predicate (Digits M w)} {m : Nat}
      (_ : Track (machine f) (rules (machine f)) (m+1) T),
      k ≤ m → Covered (machine f) T (m+1) F →
      SetInduction M w (f.arithmetic.rel q) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨k,b⟩ := interpret p
  refine ⟨k,?_⟩
  intro D M w f T m s e u X _ t i
  obtain ⟨x,r⟩ := Counting.num_total f i
  obtain ⟨z,a⟩ := Descent.atNumbers (b s e u) (Stage.Counting.has_numeral s r)
  have b₀ : Basic (actual f) (Lookup M X) := Seen.table (actual f) (Epoch.E.fixed X)
  exact Stage.Access.represented s q b₀ t r a

end Thin

end IIR

/-! In each reflecting domain and in the ambient model one can insert an ordinary
level above any given parameter, including the preceding reflecting domain. -/
namespace IIR

namespace Thin

open Table SetLogic SetLogic.PR Numeric IIR.Heights SetLogic.Triple Epoch
variable {D : Type} {M : Model D} {w d x y : D} {n k : Nat}
variable {F : Nat → Prop} {U : D → Prop} {L : List Nat}

def Weak (M : Model D) (w d : D) := Place M w d ∧ Reduce.Slice.Ladder M w d

def Plenty (M : Model D) (w : D) (U : D → Prop) :=
  U w ∧ ∀ x, U x → ∃ d, U d ∧ M.mem x d ∧ Weak M w d

def Supply (M : Model D) (U : D → Prop) : Nat → Prop
  | 0 => True
  | k+1 => ∃ d, U d ∧ Nested M k d

def insideD (M : Model D) (d : D) (x : D) := M.mem x d

theorem openSupply (h : Supply M U (k+1)) :
    ∃ d, U d ∧ Heights.Domain M d ∧ Supply M (insideD M d) k := by
  obtain ⟨d,e,t⟩ := h
  cases k with
  | zero => exact ⟨d,e,t,trivial⟩
  | succ k => exact ⟨d,e,t.1,t.2⟩

variable (f : Frame M w)

include f
theorem localAxioms (h : Heights.Domain M d) (i : Nat) : Within M d (ax (i+1)) := by
  have b := h.kp f.kp f.ext
  have e := ext_domain f.ext h.1.trans
  exact (true_domain ..).mp (many (reflects ((true_domain ..).mpr h.2) b e) b e i)

theorem withinDomain (h : Heights.Domain M d) : Weak M w d ∧ Plenty M w (insideD M d) := by
  refine ⟨⟨Table.inside f h.1,ladder f h.1 (localAxioms f h 0)⟩,
    (Table.inside f h.1).owner,?_⟩
  intro x p
  obtain ⟨y,q,a⟩ := localAxioms f h 1 x p
  have t := (Increment.valid (pureAx 1)).absolute h.1.trans ((members_one p).extend q)
  have e : Sat M (cons y (one x)) (Increment.cell (ax 1)) := t.mp a
  simp only [Increment.cell,Sat,sat_inside,sat_restrict,scoped_embed] at e
  exact ⟨y,q,e.1,Table.inside f e.2.1,ladder f e.2.1 e.2.2⟩

theorem outer (a : TrueIn M (ax 2)) : Plenty M w (fun _ => True) := by
  refine ⟨trivial,?_⟩
  intro x _
  obtain ⟨d,i,t⟩ := havePlace f a x
  exact ⟨d,trivial,i,t⟩

end Thin

end IIR

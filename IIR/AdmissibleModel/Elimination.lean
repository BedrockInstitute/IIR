module

public import IIR.AdmissibleModel.Closure

@[expose] public section

set_option autoImplicit false

/-! Connect the real inputs to the local rules. All conditions for the
two small input- and motive-formation lemmas have been discharged. -/
namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

theorem Instance.window (t : Instance s H T k r I I' O x y) :
    GeneralIIR.Bottom.Window f (s.table k) (s.room k) (packet (machine f) r I O)
      (key (machine f) r I x) (key (machine f) r I' y) r.shape := by
  refine ⟨s.top k,s.checked k,s.up k,?_,t.basis,t.index,fun z _ => t.left z,fun z _ => t.right z⟩
  rw [lowWidth t.bound,s.internal]

theorem Window.here (g : Window s H T) (m : OnlyLow r) (h : r.top < 2)
    (p : Inputs (machine f) T r I I' O O') (d : Codes (machine f) T r I O x y) :
    ∃ k, Instance s H T k r I I' O x y := by
  obtain ⟨i,b⟩ := g.available m h p d
  exact ⟨i,b i (Nat.le_refl _)⟩

theorem Slot.here (s : Slot (machine f) (rules (machine f)) n T)
    (m : OnlyLow r) (h : r.top < n)
    (p : Inputs (machine f) T r I I' O O') (d : Codes (machine f) T r I O x y) :
    ∃ b : Basement f, ∃ H k, Instance b H T k r I I' O x y := by
  obtain ⟨rfl,b,H,w⟩ := s.layout
  exact ⟨b,H,w.here m h p d⟩

theorem Slot.selectAt (s : Slot (machine f) (rules (machine f)) n T)
    (m : OnlyLow r) (h : r.top < n)
    (p : Inputs (machine f) T r I I' O O') (d : Codes (machine f) T r I O x y)
    (e : l = 0) (v : Predicates (machine f) T r l I x u u') :
    ∃ b : Basement f, ∃ H k, Selected b H T k r I I' O x y u u' := by
  obtain ⟨rfl,b,H,w⟩ := s.layout
  subst l
  exact ⟨b,H,w.selectAt m h p d v⟩

namespace Read
variable (slot : Slot (machine f) (rules (machine f)) n T)
include slot
theorem low (cost : OnlyLow r)
    (l : r.top < n) (a : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z') :
    Ordinary.Univ (machine f) T r.data
      ((key (machine f) r I x).type (machine f) z)
      ((key (machine f) r I' y).type (machine f) z') := by
  obtain ⟨b₀,_,i,w⟩ := slot.here cost l a b
  unfold Ordinary.Univ
  rw [cost.1,w.home.small]
  rw [← w.indexEq] at k
  exact Stable.eq (b₀.child i).stable (w.family k)

theorem outputs (cost : OnlyLow r) (l : r.top < n) (a₀ : Inputs (machine f) T r I I' O O')
    (d : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z')
    (h : Clan (machine f) T r I x z a b) :
    LiftRel (Out (machine f) T r O z)
      ((machine f).ap (Realize.D (machine f) x) a) ((machine f).ap (Realize.D (machine f) y) b) := by
  obtain ⟨b₀,_,i,w⟩ := slot.here cost l a₀ d
  rw [w.clan] at h
  rw [w.outEq k]
  exact (Core.decodeNode (b₀.top i) w.related.first h).2 _ _ w.related.first.root
    w.related.roots

end Read

end

end UniverseLevels.Bottom

/-! Read each level-zero application at an admissible stage chosen from its inputs. -/
namespace IIR
namespace Carrier
open GeneralIIR.Joint UniverseLevels.Bottom GeneralIIR.Tight
open Table Write IIR.Ordinary IIR.Schema
open SetLogic SetLogic.PR Numeric Realize
variable {n d l : Nat} {p : Write.Params} {r : Levels} {S X Z P D₀ : Term}
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Slot (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' u u' B B' : Digits M w}

section
variable (cost : OnlyLow p.r)
variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')
include s cost l₀ a₀ k t t'

theorem Root.inputAdCap :
    Form (machine f) T d e e' (p.input S Z) (Clan (machine f) T p.r I x z) :=
by
  obtain ⟨_,_,_,u⟩ := s.here cost l₀ a₀.data.args a₀.valid
  rw [u.clan]
  rw [← u.indexEq] at k
  apply u.widen
  exact u.window.inputForm rfl
    (ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left)
    (ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right)
    a₀.left.now a₀.right.now (fun _ => t.now) (fun _ => t'.now) k

theorem Root.familyAdCap :
    Form (machine f) T d e e' (p.atIndex (p.family S) Z) (Clan (machine f) T p.r I x z) := by
  obtain ⟨_,_,_,u₀⟩ := s.here cost l₀ a₀.data.args a₀.valid
  have l := ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left
  have r := ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨u,h,j⟩ := l.atFam
  obtain ⟨v,h',j'⟩ := r.atFam
  apply Form.intro
  cases sh : p.r.shape with
  | plain =>
    obtain ⟨rfl,rfl⟩ := Read.index_unique s a₀.data.args sh k
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh,h.now,h'.now,j,j']
    exact u₀.describes k
  | indexed _ =>
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh]
    rw [eval_call (exactMachine f) h.now t.now,eval_call (exactMachine f) h'.now t'.now,j,j']
    exact u₀.describes k

end

section
variable (cost : OnlyLow r)
include s cost

theorem fam_validAdCap (l : r.top < n) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).Equal Γ (.const (.fam r)) (.const (.fam r))
      (Symbol.fam r).type := by
  apply Visible.constant s (exactMachine f) (b := .fam r)
    (R := Parameters (machine f) T r (Fams (machine f) T r))
  · intro e e'
    apply Read.parameters_form s (exactMachine f) l (k := fun p => p.sig ⟶ p.bindIx fun _ => U p.r.data)
    intro I I' O O' z
    have k := Read.fam_form s (by rw [fields_levels]; exact l)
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
    have p₀ := Read.index_zero s t rfl
    have p₁ := Read.low s (I := pt (machine f)) (I' := pt (machine f))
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
  exact Read.low s cost l (r := ⟨.indexed k,i,j⟩) (I := I) (I' := I') (O := O) (O' := O') ⟨t,u⟩ h w

end

section
variable (cost : OnlyLow p.r)
include s cost

theorem intro_formAdCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (introduceType p) (Introduce (machine f) T p.r I O) := by
  unfold Introduce introduceType
  apply Form.prod (exactMachine f) s.checks (Read.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Read.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.inputAdCap s cost l k a a')
  intro w w' _
  exact (j.next w w').familyAdCap s cost l k (a.next _) (a'.next _)

theorem out_formAdCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (decodeType p) (Decode (machine f) T p.r I O) := by
  unfold Decode decodeType
  apply Form.prod (exactMachine f) s.checks (Read.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Read.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.familyAdCap s cost l k a a')
  intro w w' _
  exact Read.output_form s (j.data.next w w') k (a.next _) (a'.next _)

end

section
variable (cost : OnlyLow r)
include s cost

theorem intro_validAdCap (l : r.top < n) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).Equal Γ (.const (.intro r)) (.const (.intro r))
      (Symbol.intro r).type := by
  apply Visible.constant s (exactMachine f) (b := .intro r)
    (R := Parameters (machine f) T r (Introduce (machine f) T r))
  · intro e e'
    apply Read.parameters_form s (exactMachine f) l (k := introduceType)
    intro I I' O O' z
    have k := intro_formAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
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

theorem out_validAdCap (l : r.top < n) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).Equal Γ (.const (.out r)) (.const (.out r))
      (Symbol.out r).type := by
  apply Visible.constant s (exactMachine f) (b := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply Read.parameters_form s (exactMachine f) l (k := decodeType)
    intro I I' O O' z
    have k := out_formAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' g x y d
  cases sh : r.shape with
  | plain =>
    simp only [sh,out_plain,lifted,Schema.Indexed]
    exact fun _ _ => Read.outputs s cost l g d (Read.index_zero s g sh)
  | indexed k =>
    simp only [sh,out_index,lifted,Schema.Indexed]
    intro z z' k₀
    rw [out_end,out_end,lifted]
    exact fun _ _ => Read.outputs s cost l g d k₀

end

section
variable (cost : OnlyLow p.r)
include s cost

theorem output_formAdCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (outputTail p).ty (Decode (machine f) T p.r I O) := by
  rw [output_ty]
  unfold Decode outputType
  apply Form.prod (exactMachine f) s.checks (Read.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Read.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.inputAdCap s cost l k a a')
  intro w w' _
  exact Read.output_form s (j.data.next w w') k (a.next _) (a'.next _)

end

section
variable (cost : OnlyLow p.r)
variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')
include s cost l₀ a₀ k t t'

theorem Root.betaAdCap (u : Present (machine f) d e X a) (v : Present (machine f) d e' X b)
    (j : Clan (machine f) T p.r I x z a b) :
    LiftRel (Out (machine f) T p.r O z)
      (Eval (machine f) d e (outputBody p S Z X).lhs)
      (Eval (machine f) d e' (outputBody p S Z X).rhs) := by
  have h : (machine f).Exact := exactMachine f
  obtain ⟨cap,_,stage,g⟩ := s.here cost l₀ a₀.data.args a₀.valid
  have r := g.basis
  rw [g.outEq k]
  rw [g.clan] at j
  rw [← g.indexEq] at k
  have w := ready h a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨F,l,q⟩ := Evaluate.extractF h w r.other a₀.right.now
  have j₀ := left_output h a₀.data.left a₀.left t u
  have i : Eval (machine f) d e' (outputBody p S Z X).rhs =
      runAt (machine f) p.r.shape F y z' b :=
    Evaluate.applicationIx h (p := p) (Z := Z) (z := z') l (fun _ => t'.now) v.now
  have g₀ := Core.outputAgreement (cap.top stage) r (z := z) (z' := z') q k j
  have g₁ : LiftRel (Out (machine f) (cap.room stage) p.r O z)
      ((machine f).ap (Realize.D (machine f) x) a)
      (runAt (machine f) p.r.shape F y z' b) := g₀
  exact combine j₀ i g₁

end

section
variable (cost : OnlyLow p.r)
include s cost

theorem output_relatedAdCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Decode (machine f) T p.r I O)
      (Eval (machine f) d e (outputTail p).lhs) (Eval (machine f) d e' (outputTail p).rhs) := by
  unfold Decode outputTail
  simp only [Write.bind]
  apply relate_lam (exactMachine f)
  intro x y b
  have a := root (exactMachine f) g b
  apply Read.index_related s a.data
  intro i u v t z z' k k' l₁ l₂ w
  dsimp only
  apply relate_lam (exactMachine f)
  intro r r' j
  exact ((a.later k k').next r r').betaAdCap s cost l w (l₁.next _) (l₂.next _)
    (Present.last (exactMachine f)) (Present.last (exactMachine f)) j

end

section
variable (cost : OnlyLow r)
include s cost

theorem out_betaAdCap (l : r.top < n) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).trueAt ((Rule.out r).law.goal Γ) := by
  apply Visible.equation s (exactMachine f) (r := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply Read.over_form s (exactMachine f) l (k := outputTail)
    intro I I' O O' t
    have v := output_formAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) t)
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := outputTail)
  intro I I' O O' t
  have v := output_relatedAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end

end Carrier
end IIR

namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

open IIR.Realize IIR.Ordinary
namespace Selected
variable {B B' : Digits M w} {stage : Nat}
variable (t : Selected s H T stage r I I' O x y u u')
include t

theorem motiveIn : GeneralIIR.Bottom.MotiveIn (machine f) (s.table stage) (s.room stage)
    (packet (machine f) r I O) (key (machine f) r I x)
    (handler (machine f) r.shape u) (handler (machine f) r.shape u') :=
  fun i j a b q v => t.small i j q a b v

theorem hypEq (q : Q (machine f) (s.room stage) I i j) (v : Clan (machine f) (s.room stage) r I x i a b) :
    Hyp (machine f) T r.shape (auxHyp (exactMachine f) r I x u) x i a =
      Hyp (machine f) (s.room stage) r.shape (auxHyp (exactMachine f) r I x u) x i a := by
  have c := Evaluate.canonical_ok (exactMachine f) r.shape (key (machine f) r I x) u
  have c' := Evaluate.canonical_ok (exactMachine f) r.shape (key (machine f) r I' y) u'
  have d := t.window.hypDescribes t.motiveIn c c' c
      (z := i) (z' := j) q v
  exact (t.widen d).through

theorem admissible (k : Algebras (exactMachine f) T r I x u B B') :
    Admissible (machine f) (s.room stage) (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') := by
  intro i j a b q v
  have e := readIndexed (r := r) (x := x) (z := i) (z' := j) (I := I) (T := T)
    (fun z a _ => Maps (machine f)
      (Hyp (machine f) T r.shape (auxHyp (exactMachine f) r I x u) x z a)
      (IIR.Carrier.inst (machine f) T r u z a)) (a := a) (b := b)
      (by rw [← t.indexEq]; exact q) (by rw [t.clan];exact v)
      (t.zeroAt (z' := j) q) k
  rw [t.hypEq (j := j) (b := b) q v,t.instEq (j := j) (b := b) q v] at e
  exact e

theorem together (b₀ : Per (Algebras (exactMachine f) T r I x u))
    (k : Algebras (exactMachine f) T r I x u B B') :
    Together (machine f) (s.room stage) (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') :=
  ⟨t.admissible (b₀.left k),t.admissible k,t.admissible (b₀.rev k),
    t.admissible (b₀.right k)⟩

end Selected
end

end UniverseLevels.Bottom

/-! Discharge the actual elimination and both sides of its equation at a stage
chosen jointly for the signature, parameters and the given pair of motives. -/
namespace IIR
namespace Carrier
open GeneralIIR.Joint UniverseLevels.Bottom GeneralIIR.Tight
open Table Write IIR.Ordinary IIR.Schema
open SetLogic SetLogic.PR Numeric Realize
variable {n d : Nat} {p : Write.Params} {r : Levels} {S X Z P D₀ : Term}
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Slot (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' u u' B B' : Digits M w}

section
variable (cost : OnlyLow p.r)
include s cost

theorem Root.predicateAdCap (h : p.r.top < n) (i : 0 < n)
    (t : Root (machine f) T d e e' p I I' O O' S x y) :
    Form (machine f) T d e e' (p.predType 0 (p.family S)) (Predicates (machine f) T p.r 0 I x) := by
  unfold Predicates Write.Params.predType
  apply Read.bind_index s t.data
  intro j u v Z z z' k k' a a' q
  apply Form.prod (exactMachine f) s.checks ((t.later k k').familyAdCap s cost h q a a')
  exact fun _ _ _ => Form.level s.checks i

end

section
variable (cost : OnlyLow p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y 0 P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)
include s cost l₀ t k h h' q q' v₀

theorem Focus.hypothesesAdCap :
    Form (machine f) T d e e' (p.hypotheses 0 (p.family S) (p.out S) S P Z X)
      (Hyp (machine f) T p.r.shape (auxHyp (exactMachine f) p.r I x u) x z a) := by
  have ex : (machine f).Exact := exactMachine f
  have g := t.atRoot.data
  obtain ⟨cap,_,stage,link⟩ := s.selectAt cost l₀ g.args t.atRoot.valid rfl t.pred
  have e := ready ex g.left (fun r => (g.args.plain r).1) t.atRoot.left
  have e' := ready ex g.right (fun r => (g.args.plain r).2.1) t.atRoot.right
  obtain ⟨_,d₀⟩ := e.input
  obtain ⟨_,d₁⟩ := e'.input
  obtain ⟨H,i,l'⟩ := Evaluate.extractH ex d₀ e.decoder t.left 0 (p.family S) t.atRoot.left.now
  obtain ⟨H',i',r'⟩ := Evaluate.extractH ex d₁ e'.decoder t.right 0 (p.family S) t.atRoot.right.now
  apply Form.intro
  unfold Write.Params.hypotheses
  rw [Evaluate.applicationIx ex i (fun _ => h.now) q.now,
    Evaluate.applicationIx ex i' (fun _ => h'.now) q'.now]
  rw [← link.indexEq] at k
  rw [link.clan] at v₀
  rw [link.hypEq k v₀]
  exact link.widen (link.window.hypDescribes link.motiveIn l' r'
    (Evaluate.canonical_ok ex ..) (z := z) (z' := z') k v₀)

theorem Focus.resultAdCap :
    Form (machine f) T d e e' (p.atIndex P Z ⬝ X) (inst (machine f) T p.r u z a) := by
  obtain ⟨cap,_,stage,link⟩ := s.selectAt cost l₀ t.atRoot.data.args t.atRoot.valid rfl t.pred
  apply Form.intro
  rw [applied (exactMachine f) t.left h q,applied (exactMachine f) t.right h' q']
  rw [← link.indexEq] at k
  rw [link.clan] at v₀
  have d := link.widen (interpreted (link.motiveIn z z' a b k v₀))
  rw [← d.through] at d
  exact d

end

section
variable (cost : OnlyLow p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y 0 P u u')
include s cost l₀ t

theorem Focus.algebraAdCap :
    Form (machine f) T d e e' (p.algebra 0 S P) (Algebras (exactMachine f) T p.r I x u) := by
  unfold Algebras Write.Params.algebra
  apply Read.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.inputAdCap s cost l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  apply Form.prod ex s.checks (c.hypothesesAdCap s cost l₀ h (a.next _) (a'.next _)
    (Present.last ex) (Present.last ex) l)
  intro v v' _
  have q := introduce ex c.atRoot.data.left c.atRoot.left (a.next w) (Present.last ex)
  have q' := introduce ex c.atRoot.data.right c.atRoot.right (a'.next w') (Present.last ex)
  exact (c.next v v').resultAdCap s cost l₀ h ((a.next _).next _) ((a'.next _).next _)
    (q.next _) (q'.next _) l

theorem Focus.sectionTypeAdCap :
    Form (machine f) T d e e' (p.sectionType (p.family S) P) (Sections (machine f) T p.r I x u) := by
  unfold Sections Write.Params.sectionType
  apply Read.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.familyAdCap s cost l₀ h a a')
  intro w w' l
  exact (b.next w w').resultAdCap s cost l₀ h (a.next _) (a'.next _) (Present.last (exactMachine f))
    (Present.last (exactMachine f)) l

theorem Focus.sectionAtInputAdCap :
    Form (machine f) T d e e' (p.bindIx fun z => pi (p.input S z) fun x =>
      p.atIndex P z ⬝ p.intro S z x) (Sections (machine f) T p.r I x u) := by
  unfold Sections
  apply Read.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.inputAdCap s cost l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  exact c.resultAdCap s cost l₀ h (a.next _) (a'.next _)
    (introduce ex c.atRoot.data.left c.atRoot.left (a.next _) (Present.last ex))
    (introduce ex c.atRoot.data.right c.atRoot.right (a'.next _) (Present.last ex)) l

end

section
variable (cost : OnlyLow p.r)
variable (h : p.r.top < n) (hi : 0 < n) (z₀ : Data (machine f) T d e e' p I I' O O')
include s cost h hi z₀

theorem both_formsAdCap :
    let E := Eliminates (exactMachine f) T p.r 0 I O
    Form (machine f) T d e e' (p.elimType 0) E ∧
      Form (machine f) T d e e' (elimTail 0 p).ty E := by
  rw [elim_ty]
  unfold Eliminates Write.Params.elimType elimInput
  constructor <;> apply Form.prod (exactMachine f) s.checks (Read.sig_form s (supports ..) h z₀) <;>
    intro x y g <;> have q := root (exactMachine f) z₀ g <;>
    apply Form.prod (exactMachine f) s.checks (q.predicateAdCap s cost h hi) <;>
    intro u u' o <;> have t := focus (exactMachine f) q o <;>
    apply Form.prod (exactMachine f) s.checks (t.algebraAdCap s cost h) <;> intro b b' _
  · exact (t.next b b').sectionTypeAdCap s cost h
  exact (t.next b b').sectionAtInputAdCap s cost h

end

section
variable (cost : OnlyLow p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y 0 P u u')
include s cost l₀ t

theorem Focus.methodsAdCap (b₀ : Algebras (exactMachine f) T p.r I x u B B') :
    Sections (machine f) T p.r I x u
      (eliminator (machine f) p.r.shape x (handler (machine f) p.r.shape B))
      (eliminator (machine f) p.r.shape y (handler (machine f) p.r.shape B')) := by
  obtain ⟨cap,_,stage,link⟩ := s.selectAt cost l₀ t.atRoot.data.args t.atRoot.valid rfl t.pred
  have h := link.basis
  have ht := link.together ((t.algebraAdCap s cost l₀).per s.checks) b₀
  have step (i j a b : Digits M w) (k : Q (machine f) T I i j)
      (v : Clan (machine f) T p.r I x i a b) :
      LiftRel (inst (machine f) T p.r u i a)
        (image (machine f) (G (machine f) x (handler (machine f) p.r.shape B)) i a)
        (image (machine f) (G (machine f) y (handler (machine f) p.r.shape B')) j b) :=
  by
    rw [← link.indexEq] at k
    rw [link.clan] at v
    rw [link.instEq k v]
    exact Core.sections (cap.top stage) h (link.respects) (Evaluate.canonical_ok (exactMachine f) ..)
      ht (z := i) (z' := j) k v
  have ex : (machine f).Exact := exactMachine f
  cases sh : p.r.shape with
  | plain =>
    simp only [Sections,Schema.Indexed,sh,eliminator]
    intro a b v
    have w := step _ _ _ _ (Read.index_zero s t.atRoot.data.args sh) v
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
variable (cost : OnlyLow p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y 0 P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)
include s cost l₀ t k h h' q q' v₀

theorem Focus.betaAdCap (a₀ : Present (machine f) d e D₀ B)
    (a₁ : Present (machine f) d e' D₀ B')
    (g : Algebras (exactMachine f) T p.r I x u B B') :
    LiftRel (inst (machine f) T p.r u z a)
      (Eval (machine f) d e (elimBody p 0 S P D₀ Z X).lhs)
      (Eval (machine f) d e' (elimBody p 0 S P D₀ Z X).rhs) := by
  have ex : (machine f).Exact := exactMachine f
  have r := t.atRoot
  obtain ⟨cap,_,stage,link⟩ := s.selectAt cost l₀ r.data.args r.valid rfl t.pred
  have w := link.basis
  have ht := link.together ((t.algebraAdCap s cost l₀).per s.checks) g
  have l₁ := elims ex r.data.left 0 r.left t.left a₀
  have r₁ := elims ex r.data.right 0 r.right t.right a₁
  have y₁ := ready ex r.data.right (fun a => (r.data.args.plain a).2.1) r.right
  obtain ⟨_,inp⟩ := y₁.input
  obtain ⟨W,mw,code⟩ := Evaluate.extractMap ex inp y₁.decoder t.right 0 (p.family S)
    r₁ r.right.now
  have l₂ := apply_elim (p := p) ex l₁ h (introduce ex r.data.left r.left h q)
  have r₂ : Eval (machine f) d e' (elimBody p 0 S P D₀ Z X).rhs =
      (machine f).call (image (machine f) (handler (machine f) p.r.shape B') z' b)
        (runAt (machine f) p.r.shape W y z' b) := by
    simp only [elimBody]
    rw [Ordinary.eval_app ex,applied ex a₁ h' q',
      Evaluate.applicationIx ex mw (fun _ => h'.now) q'.now]
  rw [← link.indexEq] at k
  rw [link.clan] at v₀
  rw [link.instEq k v₀]
  have v := Core.computation (cap.top stage) w (link.respects)
    (Evaluate.canonical_ok ex ..) ht code (z := z) (z' := z') k v₀
  exact combine l₂ r₂ v

end

section
variable (cost : OnlyLow p.r)
include s cost

theorem elim_relationAdCap (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Eliminates (exactMachine f) T p.r 0 I O
      (elimCore (machine f) p.r.shape) (elimCore (machine f) p.r.shape) := by
  intro x y v
  rw [elim_signature,elim_signature,lifted]
  intro u u' h
  rw [elim_motive,elim_motive,lifted]
  intro b b' k
  rw [actAt (exactMachine f),actAt (exactMachine f),lifted]
  exact (focus (exactMachine f) (root (exactMachine f) g v) h).methodsAdCap s cost q k

end

section
variable (cost : OnlyLow r)
include s cost

theorem elim_validAdCap (h : r.top < n) (k : 0 < n) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).Equal Γ (.const (.elim r 0)) (.const (.elim r 0))
      (Symbol.elim r 0).type := by
  apply Visible.constant s (exactMachine f) (b := .elim r 0)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r 0))
  · intro e e'
    apply Read.parameters_form s (exactMachine f) h (k := fun p => p.elimType 0)
    intro I I' O O' z
    have v := (both_formsAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) z)).1
    rw [fields_levels] at v
    exact v
  apply dropped (r := r)
  intro I I' O O' g
  have v := elim_relationAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h)
    (data (e := (machine f).zero) (f := (machine f).zero) (exactMachine f) g)
  rw [fields_levels] at v
  exact v

end

section
variable (cost : OnlyLow p.r)
include s cost

theorem elim_relatedAdCap (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Eliminates (exactMachine f) T p.r 0 I O)
      (Eval (machine f) d e (elimTail 0 p).lhs) (Eval (machine f) d e' (elimTail 0 p).rhs) := by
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
  apply Read.index_related s r.atRoot.data
  intro i e e' Z z z' a a' c c' w
  dsimp only
  apply relate_lam ex
  intro j j' o
  exact ((r.later a a').next j j').betaAdCap s cost q w (c.next _) (c'.next _)
    (Present.last ex) (Present.last ex) o
    (((Present.last ex).later a).next j) (((Present.last ex).later a').next j') k

end

section
variable (cost : OnlyLow r)
include s cost

theorem elim_betaAdCap (h : r.top < n) (k : 0 < n) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).trueAt ((Rule.elim r 0).law.goal Γ) := by
  apply Visible.equation s (exactMachine f) (r := .elim r 0)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r 0))
  · intro e e'
    apply Read.over_form s (exactMachine f) h (k := elimTail 0)
    intro I I' O O' t
    have v := (both_formsAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) t)).2
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := elimTail 0)
  intro I I' O O' t
  have v := elim_relatedAdCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end

end Carrier
end IIR

namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds

section
/-! The dependencies below hold without restricting annotation height. -/
def verify (P : Head → Prop) : IIR.Expr → Prop
  | .const s => P (.inl s)
  | .pi a b => verify P a ∧ verify P b
  | .lam t | .app t _ | .sub t _ => verify P t
  | _ => True

def picker (P : Head → Prop) : List Bool → IIR.Expr → Prop
  | [], t => verify P t
  | false :: p, .pi a _ => picker P p a
  | true :: p, .pi _ b => picker P p b
  | _, _ => True

theorem field (P : Head → Prop) (t : IIR.Expr) (l : List Bool) :
    verify P t → picker P l t := by
  induction l generalizing t with
  | nil => exact id
  | cons b l v =>
    cases b <;> cases t <;> first | exact fun _ => True.intro | skip
    · exact fun h => v _ h.1
    · exact fun h => v _ h.2

def bothFolds (P : Head → Prop) (r : Levels) (l : Nat) :=
  P (.inl (.fold r (r.data+1))) ∧ P (.inl (.fold r (max r.data (r.ih l+1))))

def requires (P : Head → Prop) : Head → Prop
  | .inl (.intro r) | .inr (.out r) => P (.inl (.fold r (r.data+1)))
  | .inl (.elim r l) | .inr (.elim r l) => bothFolds P r l
  | _ => True

theorem sits (P : Head → Prop) (s : Symbol) :
    verify P s.type → requires P (.inl s) := by
  cases s <;> first | exact fun _ => True.intro | skip
  case intro r =>
    rcases r with ⟨_|k,i,j⟩
    · exact field _ _ [true,true,false]
    · exact field _ _ [true,true,true,true,false]
  case elim r l =>
    rcases r with ⟨_|k,i,j⟩
    · exact fun h => ⟨field _ _ [true,true,true,false,false] h,
        field _ _ [true,true,true,false,true,false] h⟩
    · exact fun h => ⟨field _ _ [true,true,true,true,false,true,false] h,
        field _ _ [true,true,true,true,false,true,true,false] h⟩

theorem occurrence (P : Head → Prop) (s : Rule) :
    verify P (Write.run s.law.ty) → requires P (.inr s) := by
  cases s <;> first | exact fun _ => True.intro | skip
  case out r =>
    rcases r with ⟨_|k,i,j⟩
    · exact field _ _ [true,true,false]
    · exact field _ _ [true,true,true,true,false]
  case elim r l =>
    rcases r with ⟨_|k,i,j⟩
    · exact fun h => ⟨field _ _ [true,true,true,false,false] h,
        field _ _ [true,true,true,false,true,false] h⟩
    · exact fun h => ⟨field _ _ [true,true,true,true,false,true,false] h,
        field _ _ [true,true,true,true,false,true,true,false] h⟩

end

section
/-! Propagate named dependencies of actual inference steps. -/
def bothSides (P : Head → Prop) : Cell → Prop
  | .term _ x y _ => verify P x.erase ∧ verify P y.erase
  | _ => True
def every (P : Head → Prop) (l : List Head) := ∀ x ∈ l, P x

theorem everyAdd (P : Head → Prop) (a b : List Head) :
    every P (a ++ b) ↔ every P a ∧ every P b := by
  constructor
  · exact fun u => ⟨fun _ h => u _ (List.mem_append_left _ h),
      fun _ h => u _ (List.mem_append_right _ h)⟩
  · intro u x e
    rcases List.mem_append.mp e with r|r
    · exact u.1 _ r
    · exact u.2 _ r

theorem everyOne (P : Head → Prop) (x : Head) : every P [x] ↔ P x := by
  simp [every]
theorem everyNone (P : Head → Prop) : every P [] := by simp [every]

variable {d : Display} {g : Cell}

set_option maxHeartbeats 1200000 in
theorem dependencies (m : Matches d) (P : Head → Prop) (p : GeneralIIR.Tree d g) :
    every P (heads p) → every (requires P) (heads p) ∧ bothSides P g := by
  induction p <;>
    simp_all only [heads,everyAdd,everyOne,everyNone,bothSides,Cell.ok,Cell.map,
      Cell.has,Cell.ty,applyLast,pull,GeneralIIR.Term.erase,verify,m.declaration,m.result,
      and_true,and_self] <;>
    try grind only
  case constant s _ _ _ _ =>
    have h := sits P s
    grind only
  case constSub s _ _ _ _ _ _ =>
    have h := sits P s
    grind only
  case compute r _ _ _ _ _ _ =>
    have h := occurrence P r
    grind only

theorem actual (m : Matches d) (p : GeneralIIR.Tree d g) :
    ∀ a ∈ heads p, requires (fun x => x ∈ heads p) a :=
  (dependencies m _ p (fun _ h => h)).1

theorem actualStrict (p : GeneralIIR.Tree Builder.finished.display g) :
    ∀ a ∈ heads p, requires (fun x => x ∈ heads p) a := actual Builder.faithful p

end

end GeneralIIR.Tight

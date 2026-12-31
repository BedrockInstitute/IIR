module

public import IIR.UniverseModels.Worlds
import all IIR.Upper.Closure
import all IIR.Upper.Coherence
import all IIR.Upper.Elimination
import all IIR.Upper.Eliminators
import all IIR.Upper.Extension
import all IIR.Upper.Folds
import all IIR.Upper.Inputs
import all IIR.Upper.Methods
import all IIR.Upper.OutputEquations
import all IIR.Upper.Outputs
import all IIR.Upper.Payload
import all IIR.Upper.Predecessors
import all IIR.Upper.Relations
import all IIR.Upper.Signatures

@[expose] public section

set_option autoImplicit false

section
/-! Ordinary closure on the external union. Every old code keeps its complete
binary relation. The union need not be an element of the model. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch
noncomputable section

variable {D : Type} {M : Model D} {w : D} {f : Frame M w} {n : Nat}
variable {p : Rules (Digits M w)} {d : Nat → D}
variable {a b x y : Digits M w} {P : Terms M w}
namespace Shelf
variable (s : Shelf f p n)

theorem localInduct (i : Nat) (v : Basic (actual f) P)
    (h : StepOn (machine f) p P (s.table i)) :
    validOn (machine f) P (s.table i) := by
  refine Run.derive (visibleAux f v) s.rule (s.limits i).ordinal ?_ h
  rw [s.seed]
  exact fun z q => s.series.induct v (StepOn.restrict h (s.seedAt i).1) _ ((auxRaise ..).mp q)

theorem induct (v : Basic (actual f) P)
    (h : StepOn (machine f) p P s.result) :
    validOn (machine f) P s.result := by
  rintro z ⟨i,t⟩
  exact s.localInduct i v (StepOn.restrict h (s.child i)) z t

theorem clean : Clean (machine f) s.result := by
  rintro a x y ⟨i,l⟩
  exact ⟨i,(s.checked i).clean (a := a) (x := x) (y := y) l⟩

theorem sound : Sound (machine f) s.result := by
  rintro a ⟨i,l⟩
  have h : Has (machine f) (s.table i) a := l
  rw [← ((s.child i).stable h).2]
  exact (s.checked i).sound h

theorem witness : Witness (machine f) s.result p := by
  rintro a b ⟨i,l⟩
  have h : Has (machine f) (s.table i) a := l
  obtain ⟨r,t,g,j⟩ := (s.checked i).origin _ b h
  exact ⟨_,Stable.chain t (s.child i).stable,g,((s.child i).stable h).2.symm.trans j⟩

theorem belowAll (j : Nat) : Has (machine f) s.result (tower (machine f) j) ↔ j < n+1 := by
  constructor
  · rintro ⟨i,l⟩
    exact ((s.checked i).below _).mp l
  exact fun h => ⟨0,((s.checked 0).below _).mpr h⟩

theorem closed (u : Saturated M) : Table.Closed (machine f) s.result where
  unit := ⟨0,(s.checked 0).closed.unit⟩
  bit := ⟨0,(s.checked 0).closed.bit⟩
  product e := by
    obtain ⟨j,t⟩ := s.growth.ready u e
    exact ⟨j,(s.checked j).closed.product t⟩
  sum e := by
    obtain ⟨j,t⟩ := s.growth.ready u e
    exact ⟨j,(s.checked j).closed.sum t⟩
  path {a x y} e l r := by
    obtain ⟨i,h⟩ := e
    have t : Has (machine f) (s.table i) a := h
    rw [← ((s.child i).stable t).2] at l r
    exact ⟨i,(s.checked i).closed.path t l r⟩

theorem checks (u : Saturated M) : Table.Checks (machine f) p (n+1) s.result :=
  ⟨s.clean,s.sound,s.witness,s.closed u,s.belowAll⟩

theorem startBased (u : Saturated M) {c : Params (Digits M w)}
    (e : Based (machine f) s.result c) :
    ∃ j k, M.mem j k ∧ Limit s.r j ∧ Limit s.r k ∧
      Based (machine f) (s.r.state j) c ∧ Extends (machine f) (s.r.state k) s.result := by
  obtain ⟨i,v⟩ := s.growth.based u e
  exact ⟨_,_,s.later i,s.limits i,s.limits (i+1),v,s.child _⟩

end Shelf

end
end GeneralIIR.Joint

end

section
/-! The regularity field of ReduceTrack is not used by these proofs.
Here every last cut need only be a Limit. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Epoch IIR.Table
noncomputable section
variable {D : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}
variable {f : Frame M w} {p : Rules (Digits M w)} {T S P : Predicate (Digits M w)}
variable {x y z k : Digits M w}

inductive Prime (m : Machine (Digits M w)) (p : Rules (Digits M w)) :
    Nat → Predicate (Digits M w) → Prop
  | first {r : Run M w m} {a : D}
      (g : r.rules = Table.base m p) (l : Limit r a) (e : r.seed = Table.Empty) :
      Prime m p 0 (r.state a)
  | next {r : Run M w m} {a n T} (prev : Prime m p n T)
      (g : r.rules = Table.base m p) (l : Limit r a) (e : r.seed = raise m T n) :
      Prime m p (n+1) (r.state a)

theorem Prime.checks (v : Prime m p n T) : Checks m p n T := by
  induction v with
  | @first r a g l e =>
    refine ⟨r.cleanAt l.ordinal,r.soundAt l.ordinal,r.witness g ?_ l.ordinal,l.ordinary g,?_⟩
    · rw [e]; exact fun _ _ h => False.elim h
    intro j
    rw [r.tower_iff g l.ordinal,e]
    exact ⟨fun h => False.elim h,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | @next r a n S t g l e ih =>
    refine ⟨r.cleanAt l.ordinal,r.soundAt l.ordinal,r.witness g ?_ l.ordinal,l.ordinary g,?_⟩
    · rw [e]; exact ih.origin.raise ih.fresh
    intro j
    rw [r.tower_iff g l.ordinal,e,hasRaise,ih.below,towerEq]
    omega

theorem extendsPrime (e : r.seed = raise m T n) (l : Limit r a) (v : Checks m p n T) :
    Stable m T (r.state a) ∧ Q m (r.state a) (tower m n) = TypeEq m T := by
  have h : Stable m (raise m T n) (r.state a) := by rw [← e]; exact r.before l.ordinal
  exact ⟨Stable.chain (raiseStable v.fresh) h,
    (h ((hasRaise ..).mpr (Or.inr rfl))).2.symm.trans (raised v.clean v.fresh)⟩

theorem Prime.lower (s : Prime m p n T) (i : Nat) (h : i < n) :
    ∃ R, Prime m p i R ∧ Extends m R T ∧ Q m T (tower m i) = TypeEq m R := by
  induction s with
  | first => omega
  | @next r a n S t g l e ih =>
    obtain ⟨k,z⟩ := extendsPrime e l t.checks
    have v : Extends m S (r.state a) := by
      refine ⟨k,?_⟩
      intro u b
      apply Or.inl
      rw [e]
      exact Or.inl b
    by_cases x : i = n
    · subst i; exact ⟨_,t,v,z⟩
    have y : i < n := by omega
    obtain ⟨R,w,b,o⟩ := ih y
    exact ⟨_,w,b.chain v,(k ((t.checks.below i).mpr y)).2.symm.trans o⟩

theorem Prime.subtype (s : Prime m p n T) {i j : Nat} (l : i ≤ j) (h : j < n) :
    ∀ {x y}, Q m T (tower m i) x y → Q m T (tower m j) x y := by
  rcases Nat.eq_or_lt_of_le l with rfl|d
  · exact fun e => e
  obtain ⟨S,v,p,q⟩ := s.lower j h
  obtain ⟨R,_,a,b⟩ := v.lower i d
  rw [q,← (p.stable ((v.checks.below i).mpr d)).2,b]
  exact fun e => Stable.eq a.stable e

theorem Prime.basic (s : Prime (machine f) p n T) :
    Basic (actual f) T := by
  induction s with
  | first _ l e =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact Basic.empty _
  | next _ _ l e h =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact h.raise _

theorem Prime.derive (s : Prime m p n T) (v : Epoch.Checks M w (validOn m P))
    (h : StepOn m p P T) : validOn m P T := by
  induction s with
  | first g l e =>
    refine Run.derive v g l.ordinal ?_ h
    rw [e]
    exact fun _ o => False.elim o
  | @next r a n S t g l e ih =>
    refine Run.derive v g l.ordinal ?_ h
    have b : Extends m S (r.state a) := by
      refine ⟨(extendsPrime e l t.checks).1,?_⟩
      intro z x
      apply Or.inl
      rw [e]
      exact Or.inl x
    rw [e]
    exact fun z q => ih (StepOn.restrict h b) _ ((auxRaise ..).mp q)

theorem Prime.induct (s : Prime (machine f) p n T) (v : Basic (actual f) P)
    (h : StepOn (machine f) p P T) : validOn (machine f) P T :=
  s.derive (visibleAux f v) h

theorem Prime.last (h : Prime (machine f) p n T) :
    ∃ (r : Run M w (machine f)) (a : D), r.rules = Table.base (machine f) p ∧
      Basic (actual f) r.seed ∧ Limit r a ∧ T = r.state a := by
  cases h with
  | first g l e => exact ⟨_,_,g,by rw [e]; exact Basic.empty _,l,rfl⟩
  | next s g l e => exact ⟨_,_,g,by rw [e]; exact s.basic.raise _,l,rfl⟩

theorem Prime.retained (s : Prime (machine f) p n T) (e : Additional (machine f) k)
    (h : Has (machine f) T k) :
    ∃ S, Basic (actual f) S ∧ Extends (machine f) S T ∧ p.valid S k ∧
      Q (machine f) T k = p.relation S k := by
  have l (r : Run M w (machine f)) (a : D) (g : r.rules = Table.base (machine f) p)
      (u : Basic (actual f) r.seed) (o : Origin.Ordinal M a)
      (b : ∃ i, M.mem i a ∧ r.award i k) :
      ∃ S, Basic (actual f) S ∧ Extends (machine f) S (r.state a) ∧ p.valid S k ∧
        Q (machine f) (r.state a) k = p.relation S k := by
    obtain ⟨i,x,v⟩ := b
    have d := v.2.1
    have c := r.decode o x v
    rw [g,moreYes _ _ _ e] at d
    rw [g,moreRel _ _ _ e] at c
    exact ⟨_,Run.basic u (o.lower x),r.extendsAt o x,d,c⟩
  induction s with
  | @first r a g o y =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y] at b; exact False.elim b
    exact l r a g (by rw [y]; exact Basic.empty _) o.ordinal b
  | @next r a n B v g o y ih =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y,hasRaise] at b
      rcases b with b|rfl
      · obtain ⟨U,u,z,d,t⟩ := ih b
        have j : Extends (machine f) B (r.state a) := by
          refine ⟨(extendsPrime y o v.checks).1,?_⟩
          intro z h
          apply Or.inl
          rw [y]
          exact Or.inl h
        exact ⟨_,u,z.chain j,d,(j.stable b).2.symm.trans t⟩
      simp [Additional,tower,markEq] at e
    exact l r a g (by rw [y]; exact v.basic.raise _) o.ordinal b

theorem Prime.usable (s : Prime m p n T) (i : Nat) (b : i < n) :
    Usable m T (tower m i) := by
  obtain ⟨R,h,q,e⟩ := s.lower i b
  refine ⟨(s.checks.below _).mpr b,?_⟩
  rw [e]
  exact fun _ _ h => Stable.eq q.stable h

theorem Prime.old (u : Track m p n T) : Prime m p n T := by
  induction u with
  | first g l e => exact .first g l.toLimit e
  | next _ g l e ih => exact .next ih g l.toLimit e

theorem Shelf.prime (s : Shelf f p n) (i : Nat) :
    Prime (machine f) p (n+1) (s.table i) :=
  .next (.old s.series) s.rule (s.limits i) s.seed

theorem relay {r : Run M w m} {a : D} (h : Limit r a) : Limit r a := h
end
end GeneralIIR.Joint

end

section
/-! Exact recheck of the portions of IIR.StageReplay whose proofs
use only the admissible cut, with no partial regularity/issue rule. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint.Adapt
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic

theorem basic {D : Type} {M : Model D} {w : D} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    Prime (machine f) p n T → Basic (actual f) T :=
  @GeneralIIR.Joint.Prime.basic D M w n f p T

theorem checks {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Prime m p n T → Checks m p n T :=
  @GeneralIIR.Joint.Prime.checks D M w n m p T

theorem induct {D : Type} {M : Model D} {w : D} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    ∀ {P : Predicate (Digits M w)}, Prime (machine f) p n T → Basic (actual f) P →
      StepOn (machine f) p P T → validOn (machine f) P T :=
  @GeneralIIR.Joint.Prime.induct D M w n f p T

theorem last {D : Type} {M : Model D} {w : D} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    Prime (machine f) p n T → ∃ (r : Run M w (machine f)) (a : D),
      r.rules = Table.base (machine f) p ∧ Basic (actual f) r.seed ∧ Limit r a ∧ T = r.state a :=
  @GeneralIIR.Joint.Prime.last D M w n f p T

theorem lower {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Prime m p n T → ∀ i, i < n →
      ∃ R, Prime m p i R ∧ Extends m R T ∧ Q m T (tower m i) = TypeEq m R :=
  @GeneralIIR.Joint.Prime.lower D M w n m p T

theorem retained {D : Type} {M : Model D} {w : D} {k : Digits M w} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    Prime (machine f) p n T → Additional (machine f) k → Has (machine f) T k →
      ∃ S, Basic (actual f) S ∧ Extends (machine f) S T ∧ p.valid S k ∧
        Q (machine f) T k = p.relation S k :=
  @GeneralIIR.Joint.Prime.retained D M w n f p T k

theorem subtype {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Prime m p n T → ∀ {i j : Nat}, i ≤ j → j < n → ∀ {x y},
      Q m T (tower m i) x y → Q m T (tower m j) x y :=
  @GeneralIIR.Joint.Prime.subtype D M w n m p T

theorem usable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Prime m p n T → ∀ i, i < n → Usable m T (tower m i) :=
  @GeneralIIR.Joint.Prime.usable D M w n m p T

end GeneralIIR.Joint.Adapt

recheck_declarations [
  IIR.Table.Mahlo => IIR.Table.Limit,
  IIR.Table.Mahlo.toLimit => GeneralIIR.Joint.relay,
  IIR.Table.Series => GeneralIIR.Joint.Prime,
  IIR.Table.Series.basic => GeneralIIR.Joint.Adapt.basic,
  IIR.Table.Series.checks => GeneralIIR.Joint.Adapt.checks,
  IIR.Table.Series.induct => GeneralIIR.Joint.Adapt.induct,
  IIR.Table.Series.last => GeneralIIR.Joint.Adapt.last,
  IIR.Table.Series.lower => GeneralIIR.Joint.Adapt.lower,
  IIR.Table.Series.retained => GeneralIIR.Joint.Adapt.retained,
  IIR.Table.Series.subtype => GeneralIIR.Joint.Adapt.subtype,
  IIR.Table.Series.usable => GeneralIIR.Joint.Adapt.usable
] [
  IIR.Table.closedCarrier => GeneralIIR.Joint.Core.closedCarrier,
  IIR.Table.completeSig => GeneralIIR.Joint.Core.completeSig,
  IIR.Table.deriveSig => GeneralIIR.Joint.Core.deriveSig,
  IIR.Table.jointly => GeneralIIR.Joint.Core.jointly,
  IIR.Table.unroll => GeneralIIR.Joint.Core.unroll,
  IIR.Table.extensionDescribes => GeneralIIR.Joint.Core.extensionDescribes,
  IIR.Table.foldSig => GeneralIIR.Joint.Core.foldSig,
  IIR.Table.hypEquivalent => GeneralIIR.Joint.Core.hypEquivalent,
  IIR.Table.inspectCarrier => GeneralIIR.Joint.Core.inspectCarrier,
  IIR.Table.reads => GeneralIIR.Joint.Core.reads,
  IIR.Table.saveNode => GeneralIIR.Joint.Core.saveNode,
  IIR.Table.signatureMin => GeneralIIR.Joint.Core.signatureMin,
  IIR.Table.signaturePer => GeneralIIR.Joint.Core.signaturePer,
  IIR.Table.authorized => GeneralIIR.Joint.Core.authorized,
  IIR.Table.decodeNode => GeneralIIR.Joint.Core.decodeNode,
  IIR.Table.earlierSig => GeneralIIR.Joint.Core.earlierSig,
  IIR.Table.payIff => GeneralIIR.Joint.Core.payIff,
  IIR.Table.readCarrier => GeneralIIR.Joint.Core.readCarrier,
  IIR.Table.sameSig => GeneralIIR.Joint.Core.sameSig,
  IIR.Table.shifted => GeneralIIR.Joint.Core.shifted,
  IIR.Table.typedTail => GeneralIIR.Joint.Core.typedTail,
  IIR.Table.arrangement => GeneralIIR.Joint.Core.arrangement,
  IIR.Table.fill => GeneralIIR.Joint.Core.fill,
  IIR.Table.nodeEq => GeneralIIR.Joint.Core.nodeEq,
  IIR.Table.payEq => GeneralIIR.Joint.Core.payEq,
  IIR.Table.readSig => GeneralIIR.Joint.Core.readSig,
  IIR.Table.carrierEq => GeneralIIR.Joint.Core.carrierEq,
  IIR.Table.samePay => GeneralIIR.Joint.Core.samePay,
  IIR.Table.agreesPay => GeneralIIR.Joint.Core.agreesPay,
  IIR.Table.elimination => GeneralIIR.Joint.Core.elimination,
  IIR.Table.unpack => GeneralIIR.Joint.Core.unpack,
  IIR.Table.computation => GeneralIIR.Joint.Core.computation,
  IIR.Table.hypDescribes => GeneralIIR.Joint.Core.hypDescribes,
  IIR.Table.inputDescribes => GeneralIIR.Joint.Core.inputDescribes,
  IIR.Table.outputAgreement => GeneralIIR.Joint.Core.outputAgreement,
  IIR.Table.sections => GeneralIIR.Joint.Core.sections,
  IIR.Table.inputForm => GeneralIIR.Joint.Core.inputForm
]

end

section
/-! One additional containing admissible cut.  No uniform sequence is
assumed to belong to the underlying structure. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch
noncomputable section
variable {D : Type} {M : Model D} {w : D} {f : Frame M w} {n : Nat}
variable {p : Rules (Digits M w)} {d : Nat → D}

structure Back (f : Frame M w) (p : Rules (Digits M w)) (n : Nat) extends Shelf f p n where
  cap : D
  late : ∀ k, M.mem (key k) cap
  lim : Limit r cap
  sat : Saturated M

namespace Back
variable (g : Back f p n)
def room := g.r.state g.cap

theorem high : Prime (machine f) p (n+1) g.room :=
  .next (.old g.series) g.rule g.lim g.seed

theorem embeds : Extends (machine f) g.result g.room := by
  have e (k : Nat) : Extends (machine f) (g.table k) g.room :=
    g.r.extendsAt g.lim.ordinal (g.late k)
  constructor
  · intro a b
    obtain ⟨k,l⟩ := b
    have t : Has (machine f) (g.table k) a := l
    exact ⟨((e k).stable t).1,((g.child k).stable t).2.symm.trans ((e k).stable t).2⟩
  · rintro a ⟨k,b⟩
    exact (e k).2 b
end Back

end
end GeneralIIR.Joint

end

section
/-! No regularity of the containing table is needed for admissible calls.
The visible universe is external. It pays for a signature exactly when the
base is present, and for carriers authorized in the containing table. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch
noncomputable section
variable {D : Type} {M : Model D} {w : D} {f : Frame M w} {n : Nat}
variable {p : Rules (Digits M w)} {d : Nat → D}

namespace Back
variable {key key' : Key (Digits M w)} {c c' : Params (Digits M w)}
variable {x y z : Digits M w}
variable (g : Back f (rules (machine f)) n)

theorem issueSig (h : Based (machine f) g.result c) :
    Has (machine f) g.result (c.code (machine f)) := by
  obtain ⟨k,b⟩ := g.growth.based g.sat h
  have law : SupportsSig (machine f) (rules (machine f)) := supports _ _
  have v := Core.completeSig (g.prime k) law b
  refine ⟨k+1,g.r.accept (g.limits _).ordinal (g.later k) ?_⟩
  rw [g.rule,Grants,moreYes _ _ _ (Params.additional ..),moreRel _ _ _ (Params.additional ..),
    law.valid,law.relation]
  exact ⟨v,Core.signaturePer (g.prime k) law v⟩

theorem readSig (h : Based (machine f) g.result c) :
    Q (machine f) g.result (c.code (machine f)) = Sig (machine f) g.room c := by
  have a := g.embeds.stable (g.issueSig h)
  exact a.2.trans (Core.readSig g.high (supports _ _) a.1).2

theorem formSig (h : Based (machine f) g.result c)
    (j : Based (machine f) g.result c') (z : Align (machine f) g.room g.room c c') :
    TypeEq (machine f) g.result (c.code (machine f)) (c'.code (machine f)) := by
  have v := Core.sameSig g.high (supports _ _) (Stable.based g.embeds.stable h)
    (Stable.based g.embeds.stable j) z
  exact ⟨g.issueSig h,g.issueSig j,(g.readSig h).trans (v.trans (g.readSig j).symm)⟩

theorem compact (a : Usable (machine f) g.result c.small)
    (b : Has (machine f) g.result key.index) :
    ∃ k, Fits (machine f) g.room (g.table k) c key := by
  obtain ⟨j,e⟩ := g.growth.usable g.sat a
  obtain ⟨k,b⟩ := b
  let h := max j k
  have l : Usable (machine f) (g.table h) c.small :=
    Stable.usable (g.growth.stable (Nat.le_max_left j k)) e
  have t : Stable (machine f) (g.table h) g.room := Stable.chain (g.child h).stable g.embeds.stable
  refine ⟨h,g.growth.expand (Nat.le_max_right j k) b,fun x y p => ?_⟩
  exact (l.2 _ _ (by rw [(t l.1).2]; exact p)).1

theorem writeKey (ctx : Authorized (machine f) g.room c key)
    (a : Usable (machine f) g.result c.small)
    (b : Has (machine f) g.result key.index) (z : Digits M w) :
    Has (machine f) g.result (key.type (machine f) z) := by
  obtain ⟨k,e⟩ := g.compact a b
  have h := Core.fill g.high ctx ((g.child k).chain g.embeds) e
  have v := (g.limits k).full g.rule key
  have d : Additional (machine f) (key.type (machine f) z) := Or.inr ⟨_,rfl⟩
  refine ⟨k+1,g.r.accept (g.limits _).ordinal (g.later k) ?_⟩
  rw [g.rule,Grants,moreYes _ _ _ d,moreRel _ _ _ d,keyValid,keyRelation]
  exact ⟨⟨h,v⟩,v.per z⟩
end Back

end
end GeneralIIR.Joint

end

section
/-! The semantic universe at n+1 need not be a table inside the model.
The data and signature bounds below are both inclusive of this last level. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch
noncomputable section
variable {D : Type} {M : Model D} {w : D} {f : Frame M w} {n : Nat}
variable {p : Rules (Digits M w)} {d : Nat → D}

namespace Back
variable {key key' : Key (Digits M w)} {c c' : Params (Digits M w)}
variable {x y z z' a b : Digits M w} {i j : Nat} {S : Terms M w}
variable (g : Back f (rules (machine f)) n)

def sky (i : Nat) : Relation (Digits M w) :=
  if i = n+1 then TypeEq (machine f) g.result else Q (machine f) g.room (tower (machine f) i)

structure Deck (j : Nat) (S : Terms M w) : Prop where
  view : g.sky j = TypeEq (machine f) S
  checks : Table.Checks (machine f) (rules (machine f)) j S
  extend : Extends (machine f) S g.room
  issue : ∀ {c}, Based (machine f) S c → Has (machine f) S (c.code (machine f))
  carrier : j = n+1 → ∀ {i} {c} {key} (_ : i < n+1) (_ : c.small = tower (machine f) i),
    Authorized (machine f) g.room c key → Fits (machine f) g.room S c key →
      ∀ z, Has (machine f) S (key.type (machine f) z)

theorem fullView (h : i < n+1) :
    g.sky i = Q (machine f) g.room (tower (machine f) i) :=
  ite_eq_right (Nat.ne_of_lt h)

theorem topView : g.sky (n+1) = TypeEq (machine f) g.result :=
  ite_eq_left rfl

theorem get (h : j < n+2) : ∃ S, g.Deck j S := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|u
  · refine ⟨_,g.topView,g.checks g.sat,g.embeds,fun h => g.issueSig h,?_⟩
    intro _ i c key e v ctx b z
    have t : Usable (machine f) g.result c.small := by
      rw [v]
      have a := (g.belowAll i).mpr e
      refine ⟨a,fun x y p => ?_⟩
      have j := b.2 _ _ (by rw [v,← (g.embeds.stable a).2];exact p)
      have k := b.2 _ _ (by rw [v,← (g.embeds.stable a).2];exact (g.sound a).rev p)
      have t := (g.high.usable _ e).2 _ _ (by rw [← (g.embeds.stable a).2]; exact p)
      exact ⟨j,k,(g.embeds.stable j).2.trans (t.2.2.trans (g.embeds.stable k).2.symm)⟩
    exact g.writeKey ctx t b.1 z
  have p : ∃ S, Track (machine f) (rules (machine f)) j S ∧ Extends (machine f) S g.room ∧
      g.sky j = TypeEq (machine f) S := by
    rw [g.fullView u]
    have v := g.previous.1.chain g.embeds
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|w
    · have t := (g.belowAll _).mpr u
      exact ⟨_,g.series,v,(g.embeds.stable t).2.symm.trans g.previous.2⟩
    obtain ⟨S,x,y,z⟩ := g.series.lower j w
    exact ⟨S,x,y.chain v,(v.stable ((g.series.checks.below _).mpr w)).2.symm.trans z⟩
  obtain ⟨S,x,v,t⟩ := p
  exact ⟨S,t,x.checks,v,fun h => Stage.Table.issueSig x (supports _ _) h,
    fun e => (Nat.ne_of_lt u e).elim⟩

theorem ascend (l : i ≤ j) (h : j < n+2) (q : g.sky i a b) :
    g.sky j a b := by
  rcases Nat.eq_or_lt_of_le l with rfl|z
  · exact q
  rw [g.fullView (by omega)] at q
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|k
  · rw [g.topView]
    have p := g.high.subtype (j := n) (by omega) (Nat.lt_succ_self _) q
    rw [← (g.embeds.stable ((g.belowAll _).mpr (Nat.lt_succ_self n))).2,g.previous.2] at p
    exact Stable.eq g.previous.1.stable p
  rw [g.fullView k]
  exact g.high.subtype (Nat.le_of_lt z) k q

theorem understood (h : i < n+2) (q : g.sky i a b) :
    TypeEq (machine f) g.room a b := by
  obtain ⟨S,x⟩ := g.get h
  rw [x.view] at q
  exact Stable.eq x.extend.stable q

end Back
end
end GeneralIIR.Joint

end

section
/-! The type of all signatures and the carrier type at the exact assigned
levels.  Related parameters are allowed to have different codes. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch
noncomputable section
variable {D : Type} {M : Model D} {w : D} {f : Frame M w} {n : Nat}
variable {p : Rules (Digits M w)} {d : Nat → D}

namespace Back
variable {key key' : Key (Digits M w)} {c c' : Params (Digits M w)}
variable {x y z z' a b : Digits M w} {i j : Nat} {S : Terms M w}
variable (g : Back f (rules (machine f)) n)

theorem towerOf (v : g.Deck j S) (h : i < j) (l : j < n+2) :
    Q (machine f) S (tower (machine f) i) = g.sky i :=
  ((v.extend.stable ((v.checks.below i).mpr h)).2).trans (g.fullView (by omega)).symm

theorem used (v : g.Deck j S) (h : i < j) (l : j < n+2) :
    Usable (machine f) S (tower (machine f) i) := by
  refine ⟨(v.checks.below i).mpr h,?_⟩
  rw [g.towerOf v h l]
  intro x y p
  have k := g.ascend (Nat.le_of_lt h) l p
  rw [v.view] at k
  exact k

theorem toRoom (v : g.Deck j S) (e : Has (machine f) S x)
    (h : Has (machine f) S y) (q : TypeEq (machine f) g.room x y) :
    g.sky j x y := by
  rw [v.view]
  exact ⟨e,h,(v.extend.stable e).2.trans (q.2.2.trans (v.extend.stable h).2.symm)⟩

theorem signature (b : i < j) (l : j < n+2) {I J O P : Digits M w}
    (h : g.sky j I J)
    (a : ∀ x y, Q (machine f) g.room I x y →
      LiftRel (g.sky j) ((machine f).ap O x) ((machine f).ap P y)) :
    g.sky j (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  obtain ⟨S,v⟩ := g.get l
  rw [v.view] at h a
  rw [← (v.extend.stable h.1).2] at a
  have s := v.checks.sound h.1
  have u := g.used v b l
  have d : Over (machine f) S I O P := a
  let c : Params (Digits M w) := ⟨tower (machine f) i,I,O⟩
  let c' : Params (Digits M w) := ⟨tower (machine f) i,J,P⟩
  have a₁ : Based (machine f) S c := ⟨u,d.left ⟨h.1,s⟩⟩
  have a₂ : Based (machine f) S c' := ⟨u,d.right ⟨h,s⟩⟩
  have ca := v.issue a₁
  have cb := v.issue a₂
  have h' := Stable.eq v.extend.stable h
  have e : Align (machine f) g.room g.room c c' :=
    matchOutput ⟨h',g.high.checks.sound h'.1⟩ (Stable.over v.extend.stable h.1 d)
  have law : SupportsSig (machine f) (rules (machine f)) := supports _ _
  have α := (Core.readSig g.high law (v.extend.stable ca).1).2
  have β := (Core.readSig g.high law (v.extend.stable cb).1).2
  have γ := Core.sameSig g.high law (Stable.based v.extend.stable a₁)
    (Stable.based v.extend.stable a₂) e
  exact g.toRoom v ca cb ⟨(v.extend.stable ca).1,(v.extend.stable cb).1,
      α.trans (γ.trans β.symm)⟩

theorem carrier (top : j = n+1) (b : i ≤ j) (small : i < n+1) (l : j < n+2)
    (c₀ : c.small = tower (machine f) i)
    (al : Allied (machine f) g.room c key key')
    (h : g.sky j key.index key'.index) (t : Q (machine f) g.room c.index z z') :
    g.sky j (key.type (machine f) z) (key'.type (machine f) z') := by
  obtain ⟨S,v⟩ := g.get l
  rw [v.view] at h
  have p (x y) (r : Q (machine f) g.room c.small x y) : Has (machine f) S x := by
    rw [c₀,← g.fullView small] at r
    have w := g.ascend b l r
    rw [v.view] at w
    exact w.1
  have a := v.carrier top small c₀ al.first ⟨h.1,p⟩ z
  have a' := v.carrier top small c₀ al.reverse.first ⟨h.2.1,p⟩ z'
  exact g.toRoom v a a' (Core.carrierEq g.high al t (v.extend.stable a).1
    (v.extend.stable a').1)

end Back
end
end GeneralIIR.Joint

end

/-! A maximal external extension under an arbitrary operation which adds
only new type codes.  Old decoded relations stay literally equal. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint.Expansion
open IIR IIR.Table
noncomputable section
variable {A : Type} {m : Machine A} {T U V W : Predicate A}

def blend (f : Predicate A → Prop) : Predicate A := fun z => ∃ S, f S ∧ S z

theorem seed (m : Machine A) (T : Predicate A) : Extends m T T :=
  ⟨fun h => ⟨h,rfl⟩,fun h => h⟩

theorem anti (h : Extends m U V) (k : Extends m V U) : U = V :=
  funext fun _ => propext ⟨fun a => h.grows a,fun b => k.grows b⟩

theorem contained {f : Predicate A → Prop} (h : f U)
    (c : ∀ V, f V → Extends m U V ∨ Extends m V U) :
    Extends m U (blend f) := by
  refine ⟨?_,fun z => ⟨U,h,z⟩⟩
  intro a e
  refine ⟨⟨U,h,e⟩,?_⟩
  funext x y
  refine propext ⟨fun z => ⟨U,h,z⟩,?_⟩
  rintro ⟨V,v,z⟩
  rcases c V v with r|r
  · rw [(r.stable e).2]
    exact z
  exact r.grows z

theorem bounded {f : Predicate A → Prop} (i : ∃ U, f U)
    (h : ∀ U, f U → Extends m U V) :
    Extends m (blend f) V := by
  obtain ⟨_,_⟩ := i
  refine ⟨?_,?_⟩
  · rintro a ⟨T,t,e⟩
    have v : Has m T a := e
    refine ⟨(h T t).grows e,?_⟩
    funext x y
    refine propext ⟨?_,fun z => ⟨T,t,?_⟩⟩
    · rintro ⟨S,s,z⟩
      exact (h S s).grows z
    · rw [← ((h T t).stable v).2] at z
      exact z
  rintro a ⟨S,s,z⟩
  exact (h S s).grows z

inductive Chain (m : Machine A) (T : Predicate A) (s : Predicate A → Predicate A) : Predicate A → Prop
  | first : Chain m T s T
  | next {U : Predicate A} : Chain m T s U → Chain m T s (s U)
  | limit (f : Predicate A → Prop) : (∃ U, f U) → (∀ U, f U → Chain m T s U) →
      (∀ U, f U → Extends m U (blend f)) → Chain m T s (blend f)

def Past (m : Machine A) (T : Predicate A) (s : Predicate A → Predicate A) (U : Predicate A) :=
  ∀ V, Chain m T s V → Extends m V U → (Extends m U V → False) → Extends m (s V) U

variable {s : Predicate A → Predicate A}
variable (inc : ∀ U, Extends m U (s U))
include inc

theorem base (p : Chain m T s U) : Extends m T U := by
  induction p with
  | first => exact seed _ _
  | next _ ih => exact ih.chain (inc _)
  | limit _ yes _ e ih =>
    obtain ⟨W,w⟩ := yes
    exact (ih W w).chain (e W w)

theorem compare (p : Chain m T s U) (h : Past m T s U) (v : Chain m T s V) :
    Extends m V U ∨ Extends m (s U) V := by
  induction v with
  | first => exact .inl (base inc p)
  | @next W q ih =>
    rcases ih with l|r
    · by_cases u : Extends m U W
      · rw [anti l u]; exact .inr (seed _ _)
      exact .inl (h _ q l u)
    exact .inr (r.chain (inc _))
  | limit f yes _ e ih =>
    by_cases b : ∀ W, f W → Extends m W U
    · exact .inl (bounded yes b)
    obtain ⟨W,no⟩ := Classical.not_forall.mp b
    obtain ⟨w,q⟩ := Classical.not_imp.mp no
    exact .inr (((ih W w).resolve_left q).chain (e W w))

theorem prior (p : Chain m T s U) : Past m T s U := by
  induction p with
  | first =>
    intro V v _ n
    exact False.elim (n (base inc v))
  | @next W w ih =>
    intro V v _ n
    have r : Extends m V W := (compare inc w ih v).resolve_right n
    by_cases t : Extends m W V
    · rw [anti r t]; exact seed _ _
    exact (ih V v r t).chain (inc W)
  | limit f yes ok e ih =>
    intro V v _ n
    have d : ¬ ∀ W, f W → Extends m W V := fun all => n (bounded yes all)
    obtain ⟨W,no⟩ := Classical.not_forall.mp d
    obtain ⟨w,q⟩ := Classical.not_imp.mp no
    have r := (compare inc (ok W w) (ih W w) v).resolve_right
      (fun t => q ((inc W).chain t))
    exact (ih W w V v r q).chain (e W w)

theorem maximal (T : Predicate A) : ∃ V, Chain m T s V ∧ Extends m T V ∧ s V = V := by
  have h (U) (p : Chain m T s U) : Extends m U (blend (Chain m T s)) := by
    apply contained p
    intro V q
    exact (compare inc p (prior inc p) q).symm.imp_left ((inc U).chain)
  have z : Chain m T s (blend (Chain m T s)) := .limit _ ⟨_,.first⟩ (fun _ e => e) h
  exact ⟨_,z,h _ .first,anti (h _ (.next z)) (inc _)⟩
end
end GeneralIIR.Joint.Expansion

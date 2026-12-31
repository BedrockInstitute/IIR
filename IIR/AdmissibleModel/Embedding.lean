module

public import IIR.AdmissibleModel.Bound
import all IIR.UniverseModels.Signatures
import all IIR.UniverseModels.Substitution
import all IIR.Upper.Computation
import all IIR.Upper.Equality
import all IIR.Upper.FoldEquations
import all IIR.Upper.SignatureCases
import all IIR.Upper.SignatureFormation

@[expose] public section

set_option autoImplicit false

section
/-! Only the parameters containing the new universe are required to
have external induction. This is forced by their absence from every
earlier cut, including for signatures arising in nonstandard contexts. -/
namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {q : PR 2}
namespace Bottom
open GeneralIIR GeneralIIR.LevelSemantics GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open MahloDomains Stratification.Finite IIR.RecursiveMahlo
open IIR.Counting

noncomputable section
variable {f : Frame M w} {T S : Terms M w} {n i j k : Nat}
variable {a x y z : Digits M w} {m : Machine (Digits M w)}

open GeneralIIR.Joint.Expansion
variable {c : Params (Digits M w)}

def signatureOnly {A : Type} (m : Machine A) := inject m (Expansion.stop (payloads m))

theorem unchanged {A : Type} {m : Machine A} {T U : Predicate A}
    (h : Expansion.Chain m T (add m (signatureOnly m)) U)
    {x : A} (z : Notice m U x) : Notice m T x := by
  induction h with
  | first => exact z
  | next _ ih =>
    rcases z with q|q
    · exact ih q
    have r := (auxNew m (Table.base m (signatureOnly m)) _ (a := mark m 1 x)).mp q
    change (signatureOnly m).more _ _ at r
    simp [signatureOnly,inject,Expansion.stop,Params.entry,markEq] at r
  | limit g _ _ _ ih =>
    obtain ⟨S,s,k⟩ := z
    exact ih _ s k

structure Front (s : Basement f) (H : Terms M w) : Prop where
  spine : Spine (machine f) (rules (machine f)) 1 H
  toHere : Extends (machine f) s.result H
  read : Q (machine f) H (tower (machine f) 0) = TypeEq (machine f) s.result
  fixed : add (machine f) (signatureOnly (machine f)) H = H
  same : Notice (machine f) H = Notice (machine f) s.result
  fresh : ∀ c : Params (Digits M w), c.small = tower (machine f) 0 → Generated (machine f) H c

namespace Basement
variable (s : Basement f)

theorem absent (e : c.small = tower (machine f) 0) (i : Nat)
    (u : Based (machine f) (s.table i) c) : False := by
  have v := u.1.1
  rw [e] at v
  exact Nat.lt_irrefl 0 (((s.checked i).below 0).mp v)

theorem startFresh (h : c.small = tower (machine f) 0) :
    Generated (machine f) (openUp (machine f) 0 s.result s.result) c := by
  have law : SupportsSig (machine f) (rules (machine f)) := supports ..
  constructor
  · intro R _ a b t
    have v : Sig (machine f) s.result c a b := by
      rcases t with g|g
      · exact g
      exact (auxRaise ..).mp g
    obtain ⟨i,g⟩ := v
    exact (s.absent h i (Core.unroll (s.prime i) law (u := c) (x := a) (y := b) g).1).elim
  intro z
  rcases (openHas (Expansion.seed _ _)).mp z with v|v
  · obtain ⟨i,g⟩ := v
    exact (s.absent h i (Core.readSig (s.prime i) law (u := c) g).1).elim
  simp [Params.code,schema,Table.tower,markEq] at v

theorem present : ∃ H, Front s H := by
  have b := Expansion.seed (machine f) s.result
  have v : Legal (machine f) (signatureOnly (machine f)) 1
      (openUp (machine f) 0 s.result s.result) := by
    have t := openLegal b s.complete
    exact ⟨t.clean,t.sound,t.origin,t.below⟩
  obtain ⟨H,k,e,z⟩ := maximal (grow (machine f) (signatureOnly (machine f)))
    (openUp (machine f) 0 s.result s.result)
  have j := v.keep k
  have a : Table.Checks (machine f) (rules (machine f)) 1 H :=
    ⟨j.clean,j.sound,j.origin,fixedClosed z j,j.below⟩
  have u := (opens b s.complete).chain e
  have y : Has (machine f) (openUp (machine f) 0 s.result s.result) (tower (machine f) 0) :=
    (openHas b).mpr (.inr rfl)
  have l := (e.stable y).2.symm.trans (opensAt b s.complete)
  refine ⟨H,.next (.first s.complete) a u l,u,l,z,?_,
    fun _ h => (s.startFresh h).stages (supports ..) v k⟩
  funext x
  refine propext ⟨?_,fun r => u.grows r⟩
  intro r
  rcases unchanged k r with h|h
  · exact h
  exact (auxRaise ..).mp h

end Basement

end

end Bottom
end UniverseLevels

end

section
/-! Form the visible spine above the increasing small table. The new
type codes do not change the numerical carrier relations at any key. -/
namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {q : PR 2}

namespace Bottom
open GeneralIIR GeneralIIR.LevelSemantics GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open MahloDomains Stratification.Finite IIR.RecursiveMahlo

open IIR.Counting
noncomputable section
variable {f : Frame M w} {T S : Terms M w} {n i j k : Nat}
variable {a x y z : Digits M w} {m : Machine (Digits M w)}

variable {H : Terms M w} {s : Basement f} {p : Rules (Digits M w)}

structure Window (s : Basement f) (H T : Terms M w) : Prop where
  front : Front s H
  keep : Extends (machine f) H T
  read : Q (machine f) T (tower (machine f) 1) = TypeEq (machine f) H
  entries : Aux (machine f) T = Aux (machine f) H
  spine : Spine (machine f) (rules (machine f)) 2 T

structure Slot (m : Machine (Digits M w)) (p : Rules (Digits M w))
    (n : Nat) (T : Terms M w) : Prop where
  spine : Spine m p n T
  link : ∃ f : Frame M w, m = machine f ∧ n = 2 ∧
    ∃ s : Basement f, ∃ H, Window s H T

theorem Slot.layout (v : Slot (machine f) p n T) :
    n = 2 ∧ ∃ s : Basement f, ∃ H, Window s H T := by
  obtain ⟨_,_,e,g⟩ := v.link
  exact ⟨e,g⟩

theorem Basement.window (s : Basement f) : ∃ H T, Window s H T := by
  obtain ⟨H,h⟩ := s.present
  obtain ⟨T,v,c,t,e⟩ := Expansion.fixedAux (Expansion.seed _ _) h.spine.checks
  exact ⟨H,T,h,v,t,e,.next h.spine c v t⟩

namespace Window
variable (g : Window s H T)
theorem slot (g : Window s H T) : Slot (machine f) (rules (machine f)) 2 T :=
  ⟨g.spine,f,rfl,rfl,s,H,g⟩
theorem across (g : Window s H T) : Extends (machine f) s.result T :=
  g.front.toHere.chain g.keep
theorem small (g : Window s H T) :
    Q (machine f) T (tower (machine f) 0) = TypeEq (machine f) s.result :=
  (g.keep.stable ((g.front.spine.checks.below _).mpr (Nat.zero_lt_one))).2.symm.trans g.front.read

include g in
theorem unchanged : Notice (machine f) T = Notice (machine f) s.result := by
  unfold Notice
  rw [g.entries]
  exact g.front.same

theorem decode (g : Window s H T) {i : Nat} (h : Ordinary.Univ (machine f) T i x y) :
    TypeEq (machine f) H x y := by
  have l := (g.spine.checks.below i).mp (g.spine.checks.clean h)
  unfold Ordinary.Univ at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [g.small] at h
    exact Stable.eq g.front.toHere.stable h
  rw [g.read] at h
  exact h
end Window
end
end UniverseLevels.Bottom

recheck_declarations [
  GeneralIIR.Joint.Gate => UniverseLevels.Bottom.Slot,
  GeneralIIR.Joint.Gate.spine => UniverseLevels.Bottom.Slot.spine
] [
  GeneralIIR.Joint.Gate.checks => UniverseLevels.Bottom.Slot.checks,
  GeneralIIR.Joint.Gate.subtype => UniverseLevels.Bottom.Slot.subtype,
  GeneralIIR.Joint.Gate.usable => UniverseLevels.Bottom.Slot.usable,
  GeneralIIR.Joint.Gate.envelope => UniverseLevels.Bottom.Slot.envelope,
  GeneralIIR.Joint.Gate.outer => UniverseLevels.Bottom.Slot.outer,
  GeneralIIR.Joint.Gate.built => UniverseLevels.Bottom.Slot.built,
  GeneralIIR.Joint.Gate.kept => UniverseLevels.Bottom.Slot.kept,
  GeneralIIR.Joint.Ambient.target => UniverseLevels.Bottom.Visible.target,
  GeneralIIR.Joint.Ambient.decode => UniverseLevels.Bottom.Visible.decode,
  GeneralIIR.Joint.Ambient.decode_lift => UniverseLevels.Bottom.Visible.decode_lift,
  GeneralIIR.Joint.Ambient.use_family => UniverseLevels.Bottom.Visible.use_family,
  GeneralIIR.Joint.Ambient.encode_unit => UniverseLevels.Bottom.Visible.encode_unit,
  GeneralIIR.Joint.Ambient.widen => UniverseLevels.Bottom.Visible.widen,
  GeneralIIR.Joint.Ambient.form_equal => UniverseLevels.Bottom.Visible.form_equal,
  GeneralIIR.Joint.Ambient.sums_form => UniverseLevels.Bottom.Visible.sums_form,
  GeneralIIR.Joint.Ambient.constant => UniverseLevels.Bottom.Visible.constant,
  GeneralIIR.Joint.Ambient.equation => UniverseLevels.Bottom.Visible.equation
]

end

section
/-! Equality of the two actual high signature codes, their decoding and
their elimination rules, for the full range of admissible parameters. -/
namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

theorem supplying {A : Type} {m : Machine A} {U : Predicate A}
    {P : Rules A} (law : SupportsSig m P)
    (fixed : Expansion.add m P U = U) (s : Sound m U)
    {u : A} (v : Usable m U u) (g : ∀ c : Params A, c.small = u → Generated m U c)
    {I J O O' : A} (h : TypeEq m U I J) (d : Over m U I O O') :
    TypeEq m U (schema m u I O) (schema m u J O') := by
  have r := s h.1
  exact Generated.same (c := ⟨u,I,O⟩) (d := ⟨u,J,O'⟩) law fixed
    (g _ rfl) (g _ rfl) s ⟨v,d.left ⟨h.1,r⟩⟩ ⟨v,d.right ⟨h,r⟩⟩
    (matchOutput (u := u) ⟨h,r⟩ d)

theorem Slot.highSig (s : Slot (machine f) p n T) (_law : SupportsSig (machine f) p)
    {i j : Nat} (b : i < j) (l : j < n) {I J O P : Digits M w}
    (h : Q (machine f) T (tower (machine f) j) I J)
    (a : ∀ x y, Q (machine f) T I x y →
      LiftRel (Q (machine f) T (tower (machine f) j)) ((machine f).ap O x) ((machine f).ap P y)) :
    Q (machine f) T (tower (machine f) j)
      (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  obtain ⟨rfl,u,H,t⟩ := s.layout
  have e : i = 0 := by omega
  have g : j = 1 := by omega
  subst i
  subst j
  rw [t.read] at h a ⊢
  rw [← (t.keep.stable h.1).2] at a
  have d : Over (machine f) H I O P := a
  have law : SupportsSig (machine f) (signatureOnly (machine f)) :=
    supports (machine f) (Expansion.stop (payloads (machine f)))
  exact supplying (u := tower (machine f) 0) (I := I) (J := J) (O := O) (O' := P)
    law t.front.fixed t.front.spine.checks.sound (t.front.spine.usable _ (by decide))
    t.front.fresh h d

theorem Slot.packet (s : Slot (machine f) p n T) {r : Levels} (l : r.top < n)
    {a I O i} (q : Ordinary.Univ (machine f) T i
      ((Schema.packet (machine f) r I O).code (machine f)) a) :
    let c := Schema.packet (machine f) r I O
    Q (machine f) T (c.code (machine f)) = Sig (machine f) T c ∧
      Solid (machine f) T c ∧ Initial (machine f) T c := by
  obtain ⟨rfl,_,H,t⟩ := s.layout
  let c := Schema.packet (machine f) r I O
  have g : c.small = tower (machine f) 0 := by
    have z : r.i = 0 := by
      rcases r with ⟨_|i,h,j⟩ <;> simp only [Levels.top,Levels.sig] at l ⊢ <;> omega
    change tower (machine f) r.i = _
    rw [z]
  have k : Has (machine f) H (c.code (machine f)) := (t.decode q).1
  have fresh := t.front.fresh c g
  obtain ⟨v,j⟩ := fresh.reads k
  have a : Sig (machine f) T c = Sig (machine f) H c := by
    funext x y
    exact congrFun t.entries _
  refine ⟨(t.keep.stable k).2.symm.trans (j.trans a.symm),
    ⟨Stable.based t.keep.stable v.1,?_⟩,?_⟩
  · rw [a]
    exact fun _ _ h => v.2 _ _ ((Stable.align t.keep.stable v.1).rev.roll h)
  intro R d x y p
  change Sig (machine f) T c x y at p
  rw [a] at p
  exact fresh.least.back t.keep d p

end
end UniverseLevels.Bottom

recheck_declarations [
  GeneralIIR.Joint.Gate => UniverseLevels.Bottom.Slot,
  GeneralIIR.Joint.Gate.subtype => UniverseLevels.Bottom.Slot.subtype,
  GeneralIIR.Joint.Gate.highSig => UniverseLevels.Bottom.Slot.highSig,
  GeneralIIR.Joint.Ambient.encode_unit => UniverseLevels.Bottom.Visible.encode_unit
] [
  GeneralIIR.Joint.Open.high => UniverseLevels.Bottom.Read.high
]

end

section
/-! Open signature rules on the externally inductive slice. -/
namespace UniverseLevels.Bottom.Read
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Schema IIR.Ordinary
noncomputable section
variable {n : Nat} {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Slot (machine f) p n T) (e : SupportsSig (machine f) p)
  {r : Levels} {I I' O O' : Digits M w}
include s e

theorem read (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Describes (machine f) T (some ((packet (machine f) r I O).code (machine f)))
      (some ((packet (machine f) r I' O').code (machine f)))
      (Codes (machine f) T r I O) := by
  have v := Read.high s e l a
  exact ⟨_,_,rfl,rfl,Visible.decode s v,(s.packet l v).1⟩

theorem solid (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Solid (machine f) T (packet (machine f) r I O) := by
  exact (s.packet l (Read.high s e l a)).2.1

end
end UniverseLevels.Bottom.Read

recheck_declarations [
  IIR.Table.Series => UniverseLevels.Bottom.Slot,
  IIR.Table.Series.checks => UniverseLevels.Bottom.Slot.checks,
  IIR.Table.Series.subtype => UniverseLevels.Bottom.Slot.subtype,
  IIR.Table.Series.usable => UniverseLevels.Bottom.Slot.usable,
  IIR.Ordinary.target => UniverseLevels.Bottom.Visible.target,
  IIR.Ordinary.decode => UniverseLevels.Bottom.Visible.decode,
  IIR.Ordinary.decode_lift => UniverseLevels.Bottom.Visible.decode_lift,
  IIR.Ordinary.encode_unit => UniverseLevels.Bottom.Visible.encode_unit,
  IIR.Ordinary.use_family => UniverseLevels.Bottom.Visible.use_family,
  IIR.Ordinary.sums_form => UniverseLevels.Bottom.Visible.sums_form,
  IIR.Ordinary.constant => UniverseLevels.Bottom.Visible.constant,
  IIR.Ordinary.equation => UniverseLevels.Bottom.Visible.equation,
  IIR.Ordinary.form_equal => UniverseLevels.Bottom.Visible.form_equal,
  IIR.Schema.high => UniverseLevels.Bottom.Read.high,
  IIR.Schema.read => UniverseLevels.Bottom.Read.read,
  IIR.Schema.solid => UniverseLevels.Bottom.Read.solid
] [
  IIR.Schema.index_unique => UniverseLevels.Bottom.Read.index_unique,
  IIR.Schema.index_zero => UniverseLevels.Bottom.Read.index_zero,
  IIR.Schema.compare_map => UniverseLevels.Bottom.Read.compare_map,
  IIR.Schema.default_map => UniverseLevels.Bottom.Read.default_map,
  IIR.Schema.form_at => UniverseLevels.Bottom.Read.form_at,
  IIR.Schema.index_form => UniverseLevels.Bottom.Read.index_form,
  IIR.Schema.index_related => UniverseLevels.Bottom.Read.index_related,
  IIR.Schema.bind_index => UniverseLevels.Bottom.Read.bind_index,
  IIR.Schema.goal_change => UniverseLevels.Bottom.Read.goal_change,
  IIR.Schema.map_form => UniverseLevels.Bottom.Read.map_form,
  IIR.Schema.map_related => UniverseLevels.Bottom.Read.map_related,
  IIR.Schema.parameters_form => UniverseLevels.Bottom.Read.parameters_form,
  IIR.Schema.return_form => UniverseLevels.Bottom.Read.return_form,
  IIR.Schema.Checked.index => UniverseLevels.Bottom.Read.Checked.index,
  IIR.Schema.bind_map => UniverseLevels.Bottom.Read.bind_map,
  IIR.Schema.output_form => UniverseLevels.Bottom.Read.output_form,
  IIR.Schema.over_form => UniverseLevels.Bottom.Read.over_form,
  IIR.Schema.section_form => UniverseLevels.Bottom.Read.section_form,
  IIR.Schema.Checked.map => UniverseLevels.Bottom.Read.Checked.map,
  IIR.Schema.checked_over => UniverseLevels.Bottom.Read.checked_over,
  IIR.Schema.results_form => UniverseLevels.Bottom.Read.results_form,
  IIR.Schema.sig_valid => UniverseLevels.Bottom.Read.sig_valid,
  IIR.Schema.arg_head => UniverseLevels.Bottom.Read.arg_head,
  IIR.Schema.rec_head => UniverseLevels.Bottom.Read.rec_head,
  IIR.Schema.sig_form => UniverseLevels.Bottom.Read.sig_form,
  IIR.Schema.stop_head => UniverseLevels.Bottom.Read.stop_head,
  IIR.Schema.at_stop => UniverseLevels.Bottom.Read.at_stop,
  IIR.Schema.goal_form => UniverseLevels.Bottom.Read.goal_form,
  IIR.Schema.later_form => UniverseLevels.Bottom.Read.later_form,
  IIR.Schema.ordinary_form => UniverseLevels.Bottom.Read.ordinary_form,
  IIR.Schema.plain_normal => UniverseLevels.Bottom.Read.plain_normal,
  IIR.Schema.stop_form => UniverseLevels.Bottom.Read.stop_form,
  IIR.Schema.arg_form => UniverseLevels.Bottom.Read.arg_form,
  IIR.Schema.at_arg_case => UniverseLevels.Bottom.Read.at_arg_case,
  IIR.Schema.at_rec => UniverseLevels.Bottom.Read.at_rec,
  IIR.Schema.branches => UniverseLevels.Bottom.Read.branches,
  IIR.Schema.rec_form => UniverseLevels.Bottom.Read.rec_form,
  IIR.Schema.stop_valid => UniverseLevels.Bottom.Read.stop_valid,
  IIR.Schema.arg_valid => UniverseLevels.Bottom.Read.arg_valid,
  IIR.Schema.check_stop => UniverseLevels.Bottom.Read.check_stop,
  IIR.Schema.checked_close => UniverseLevels.Bottom.Read.checked_close,
  IIR.Schema.four_form => UniverseLevels.Bottom.Read.four_form,
  IIR.Schema.rec_valid => UniverseLevels.Bottom.Read.rec_valid
]

end

section
/-! All signature folds include the open recursive-field equation.
The motive may use the full permitted height. -/
namespace UniverseLevels.Bottom.Read
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Schema IIR.Ordinary
noncomputable section
variable {n : Nat} {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Slot (machine f) p n T) (e : SupportsSig (machine f) p)
  {l : Nat} {r : Levels} {I I' O O' : Digits M w}
include s e

theorem result (a : r.top < n) (z : Inputs (machine f) T r I I' O O')
    {x y : Ops (Digits M w)} (v : Acts (machine f) T r I O l x y) :
    Result (machine f) T r I O x.pred (run (machine f) r x) (run (machine f) r y) := by
  have h := s.packet a (Read.high s e a z)
  have w := Read.branches s e a z v.pred v.stop v.arg v.recField
  exact fun _ _ p => h.2.2.fold (exactMachine f) h.2.1 w p
end
end UniverseLevels.Bottom.Read

recheck_declarations [
  IIR.Table.Series => UniverseLevels.Bottom.Slot,
  IIR.Table.Series.checks => UniverseLevels.Bottom.Slot.checks,
  IIR.Table.Series.subtype => UniverseLevels.Bottom.Slot.subtype,
  IIR.Table.Series.usable => UniverseLevels.Bottom.Slot.usable,
  IIR.Ordinary.target => UniverseLevels.Bottom.Visible.target,
  IIR.Ordinary.decode => UniverseLevels.Bottom.Visible.decode,
  IIR.Ordinary.decode_lift => UniverseLevels.Bottom.Visible.decode_lift,
  IIR.Ordinary.encode_unit => UniverseLevels.Bottom.Visible.encode_unit,
  IIR.Ordinary.use_family => UniverseLevels.Bottom.Visible.use_family,
  IIR.Ordinary.sums_form => UniverseLevels.Bottom.Visible.sums_form,
  IIR.Ordinary.constant => UniverseLevels.Bottom.Visible.constant,
  IIR.Ordinary.equation => UniverseLevels.Bottom.Visible.equation,
  IIR.Ordinary.form_equal => UniverseLevels.Bottom.Visible.form_equal,
  IIR.Schema.high => UniverseLevels.Bottom.Read.high,
  IIR.Schema.read => UniverseLevels.Bottom.Read.read,
  IIR.Schema.solid => UniverseLevels.Bottom.Read.solid,
  IIR.Schema.index_unique => UniverseLevels.Bottom.Read.index_unique,
  IIR.Schema.index_zero => UniverseLevels.Bottom.Read.index_zero,
  IIR.Schema.compare_map => UniverseLevels.Bottom.Read.compare_map,
  IIR.Schema.default_map => UniverseLevels.Bottom.Read.default_map,
  IIR.Schema.form_at => UniverseLevels.Bottom.Read.form_at,
  IIR.Schema.index_form => UniverseLevels.Bottom.Read.index_form,
  IIR.Schema.index_related => UniverseLevels.Bottom.Read.index_related,
  IIR.Schema.bind_index => UniverseLevels.Bottom.Read.bind_index,
  IIR.Schema.goal_change => UniverseLevels.Bottom.Read.goal_change,
  IIR.Schema.map_form => UniverseLevels.Bottom.Read.map_form,
  IIR.Schema.map_related => UniverseLevels.Bottom.Read.map_related,
  IIR.Schema.parameters_form => UniverseLevels.Bottom.Read.parameters_form,
  IIR.Schema.return_form => UniverseLevels.Bottom.Read.return_form,
  IIR.Schema.Checked.index => UniverseLevels.Bottom.Read.Checked.index,
  IIR.Schema.bind_map => UniverseLevels.Bottom.Read.bind_map,
  IIR.Schema.output_form => UniverseLevels.Bottom.Read.output_form,
  IIR.Schema.over_form => UniverseLevels.Bottom.Read.over_form,
  IIR.Schema.section_form => UniverseLevels.Bottom.Read.section_form,
  IIR.Schema.Checked.map => UniverseLevels.Bottom.Read.Checked.map,
  IIR.Schema.checked_over => UniverseLevels.Bottom.Read.checked_over,
  IIR.Schema.results_form => UniverseLevels.Bottom.Read.results_form,
  IIR.Schema.sig_valid => UniverseLevels.Bottom.Read.sig_valid,
  IIR.Schema.arg_head => UniverseLevels.Bottom.Read.arg_head,
  IIR.Schema.rec_head => UniverseLevels.Bottom.Read.rec_head,
  IIR.Schema.sig_form => UniverseLevels.Bottom.Read.sig_form,
  IIR.Schema.stop_head => UniverseLevels.Bottom.Read.stop_head,
  IIR.Schema.at_stop => UniverseLevels.Bottom.Read.at_stop,
  IIR.Schema.goal_form => UniverseLevels.Bottom.Read.goal_form,
  IIR.Schema.later_form => UniverseLevels.Bottom.Read.later_form,
  IIR.Schema.ordinary_form => UniverseLevels.Bottom.Read.ordinary_form,
  IIR.Schema.plain_normal => UniverseLevels.Bottom.Read.plain_normal,
  IIR.Schema.stop_form => UniverseLevels.Bottom.Read.stop_form,
  IIR.Schema.arg_form => UniverseLevels.Bottom.Read.arg_form,
  IIR.Schema.at_arg_case => UniverseLevels.Bottom.Read.at_arg_case,
  IIR.Schema.at_rec => UniverseLevels.Bottom.Read.at_rec,
  IIR.Schema.branches => UniverseLevels.Bottom.Read.branches,
  IIR.Schema.rec_form => UniverseLevels.Bottom.Read.rec_form,
  IIR.Schema.stop_valid => UniverseLevels.Bottom.Read.stop_valid,
  IIR.Schema.arg_valid => UniverseLevels.Bottom.Read.arg_valid,
  IIR.Schema.check_stop => UniverseLevels.Bottom.Read.check_stop,
  IIR.Schema.checked_close => UniverseLevels.Bottom.Read.checked_close,
  IIR.Schema.four_form => UniverseLevels.Bottom.Read.four_form,
  IIR.Schema.rec_valid => UniverseLevels.Bottom.Read.rec_valid,
  IIR.Schema.result => UniverseLevels.Bottom.Read.result
] [
  IIR.Schema.check_arg => UniverseLevels.Bottom.Read.check_arg,
  IIR.Schema.check_law => UniverseLevels.Bottom.Read.check_law,
  IIR.Schema.check_rec => UniverseLevels.Bottom.Read.check_rec,
  IIR.Schema.fold_form => UniverseLevels.Bottom.Read.fold_form,
  IIR.Schema.arg_law => UniverseLevels.Bottom.Read.arg_law,
  IIR.Schema.fold_valid => UniverseLevels.Bottom.Read.fold_valid,
  IIR.Schema.rec_law => UniverseLevels.Bottom.Read.rec_law,
  IIR.Schema.stop_law => UniverseLevels.Bottom.Read.stop_law
]

open GeneralIIR.LevelSemantics
namespace UniverseLevels.Bottom.Read
open IIR IIR.Schema
open Table Write

variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Slot (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem symbols (b : Symbol) (a : isSymbol b) (l : b.cut ≤ n+1) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).Equal Γ (.const b) (.const b) b.type := by
  cases b <;> simp only [isSymbol] at a <;> try contradiction
  all_goals simp only [Symbol.cut] at l
  case sig r => exact sig_valid s g (by omega) Γ
  case stop r => exact stop_valid s g (by omega) Γ
  case arg r => exact arg_valid s g (by omega) Γ
  case recField r => exact rec_valid s g (by omega) Γ
  case fold r i => exact fold_valid s g (by omega) (by omega) Γ

theorem equations (r : Rule) (a : isRule r) (l : r.cut ≤ n+1) (Γ : Ctx) :
    (Visible.target s (exactMachine f)).trueAt (r.law.goal Γ) := by
  cases r <;> simp only [isRule] at a <;> try contradiction
  all_goals simp only [Rule.cut] at l
  case stop r i => exact stop_law s g (by omega) (by omega) Γ
  case arg r i => exact arg_law s g (by omega) (by omega) Γ
  case recField r i => exact rec_law s g (by omega) (by omega) Γ

end UniverseLevels.Bottom.Read

end

namespace UniverseLevels.Bottom

section
/-! The small relation can increase between two outer stages. Only
relations on types already present must be preserved exactly. -/
open IIR IIR.Table GeneralIIR.Joint GeneralIIR.Joint.Expansion

noncomputable section
variable {A : Type} {m : Machine A} {T S U : Predicate A} {c d : Params A}
variable {x y z : A} {p : Rules A} {R : Relation A}

variable {a b i j : A}
structure Incl (m : Machine A) (T S : Predicate A) (c d : Params A) : Prop where
  small : ∀ {a b}, Q m T c.small a b → Q m S d.small a b
  data : ∀ {a b}, Q m T c.small a b → Q m T a = Q m S a
  index : Q m T c.index = Q m S d.index
  output : ∀ {x y}, Q m T c.index x y → Fiber m T c.output x = Fiber m S d.output x

namespace Incl
theorem pairs (t : Incl m T S c d) (h : Q m T c.small a b) :
    Pairs m T c a = Pairs m S d a := by
  unfold Pairs
  rw [t.index,t.data h]

theorem vals (t : Incl m T S c d) (h : Q m T c.small a b)
    (p : Pairs m T c a i j) : Vals m T c a i = Vals m S d a i := by
  funext f g
  unfold Vals
  rw [← t.data h]
  apply propext
  refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun r => ?_
  obtain ⟨u,v,l,_,q⟩ := p _ _ r
  simp [l,t.output q]

theorem roll (t : Incl m T S c d) (p : Roll m T c R x y) : Roll m S d R x y := by
  rcases p with ⟨a,b,u,v,rfl,rfl,h,q⟩|⟨a,b,u,v,rfl,rfl,h,p⟩|⟨a,j,b,u,l,v,rfl,rfl,h,p,q⟩
  · exact .inl ⟨a,b,u,v,rfl,rfl,t.index ▸ h,t.output h ▸ q⟩
  · exact .inr (.inl ⟨a,b,u,v,rfl,rfl,t.small h,t.data h ▸ p⟩)
  exact .inr (.inr ⟨a,j,b,u,l,v,rfl,rfl,t.small h,t.pairs h ▸ p,t.vals h p ▸ q⟩)
end Incl

def approx (m : Machine A) (T : Nat → Predicate A) (c : Params A) : Nat → Relation A
  | 0 => fun _ _ => False
  | n+1 => Roll m (T n) c (approx m T c n)

theorem raises {H : Nat → Predicate A} (a : ∀ i j, i ≤ j → Incl m (H i) (H j) c c)
    {i j : Nat} (e : i ≤ j) (u : approx m H c i x y) : approx m H c j x y := by
  induction i generalizing j x y with
  | zero => exact False.elim u
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have b := Nat.le_of_succ_le_succ e
      rw [approx] at u ⊢
      exact (a i j b).roll (u.map (fun _ _ => ih b))

end

end

section
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

section
/-! Every finite approximation and every question about a pair of
values in it is definable in the old model. Saturation also applies
to pairs of *functions* in the recursive-field case. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.LevelSemantics
variable {G : Nat → Terms M w} {R : Nat → Relation (Digits M w)}
variable {x y z a b i j : Digits M w}

theorem definable (c : Params (Digits M w)) (u : ∀ n, Basic (actual f) (G n))
    (n : Nat) : Basic (actual f) (approx (machine f) G c n) := by
  induction n with
  | zero =>
    apply Seen.lam
    intro X t π _ x h
    apply Seen.lam
    intro Y u σ l y e
    exact Seen.truth _ False
  | succ n ih =>
    apply Seen.lam
    intro X t π _ x h
    apply Seen.lam
    intro Y v σ l y e
    exact ((u n).any _).roll (Seen.packet ..) (ih.any _) (h.map l) e

def query (f : Frame M w) (R : Relation (Digits M w)) (a b x y : Digits M w) :=
  LiftRel R ((machine f).ap a x) ((machine f).ap b y)

theorem shows {F : Relation (Digits M w)} (u : Basic (actual f) F)
    (a b : Digits M w) : Basic (actual f) (query f F a b) := by
  unfold query LiftRel
  apply Seen.lam
  intro X t π _ x h
  apply Seen.lam
  intro Y v σ l y e
  have j := h.map l
  have q := u.any v
  repeat' first | apply Seen.relation | arithmetic_fact

theorem uniform {F : Relation (Digits M w)} (v : Saturated M) (u : Basic (actual f) F)
    (p : ∀ n, Basic (actual f) (R n))
    (r : ∀ {i j : Nat}, i ≤ j → ∀ {x y}, R i x y → R j x y)
    (h : Calls (machine f) F (fun x y => ∃ j, R j x y) a b) :
    ∃ n, Calls (machine f) F (R n) a b := by
  have e (x y) (q : F x y) : ∃ n, query f (R n) a b x y := by
    obtain ⟨l,m,i,j,n,t⟩ := h _ _ q
    exact ⟨n,l,m,i,j,t⟩
  obtain ⟨n,t⟩ := v.cross u (fun k => shows (p k) a b) e
  refine ⟨n,fun x y b => ?_⟩
  obtain ⟨k,l,x',y',w,v,r₀⟩ := t _ _ b
  exact ⟨x',y',w,v,r l r₀⟩

end

end

section
/-! A genuine external signature over two small parameters is present in
one ordinary finite approximation, hence in all sufficiently late cuts.
Inclusion of signatures between different cuts is never assumed. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.LevelSemantics
variable {G : Nat → Terms M w} {R : Nat → Relation (Digits M w)}
variable {x y z a b i j : Digits M w}

structure Slice (f : Frame M w) (c : Params (Digits M w)) (T : Terms M w)
    (G : Nat → Terms M w) : Prop where
  sat : Saturated M
  seen : ∀ n, Basic (actual f) (G n)
  grow : ∀ i j, i ≤ j → Incl (machine f) (G i) (G j) c c
  embed : ∀ n, Incl (machine f) (G n) T c c
  capture : ∀ {a b}, Q (machine f) T c.small a b →
    ∃ n, Q (machine f) (G n) c.small a b

namespace Slice
variable (u : Slice f c T G)
include u

theorem bounded (h : Initial (machine f) T c)
    (q : Sig (machine f) T c x y) :
    ∃ n, approx (machine f) G c n x y := by
  let m := machine f
  let R := approx m G c
  have s := definable c u.seen
  have r {n j : Nat} (l : n ≤ j) {x y} (e : R n x y) : R j x y := raises u.grow l e
  refine h (fun x y => ∃ n, R n x y) ?_ q
  intro x y _ p
  rcases p with ⟨i,a,j,b,rfl,rfl,t,v⟩|⟨a,b,a',b',rfl,rfl,e,p⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,e,p,d⟩
  · have z := u.embed 0
    refine ⟨1,.inl ⟨i,a,j,b,rfl,rfl,?_,?_⟩⟩
    · rw [z.index];exact t
    have w : Q m (G 0) c.index i j := by rw [z.index];exact t
    rw [z.output w]
    exact v
  · obtain ⟨n,a₀⟩ := u.capture e
    have k : Basic (actual f) (Q m T a) := by
      rw [← (u.embed n).data a₀]
      exact (u.seen n).onCode (.fixed _ a)
    obtain ⟨l,z⟩ := uniform u.sat k s r p
    have v := (u.grow n (max n l) (Nat.le_max_left ..)).small a₀
    refine ⟨max n l + 1,.inr (.inl ⟨a,b,a',b',rfl,rfl,v,?_⟩)⟩
    rw [(u.embed _).data v]
    exact z.map (fun _ _ => r (Nat.le_max_right ..))
  obtain ⟨n,a₀⟩ := u.capture e
  have pre : Pairs m (G n) c a j j' := by rw [(u.embed n).pairs a₀];exact p
  have k : Basic (actual f) (Vals m T c a j) := by
    rw [← (u.embed n).vals a₀ pre]
    exact Seen.valRel (u.seen n) (Seen.packet ..) (.fixed _ _) (.fixed _ _)
  obtain ⟨l,z⟩ := uniform u.sat k s r d
  have v := (u.grow n (max n l) (Nat.le_max_left ..)).small a₀
  have post : Pairs m (G (max n l)) c a j j' := by
    rw [(u.embed _).pairs v]
    exact p
  refine ⟨max n l + 1,.inr (.inr ⟨a,j,b,a',j',b',rfl,rfl,v,post,?_⟩)⟩
  rw [(u.embed _).vals v post]
  exact z.map (fun _ _ => r (Nat.le_max_right ..))

theorem reflect (b : ∀ n, Solid (machine f) (G n) c)
    (p : approx (machine f) G c n x y) :
    ∀ j, n ≤ j → Sig (machine f) (G j) c x y := by
  induction n generalizing x y with
  | zero => exact False.elim p
  | succ n ih =>
    intro j l
    rw [approx] at p
    have h : n ≤ j := Nat.le_of_succ_le l
    exact (b j).2 _ _ ((u.grow n j h).roll (p.map fun _ _ t => ih t j h))

end Slice

end

end

section
/-! For one small parameter packet choose an initial cut large enough to
contain the index and output family. All larger cuts then meet the precise
compatibility hypotheses of the finite signature lemma. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.LevelSemantics
variable {G : Nat → Terms M w} {R : Nat → Relation (Digits M w)}
variable {x y z a b i j : Digits M w}

variable {k l : Nat}
namespace Basement
variable (s : Basement f)

def room (k : Nat) := Classical.choose (s.roof k)

theorem prepared (k : Nat) : Roof f (s.table k) (s.room k) :=
  Classical.choose_spec (s.roof k)

theorem top (k : Nat) :
    Prime (machine f) (rules (machine f)) 1 (s.room k) := (s.prepared k).active

theorem up (k : Nat) : Extends (machine f) (s.table k) (s.room k) :=
  (s.prepared k).kept

theorem internal (k : Nat) :
    Q (machine f) (s.room k) (tower (machine f) 0) = TypeEq (machine f) (s.table k) :=
  (s.prepared k).decode

theorem across {k l} (v : k ≤ l) :
    Extends (machine f) (s.table k) (s.table l) := ⟨s.growth.stable v,s.growth.expand v⟩

theorem compatible (w : c.small = tower (machine f) 0)
    (b : Ready (machine f) (s.table k) c.index c.output) (l₀ : k ≤ l) :
    Incl (machine f) (s.room k) (s.room l) c c := by
  have h := s.across l₀
  have v := h.chain (s.up l)
  have y := s.up k
  refine ⟨?_,?_,((y.stable b.1.1).2.symm.trans (v.stable b.1.1).2),?_⟩
  · rw [w,s.internal,s.internal]
    exact fun t => Stable.eq h.stable t
  · rw [w,s.internal]
    exact fun t => (y.stable t.1).2.symm.trans (v.stable t.1).2
  intro i j t
  rw [← (y.stable b.1.1).2] at t
  exact (Stable.fiber y.stable b t).symm.trans (Stable.fiber v.stable b t)

variable {s}
theorem compare (g : Window s H T) (w : c.small = tower (machine f) 0)
    (b : Ready (machine f) (s.table k) c.index c.output) :
    Incl (machine f) (s.room k) T c c := by
  have h := s.child k
  have v := h.chain g.across
  have y := s.up k
  refine ⟨?_,?_,((y.stable b.1.1).2.symm.trans (v.stable b.1.1).2),?_⟩
  · rw [w,s.internal,g.small]
    exact fun t => Stable.eq h.stable t
  · rw [w,s.internal]
    exact fun t => (y.stable t.1).2.symm.trans (v.stable t.1).2
  intro i j t
  rw [← (y.stable b.1.1).2] at t
  exact (Stable.fiber y.stable b t).symm.trans (Stable.fiber v.stable b t)

theorem slice (g : Window s H T) (w : c.small = tower (machine f) 0)
    (b : Ready (machine f) (s.table k) c.index c.output) :
    Slice f c T (fun n => s.room (k+n)) := by
  have later (n : Nat) := Stable.ready (s.across (Nat.le_add_right k n)).stable b
  refine ⟨s.sat,fun n => (s.top _).basic,
    fun i j l => s.compatible w (later i) (Nat.add_le_add_left l k),
    fun n => compare g w (later n),?_⟩
  rw [w,g.small]
  intro a b h
  obtain ⟨j,t⟩ := s.growth.reflectEq h
  refine ⟨j,?_⟩
  rw [s.internal]
  exact Stable.eq (s.across (Nat.le_add_left j k)).stable t

end Basement
end

end

end

end UniverseLevels.Bottom

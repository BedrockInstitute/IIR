module

public import IIR.UniverseModels.Substitution
import all IIR.Upper.Computation
import all IIR.Upper.Equality
import all IIR.Upper.FoldEquations
import all IIR.Upper.SignatureCases
import all IIR.Upper.SignatureFormation

@[expose] public section

set_option autoImplicit false

section
/-! An upper signature is issued at its own numeric level and read back at
the internal cut where its auxiliary relation was computed. -/
open GeneralIIR.LevelSemantics

namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {g : Back f (rules (machine f)) n} {c : Params (Digits M w)}

theorem Gate.highSig (s : Gate (machine f) p n T) (_law : SupportsSig (machine f) p)
    {i j : Nat} (b : i < j) (l : j < n) {I J O P : Digits M w}
    (h : Q (machine f) T (tower (machine f) j) I J)
    (a : ∀ x y, Q (machine f) T I x y →
      LiftRel (Q (machine f) T (tower (machine f) j)) ((machine f).ap O x) ((machine f).ap P y)) :
    Q (machine f) T (tower (machine f) j)
      (schema (machine f) (tower (machine f) i) I O)
      (schema (machine f) (tower (machine f) i) J P) := by
  obtain ⟨k,rfl,g,t⟩ := s.actual
  have w := (t.decode h).1
  rw [t.view l] at h a ⊢
  rw [← (t.ext.stable w).2] at a
  exact g.signature b l h a

theorem backAlign {A : Type} {m : Machine A} {S U : Predicate A} {c : Params A}
    (h : Align m S U c c) : Align m U S c c where
  small := h.small.symm
  data v := (h.data (by rw [h.small];exact v)).symm
  index := h.index.symm
  output v := (h.output (by rw [h.index];exact v)).symm

namespace Link
theorem sig (t : Link g T) (c : Params (Digits M w)) :
    Sig (machine f) T c = Sig (machine f) g.room c := by
  funext x y
  exact congrFun t.text _

theorem inward (t : Link g T) {i a}
    (q : Ordinary.Univ (machine f) T i (c.code (machine f)) a) :
    Solid (machine f) g.room c := by
  have h := (Core.readSig g.high (supports _ _) (t.decode q).1).1
  exact Core.completeSig g.high (supports _ _) h

theorem soundSig (t : Link g T) {i a}
    (q : Ordinary.Univ (machine f) T i (c.code (machine f)) a) :
    Q (machine f) T (c.code (machine f)) = Sig (machine f) T c := by
  have d := (t.decode q).1
  exact (t.ext.stable d).2.symm.trans
    ((Core.readSig g.high (supports _ _) d).2.trans (t.sig c).symm)

theorem solid (t : Link g T) {i a}
    (q : Ordinary.Univ (machine f) T i (c.code (machine f)) a) :
    Solid (machine f) T c := by
  have v := t.inward q
  refine ⟨Stable.based t.ext.stable v.1,?_⟩
  rw [t.sig]
  have u := backAlign (Stable.align t.ext.stable v.1)
  exact fun x y h => v.2 x y (u.roll h)
end Link

end
end GeneralIIR.Joint

recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Gate,
  IIR.Table.Series.subtype => GeneralIIR.Joint.Gate.subtype,
  IIR.Table.highSig => GeneralIIR.Joint.Gate.highSig,
  IIR.Ordinary.encode_unit => GeneralIIR.Joint.Ambient.encode_unit
] [
  IIR.Schema.high => GeneralIIR.Joint.Open.high
]

namespace GeneralIIR.Joint.Open
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Schema IIR.Ordinary
noncomputable section
variable {n : Nat} {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Gate (machine f) p n T) (e : SupportsSig (machine f) p)
  {r : Levels} {I I' O O' : Digits M w}
include s e

theorem read (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Describes (machine f) T (some ((packet (machine f) r I O).code (machine f)))
      (some ((packet (machine f) r I' O').code (machine f)))
      (Codes (machine f) T r I O) := by
  obtain ⟨k,rfl,g,u⟩ := s.actual
  have v := Open.high s e l a
  exact ⟨_,_,rfl,rfl,Ambient.decode s v,u.soundSig v⟩

theorem solid (l : r.top < n) (a : Inputs (machine f) T r I I' O O') :
    Solid (machine f) T (packet (machine f) r I O) := by
  obtain ⟨k,rfl,g,u⟩ := s.actual
  exact u.solid (Open.high s e l a)

end
end GeneralIIR.Joint.Open

end

section
/-! Schema formation on the short table. Premises about the level of
input universes still refer to its exact height. -/
recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Gate,
  IIR.Table.Series.checks => GeneralIIR.Joint.Gate.checks,
  IIR.Table.Series.subtype => GeneralIIR.Joint.Gate.subtype,
  IIR.Table.Series.usable => GeneralIIR.Joint.Gate.usable,
  IIR.Ordinary.target => GeneralIIR.Joint.Ambient.target,
  IIR.Ordinary.decode => GeneralIIR.Joint.Ambient.decode,
  IIR.Ordinary.decode_lift => GeneralIIR.Joint.Ambient.decode_lift,
  IIR.Ordinary.encode_unit => GeneralIIR.Joint.Ambient.encode_unit,
  IIR.Ordinary.use_family => GeneralIIR.Joint.Ambient.use_family,
  IIR.Ordinary.sums_form => GeneralIIR.Joint.Ambient.sums_form,
  IIR.Ordinary.constant => GeneralIIR.Joint.Ambient.constant,
  IIR.Ordinary.equation => GeneralIIR.Joint.Ambient.equation,
  IIR.Ordinary.form_equal => GeneralIIR.Joint.Ambient.form_equal,
  IIR.Schema.high => GeneralIIR.Joint.Open.high,
  IIR.Schema.read => GeneralIIR.Joint.Open.read,
  IIR.Schema.solid => GeneralIIR.Joint.Open.solid
] [
  IIR.Schema.index_unique => GeneralIIR.Joint.Open.index_unique,
  IIR.Schema.index_zero => GeneralIIR.Joint.Open.index_zero,
  IIR.Schema.compare_map => GeneralIIR.Joint.Open.compare_map,
  IIR.Schema.default_map => GeneralIIR.Joint.Open.default_map,
  IIR.Schema.form_at => GeneralIIR.Joint.Open.form_at,
  IIR.Schema.index_form => GeneralIIR.Joint.Open.index_form,
  IIR.Schema.index_related => GeneralIIR.Joint.Open.index_related,
  IIR.Schema.bind_index => GeneralIIR.Joint.Open.bind_index,
  IIR.Schema.goal_change => GeneralIIR.Joint.Open.goal_change,
  IIR.Schema.map_form => GeneralIIR.Joint.Open.map_form,
  IIR.Schema.map_related => GeneralIIR.Joint.Open.map_related,
  IIR.Schema.parameters_form => GeneralIIR.Joint.Open.parameters_form,
  IIR.Schema.return_form => GeneralIIR.Joint.Open.return_form,
  IIR.Schema.Checked.index => GeneralIIR.Joint.Open.Checked.index,
  IIR.Schema.bind_map => GeneralIIR.Joint.Open.bind_map,
  IIR.Schema.output_form => GeneralIIR.Joint.Open.output_form,
  IIR.Schema.over_form => GeneralIIR.Joint.Open.over_form,
  IIR.Schema.section_form => GeneralIIR.Joint.Open.section_form,
  IIR.Schema.Checked.map => GeneralIIR.Joint.Open.Checked.map,
  IIR.Schema.checked_over => GeneralIIR.Joint.Open.checked_over,
  IIR.Schema.results_form => GeneralIIR.Joint.Open.results_form,
  IIR.Schema.sig_valid => GeneralIIR.Joint.Open.sig_valid,
  IIR.Schema.arg_head => GeneralIIR.Joint.Open.arg_head,
  IIR.Schema.rec_head => GeneralIIR.Joint.Open.rec_head,
  IIR.Schema.sig_form => GeneralIIR.Joint.Open.sig_form,
  IIR.Schema.stop_head => GeneralIIR.Joint.Open.stop_head,
  IIR.Schema.at_stop => GeneralIIR.Joint.Open.at_stop,
  IIR.Schema.goal_form => GeneralIIR.Joint.Open.goal_form,
  IIR.Schema.later_form => GeneralIIR.Joint.Open.later_form,
  IIR.Schema.ordinary_form => GeneralIIR.Joint.Open.ordinary_form,
  IIR.Schema.plain_normal => GeneralIIR.Joint.Open.plain_normal,
  IIR.Schema.stop_form => GeneralIIR.Joint.Open.stop_form,
  IIR.Schema.arg_form => GeneralIIR.Joint.Open.arg_form,
  IIR.Schema.at_arg_case => GeneralIIR.Joint.Open.at_arg_case,
  IIR.Schema.at_rec => GeneralIIR.Joint.Open.at_rec,
  IIR.Schema.branches => GeneralIIR.Joint.Open.branches,
  IIR.Schema.rec_form => GeneralIIR.Joint.Open.rec_form,
  IIR.Schema.stop_valid => GeneralIIR.Joint.Open.stop_valid,
  IIR.Schema.arg_valid => GeneralIIR.Joint.Open.arg_valid,
  IIR.Schema.check_stop => GeneralIIR.Joint.Open.check_stop,
  IIR.Schema.checked_close => GeneralIIR.Joint.Open.checked_close,
  IIR.Schema.four_form => GeneralIIR.Joint.Open.four_form,
  IIR.Schema.rec_valid => GeneralIIR.Joint.Open.rec_valid
]

end

section
/-! Reinterpret the actual open fold at the internal cut. No assumption
that the external union is a definable predicate is used. -/
open GeneralIIR.LevelSemantics

namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {g : Back f (rules (machine f)) n} {c : Params (Digits M w)}

namespace Link
open IIR.Realize
variable {P P' i j k i' j' k' x y : Digits M w} {l : Nat} {r : Shape}
variable (t : Link g T)
include t

theorem sectionLift {L : Relation (Digits M w)} {b h a : Digits M w}
    (e : Section (machine f) g.room P L b h a) :
    Section (machine f) T P L b h a := by
  intro u v p
  obtain ⟨w,q,m,n,y,z,d,k,j⟩ := e u v p
  exact ⟨_,q,m,n,y,z,d,k,t.ext.grows j⟩

theorem sameFiber (h : LiftRel (Ordinary.Univ (machine f) T l)
    ((machine f).ap P x) ((machine f).ap P' y)) :
    Fiber (machine f) g.room P x = Fiber (machine f) T P x := by
  obtain ⟨a,b,e,_,p⟩ := h
  have v := t.decode p
  funext u w
  simp only [Fiber,e,Option.some.injEq,exists_eq_left',(t.ext.stable v.1).2]

theorem branchIn (v : Solid (machine f) g.room c)
    (motive : ∀ x y, Sig (machine f) T c x y →
      LiftRel (Ordinary.Univ (machine f) T l) ((machine f).ap P x) ((machine f).ap P' y))
    (b : Branches (machine f) T c P r i j k i' j' k') :
    Branches (machine f) g.room c P r i j k i' j' k' := by
  have u := Stable.align t.ext.stable v.1
  rw [t.sig] at motive
  constructor
  · intro z o z' o' e
    have w := v.2 _ _ (.inl ⟨z,o,z',o',rfl,rfl,e⟩)
    rw [t.sameFiber (motive _ _ w)]
    apply b.stop
    exact ⟨u.index ▸ e.1,by rw [← u.output e.1]; exact e.2⟩
  · intro a b₀ a' b₀' h h' e v₀ s₀
    have w := v.2 _ _ (.inr (.inl ⟨a,b₀,a',b₀',rfl,rfl,e,v₀⟩))
    rw [t.sameFiber (motive _ _ w)]
    apply b.arg _ _ _ _ _ _ (t.ext.grows e)
    · rw [← u.data e,t.sig];exact v₀
    rw [← u.data e]
    exact t.sectionLift s₀
  intro a d b₀ a' d' b₀' h h' e p v₀ s₀
  have w := v.2 _ _ (.inr (.inr ⟨a,d,b₀,a',d',b₀',rfl,rfl,e,p,v₀⟩))
  rw [t.sameFiber (motive _ _ w)]
  apply b.recField _ _ _ _ _ _ _ _ (t.ext.grows e)
  · rw [← u.pairs e]; exact p
  · rw [← u.vals e p,t.sig]; exact v₀
  rw [← u.vals e p]
  exact t.sectionLift s₀
end Link

end
end GeneralIIR.Joint

namespace GeneralIIR.Joint.Open
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Schema IIR.Ordinary
noncomputable section
variable {n : Nat} {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Gate (machine f) p n T) (e : SupportsSig (machine f) p)
  {l : Nat} {r : Levels} {I I' O O' : Digits M w}
include s e

theorem result (a : r.top < n) (z : Inputs (machine f) T r I I' O O')
    {x y : Ops (Digits M w)} (v : Acts (machine f) T r I O l x y) :
    Result (machine f) T r I O x.pred (run (machine f) r x) (run (machine f) r y) := by
  obtain ⟨k,rfl,g,t⟩ := s.actual
  have h := t.inward (Open.high s e a z)
  have w := Open.branches s e a z v.pred v.stop v.arg v.recField
  have u := t.branchIn h v.pred w
  intro i j p
  have q := v.pred i j p
  unfold Codes at p
  rw [t.sig] at p
  change LiftRel (Fiber (machine f) T x.pred i) _ _
  rw [← t.sameFiber q]
  exact Core.foldSig g.high (supports _ _) u p
end
end GeneralIIR.Joint.Open

end

section
/-! The five signature constants and their three computation rules,
including folding into the actual last universe. -/
recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Gate,
  IIR.Table.Series.checks => GeneralIIR.Joint.Gate.checks,
  IIR.Table.Series.subtype => GeneralIIR.Joint.Gate.subtype,
  IIR.Table.Series.usable => GeneralIIR.Joint.Gate.usable,
  IIR.Ordinary.target => GeneralIIR.Joint.Ambient.target,
  IIR.Ordinary.decode => GeneralIIR.Joint.Ambient.decode,
  IIR.Ordinary.decode_lift => GeneralIIR.Joint.Ambient.decode_lift,
  IIR.Ordinary.encode_unit => GeneralIIR.Joint.Ambient.encode_unit,
  IIR.Ordinary.use_family => GeneralIIR.Joint.Ambient.use_family,
  IIR.Ordinary.sums_form => GeneralIIR.Joint.Ambient.sums_form,
  IIR.Ordinary.constant => GeneralIIR.Joint.Ambient.constant,
  IIR.Ordinary.equation => GeneralIIR.Joint.Ambient.equation,
  IIR.Ordinary.form_equal => GeneralIIR.Joint.Ambient.form_equal,
  IIR.Schema.high => GeneralIIR.Joint.Open.high,
  IIR.Schema.read => GeneralIIR.Joint.Open.read,
  IIR.Schema.solid => GeneralIIR.Joint.Open.solid,
  IIR.Schema.index_unique => GeneralIIR.Joint.Open.index_unique,
  IIR.Schema.index_zero => GeneralIIR.Joint.Open.index_zero,
  IIR.Schema.compare_map => GeneralIIR.Joint.Open.compare_map,
  IIR.Schema.default_map => GeneralIIR.Joint.Open.default_map,
  IIR.Schema.form_at => GeneralIIR.Joint.Open.form_at,
  IIR.Schema.index_form => GeneralIIR.Joint.Open.index_form,
  IIR.Schema.index_related => GeneralIIR.Joint.Open.index_related,
  IIR.Schema.bind_index => GeneralIIR.Joint.Open.bind_index,
  IIR.Schema.goal_change => GeneralIIR.Joint.Open.goal_change,
  IIR.Schema.map_form => GeneralIIR.Joint.Open.map_form,
  IIR.Schema.map_related => GeneralIIR.Joint.Open.map_related,
  IIR.Schema.parameters_form => GeneralIIR.Joint.Open.parameters_form,
  IIR.Schema.return_form => GeneralIIR.Joint.Open.return_form,
  IIR.Schema.Checked.index => GeneralIIR.Joint.Open.Checked.index,
  IIR.Schema.bind_map => GeneralIIR.Joint.Open.bind_map,
  IIR.Schema.output_form => GeneralIIR.Joint.Open.output_form,
  IIR.Schema.over_form => GeneralIIR.Joint.Open.over_form,
  IIR.Schema.section_form => GeneralIIR.Joint.Open.section_form,
  IIR.Schema.Checked.map => GeneralIIR.Joint.Open.Checked.map,
  IIR.Schema.checked_over => GeneralIIR.Joint.Open.checked_over,
  IIR.Schema.results_form => GeneralIIR.Joint.Open.results_form,
  IIR.Schema.sig_valid => GeneralIIR.Joint.Open.sig_valid,
  IIR.Schema.arg_head => GeneralIIR.Joint.Open.arg_head,
  IIR.Schema.rec_head => GeneralIIR.Joint.Open.rec_head,
  IIR.Schema.sig_form => GeneralIIR.Joint.Open.sig_form,
  IIR.Schema.stop_head => GeneralIIR.Joint.Open.stop_head,
  IIR.Schema.at_stop => GeneralIIR.Joint.Open.at_stop,
  IIR.Schema.goal_form => GeneralIIR.Joint.Open.goal_form,
  IIR.Schema.later_form => GeneralIIR.Joint.Open.later_form,
  IIR.Schema.ordinary_form => GeneralIIR.Joint.Open.ordinary_form,
  IIR.Schema.plain_normal => GeneralIIR.Joint.Open.plain_normal,
  IIR.Schema.stop_form => GeneralIIR.Joint.Open.stop_form,
  IIR.Schema.arg_form => GeneralIIR.Joint.Open.arg_form,
  IIR.Schema.at_arg_case => GeneralIIR.Joint.Open.at_arg_case,
  IIR.Schema.at_rec => GeneralIIR.Joint.Open.at_rec,
  IIR.Schema.branches => GeneralIIR.Joint.Open.branches,
  IIR.Schema.rec_form => GeneralIIR.Joint.Open.rec_form,
  IIR.Schema.stop_valid => GeneralIIR.Joint.Open.stop_valid,
  IIR.Schema.arg_valid => GeneralIIR.Joint.Open.arg_valid,
  IIR.Schema.check_stop => GeneralIIR.Joint.Open.check_stop,
  IIR.Schema.checked_close => GeneralIIR.Joint.Open.checked_close,
  IIR.Schema.four_form => GeneralIIR.Joint.Open.four_form,
  IIR.Schema.rec_valid => GeneralIIR.Joint.Open.rec_valid,
  IIR.Schema.result => GeneralIIR.Joint.Open.result
] [
  IIR.Schema.check_arg => GeneralIIR.Joint.Open.check_arg,
  IIR.Schema.check_law => GeneralIIR.Joint.Open.check_law,
  IIR.Schema.check_rec => GeneralIIR.Joint.Open.check_rec,
  IIR.Schema.fold_form => GeneralIIR.Joint.Open.fold_form,
  IIR.Schema.arg_law => GeneralIIR.Joint.Open.arg_law,
  IIR.Schema.fold_valid => GeneralIIR.Joint.Open.fold_valid,
  IIR.Schema.rec_law => GeneralIIR.Joint.Open.rec_law,
  IIR.Schema.stop_law => GeneralIIR.Joint.Open.stop_law
]

open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint.Open
open IIR IIR.Schema
open Table Write

variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}
open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Gate (machine f) p n T) (g : SupportsSig (machine f) p)
  {d l : Nat} {q : Write.Params} {r : Levels} {e e' I I' O O' : Digits M w}

include s g

theorem symbols (b : Symbol) (a : isSymbol b) (l : b.cut ≤ n+1) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).Equal Γ (.const b) (.const b) b.type := by
  cases b <;> simp only [isSymbol] at a <;> try contradiction
  all_goals simp only [Symbol.cut] at l
  case sig r => exact sig_valid s g (by omega) Γ
  case stop r => exact stop_valid s g (by omega) Γ
  case arg r => exact arg_valid s g (by omega) Γ
  case recField r => exact rec_valid s g (by omega) Γ
  case fold r i => exact fold_valid s g (by omega) (by omega) Γ

theorem equations (r : Rule) (a : isRule r) (l : r.cut ≤ n+1) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).trueAt (r.law.goal Γ) := by
  cases r <;> simp only [isRule] at a <;> try contradiction
  all_goals simp only [Rule.cut] at l
  case stop r i => exact stop_law s g (by omega) (by omega) Γ
  case arg r i => exact arg_law s g (by omega) (by omega) Γ
  case recField r i => exact rec_law s g (by omega) (by omega) Γ

end GeneralIIR.Joint.Open

end

namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}
namespace Mixed
open MahloDomains Stratification.Finite IIR.RecursiveMahlo
variable {A : Nat → Prop} {L : List Nat}

section
/-! Fixing the initial chain by saturation before using any induction
statement. The finite choice of marked levels is independent of the model. -/
open GeneralIIR.LevelSemantics
variable {a : F 1}

def check (M : Model D) (a : F 1) : Nat → (Nat → D) → Prop
  | 0, d => Sat M (one (d 0)) a
  | n+1, d => admissible M (d (n+1)) ∧ M.mem (d n) (d (n+1))

theorem defined (v : Models M KP) (p : Matrix a) (n : Nat) :
    Express M .unbounded (keys D Nat) (check M a n) := by
  cases n with
  | zero => exact testOne 0 p.pure
  | succ i => exact testNeed v 0 (i+1)

theorem choose {y} (h : Tower M (fun x => Sat M (one x) a) (admissible M) n y) :
    ∃ d : Nat → D, d n = y ∧ ∀ k, k ≤ n → check M a k d := by
  induction n generalizing y with
  | zero =>
    refine ⟨fun _ => y,rfl,fun k u => ?_⟩
    rw [Nat.eq_zero_of_le_zero u]
    exact h
  | succ n ih =>
    obtain ⟨ad,x,e,t⟩ := h
    obtain ⟨d,r,h'⟩ := ih t
    let z (j : Nat) := if j ≤ n then d j else y
    have z₀ : z (n+1) = y := ite_eq_right (by omega)
    have q (j) (l : j ≤ n) : z j = d j := ite_eq_left l
    refine ⟨z,z₀,fun k l => ?_⟩
    rcases Nat.eq_or_lt_of_le l with rfl|l
    · rw [check,z₀,q _ (Nat.le_refl _),r]; exact ⟨ad,e⟩
    have u := Nat.le_of_lt_succ l
    have v := h' k u
    cases k with
    | zero => rw [check,q 0 u]; exact v
    | succ k => rw [check,q _ u,q k (by omega)]; exact v

theorem common (s : Saturated M) (v : Models M (Scheme a)) (p : Matrix a) :
    ∃ d, ∀ j, check M a j d := by
  have k : Models M KP := fun _ c => v (.kp c)
  apply s Nat _ (defined k p)
  intro n
  obtain ⟨d,t⟩ := v (.tail n)
  obtain ⟨r,_,g⟩ := choose ((read k a n d).mp t)
  exact ⟨r,g⟩

structure Floor (f : Frame M w) (k : Nat) (A : Nat → Prop) (d : Nat → D) : Prop where
  ground : Plan M w A k (d 0)
  proper (j : Nat) : admissible M (d (j+1))
  climb (j : Nat) : M.mem (d j) (d (j+1))

theorem realize (f : Frame M w) (s : Saturated M) (t : Models M (theory k b))
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L) : ∃ d, Floor f k A d := by
  obtain ⟨d,g⟩ := common s t (matrix k b)
  obtain ⟨y,u,c⟩ := allocate f (g 0) l covers
  let r : Nat → D := fun j => Nat.casesOn j y (fun i => d (i+1))
  refine ⟨r,c,fun i => (g (i+1)).1,?_⟩
  intro i
  cases i with
  | zero =>
    have a := (g 1).2
    change M.mem y (d 1)
    exact u.elim (fun eq => eq.symm ▸ a) ((g 1).1.1 a)
  | succ i => exact (g (i+2)).2

theorem withFloor {C : F 0} (p : SetLogic.Pure C)
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L)
    (h : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w) {d},
      Floor f k A d → Saturated M → TrueIn M C) :
    Provable (theory k b) C := by
  apply complete
  intro M r
  obtain ⟨D,N,t,u,s,e⟩ := saturate M ((true_ext M).mp (r (.kp .extAx)))
  have v : Models N (theory k b) := fun C c => (e C (pure (matrix k b) c)).mpr (r c)
  have q := (kp_rules N).mp (show Models N KP from fun _ c => v (.kp c))
  obtain ⟨w,o⟩ := Origin.has_natural q u
  let f : Frame N w := ⟨q,u,o⟩
  obtain ⟨d,g⟩ := realize f s v l covers
  exact (e _ p).mp (h f g s)

variable {f : Frame M w} {d : Nat → D}

theorem Floor.higher (h : Floor f k A d) (u : Saturated M) :
    ∃ e, Interior M e Seven.table ∧ ∀ i, M.mem (d (i+1)) e := by
  let P (k : Nat) (x : Nat → D) := M.mem (d (k+1)) (x 0) ∧ Interior M (x 0) Seven.table
  have ev (k : Nat) : Express M .unbounded (keys D Nat) (P k) := by
    have v : Express M .unbounded (keys D Nat) (fun x => M.mem (d (k+1)) (x 0)) :=
      Express.mem (M := M) (s := keys D Nat) (u := fun _ => d (k+1)) (v := fun x => x 0)
      (.inr ⟨_,rfl⟩) (.inl ⟨0,rfl⟩)
    have t := testOne (M := M) 0 (matrix_inside (0 : Fin 1) Seven.table).pure
    exact (v.and t).transport fun _ => and_congr Iff.rfl (by rw [sat_inside];rfl)
  have b (m : Nat) : ∃ x, ∀ k, k ≤ m → P k x := by
    refine ⟨fun _ => d (m+2),fun k j => ⟨?_,(h.proper (m+1)).interior _⟩⟩
    change M.mem (d (k+1)) (d (m+2))
    induction j with
    | refl => exact h.climb _
    | step _ ih => exact (h.proper _).1 (h.climb _) ih
  obtain ⟨x,q⟩ := u Nat P ev b
  exact ⟨_,(q 0).2,fun i => (q i).1⟩

end

section
/-! The actual interpretation table carries a stable witness to the
registered keys for each marked layer. No witness is requested from
either of the two purely ordinary extensions. -/
open GeneralIIR.LevelSemantics GeneralIIR.Joint IIR.Arithmetic

theorem Floor.prepare (f : Frame M w) {d}
    (h : Floor f n A d) (u₀ : Saturated M) :
    ∃ g : Back f (rules (machine f)) n,
      Covered (machine f) g.lower n A ∧ (A n → AllKeys (machine f) g.lower) := by
  have q : FiniteRules (machine f) (rules (machine f)) := Arithmetic.finite (machine f)
  obtain ⟨e,t,b⟩ := h.higher u₀
  have v : Place M w e := inside f t
  obtain ⟨L,s,l,C,K⟩ := Thin.build f h.ground
  have u (j : Nat) : Place M w (d (j+1)) := inside f ((h.proper j).interior _)
  have y := (l _ (u 0) (h.climb 0)).raise f (u 0) n
  have st (j : Nat) : Stored M (d (j+1)) (raise (machine f) L n) := by
    induction j with
    | zero => exact y
    | succ j ih => exact ih.up (u _).trans (h.climb _)
  have a := s.checks
  let r := Table.start f q y (Clean.raise a.clean n) (raiseSound a.clean a.sound a.fresh)
  have shift (j : Nat) (z : D) (k : M.mem (d (j+1)) z) (v : Place M w z) :
      M.mem (height f (d (j+1))) (height f z) := by
    have a : M.mem (height f (d (j+1))) z :=
      sameHeight v.trans v.owner f v.rules ⟨_,k⟩ ▸
        (height (localFrame v.trans v.owner f v.rules) ⟨_,k⟩).property
    exact (mem_height f).mpr ⟨a,ordinal_height f (u j).trans⟩
  exact ⟨⟨⟨L,s,r,rfl,rfl,fun j => height f (d (j+1)),
    fun j => localLimit f r q.base (st j) (u j),
    fun j => shift j _ (h.climb _) (u _)⟩,height f e,fun j => shift j _ (b j) v,
    localLimit f r q.base (y.up v.trans (b 0)) v,u₀⟩,C,K⟩

variable {f : Frame M w} {T : Predicate (Digits M w)}

theorem mark (g : Back f (rules (machine f)) n)
    (c : Covered (machine f) g.lower n A) (p : A n → AllKeys (machine f) g.lower)
    (t : Link g T) : Covered (machine f) T (n+1) A := by
  have v := g.previous.1.chain (g.embeds.chain t.ext)
  intro i l a
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with eq|w
  · subst i
    have e := (g.belowAll _).mpr l
    exact ⟨_,v,((g.embeds.chain t.ext).stable e).2.symm.trans g.previous.2,p a⟩
  obtain ⟨U,u,b,k⟩ := c i w a
  exact ⟨U,u.chain v,(v.stable ((g.series.checks.below i).mpr w)).2.symm.trans b,k⟩

theorem provision (g : Back f (rules (machine f)) n)
    (c : Covered (machine f) g.lower n A) (p : A n → AllKeys (machine f) g.lower) :
    ∃ T, Gate (machine f) (rules (machine f)) (n+2) T ∧ Covered (machine f) T (n+1) A := by
  have a : Spine (machine f) (rules (machine f)) (n+1) g.result :=
    .next (.ofPrime (.old g.series)) (g.checks g.sat) g.previous.1 g.previous.2
  obtain ⟨H,t,d,v,r⟩ := Expansion.fixedAux g.embeds g.high.checks
  have b := Spine.next a d (g.embeds.chain t) v
  have z : Link g H := ⟨t,v,r,b⟩
  exact ⟨H,⟨b,f,n,rfl,rfl,g,z⟩,mark g c p z⟩

theorem withGate {C : F 0} (p : SetLogic.Pure C)
    (l : L.length ≤ b) (covers : ∀ i ≤ n, A i → i ∈ L)
    (h : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w) {T},
      Gate (machine f) (rules (machine f)) (n+2) T →
      Covered (machine f) T (n+1) A → TrueIn M C) :
    Provable (theory n b) C := by
  apply withFloor p l covers
  intro D M w f d g s
  obtain ⟨u,c,a⟩ := g.prepare f s
  obtain ⟨T,k,x⟩ := provision u c a
  exact h f k x

end

end Mixed
end UniverseLevels

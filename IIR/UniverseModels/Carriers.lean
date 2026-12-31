module

public import IIR.UniverseModels.Signatures
import all IIR.Upper.Inputs

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch IIR.Reduce.Slice

/-! A signature and its output parameters are interpreted on the outer
table, while the induction over real requests runs on the internal table.
The latter has exactly the same auxiliary judgments. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D} {n : Nat} {f : Frame M w}
variable {T S : Terms M w} {g : Back f (rules (machine f)) n}
variable {r : Levels} {key key' : Key (Digits M w)}
variable {I I' O O' x y z z' : Digits M w}

namespace Link

theorem early (t : Link g T) {j : Nat} (b : j < n+1) :
    ∃ S, Track (machine f) (rules (machine f)) j S ∧ Extends (machine f) S g.room ∧
      Q (machine f) T (tower (machine f) j) = TypeEq (machine f) S := by
  rw [t.view (by omega),g.fullView b]
  have v := g.previous.1.chain g.embeds
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|u
  · have a := (g.belowAll _).mpr b
    exact ⟨_,g.series,v,(g.embeds.stable a).2.symm.trans g.previous.2⟩
  obtain ⟨S,s,y,z⟩ := g.series.lower j u
  exact ⟨S,s,y.chain v,(v.stable ((g.series.checks.below _).mpr u)).2.symm.trans z⟩

theorem inLower (t : Link g T) (h : r.data < n+1)
    (eq : Q (machine f) T (tower (machine f) r.data) = TypeEq (machine f) S) :
    LevelsAt (machine f) T S r.data := by
  intro j b x y p
  rw [← eq]
  exact t.spine.subtype b (by omega) p

theorem fitsAt (t : Link g T) (h : r.i < n+1)
    (lv : LevelsAt (machine f) T S r.data) (p : Ordinary.Univ (machine f) T r.data key.index x) :
    Fits (machine f) g.room S (Schema.packet (machine f) r I O) key := by
  refine ⟨(lv _ (Nat.le_refl _) _ _ p).1,?_⟩
  intro a b q
  change Q (machine f) g.room (tower (machine f) r.i) a b at q
  rw [← g.fullView h,← t.view (by omega)] at q
  exact (lv _ (Carrier.data_le _) _ _ q).1

theorem cheap (t : Link g T) (l : r.data < n+1)
    (range : r.j ≤ r.data ∨ r.i < r.data)
    (a : Schema.Inputs (machine f) T r I I' O O')
    (c : Authorized (machine f) g.room (Schema.packet (machine f) r I O) key)
    (p : Ordinary.Univ (machine f) T r.data key.index x) (z) :
    Ordinary.Univ (machine f) T r.data (key.type (machine f) z) (key.type (machine f) z) := by
  obtain ⟨S,s,v,u⟩ := t.early l
  have lv := t.inLower l u
  have index : Has (machine f) S I := by
    cases e : r.shape with
    | plain => rw [(a.plain e).1];exact s.checks.closed.unit
    | indexed k =>
      exact (lv k (by simp [Levels.data,e];omega) _ _ (a.indexed e).1).1
  have fit := t.fitsAt (I := I) (O := O) (Nat.lt_of_le_of_lt (Carrier.data_le r) l) lv p
  have seen : Has (machine f) S (key.type (machine f) z) := by
    obtain ⟨r₀,d,g₀,j,y,b,m,rfl⟩ := s.present
    rcases range with k|k
    · have q := lowOutput a index (v.chain t.ext) s.checks.sound lv k
      exact output g₀ j b m g.high.basic v c fit y q z
    exact smallEarlier g₀ j y b m g.high.basic v c fit ((s.checks.below _).mpr k) z
  unfold Ordinary.Univ
  rw [u]
  exact ⟨seen,seen,rfl⟩

theorem marked (t : Link g T) (l : r.data < n+1)
    (paid : Thin.StrongAt (machine f) T r.data)
    (c : Authorized (machine f) g.room (Schema.packet (machine f) r I O) key)
    (p : Ordinary.Univ (machine f) T r.data key.index x) (z) :
    Ordinary.Univ (machine f) T r.data (key.type (machine f) z) (key.type (machine f) z) := by
  obtain ⟨S,v,u,a⟩ := paid
  have fit := t.fitsAt (I := I) (O := O) (Nat.lt_of_le_of_lt (Carrier.data_le r) l)
    (t.inLower l u) p
  have seen : Has (machine f) S (key.type (machine f) z) := by
    apply a _ z
    refine ⟨fit.1,?_⟩
    intro h x reached req
    have j : Reached (machine f) g.room key h := by
      unfold Reached Notice
      rw [← t.text]
      exact v.grows reached
    have q := c.look (Core.typedTail g.high c j)
    rcases req with ⟨b,rfl⟩|⟨j,b,rfl⟩
    · obtain ⟨a',_,_,k,_⟩ := headArg q
      exact fit.2 _ _ k
    obtain ⟨a',_,_,_,k,_⟩ := headRec q
    exact fit.2 _ _ k
  unfold Ordinary.Univ
  rw [u]
  exact ⟨seen,seen,rfl⟩

end Link
end

/-! The only non-ordinary request is made when branching and data are
at exactly the same layer and the output is strictly higher. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D} {n : Nat} {f : Frame M w}
variable {T S : Terms M w} {g : Back f (rules (machine f)) n}
variable {r : Levels} {key key' : Key (Digits M w)}
variable {I I' O O' x y z z' : Digits M w}

namespace Link

theorem fee {A : Nat → Prop} (c : Thin.Covered (machine f) T (n+1) A)
    (l : r.top < n+2) (p : Thin.Allowed A r) : Thin.Resources (machine f) T r := by
  have j := Nat.lt_of_le_of_lt (Nat.le_max_right r.data r.sig) l
  have small : r.i < n+1 := by
    unfold Levels.sig at j
    split at j <;> omega
  rcases p with z | u
  · exact .inl z
  by_cases e : r.data < n+1
  · exact .inr (c r.data e u)
  exact .inl (.inr (by omega))

theorem issue (t : Link g T) (cost : Thin.Resources (machine f) T r)
    (l : r.top < n+2) (a : Schema.Inputs (machine f) T r I I' O O')
    (q : Authorized (machine f) g.room (Schema.packet (machine f) r I O) key)
    (idx : Ordinary.Univ (machine f) T r.data key.index x) (z) :
    Ordinary.Univ (machine f) T r.data (key.type (machine f) z) (key.type (machine f) z) := by
  have h := Nat.lt_of_le_of_lt (Nat.le_max_left r.data r.sig) l
  have j := Nat.lt_of_le_of_lt (Nat.le_max_right r.data r.sig) l
  have small : r.i < n+1 := by
    unfold Levels.sig at j
    split at j <;> omega
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|earlier
  · obtain ⟨S,v⟩ := g.get h
    unfold Ordinary.Univ at idx ⊢
    rw [t.view h,v.view] at idx ⊢
    have y : Fits (machine f) g.room S (Schema.packet (machine f) r I O) key := by
      refine ⟨idx.1,?_⟩
      intro u v₀ k
      change Q (machine f) g.room (tower (machine f) r.i) u v₀ at k
      rw [← g.fullView small] at k
      have w := g.ascend (Carrier.data_le r) h k
      rw [v.view] at w
      exact w.1
    have g₀ := v.carrier e small rfl q y z
    exact ⟨g₀,g₀,rfl⟩
  rcases cost with free|paid
  · exact t.cheap earlier free a q idx z
  · exact t.marked earlier paid q idx z

end Link
end

end GeneralIIR.Joint

section
/-! Local issuance for a specific parameter packet. The single point for
substituting a cheaper lower-level allocator is Link.formed. -/
recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Gate,
  IIR.Table.Series.checks => GeneralIIR.Joint.Gate.checks,
  IIR.Table.Series.subtype => GeneralIIR.Joint.Gate.subtype,
  IIR.Ordinary.encode_unit => GeneralIIR.Joint.Ambient.encode_unit,
  IIR.Schema.sig_form => GeneralIIR.Joint.Open.sig_form,
  IIR.Schema.bind_index => GeneralIIR.Joint.Open.bind_index
] [
  IIR.Carrier.index_level => GeneralIIR.Joint.Open.index_level,
  IIR.Carrier.fam_form => GeneralIIR.Joint.Open.fam_form
]

open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Schema IIR.Ordinary IIR.Carrier
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {T : Terms M w} {n d l : Nat} {f : Frame M w}
variable {g : Back f (rules (machine f)) n} {c : Params (Digits M w)}
variable {r : Levels} {I I' O O' e e' x y z z' a b i j v v' : Digits M w}
variable {p : Key (Digits M w)}

abbrev Coverage {A : Type} (m : Machine A) (T : Predicate A) (r : Levels) := Thin.Resources m T r

namespace Link
variable (t : Link g T)
include t
theorem gate : Gate (machine f) (rules (machine f)) (n+2) T :=
  ⟨t.spine,f,n,rfl,rfl,g,t⟩

theorem widen {l r : Option (Digits M w)} {R}
    (a : Describes (machine f) g.room l r R) :
    Describes (machine f) T l r R := by
  obtain ⟨i,j,v,u,d,c⟩ := a
  exact ⟨i,j,v,u,Stable.eq t.ext.stable d,(t.ext.stable d.1).2.symm.trans c⟩

theorem clan (r : Levels) (I x z : Digits M w) :
    Clan (machine f) T r I x z = Clan (machine f) g.room r I x z := by
  funext a b
  exact congrFun t.text _

theorem pay (p : Key (Digits M w)) (x z : Digits M w) :
    Pay (machine f) T p x z = Pay (machine f) g.room p x z := by
  funext a b
  exact congrFun t.text _

theorem related (l : r.top < n+2) (a : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) :
    Allied (machine f) g.room (packet (machine f) r I O)
      (key (machine f) r I x) (key (machine f) r I' y) := by
  have law := supports (machine f) (payloads (machine f))
  have v := Core.signaturePer g.high law (t.inward (Open.high t.gate law l a))
  have u : Sig (machine f) g.room (packet (machine f) r I O) x y := by
    rw [← t.sig];exact b
  refine ⟨Core.authorized g.high (v.left u) rfl,?_,rfl,u⟩
  exact (t.decode (Open.index_level t.gate l a)).2.2.symm

theorem index (l : r.top < n+2) (a : Inputs (machine f) T r I I' O O') :
    Q (machine f) T I = Q (machine f) g.room I :=
  (t.ext.stable (t.decode (Open.index_level t.gate l a)).1).2.symm

theorem output (l : r.top < n+2) (a : Inputs (machine f) T r I I' O O')
    (k : Q (machine f) T I z z') :
    Out (machine f) T r O z = Out (machine f) g.room r O z := by
  have e := t.inward (Open.high t.gate (supports ..) l a)
  rw [t.index l a] at k
  exact ((Stable.align t.ext.stable e.1).output k).symm

theorem formed (_cost : Coverage (machine f) T r)
    (l : r.top < n+2) (_a : Inputs (machine f) T r I I' O O')
    (q : Authorized (machine f) g.room (packet (machine f) r I O) p)
    (idx : Univ (machine f) T r.data p.index b) (z) :
    Univ (machine f) T r.data (p.type (machine f) z) (p.type (machine f) z) := by
  exact t.issue _cost l _a q idx z

theorem low (cost : Coverage (machine f) T r)
    (l : r.top < n+2) (a : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z') :
    Univ (machine f) T r.data
      ((key (machine f) r I x).type (machine f) z)
      ((key (machine f) r I' y).type (machine f) z') := by
  have h := Nat.lt_of_le_of_lt (Nat.le_max_left r.data r.sig) l
  have al := t.related l a b
  have idx := Open.index_level t.gate l a
  have u := (t.gate.checks.sound ((t.gate.usable _ h).1)).rev idx
  have c := t.formed cost l a al.first idx z
  have d := t.formed cost l a al.reverse.first u z'
  obtain ⟨S,v⟩ := g.get h
  unfold Univ at c d ⊢
  rw [t.view h, v.view] at c d ⊢
  rw [t.index l a] at k
  refine ⟨c.1,d.1,?_⟩
  rw [(v.extend.stable c.1).2,(v.extend.stable d.1).2]
  exact (Core.carrierEq g.high al k (v.extend.grows c.1) (v.extend.grows d.1)).2.2

theorem basis (cost : Coverage (machine f) T r)
    (l : r.top < n+2) (a : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) :
    Basis (machine f) g.room r I I' O x y := by
  have h := t.related l a b
  refine ⟨h,mode fun q => (a.plain q).1,mode fun q => (a.plain q).2.1,
    t.decode (Open.index_level t.gate l a),?_,
    Core.closedCarrier g.high _,Core.arrangement g.high _,
    Core.reads g.high h.first,Core.samePay g.high h.first⟩
  intro z z' k
  have w := t.decode (t.low cost l a b (by rw [t.index l a]; exact k))
  exact ⟨_,_,rfl,rfl,w,Core.readCarrier g.high w.1⟩
end Link

namespace Open
variable (s : Gate (machine f) (rules (machine f)) n T)
include s
theorem low (cost : Coverage (machine f) T r)
    (l : r.top < n) (a : Inputs (machine f) T r I I' O O')
    (b : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z') :
    Univ (machine f) T r.data
      ((key (machine f) r I x).type (machine f) z)
      ((key (machine f) r I' y).type (machine f) z') := by
  obtain ⟨u,rfl,g,t⟩ := s.actual
  exact t.low cost l a b k

theorem outputs (l : r.top < n) (a₀ : Inputs (machine f) T r I I' O O')
    (d : Codes (machine f) T r I O x y) (k : Q (machine f) T I z z')
    (h : Clan (machine f) T r I x z a b) :
    LiftRel (Out (machine f) T r O z)
      ((machine f).ap (Realize.D (machine f) x) a) ((machine f).ap (Realize.D (machine f) y) b) := by
  obtain ⟨u,rfl,g,t⟩ := s.actual
  have al := t.related l a₀ d
  rw [t.clan] at h
  rw [t.output l a₀ k]
  exact (Core.decodeNode g.high al.first h).2 _ _ al.first.root al.4
end Open
end
end GeneralIIR.Joint

end

/-! Rechecked from IIR.ThinForms. Parameterized issuance still costs
only the requested data level. Auxiliary judgments are read in R. -/
namespace IIR
namespace Carrier
open GeneralIIR.Joint
open Table Write IIR.Ordinary IIR.Schema
open SetLogic SetLogic.PR Numeric Realize
variable {n d l : Nat} {p : Write.Params} {r : Levels} {S X Z P D₀ : Term}
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Gate (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' u u' B B' : Digits M w}

section
variable (cost : Coverage (machine f) T p.r)
variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')
include s cost l₀ a₀ k t t'

theorem Root.inputJointCap :
    Form (machine f) T d e e' (p.input S Z) (Clan (machine f) T p.r I x z) :=
by
  obtain ⟨j,rfl,g,u⟩ := s.actual
  rw [u.clan]
  rw [u.index l₀ a₀.data.args] at k
  apply u.widen
  exact Core.inputForm g.high (u.basis cost l₀ a₀.data.args a₀.valid) rfl
    (ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left)
    (ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right)
    a₀.left.now a₀.right.now (fun _ => t.now) (fun _ => t'.now) k

theorem Root.familyJointCap :
    Form (machine f) T d e e' (p.atIndex (p.family S) Z) (Clan (machine f) T p.r I x z) := by
  obtain ⟨j₀,rfl,g₀,u₀⟩ := s.actual
  have b := u₀.basis cost l₀ a₀.data.args a₀.valid
  rw [u₀.clan]
  have k₀ := k
  rw [u₀.index l₀ a₀.data.args] at k₀
  have l := ready (exactMachine f) a₀.data.left (fun g => (a₀.data.args.plain g).1) a₀.left
  have r := ready (exactMachine f) a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨u,h,j⟩ := l.atFam
  obtain ⟨v,h',j'⟩ := r.atFam
  apply Form.intro
  cases sh : p.r.shape with
  | plain =>
    obtain ⟨rfl,rfl⟩ := Open.index_unique s a₀.data.args sh k
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh,h.now,h'.now,j,j']
    exact u₀.widen (b.domain _ _ k₀)
  | indexed _ =>
    simp only [Evaluate.AtFam,sh] at j j'
    simp only [Write.Params.atIndex,sh]
    rw [eval_call (exactMachine f) h.now t.now,eval_call (exactMachine f) h'.now t'.now,j,j']
    exact u₀.widen (b.domain _ _ k₀)

end

section
variable (cost : Coverage (machine f) T r)
include s cost

theorem fam_validJointCap (l : r.top < n) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).Equal Γ (.const (.fam r)) (.const (.fam r))
      (Symbol.fam r).type := by
  apply Ambient.constant s (exactMachine f) (b := .fam r)
    (R := Parameters (machine f) T r (Fams (machine f) T r))
  · intro e e'
    apply Open.parameters_form s (exactMachine f) l (k := fun p => p.sig ⟶ p.bindIx fun _ => U p.r.data)
    intro I I' O O' z
    have k := Open.fam_form s (by rw [fields_levels]; exact l)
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
    have p₀ := Open.index_zero s t rfl
    have p₁ := Open.low s (I := pt (machine f)) (I' := pt (machine f))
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
  exact Open.low s cost l (r := ⟨.indexed k,i,j⟩) (I := I) (I' := I') (O := O) (O' := O') ⟨t,u⟩ h w

end

section
variable (cost : Coverage (machine f) T p.r)
include s cost

theorem intro_formJointCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (introduceType p) (Introduce (machine f) T p.r I O) := by
  unfold Introduce introduceType
  apply Form.prod (exactMachine f) s.checks (Open.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Open.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.inputJointCap s cost l k a a')
  intro w w' _
  exact (j.next w w').familyJointCap s cost l k (a.next _) (a'.next _)

theorem out_formJointCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (decodeType p) (Decode (machine f) T p.r I O) := by
  unfold Decode decodeType
  apply Form.prod (exactMachine f) s.checks (Open.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Open.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.familyJointCap s cost l k a a')
  intro w w' _
  exact Open.output_form s (j.data.next w w') k (a.next _) (a'.next _)

end

section
variable (cost : Coverage (machine f) T r)
include s cost

theorem intro_validJointCap (l : r.top < n) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).Equal Γ (.const (.intro r)) (.const (.intro r))
      (Symbol.intro r).type := by
  apply Ambient.constant s (exactMachine f) (b := .intro r)
    (R := Parameters (machine f) T r (Introduce (machine f) T r))
  · intro e e'
    apply Open.parameters_form s (exactMachine f) l (k := introduceType)
    intro I I' O O' z
    have k := intro_formJointCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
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

theorem out_validJointCap (l : r.top < n) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).Equal Γ (.const (.out r)) (.const (.out r))
      (Symbol.out r).type := by
  apply Ambient.constant s (exactMachine f) (b := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply Open.parameters_form s (exactMachine f) l (k := decodeType)
    intro I I' O O' z
    have k := out_formJointCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) z)
    rw [fields_levels] at k
    exact k
  apply dropped (r := r)
  intro I I' O O' g x y d
  cases sh : r.shape with
  | plain =>
    simp only [sh,out_plain,lifted,Schema.Indexed]
    exact fun _ _ => Open.outputs s l g d (Open.index_zero s g sh)
  | indexed k =>
    simp only [sh,out_index,lifted,Schema.Indexed]
    intro z z' k₀
    rw [out_end,out_end,lifted]
    exact fun _ _ => Open.outputs s l g d k₀

end

section
variable (cost : Coverage (machine f) T p.r)
include s cost

theorem output_formJointCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Form (machine f) T d e e' (outputTail p).ty (Decode (machine f) T p.r I O) := by
  rw [output_ty]
  unfold Decode outputType
  apply Form.prod (exactMachine f) s.checks (Open.sig_form s (supports ..) l g)
  intro x y h
  have b := root (exactMachine f) g h
  apply Open.bind_index s b.data
  intro i u v t z z' p₀ p₁ a a' k
  have j := b.later p₀ p₁
  apply Form.prod (exactMachine f) s.checks (j.inputJointCap s cost l k a a')
  intro w w' _
  exact Open.output_form s (j.data.next w w') k (a.next _) (a'.next _)

end

section
variable (cost : Coverage (machine f) T p.r)
variable (l₀ : p.r.top < n) (a₀ : Root (machine f) T d e e' p I I' O O' S x y)
variable (k : Q (machine f) T I z z')
variable (t : Present (machine f) d e Z z) (t' : Present (machine f) d e' Z z')
include s cost l₀ a₀ k t t'

theorem Root.betaJointCap (u : Present (machine f) d e X a) (v : Present (machine f) d e' X b)
    (j : Clan (machine f) T p.r I x z a b) :
    LiftRel (Out (machine f) T p.r O z)
      (Eval (machine f) d e (outputBody p S Z X).lhs)
      (Eval (machine f) d e' (outputBody p S Z X).rhs) := by
  have h : (machine f).Exact := exactMachine f
  obtain ⟨j₀',rfl,c₀,g⟩ := s.actual
  have r := g.basis cost l₀ a₀.data.args a₀.valid
  rw [g.output l₀ a₀.data.args k]
  rw [g.clan] at j
  rw [g.index l₀ a₀.data.args] at k
  have w := ready h a₀.data.right (fun g => (a₀.data.args.plain g).2.1) a₀.right
  obtain ⟨F,l,q⟩ := Evaluate.extractF h w r.other a₀.right.now
  have j₀ := left_output h a₀.data.left a₀.left t u
  have i : Eval (machine f) d e' (outputBody p S Z X).rhs =
      runAt (machine f) p.r.shape F y z' b :=
    Evaluate.applicationIx h (p := p) (Z := Z) (z := z') l (fun _ => t'.now) v.now
  have g₀ := Core.outputAgreement c₀.high r (z := z) (z' := z') q k j
  have g₁ : LiftRel (Out (machine f) c₀.room p.r O z)
      ((machine f).ap (Realize.D (machine f) x) a)
      (runAt (machine f) p.r.shape F y z' b) := g₀
  exact combine j₀ i g₁

end

section
variable (cost : Coverage (machine f) T p.r)
include s cost

theorem output_relatedJointCap (l : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    LiftRel (Decode (machine f) T p.r I O)
      (Eval (machine f) d e (outputTail p).lhs) (Eval (machine f) d e' (outputTail p).rhs) := by
  unfold Decode outputTail
  simp only [Write.bind]
  apply relate_lam (exactMachine f)
  intro x y b
  have a := root (exactMachine f) g b
  apply Open.index_related s a.data
  intro i u v t z z' k k' l₁ l₂ w
  dsimp only
  apply relate_lam (exactMachine f)
  intro r r' j
  exact ((a.later k k').next r r').betaJointCap s cost l w (l₁.next _) (l₂.next _)
    (Present.last (exactMachine f)) (Present.last (exactMachine f)) j

end

section
variable (cost : Coverage (machine f) T r)
include s cost

theorem out_betaJointCap (l : r.top < n) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).trueAt ((Rule.out r).law.goal Γ) := by
  apply Ambient.equation s (exactMachine f) (r := .out r)
    (R := Parameters (machine f) T r (Decode (machine f) T r))
  · intro e e'
    apply Open.over_form s (exactMachine f) l (k := outputTail)
    intro I I' O O' t
    have v := output_formJointCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
      (data (e := e) (f := e') (exactMachine f) t)
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := outputTail)
  intro I I' O O' t
  have v := output_relatedJointCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact l)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end

end Carrier
end IIR

section
/-! Internalize a motive over the actual carrier, and transport its entire
algebra on the hypotheses computed in the internal cut. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Schema IIR.Ordinary IIR.Carrier

noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {T : Terms M w} {n d l : Nat} {f : Frame M w}
variable {g : Back f (rules (machine f)) n} {c : Params (Digits M w)}
variable {r : Levels} {I I' O O' e e' x y z z' a b i j v v' : Digits M w}
variable {p : Key (Digits M w)}

namespace Link
open Realize
variable {u u' B B' : Digits M w}
variable (t : Link g T) (w₀ : Basis (machine f) g.room r I I' O x y)
include t w₀

theorem indexEq : Q (machine f) g.room I = Q (machine f) T I :=
  (t.ext.stable w₀.index.1).2

omit t in
theorem isZero (k : Q (machine f) g.room I z z') (sh : r.shape = .plain) :
    z = (machine f).zero := by
  have e := (w₀.indexOf_eq g.high.checks (z := z) (z' := z') k).1
  rw [sh] at e
  exact e.symm

theorem respects (u₀ : Predicates (machine f) T r l I x u u') :
    Respects (machine f) g.room (packet (machine f) r I O) (key (machine f) r I x)
      (handler (machine f) r.shape u) (handler (machine f) r.shape u') := by
  intro i j a b k v
  have h := readIndexed (r := r) (x := x) (T := T)
    (fun _ _ _ => Univ (machine f) T l) (z := i) (z' := j) (I := I)
    (by rw [← t.indexEq w₀]; exact k) (by rw [t.clan]; exact v)
    (isZero w₀ (z' := j) k) u₀
  obtain ⟨s,e,a,b,q⟩ := h
  exact ⟨s,e,a,b,t.decode q⟩

variable (u₀ : Predicates (machine f) T r l I x u u')
include u₀

theorem instEq (q : Q (machine f) g.room I i j) (v : Clan (machine f) g.room r I x i a b) :
    IIR.Carrier.inst (machine f) T r u i a = IIR.Carrier.inst (machine f) g.room r u i a :=
  (t.widen (interpreted (t.respects w₀ u₀ i j a b q v))).through

theorem hypEq (q : Q (machine f) g.room I i j) (v : Clan (machine f) g.room r I x i a b) :
    Hyp (machine f) T r.shape (auxHyp (exactMachine f) r I x u) x i a =
      Hyp (machine f) g.room r.shape (auxHyp (exactMachine f) r I x u) x i a := by
  have c := Evaluate.canonical_ok (exactMachine f) r.shape (key (machine f) r I x) u
  have c' := Evaluate.canonical_ok (exactMachine f) r.shape (key (machine f) r I' y) u'
  have d := Core.hypDescribes g.high w₀ (t.respects w₀ u₀) c c' c
      (z := i) (z' := j) q v
  exact (t.widen d).through

theorem admissible (k : Algebras (exactMachine f) T r I x u B B') :
    Admissible (machine f) g.room (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') := by
  intro i j a b q v
  have e := readIndexed (r := r) (x := x) (z := i) (z' := j) (I := I) (T := T)
    (fun z a _ => Maps (machine f)
      (Hyp (machine f) T r.shape (auxHyp (exactMachine f) r I x u) x z a)
      (IIR.Carrier.inst (machine f) T r u z a)) (a := a) (b := b)
      (by rw [← t.indexEq w₀]; exact q) (by rw [t.clan];exact v)
      (isZero w₀ (z' := j) q) k
  rw [t.hypEq w₀ u₀ (j := j) (b := b) q v,t.instEq w₀ u₀ (j := j) (b := b) q v] at e
  exact e

theorem together (b₀ : Per (Algebras (exactMachine f) T r I x u))
    (k : Algebras (exactMachine f) T r I x u B B') :
    Together (machine f) g.room (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') :=
  ⟨t.admissible w₀ u₀ (b₀.left k),t.admissible w₀ u₀ k,t.admissible w₀ u₀ (b₀.rev k),
    t.admissible w₀ u₀ (b₀.right k)⟩

end Link
end

end GeneralIIR.Joint

end

/-! Adapted from IIR.ThinElimination. Motives and methods are tested
on the outer table but elimination and computation occur at the internal cut. -/
namespace IIR
namespace Carrier
open GeneralIIR.Joint
open Table Write IIR.Ordinary IIR.Schema
open SetLogic SetLogic.PR Numeric Realize
variable {n d l : Nat} {p : Write.Params} {r : Levels} {S X Z P D₀ : Term}
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Gate (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' u u' B B' : Digits M w}

section
variable (cost : Coverage (machine f) T p.r)
include s cost

theorem Root.predicateJointCap (h : p.r.top < n) (i : l < n)
    (t : Root (machine f) T d e e' p I I' O O' S x y) :
    Form (machine f) T d e e' (p.predType l (p.family S)) (Predicates (machine f) T p.r l I x) := by
  unfold Predicates Write.Params.predType
  apply Open.bind_index s t.data
  intro j u v Z z z' k k' a a' q
  apply Form.prod (exactMachine f) s.checks ((t.later k k').familyJointCap s cost h q a a')
  exact fun _ _ _ => Form.level s.checks i

end

section
variable (cost : Coverage (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)
include s cost l₀ t k h h' q q' v₀

theorem Focus.hypothesesJointCap :
    Form (machine f) T d e e' (p.hypotheses l (p.family S) (p.out S) S P Z X)
      (Hyp (machine f) T p.r.shape (auxHyp (exactMachine f) p.r I x u) x z a) := by
  have ex : (machine f).Exact := exactMachine f
  have g := t.atRoot.data
  obtain ⟨n₁,rfl,g₁,link⟩ := s.actual
  have w := link.basis cost l₀ g.args t.atRoot.valid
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
  rw [← link.indexEq w] at k
  rw [link.clan] at v₀
  rw [link.hypEq w t.pred k v₀]
  exact link.widen (Core.hypDescribes g₁.high w (link.respects w t.pred) l' r'
    (Evaluate.canonical_ok ex ..) (z := z) (z' := z') k v₀)

theorem Focus.resultJointCap :
    Form (machine f) T d e e' (p.atIndex P Z ⬝ X) (inst (machine f) T p.r u z a) := by
  obtain ⟨n₁,rfl,g₁,link⟩ := s.actual
  have w := link.basis cost l₀ t.atRoot.data.args t.atRoot.valid
  apply Form.intro
  rw [applied (exactMachine f) t.left h q,applied (exactMachine f) t.right h' q']
  rw [← link.indexEq w] at k
  rw [link.clan] at v₀
  rw [link.instEq w t.pred k v₀]
  exact link.widen (interpreted (link.respects w t.pred z z' a b k v₀))

end

section
variable (cost : Coverage (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
include s cost l₀ t

theorem Focus.algebraJointCap :
    Form (machine f) T d e e' (p.algebra l S P) (Algebras (exactMachine f) T p.r I x u) := by
  unfold Algebras Write.Params.algebra
  apply Open.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.inputJointCap s cost l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  apply Form.prod ex s.checks (c.hypothesesJointCap s cost l₀ h (a.next _) (a'.next _)
    (Present.last ex) (Present.last ex) l)
  intro v v' _
  have q := introduce ex c.atRoot.data.left c.atRoot.left (a.next w) (Present.last ex)
  have q' := introduce ex c.atRoot.data.right c.atRoot.right (a'.next w') (Present.last ex)
  exact (c.next v v').resultJointCap s cost l₀ h ((a.next _).next _) ((a'.next _).next _)
    (q.next _) (q'.next _) l

theorem Focus.sectionTypeJointCap :
    Form (machine f) T d e e' (p.sectionType (p.family S) P) (Sections (machine f) T p.r I x u) := by
  unfold Sections Write.Params.sectionType
  apply Open.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.familyJointCap s cost l₀ h a a')
  intro w w' l
  exact (b.next w w').resultJointCap s cost l₀ h (a.next _) (a'.next _) (Present.last (exactMachine f))
    (Present.last (exactMachine f)) l

theorem Focus.sectionAtInputJointCap :
    Form (machine f) T d e e' (p.bindIx fun z => pi (p.input S z) fun x =>
      p.atIndex P z ⬝ p.intro S z x) (Sections (machine f) T p.r I x u) := by
  unfold Sections
  apply Open.bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.inputJointCap s cost l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  exact c.resultJointCap s cost l₀ h (a.next _) (a'.next _)
    (introduce ex c.atRoot.data.left c.atRoot.left (a.next _) (Present.last ex))
    (introduce ex c.atRoot.data.right c.atRoot.right (a'.next _) (Present.last ex)) l

end

section
variable (cost : Coverage (machine f) T p.r)
variable (h : p.r.top < n) (hi : l < n) (z₀ : Data (machine f) T d e e' p I I' O O')
include s cost h hi z₀

theorem both_formsJointCap :
    let E := Eliminates (exactMachine f) T p.r l I O
    Form (machine f) T d e e' (p.elimType l) E ∧
      Form (machine f) T d e e' (elimTail l p).ty E := by
  rw [elim_ty]
  unfold Eliminates Write.Params.elimType elimInput
  constructor <;> apply Form.prod (exactMachine f) s.checks (Open.sig_form s (supports ..) h z₀) <;>
    intro x y g <;> have q := root (exactMachine f) z₀ g <;>
    apply Form.prod (exactMachine f) s.checks (q.predicateJointCap s cost h hi) <;>
    intro u u' o <;> have t := focus (exactMachine f) q o <;>
    apply Form.prod (exactMachine f) s.checks (t.algebraJointCap s cost h) <;> intro b b' _
  · exact (t.next b b').sectionTypeJointCap s cost h
  exact (t.next b b').sectionAtInputJointCap s cost h

end

section
variable (cost : Coverage (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
include s cost l₀ t

theorem Focus.methodsJointCap (b₀ : Algebras (exactMachine f) T p.r I x u B B') :
    Sections (machine f) T p.r I x u
      (eliminator (machine f) p.r.shape x (handler (machine f) p.r.shape B))
      (eliminator (machine f) p.r.shape y (handler (machine f) p.r.shape B')) := by
  obtain ⟨n₁,rfl,g₁,link⟩ := s.actual
  have h := link.basis cost l₀ t.atRoot.data.args t.atRoot.valid
  have ht := link.together h t.pred ((t.algebraJointCap s cost l₀).per s.checks) b₀
  have step (i j a b : Digits M w) (k : Q (machine f) T I i j)
      (v : Clan (machine f) T p.r I x i a b) :
      LiftRel (inst (machine f) T p.r u i a)
        (image (machine f) (G (machine f) x (handler (machine f) p.r.shape B)) i a)
        (image (machine f) (G (machine f) y (handler (machine f) p.r.shape B')) j b) :=
  by
    rw [← link.indexEq h] at k
    rw [link.clan] at v
    rw [link.instEq h t.pred k v]
    exact Core.sections g₁.high h (link.respects h t.pred) (Evaluate.canonical_ok (exactMachine f) ..)
      ht (z := i) (z' := j) k v
  have ex : (machine f).Exact := exactMachine f
  cases sh : p.r.shape with
  | plain =>
    simp only [Sections,Schema.Indexed,sh,eliminator]
    intro a b v
    have w := step _ _ _ _ (Open.index_zero s t.atRoot.data.args sh) v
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
variable (cost : Coverage (machine f) T p.r)
variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)
include s cost l₀ t k h h' q q' v₀

theorem Focus.betaJointCap (a₀ : Present (machine f) d e D₀ B)
    (a₁ : Present (machine f) d e' D₀ B')
    (g : Algebras (exactMachine f) T p.r I x u B B') :
    LiftRel (inst (machine f) T p.r u z a)
      (Eval (machine f) d e (elimBody p l S P D₀ Z X).lhs)
      (Eval (machine f) d e' (elimBody p l S P D₀ Z X).rhs) := by
  have ex : (machine f).Exact := exactMachine f
  have r := t.atRoot
  obtain ⟨n₁,rfl,g₁,link⟩ := s.actual
  have w := link.basis cost l₀ r.data.args r.valid
  have ht := link.together w t.pred ((t.algebraJointCap s cost l₀).per s.checks) g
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
  rw [← link.indexEq w] at k
  rw [link.clan] at v₀
  rw [link.instEq w t.pred k v₀]
  have v := Core.computation g₁.high w (link.respects w t.pred)
    (Evaluate.canonical_ok ex ..) ht code (z := z) (z' := z') k v₀
  exact combine l₂ r₂ v

end

section
variable (cost : Coverage (machine f) T p.r)
include s cost

theorem elim_relationJointCap (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
    Eliminates (exactMachine f) T p.r l I O
      (elimCore (machine f) p.r.shape) (elimCore (machine f) p.r.shape) := by
  intro x y v
  rw [elim_signature,elim_signature,lifted]
  intro u u' h
  rw [elim_motive,elim_motive,lifted]
  intro b b' k
  rw [actAt (exactMachine f),actAt (exactMachine f),lifted]
  exact (focus (exactMachine f) (root (exactMachine f) g v) h).methodsJointCap s cost q k

end

section
variable (cost : Coverage (machine f) T r)
include s cost

theorem elim_validJointCap (h : r.top < n) (k : l < n) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).Equal Γ (.const (.elim r l)) (.const (.elim r l))
      (Symbol.elim r l).type := by
  apply Ambient.constant s (exactMachine f) (b := .elim r l)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r l))
  · intro e e'
    apply Open.parameters_form s (exactMachine f) h (k := fun p => p.elimType l)
    intro I I' O O' z
    have v := (both_formsJointCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) z)).1
    rw [fields_levels] at v
    exact v
  apply dropped (r := r)
  intro I I' O O' g
  have v := elim_relationJointCap s (by rw [fields_levels]; exact cost) (l := l) (by rw [fields_levels]; exact h)
    (data (e := (machine f).zero) (f := (machine f).zero) (exactMachine f) g)
  rw [fields_levels] at v
  exact v

end

section
variable (cost : Coverage (machine f) T p.r)
include s cost

theorem elim_relatedJointCap (q : p.r.top < n) (g : Data (machine f) T d e e' p I I' O O') :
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
  apply Open.index_related s r.atRoot.data
  intro i e e' Z z z' a a' c c' w
  dsimp only
  apply relate_lam ex
  intro j j' o
  exact ((r.later a a').next j j').betaJointCap s cost q w (c.next _) (c'.next _)
    (Present.last ex) (Present.last ex) o
    (((Present.last ex).later a).next j) (((Present.last ex).later a').next j') k

end

section
variable (cost : Coverage (machine f) T r)
include s cost

theorem elim_betaJointCap (h : r.top < n) (k : l < n) (Γ : Ctx) :
    (Ambient.target s (exactMachine f)).trueAt ((Rule.elim r l).law.goal Γ) := by
  apply Ambient.equation s (exactMachine f) (r := .elim r l)
    (R := Parameters (machine f) T r (Eliminates (exactMachine f) T r l))
  · intro e e'
    apply Open.over_form s (exactMachine f) h (k := elimTail l)
    intro I I' O O' t
    have v := (both_formsJointCap s (by rw [fields_levels]; exact cost) (by rw [fields_levels]; exact h) k
      (data (e := e) (f := e') (exactMachine f) t)).2
    rw [fields_levels] at v
    exact v
  intro e e'
  apply over_related (exactMachine f) (r := r) (k := elimTail l)
  intro I I' O O' t
  have v := elim_relatedJointCap s (by rw [fields_levels]; exact cost) (l := l) (by rw [fields_levels]; exact h)
    (data (e := e) (f := e') (exactMachine f) t)
  rw [fields_levels] at v
  exact v

end

end Carrier
end IIR

/-! Combine first-class signatures with the base type theory to interpret each
well-typed judgement along the given list of levels. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open IIR IIR.Thin
open Table SetLogic SetLogic.PR Numeric IIR.Carrier IIR.Ordinary IIR.Schema
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {n : Nat} {F : Nat → Prop}

theorem laws (s : Gate (machine f) (rules (machine f)) n T)
    (cover : ∀ r : Levels, r.top < n → Thin.Allowed F r → Coverage (machine f) T r) :
    Thin.Laws F (Ambient.target s (exactMachine f)) (n+1) where
  levels _ l := s.built.level (Nat.lt_succ_of_le l)
  products _ _ l := s.built.piForm (exactMachine f) _ (Nat.lt_succ_of_le l)
  functions i _ := s.built.piIntro (exactMachine f) (Realize.code _) i
  symbols b p h Γ := by
    by_cases a : IIR.Ordinary.standard b
    · exact Base.symbols s.built (exactMachine f) b a h Γ
    by_cases e : isSymbol b
    · exact Open.symbols s (Table.supports ..) b e h Γ
    cases b <;> simp only [IIR.Ordinary.standard,isSymbol,not_true_eq_false] at a e <;> try contradiction
    all_goals simp only [Symbol.cut] at h
    case fam r => exact fam_validJointCap s (cover r (by omega) p) (by omega) Γ
    case intro r => exact intro_validJointCap s (cover r (by omega) p) (by omega) Γ
    case out r => exact out_validJointCap s (cover r (by omega) p) (by omega) Γ
    case elim r l => exact elim_validJointCap s (cover r (by omega) p) (by omega) (by omega) Γ
  equations b p h Γ := by
    by_cases a : computational b
    · exact Base.equations s.built (exactMachine f) b a h Γ
    by_cases e : isRule b
    · exact Open.equations s (Table.supports ..) b e h Γ
    cases b <;> simp only [computational,isRule,not_true_eq_false] at a e <;> try contradiction
    all_goals simp only [Rule.cut] at h
    case out r => exact out_betaJointCap s (cover r (by omega) p) (by omega) Γ
    case elim r l => exact elim_betaJointCap s (cover r (by omega) p) (by omega) (by omega) Γ

theorem jointLaws (s : Gate (machine f) (rules (machine f)) (n+2) T)
    (c : Covered (machine f) T (n+1) F) :
    Thin.Laws F (Ambient.target s (exactMachine f)) ((n+2)+1) :=
  laws s fun _ l p => Link.fee c l p

end GeneralIIR.Joint

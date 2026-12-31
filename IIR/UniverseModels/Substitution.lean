module

public import IIR.UniverseModels.Charts
import all IIR.Upper.Booleans
import all IIR.Upper.DependentPairs
import all IIR.Upper.Equality
import all IIR.Upper.Signatures
import all IIR.Upper.Syntax
import all IIR.Upper.Universes

@[expose] public section

set_option autoImplicit false

section
/-! External closure with the same permanent, single-registration
reading of each ordinary type as in the internal tables. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint.Expansion
open IIR IIR.Table
noncomputable section
variable {A : Type} {m : Machine A} {T U V : Predicate A} {p : Rules A} {n : Nat}

structure Legal (m : Machine A) (p : Rules A) (n : Nat) (T : Predicate A) : Prop where
  clean : Clean m T
  sound : Sound m T
  origin : Witness m T p
  below : ∀ j, Has m T (tower m j) ↔ j < n

def add (m : Machine A) (p : Rules A) (T : Predicate A) :=
  Table.join T (new m (Table.base m p) T)

theorem grow (m : Machine A) (p : Rules A) (T : Predicate A) : Extends m T (add m p T) :=
  ⟨stableNew m (Table.base m p) T,fun h => .inl h⟩

theorem now {a : A} (h : Legal m p n T)
    (q : Has m (new m (Table.base m p) T) a) :
    Q m (add m p T) a = (Table.base m p).relation T a := by
  have b := (badgeNew ..).mp q
  funext x y
  change (Q m T a x y ∨ Q m (new m (Table.base m p) T) a x y) = _
  rw [edgeNew]
  exact propext ⟨fun z => z.elim (fun e => (b.1 (h.clean e)).elim) And.right,
    fun v => .inr ⟨b,v⟩⟩

theorem Legal.succ (h : Legal m p n T) : Legal m p n (add m p T) := by
  have e := grow m p T
  constructor
  · rintro a x y (z|z)
    · exact e.grows (h.clean z)
    exact Or.inr (cleanNew _ _ _ z)
  · rintro a (v|v)
    · rw [← (e.stable (a := a) v).2];exact h.sound v
    rw [now h (a := a) v]
    exact ((badgeNew ..).mp v).2.2
  · rintro a t (v|v)
    · obtain ⟨S,j,s,k⟩ := h.origin a t v
      exact ⟨S,Stable.chain j e.stable,s,(e.stable (a := a) v).2.symm.trans k⟩
    exact ⟨T,e.stable,((badgeNew ..).mp v).2.1,now h v⟩
  · intro i
    refine ⟨?_,fun x => e.grows ((h.below _).mpr x)⟩
    rintro (v|v)
    · exact (h.below i).mp v
    exact (noTower m p T i ((badgeNew ..).mp v).2.1).elim

theorem Legal.keep (h : Legal m p n T) (u : Chain m T (add m p) U) :
    Legal m p n U := by
  induction u with
  | first => exact h
  | next _ ih => exact ih.succ
  | limit f yes _ e ih =>
    constructor
    · rintro a x y ⟨S,s,b⟩
      exact ⟨S,s,(ih S s).clean b⟩
    · rintro a ⟨S,s,b⟩
      rw [← ((e S s).stable (a := a) b).2]
      exact (ih S s).sound b
    · rintro a t ⟨S,s,b⟩
      obtain ⟨R,j,v,l⟩ := (ih S s).origin a t b
      exact ⟨R,Stable.chain j (e S s).stable,v,((e S s).stable (a := a) b).2.symm.trans l⟩
    · intro i
      obtain ⟨S,s⟩ := yes
      refine ⟨?_,fun x => ⟨S,s,((ih S s).below _).mpr x⟩⟩
      rintro ⟨R,r,b⟩
      exact ((ih R r).below _).mp b

theorem fixedHas {a : A} (e : add m p T = T) (g : Grants (Table.base m p) T a) :
    Has m T a := by
  by_cases h : Has m T a
  · exact h
  rw [← e]
  exact Or.inr ((badgeNew ..).mpr ⟨h,g⟩)

theorem fixedClosed (e : add m p T = T) (h : Legal m p n T) :
    Closed m T where
  unit := by
    apply fixedHas e
    rw [Grants,ptRel]
    exact ⟨ptYes .., single _⟩
  bit := by
    apply fixedHas e
    rw [Grants,twoRel]
    exact ⟨twoYes ..,boolPer _⟩
  product z := by
    apply fixedHas e
    rw [Grants,arrowRel,piYes]
    exact ⟨z,z.pi h.sound⟩
  sum z := by
    apply fixedHas e
    rw [Grants,sumRel,sumYes]
    exact ⟨z,z.sigma h.sound⟩
  path u v w := by
    apply fixedHas e
    rw [Grants,pathRel,pathYes]
    exact ⟨⟨u,v,w⟩,pathPer ..⟩

theorem complete (h : Legal m p n T) :
    ∃ S, Extends m T S ∧ Table.Checks m p n S := by
  obtain ⟨S,s,e,z⟩ := maximal (grow m p) T
  have v := h.keep s
  exact ⟨S,e,v.clean,v.sound,v.origin,fixedClosed z v,v.below⟩

end
end GeneralIIR.Joint.Expansion

end

section
/-! Insert an exact universe for a subtable without exposing the extra
internal working codes in its supertable as members of this universe. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint.Expansion
open IIR IIR.Table
noncomputable section
variable {A : Type} {m : Machine A} {T U V : Predicate A} {p : Rules A} {n : Nat}

def openUp (m : Machine A) (n : Nat) (T U : Predicate A) :=
  Table.join U (raise m T n)
theorem openHas (s : Extends m T U) {x : A} :
    Has m (openUp m n T U) x ↔ Has m U x ∨ x = tower m n := by
  change Has m U x ∨ Has m (raise m T n) x ↔ _
  rw [hasRaise]
  exact ⟨fun a => a.elim Or.inl
    (fun b => b.elim (fun c => Or.inl (s.grows c)) Or.inr),
    fun a => a.imp_right Or.inr⟩

theorem opens (s : Extends m T U) (v : Table.Checks m p n U) :
    Extends m U (openUp m n T U) := by
  refine ⟨?_,fun a => .inl a⟩
  intro a h
  refine ⟨Or.inl h,?_⟩
  funext x y
  change _ = (Q m U a x y ∨ Q m (raise m T n) a x y)
  rw [edgeRaise]
  exact propext ⟨Or.inl,fun r => r.elim id fun i =>
    i.elim (fun z => s.grows z) fun z => (v.fresh (z.1 ▸ h)).elim⟩

theorem opensAt (s : Extends m T U) (v : Table.Checks m p n U) :
    Q m (openUp m n T U) (tower m n) = TypeEq m T := by
  funext x y
  change (Q m U (tower m n) x y ∨ Q m (raise m T n) (tower m n) x y) = _
  rw [edgeRaise]
  refine propext ⟨?_,fun h => .inr (.inr ⟨rfl,h⟩)⟩
  rintro (a|b|z)
  · exact (v.fresh (v.clean a)).elim
  · exact (v.fresh (v.clean (s.grows b))).elim
  exact z.2

theorem openLegal (s : Extends m T U) (v : Table.Checks m p n U) :
    Legal m p (n+1) (openUp m n T U) := by
  have h := opens s v
  constructor
  · intro a x y q
    apply (openHas s).mpr
    change Q m U a x y ∨ Q m (raise m T n) a x y at q
    rw [edgeRaise] at q
    rcases q with k|k|k
    · exact .inl (v.clean k)
    · exact .inl (v.clean (s.grows k))
    exact .inr k.1
  · intro a q
    rcases (openHas s).mp q with j|rfl
    · rw [← (h.stable j).2]
      exact v.sound j
    rw [opensAt s v]
    exact typeEqPer ..
  · intro a t q
    have j := ((openHas s).mp q).resolve_right (fun e => t ⟨_,e⟩)
    obtain ⟨S,l,g,w⟩ := v.origin a t j
    exact ⟨_,Stable.chain l h.stable,g,(h.stable j).2.symm.trans w⟩
  intro i
  rw [openHas s, v.below,towerEq]
  omega

theorem dome (s : Extends m T U) (v : Table.Checks m p n U) :
    ∃ V, Extends m U V ∧ Table.Checks m p (n+1) V ∧
      Q m V (tower m n) = TypeEq m T := by
  obtain ⟨V,k,o⟩ := complete (openLegal s v)
  have h : Has m (openUp m n T U) (tower m n) := (openHas s).mpr (.inr rfl)
  exact ⟨V,(opens s v).chain k,o,(k.stable h).2.symm.trans (opensAt s v)⟩

end
end GeneralIIR.Joint.Expansion

end

section
/-! Only the visible structure is needed for ordinary type formation. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {p : Rules (Digits M w)} {T S : Terms M w} {n : Nat}

inductive Spine (m : Machine (Digits M w)) (p : Rules (Digits M w)) :
    Nat → Terms M w → Prop
  | first {V} (v : Table.Checks m p 0 V) : Spine m p 0 V
  | next {V R} {i} (t : Spine m p i V) (v : Table.Checks m p (i+1) R)
      (e : Extends m V R) (u : Q m R (tower m i) = TypeEq m V) : Spine m p (i+1) R

theorem Spine.checks (s : Spine m p n T) : Table.Checks m p n T := by
  cases s with
  | first v | next _ v _ _ => exact v

theorem Spine.lower (s : Spine m p n T) (i : Nat) (h : i < n) :
    ∃ R, Spine m p i R ∧ Extends m R T ∧ Q m T (tower m i) = TypeEq m R := by
  induction s with
  | first => omega
  | @next V R j t y e u ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|q
    · exact ⟨V,t,e,u⟩
    obtain ⟨B,x,b,z⟩ := ih q
    exact ⟨B,x,b.chain e,(e.stable ((t.checks.below _).mpr q)).2.symm.trans z⟩

theorem Spine.ofPrime (s : Prime m p n T) : Spine m p n T := by
  induction s with
  | first g l e => exact .first (Prime.first g l e).checks
  | @next r a i V u h l e ih =>
    have z := extendsPrime e l u.checks
    have w : Extends m V (r.state a) := by
      refine ⟨z.1,?_⟩
      intro x b
      apply Or.inl
      rw [e]
      exact Or.inl b
    exact .next ih (Prime.next u h l e).checks w z.2

theorem Spine.extend (s : Spine m p n T) :
    ∃ U, Spine m p (n+1) U ∧ Extends m T U := by
  obtain ⟨U,e,v,z⟩ := Expansion.dome (Expansion.seed m T) s.checks
  exact ⟨_,.next s v e z,e⟩

variable {f : Frame M w}
structure Lifted (g : Back f (rules (machine f)) n) (U : Terms M w) : Prop where
  spine : Spine (machine f) (rules (machine f)) (n+4) U
  fromRoom : Extends (machine f) g.room U
  top : Q (machine f) U (tower (machine f) (n+1)) = TypeEq (machine f) g.result

theorem Back.lifted (g : Back f (rules (machine f)) n) : ∃ U, Lifted g U := by
  have a : Spine (machine f) (rules (machine f)) (n+1) g.result :=
    .next (.ofPrime (.old g.series)) (g.checks g.sat) g.previous.1 g.previous.2
  obtain ⟨H,t,c,v⟩ := Expansion.dome g.embeds g.high.checks
  have b := Spine.next a c (g.embeds.chain t) v
  obtain ⟨B,h,l⟩ := b.extend
  obtain ⟨C,j,o⟩ := h.extend
  have k := (l.chain o).stable ((c.below _).mpr (Nat.lt_succ_self _))
  exact ⟨C,j,t.chain (l.chain o),k.2.symm.trans v⟩

theorem Lifted.view {g : Back f (rules (machine f)) n} (h : Lifted g S)
    {i} (l : i < n+2) : Q (machine f) S (tower (machine f) i) = g.sky i := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
  · exact h.top.trans g.topView.symm
  exact (h.fromRoom.stable ((g.high.checks.below _).mpr k)).2.symm.trans (g.fullView k).symm

end
end GeneralIIR.Joint

end

section
/-! Replay the ordinary rules on the visible hierarchy. -/
recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Spine,
  IIR.Table.Series.checks => GeneralIIR.Joint.Spine.checks,
  IIR.Table.Series.lower => GeneralIIR.Joint.Spine.lower
] [
  IIR.Table.Series.subtype => GeneralIIR.Joint.Spine.subtype,
  IIR.Table.Series.usable => GeneralIIR.Joint.Spine.usable,
  IIR.Ordinary.decode => GeneralIIR.Joint.Base.decode,
  IIR.Ordinary.encode_bool => GeneralIIR.Joint.Base.encode_bool,
  IIR.Ordinary.encode_path => GeneralIIR.Joint.Base.encode_path,
  IIR.Ordinary.encode_unit => GeneralIIR.Joint.Base.encode_unit,
  IIR.Table.Series.agree => GeneralIIR.Joint.Spine.agree,
  IIR.Table.Series.align => GeneralIIR.Joint.Spine.align,
  IIR.Table.Series.level => GeneralIIR.Joint.Spine.level,
  IIR.Table.Series.world._proof_1 => GeneralIIR.Joint.Spine.world._proof_1,
  IIR.Table.Series.world._proof_2 => GeneralIIR.Joint.Spine.world._proof_2,
  IIR.Table.Series.world._proof_3 => GeneralIIR.Joint.Spine.world._proof_3,
  IIR.Table.Series.world._proof_4 => GeneralIIR.Joint.Spine.world._proof_4,
  IIR.Ordinary.at_point_form => GeneralIIR.Joint.Base.at_point_form,
  IIR.Ordinary.decode_lift => GeneralIIR.Joint.Base.decode_lift,
  IIR.Ordinary.encode_sum => GeneralIIR.Joint.Base.encode_sum,
  IIR.Ordinary.ident_read => GeneralIIR.Joint.Base.ident_read,
  IIR.Ordinary.sums_form => GeneralIIR.Joint.Base.sums_form,
  IIR.Table.Series.world => GeneralIIR.Joint.Spine.world,
  IIR.Ordinary.motive_form => GeneralIIR.Joint.Base.motive_form,
  IIR.Ordinary.motive_read => GeneralIIR.Joint.Base.motive_read,
  IIR.Ordinary.target => GeneralIIR.Joint.Base.target,
  IIR.Ordinary.tests_form => GeneralIIR.Joint.Base.tests_form,
  IIR.Ordinary.use_family => GeneralIIR.Joint.Base.use_family,
  IIR.Table.Series.piForm => GeneralIIR.Joint.Spine.piForm,
  IIR.Table.Series.piIntro => GeneralIIR.Joint.Spine.piIntro,
  IIR.Ordinary.boolean_form => GeneralIIR.Joint.Base.boolean_form,
  IIR.Ordinary.cases_form => GeneralIIR.Joint.Base.cases_form,
  IIR.Ordinary.form_equal => GeneralIIR.Joint.Base.form_equal,
  IIR.Ordinary.motive_base => GeneralIIR.Joint.Base.motive_base,
  IIR.Ordinary.pairs_form => GeneralIIR.Joint.Base.pairs_form,
  IIR.Ordinary.sum_read => GeneralIIR.Joint.Base.sum_read,
  IIR.Ordinary.at_proof_form => GeneralIIR.Joint.Base.at_proof_form,
  IIR.Ordinary.constant => GeneralIIR.Joint.Base.constant,
  IIR.Ordinary.equation => GeneralIIR.Joint.Base.equation,
  IIR.Ordinary.motive_target => GeneralIIR.Joint.Base.motive_target,
  IIR.Ordinary.projection_form => GeneralIIR.Joint.Base.projection_form,
  IIR.Ordinary.bool_valid => GeneralIIR.Joint.Base.bool_valid,
  IIR.Ordinary.boolean_valid => GeneralIIR.Joint.Base.boolean_valid,
  IIR.Ordinary.cases_valid => GeneralIIR.Joint.Base.cases_valid,
  IIR.Ordinary.eq_valid => GeneralIIR.Joint.Base.eq_valid,
  IIR.Ordinary.fst_beta => GeneralIIR.Joint.Base.fst_beta,
  IIR.Ordinary.fst_valid => GeneralIIR.Joint.Base.fst_valid,
  IIR.Ordinary.no_valid => GeneralIIR.Joint.Base.no_valid,
  IIR.Ordinary.pair_eta => GeneralIIR.Joint.Base.pair_eta,
  IIR.Ordinary.pair_valid => GeneralIIR.Joint.Base.pair_valid,
  IIR.Ordinary.path_beta => GeneralIIR.Joint.Base.path_beta,
  IIR.Ordinary.path_form => GeneralIIR.Joint.Base.path_form,
  IIR.Ordinary.refl_valid => GeneralIIR.Joint.Base.refl_valid,
  IIR.Ordinary.sigma_valid => GeneralIIR.Joint.Base.sigma_valid,
  IIR.Ordinary.snd_beta => GeneralIIR.Joint.Base.snd_beta,
  IIR.Ordinary.snd_valid => GeneralIIR.Joint.Base.snd_valid,
  IIR.Ordinary.sole_valid => GeneralIIR.Joint.Base.sole_valid,
  IIR.Ordinary.star_valid => GeneralIIR.Joint.Base.star_valid,
  IIR.Ordinary.unit_valid => GeneralIIR.Joint.Base.unit_valid,
  IIR.Ordinary.yes_valid => GeneralIIR.Joint.Base.yes_valid,
  IIR.Ordinary.equations => GeneralIIR.Joint.Base.equations,
  IIR.Ordinary.path_valid => GeneralIIR.Joint.Base.path_valid,
  IIR.Ordinary.symbols => GeneralIIR.Joint.Base.symbols
]

end

section
/-! The visible ordinary extension issues no new auxiliary judgments.
In particular it cannot change the given relation on open signatures. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint.Expansion
open IIR IIR.Table
noncomputable section
variable {A : Type} {m : Machine A} {T U V : Predicate A} {p : Rules A} {n : Nat}

def stop (p : Rules A) : Rules A := ⟨p.valid,p.relation,fun _ _ => False⟩

theorem silent (h : Chain m T (add m (stop p)) U) {x : A} (z : Aux m U x) :
    Aux m T x := by
  induction h with
  | first => exact z
  | next _ ih =>
    rcases z with q|q
    · exact ih q
    exact False.elim ((auxNew ..).mp q)
  | limit f _ _ _ ih =>
    obtain ⟨S,s,k⟩ := z
    exact ih _ s k

theorem fixedAux (s : Extends m T U) (v : Table.Checks m p n U) :
    ∃ V, Extends m U V ∧ Table.Checks m p (n+1) V ∧
      Q m V (tower m n) = TypeEq m T ∧ Aux m V = Aux m U := by
  have h : Legal m (stop p) (n+1) (openUp m n T U) := by
    have t := openLegal s v
    exact ⟨t.clean,t.sound,t.origin,t.below⟩
  obtain ⟨V,r,e,z⟩ := maximal (grow m (stop p)) (openUp m n T U)
  have d := h.keep r
  have u := (opens s v).chain e
  have k : Has m (openUp m n T U) (tower m n) := (openHas s).mpr (.inr rfl)
  refine ⟨V,u,⟨d.clean,d.sound,d.origin,fixedClosed z d,d.below⟩,
    (e.stable k).2.symm.trans (opensAt s v),?_⟩
  funext x
  refine propext ⟨?_,fun a => u.grows a⟩
  intro b
  rcases silent r (x := x) b with a|a
  · exact a
  exact s.grows ((auxRaise ..).mp a)
end
end GeneralIIR.Joint.Expansion

namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Arithmetic IIR.Numeric
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {p : Rules (Digits M w)} {T S : Terms M w} {n : Nat} {f : Frame M w}

structure Link (g : Back f (rules (machine f)) n) (T : Terms M w) : Prop where
  ext : Extends (machine f) g.room T
  top : Q (machine f) T (tower (machine f) (n+1)) = TypeEq (machine f) g.result
  text : Aux (machine f) T = Aux (machine f) g.room
  spine : Spine (machine f) (rules (machine f)) (n+2) T

structure Gate (m : Machine (Digits M w)) (p : Rules (Digits M w))
    (N : Nat) (T : Terms M w) : Prop where
  spine : Spine m p N T
  link : ∃ f : Frame M w, ∃ k, m = machine f ∧ N = k+2 ∧
    ∃ g : Back f (rules (machine f)) k, Link g T

theorem Back.gate (g : Back f (rules (machine f)) n) : ∃ T, Gate (machine f) (rules (machine f)) (n+2) T := by
  have a : Spine (machine f) (rules (machine f)) (n+1) g.result :=
    .next (.ofPrime (.old g.series)) (g.checks g.sat) g.previous.1 g.previous.2
  obtain ⟨H,t,c,v,r⟩ := Expansion.fixedAux g.embeds g.high.checks
  have b := Spine.next a c (g.embeds.chain t) v
  exact ⟨H,b,f,n,rfl,rfl,g,t,v,r,b⟩

theorem Gate.actual (s : Gate (machine f) p n T) :
    ∃ j, n=j+2 ∧ ∃ g : Back f (rules (machine f)) j, Link g T := by
  obtain ⟨u,k,_,a,z⟩ := s.link
  exact ⟨k,a,z⟩

theorem Link.view {g : Back f (rules (machine f)) n} (h : Link g T)
    {i} (l : i < n+2) : Q (machine f) T (tower (machine f) i) = g.sky i := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|k
  · exact h.top.trans g.topView.symm
  exact (h.ext.stable ((g.high.checks.below _).mpr k)).2.symm.trans (g.fullView k).symm

theorem Link.decode {g : Back f (rules (machine f)) n} (h : Link g T)
    {i} {a b} (q : Ordinary.Univ (machine f) T i a b) :
    TypeEq (machine f) g.room a b := by
  have l := (h.spine.checks.below i).mp (h.spine.checks.clean q)
  exact g.understood l (by rw [← h.view l]; exact q)
end
end GeneralIIR.Joint

end

/-! The type of each actual IR constant is checked using a table of
length N.  Its equality judgment may be used in contexts two levels higher. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat}

namespace Gate
variable (s : Gate m p n T)
theorem checks (s : Gate m p n T) : Table.Checks m p n T := s.spine.checks
theorem subtype (s : Gate m p n T) {i j : Nat} (h : i ≤ j) (l : j < n)
    {x y : Digits M w} : Q m T (tower m i) x y → Q m T (tower m j) x y :=
  s.spine.subtype h l
theorem usable (s : Gate m p n T) (i : Nat) (l : i < n) :
    Usable m T (tower m i) := s.spine.usable i l

theorem envelope (s : Gate m p n T) :
    ∃ O, Spine m p (n+2) O ∧ Extends m T O := by
  obtain ⟨U,h,t⟩ := s.spine.extend
  obtain ⟨V,i,v⟩ := h.extend
  exact ⟨V,i,t.chain v⟩

def outer (s : Gate m p n T) := Classical.choose s.envelope
theorem built (s : Gate m p n T) : Spine m p (n+2) s.outer :=
  (Classical.choose_spec s.envelope).1
theorem kept (s : Gate m p n T) : Extends m T s.outer :=
  (Classical.choose_spec s.envelope).2
end Gate

namespace Ambient
open IIR.Ordinary IIR.Write
variable {n : Nat} {B : Type} {M : Model B} {w : B}
  {m : Machine (Digits M w)} {T : Predicate (Digits M w)} {p : Rules (Digits M w)}
  (s : Gate m p n T) (h : m.Exact)
abbrev target := Base.target s.built h

theorem decode (s : Gate m p n T) {i : Nat} {a b : Digits M w}
    (q : Univ m T i a b) : TypeEq m T a b :=
  Base.decode s.spine q

theorem decode_lift (s : Gate m p n T) {i : Nat} {l r : Option (Digits M w)}
    (q : LiftRel (Univ m T i) l r) : Describes m T l r (Through m T l) :=
  Base.decode_lift s.spine q

theorem use_family (s : Gate m p n T) {i : Nat} {a x y b d : Digits M w}
    (u : IIR.Ordinary.Family m T a i b d) (e : Q m T a x y) :
    Describes m T (m.ap b x) (m.ap d y) (Fiber m T b x) :=
  Base.use_family s.spine u e

theorem encode_unit (s : Gate m p n T) {i : Nat} (e : i < n) :
    Univ m T i (pt m) (pt m) := Base.encode_unit s.spine e

theorem widen (s : Gate m p n T) {l r : Option (Digits M w)} {R}
    (a : Describes m T l r R) : Describes m s.outer l r R := by
  obtain ⟨i,j,v,t,d,c⟩ := a
  exact ⟨i,j,v,t,Stable.eq s.kept.stable d,(s.kept.stable d.1).2.symm.trans c⟩

theorem form_equal {a t u : IIR.Write.Term}
    (f : ∀ x y, ∃ r, Form m T 0 x y a r ∧
      LiftRel r (Eval m 0 x t) (Eval m 0 y u))
    (Γ : Ctx) : (target s h).Equal Γ (run t) (run u) (run a) := by
  apply Base.form_equal s.built h (a := a) (t := t) (u := u)
  intro x y
  obtain ⟨r,q,v⟩ := f x y
  exact ⟨r,widen s q,v⟩
end Ambient
end
end GeneralIIR.Joint

recheck_declarations [
  IIR.Table.Series => GeneralIIR.Joint.Gate,
  IIR.Table.Series.checks => GeneralIIR.Joint.Gate.checks,
  IIR.Ordinary.decode => GeneralIIR.Joint.Ambient.decode,
  IIR.Ordinary.decode_lift => GeneralIIR.Joint.Ambient.decode_lift,
  IIR.Ordinary.use_family => GeneralIIR.Joint.Ambient.use_family,
  IIR.Ordinary.target => GeneralIIR.Joint.Ambient.target,
  IIR.Ordinary.form_equal => GeneralIIR.Joint.Ambient.form_equal
] [
  IIR.Ordinary.sums_form => GeneralIIR.Joint.Ambient.sums_form,
  IIR.Ordinary.constant => GeneralIIR.Joint.Ambient.constant,
  IIR.Ordinary.equation => GeneralIIR.Joint.Ambient.equation
]

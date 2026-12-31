module

public import IIR.Verification.Blocks

@[expose] public section

set_option autoImplicit false

/-! Apply the fixed formula of the transitive domain to the actual pairing graph of
the ambient model. The argument requires induction only for progressive sets belonging
to h. -/
namespace SetLogic.PR
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}

variable {w A B : D} {s : Scope D X} {t : Scope D Y}
namespace Frame
noncomputable section
variable (f : Frame M w)
include f

open Test Arith Action Action.Object
variable {G h : D}

def ForSet (R : Digits M w → Digits M w → Prop) (A : D) :=
  sub M.mem A w → (∀ x, (∀ y, R y x → M.mem y.val A) → M.mem x.val A) →
    ∀ x : Digits M w, M.mem x.val A

theorem relative_ti {ρ : Fin n → D} {W g b k : Fin n} {u : Digits M w}
    (d : Given f f.ops G) (tr : Transitive M h) (p : Members M h ρ)
    (hw : ρ W = w) (hg : ρ g = G) (hb : ρ b = B) (hk : ρ k = u.val)
    (s : Scoped M h ρ (Object.induction W g b k)) (a : M.mem A h) :
    ForSet (Edge f.ops B u) A := by
  rw [Object.induction,Scoped] at s
  have hA := s A a
  rw [scoped_imp,scoped_imp] at hA
  rw [(matrix_subeq _ _).absolute tr (p.extend a),mProgress.absolute tr (p.extend a),
      (Matrix.every Matrix.pos).absolute tr (p.extend a)] at hA
  have m := satProgress d (ρ := cons A ρ) (W := W.succ) (g := g.succ) (b := b.succ)
      (k := k.succ) hw hg hb hk 0
  rw [m,sat_subeq,sat_ball] at hA
  simp only [Sat,cons_zero,cons_succ,hw,allDigits f] at hA
  exact hA

theorem relative_L (k : Digits M w)
    (d : Given f f.ops G) (tr : Transitive M h) (hw : M.mem w h) (hg : M.mem G h)
    (l : Scoped M h (Algebra.single k.val) L) :
    ∃ B, Closed f.ops action (fun i => M.mem i.val B) ∧
    ∀ A, M.mem A h → ForSet (Edge f.ops B k) A := by
  let ρ := Algebra.single k.val
  have hρ : Members M h ρ := by
    intro i
    have : i = 0 := by omega
    subst i
    exact tr hw k.property
  rw [L,Scoped] at l
  have s := l w hw
  rw [scoped_imp, mNatSet.absolute tr (hρ.extend hw), satNatSet f.ext,scoped_imp] at s
  have e := s f.nat k.property
  rw [Scoped] at e
  have t := e G hg
  let σ := cons G (cons w ρ)
  have m := (hρ.extend hw).extend hg
  rw [scoped_imp,mFunction.absolute tr m,scoped_imp,mLaws.absolute tr m] at t
  have ans := t ((satFunction (ρ := σ) (u := v₁) f rfl 0).mpr d.total)
    ((satLaws d (ρ := σ) (W := v₁) (g := 0) rfl rfl).mpr f.pair_law)
  rw [Object.answer,Scoped] at ans
  obtain ⟨B,hB,q⟩ := ans
  rw [Scoped, mProgram.absolute tr (m.extend hB)] at q
  refine ⟨B,(satProgram d (ρ := cons B σ) (W := v₁.succ) (g := (0 : Fin 3).succ)
    (b := 0) rfl rfl rfl action).mp q.1,?_⟩
  intro A ha
  exact f.relative_ti d tr (m.extend hB) rfl rfl rfl rfl q.2 ha

end
end Frame
end SetLogic.PR

/-! KP proves that the seven clauses supply any fixed table of axiom leaves. For the
converse specify the required conditions on that table individually. The theorem
domain_rules establishes them for the seven clauses. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

/-- Ask only whether the fixed axiom table, transitivity and weak infinity suffice for
the eight formulas and the uniform conditions. Assume no prior separation, collection
or set induction schemes in h. -/
def Supplies (L : Fragment) : Prop :=
  ∀ {D : Type} (M : Model D), KPRules M → Extensional M →
    ∀ h, Interior M h L → LocalRules (onDomain M h)

theorem supplies_table : Supplies table :=
  fun _ k _ _ t => domain_rules k t

theorem Supplies.get {L : Fragment} (give : Supplies L)
    (k : KPRules M) (em : Extensional M) (t : Interior M h L) :
    Interior M h table := by
  have u := internal_KP k em t.trans (give M k em h t)
  have m := (kp_rules _).mpr u
  exact ⟨t.trans,t.2.1,fun c _ => (true_domain M h c.val).mp (m c.property)⟩

end SetLogic.Seven

/-! Membership of the code itself in a transitive domain suffices to recover all its
actual components inside the domain. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

open Recode
variable {a b c e : D}

theorem shape_parts (t : Transitive M h) (p : M.mem e h) (q : shape M.mem n e a b) :
    M.mem a h ∧ M.mem b h := by
  obtain ⟨_,_,_,y,x⟩ := q
  have r := right_part t p y
  exact ⟨left_part t r x,right_part t r x⟩

theorem glyph_down (t : Transitive M h) (p : M.mem e h) (q : glyph M.mem n e) :
    glyph (onDomain M h).mem n ⟨e,p⟩ := by
  induction n generalizing e with
  | zero => exact (empty_abs t _).mpr q
  | succ n ih =>
    obtain ⟨i,r,u⟩ := q
    exact ⟨⟨i,t p r.1⟩,(single_abs t _ _).mpr r,ih _ u⟩

theorem Encoded.down (p : Encoded M.mem A e) (em : Extensional M)
    (t : Transitive M h) (u : M.mem e h) :
    Encoded (onDomain M h).mem A ⟨e,u⟩ := by
  induction p with
  | pos i j l r st =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .pos i j (glyph_down t b l) (glyph_down t c r) ((shape_abs em t _ _ _).mpr st)
  | neg i j l r st =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .neg i j (glyph_down t b l) (glyph_down t c r) ((shape_abs em t _ _ _).mpr st)
  | both _ _ st l r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .both (l b) (r c) ((shape_abs em t _ _ _).mpr st)
  | either _ _ st l r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .either (l b) (r c) ((shape_abs em t _ _ _).mpr st)
  | every i l _ st r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .every i (glyph_down t b l) (r c) ((shape_abs em t _ _ _).mpr st)
  | some i l _ st r =>
    obtain ⟨b,c⟩ := shape_parts t u st
    exact .some i (glyph_down t b l) (r c) ((shape_abs em t _ _ _).mpr st)

end SetLogic.Seven

/-! Use the explicit expansion of verify for the single test U. The combined test C
adds a second branch. These are the two codes compared here, without assuming that U
coincides with every unexpanded presentation. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

def U : F 3 := (verify 2 1 0).form

inductive Version where
  | single
  | tagged

def Version.system (L : Fragment) : Version → Basis
  | .single => ⟨L,U,(verify 2 1 0).cert⟩
  | .tagged => ⟨L,C,bounded⟩

def Version.wrap (m : D → D → Prop) (q b : D) : Version → Prop
  | .single => b = q
  | .tagged => ∃ z, Graph.empty m z ∧ Graph.ordered m b z q

def Version.param (v : Version) (m : D → D → Prop) (B : F 3) (x b : D) : Prop :=
  ∃ z a e q, Graph.empty m z ∧ Graph.ordered m a x z ∧
    Encoded m B e ∧ Graph.ordered m q e a ∧ v.wrap m q b

variable {v : Version} {B : F 3} {x b : D}

theorem Version.make (v : Version) (s : LocalRules M) (a : Matrix B) (x : D) :
    ∃ b, v.param M.mem B x b := by
  obtain ⟨z,iz⟩ := s.zero
  obtain ⟨p,w⟩ := s.link x z
  obtain ⟨e,g⟩ := s.encode a
  obtain ⟨q,t⟩ := s.link e p
  cases v with
  | single => exact ⟨q,z,p,e,q,iz,w,g,t,rfl⟩
  | tagged =>
    obtain ⟨r,f⟩ := s.link z q
    exact ⟨r,z,p,e,q,iz,w,g,t,z,iz,f⟩

theorem Version.wrap_down {q : D} (s : v.wrap M.mem q b)
    (t : Transitive M h) (hb : M.mem b h) :
    ∃ hq : M.mem q h, v.wrap (onDomain M h).mem ⟨q,hq⟩ ⟨b,hb⟩ := by
  cases v with
  | single =>
    change b = q at s
    subst q
    exact ⟨hb,rfl⟩
  | tagged =>
    obtain ⟨z,iz,op⟩ := s
    exact ⟨Recode.right_part t hb op,⟨z,Recode.left_part t hb op⟩,
      (Recode.empty_abs t _).mpr iz,(ordered_domain t _ _ _).mpr op⟩

theorem Version.param_down (s : v.param M.mem B x b) (em : Extensional M)
    (t : Transitive M h) (hb : M.mem b h) :
    ∃ hx : M.mem x h, v.param (onDomain M h).mem B ⟨x,hx⟩ ⟨b,hb⟩ := by
  obtain ⟨z,a,e,q,iz,w,g,k,u⟩ := s
  obtain ⟨hq,j⟩ := v.wrap_down u t hb
  have he := Recode.left_part t hq k
  have ha := Recode.right_part t hq k
  have hz := Recode.right_part t ha w
  exact ⟨Recode.left_part t ha w,⟨z,hz⟩,⟨a,ha⟩,⟨e,he⟩,⟨q,hq⟩,
    (Recode.empty_abs t _).mpr iz,(ordered_domain t _ _ _).mpr w,g.down em t he,
    (ordered_domain t _ _ _).mpr k,j⟩

end SetLogic.Seven

/-! Verify each input locally using the finite code in the parameter. An existential
package guarantees one actual certificate for that input alone. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

variable {v : Version} {B : F 3} {p b e a q : D}

theorem Version.ticket_iff (L : Fragment) (E : LeftSubst M.mem)
    (t : Graph.ordered M.mem q e a) (s : v.wrap M.mem q b) (x Y : D) :
    Sat M (three Y x b) (v.system L).delta ↔ ticket M.mem e x a Y := by
  cases v with
  | single =>
    change b = q at s
    subst b
    refine (holds_verify M (three Y x q) 2 1 0).trans ?_
    change Graph.verify M.mem q x Y ↔ ticket M.mem e x a Y
    constructor
    · intro r
      obtain ⟨_,_,f,g,u⟩ := r.elim_pair t
      exact ticket_congr E u f g
    · exact fun g => t.unpack_intro g
  | tagged =>
    obtain ⟨_,z,g⟩ := s
    exact (sat_C M (three Y x b)).trans (primary_audit E z t g)

theorem Version.param_iff (L : Fragment) (s : v.param M.mem B p b)
    (em : Extensional M) (k : KPRules M) :
    Sat M (one b) (v.system L).total ↔ ∀ x, ∃ y, Sat M (three y x p) B := by
  let g := Recode.kp_valid k
  obtain ⟨z,a,e,q,iz,u,i,t,w⟩ := s
  have r := g.local_rules (model_left ((kp_rules M).mpr k)) ⟨z,iz⟩ k.inf
  have data : Listed M.mem (one p) a := .push (.zero z) u
  change (∀ x, ∃ Y, Sat M (three Y x b) (v.system L).delta) ↔ _
  apply forall_congr'
  intro x
  constructor
  · rintro ⟨Y,f⟩
    obtain ⟨y,_,d⟩ := ((v.ticket_iff L r.subst t w x Y).mp f).reply
    exact ⟨y,(r.reply_value em i data x y).mp d⟩
  · rintro ⟨y,d⟩
    obtain ⟨Y,f⟩ := g.present ((r.reply_value em i data x y).mpr d)
    exact ⟨Y,(v.ticket_iff L r.subst t w x Y).mpr f⟩

end SetLogic.Seven

/-! In any extensional KP model, first reflect with the packed argument and then
recover the original parameters in the resulting domain. Both bounded tests can
reflect any fixed pure bounded matrix of arity three. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

variable {v : Version} {L : Fragment} {d p : D}

theorem sat_conclusion (b : Basis) :
    Sat M (two d p) b.localTotal ↔
    ∃ hp : M.mem p d, Interior M d b.table ∧
      Sat (onDomain M d) (one ⟨p,hp⟩) b.total := by
  rw [Basis.localTotal, Sat,Sat,Sat,sat_inside,sat_restrict]
  rw [show two d p = cons d (one p) from rfl,scoped_wk]
  have e (hp : M.mem p d) : Subtype.val ∘ one (⟨p,hp⟩ : {t // M.mem t d}) = one p :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  simp only [sat_domain,e,exists_prop]
  rfl

theorem sat_action (b : Basis) :
    TrueIn M b.rule ↔ ∀ p, Sat M (one p) b.total → ∃ d, Sat M (two d p) b.localTotal := by
  simp only [TrueIn,Basis.rule,Sat,sat_imp]

theorem sat_outer (b : Basis) :
    TrueIn M b.extra ↔ ∀ z, ∃ e, M.mem z e ∧ Interior M e b.table ∧
      TrueIn (onDomain M e) b.rule := by
  simp only [TrueIn,Basis.extra,Basis.stage,Sat,sat_inside,sat_restrict,scoped_embed]
  apply forall_congr'
  intro z
  apply exists_congr
  intro e
  exact and_congr_right' (and_congr_right' (true_domain M e b.rule).symm)

theorem Version.asks (give : Supplies L) (k : KPRules M) (em : Extensional M)
    (r : TrueIn M (v.system L).rule) (b : Basis) : TrueIn M b.rule := by
  have s := (Recode.kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  apply (sat_action b).mpr
  intro p t
  obtain ⟨u,w⟩ := v.make s b.bounded p
  obtain ⟨d,g⟩ := (sat_action _).mp r u ((v.param_iff L w em k).mpr t)
  obtain ⟨hu,dd,pay⟩ := (sat_conclusion _).mp g
  have insideL : Interior M d L := by cases v <;> exact dd
  have good := give M k em d insideL
  have ki := internal_KP k em insideL.trans good
  have ei := ext_domain em insideL.trans
  obtain ⟨hp,wn⟩ := v.param_down w em insideL.trans hu
  refine ⟨d,(sat_conclusion _).mpr ⟨hp,?_,(v.param_iff L wn ei ki).mp pay⟩⟩
  exact all_fragments k em (give.get k em insideL) b.table

end SetLogic.Seven

/-! KP proves that the C version with the seven clauses implies the extra axiom of any
fixed Basis. For the single-branch U version the transfer works both ways. With
another axiom table the converse also requires evidence of Supplies. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

variable {L : Fragment}

theorem Version.changes (v : Version) (give : Supplies L)
    (k : KPRules M) (em : Extensional M)
    (r : TrueIn M (v.system L).extra) (b : Basis) : TrueIn M b.extra := by
  apply (sat_outer b).mpr
  intro z
  obtain ⟨e,ze,a,x⟩ := (sat_outer _).mp r z
  have ins : Interior M e L := by cases v <;> exact a
  have ki := internal_KP k em ins.trans (give M k em e ins)
  exact ⟨e,ze,all_fragments k em (give.get k em ins) b.table,
    v.asks give ki (ext_domain em ins.trans) x b⟩

theorem Version.implies (v : Version) (give : Supplies L) (b : Basis) :
    Provable KP (imp (v.system L).extra b.extra) := by
  apply completeKP (.imp (v.system L).pure_extra b.pure_extra)
  exact fun M e k => (sat_imp M _ _ _).mpr fun r => v.changes give k e r b

theorem Version.bring (v : Version) (give : Supplies L) {b : Basis} {C : F 0}
    (th : Provable (S₀ b) C) : Provable (S₀ (v.system L)) C := by
  apply complete
  intro M t
  have base : Models M KP := fun _ p => t (.base p)
  have x : TrueIn M b.extra := (sat_imp M _ _ _).mp (sound base (v.implies give b)) (t .extra)
  apply sound _ th
  intro a ha
  cases ha with
  | base p => exact base p
  | extra => exact x

theorem same_theorems (v : Version) (give : Supplies L) {C : F 0} :
    Provable (S₀ (v.system L)) C ↔ Provable (S₀ basis) C :=
  ⟨Version.tagged.bring supplies_table,v.bring give⟩

theorem untagged {C : F 0} :
    Provable (S₀ (Version.single.system table)) C ↔ Provable (S₀ basis) C :=
  same_theorems .single supplies_table

end SetLogic.Seven

/-! Unprovability of a pure sentence in the seven-clause version implies its
unprovability in every Basis version. This transfers a given unprovability result
without assuming consistency or introducing a new consistency hypothesis. -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

theorem strongest (b : Basis) {z : F 0} :
    Provable (S₀ b) z → Provable (S₀ basis) z :=
  Version.tagged.bring supplies_table

end SetLogic.Seven

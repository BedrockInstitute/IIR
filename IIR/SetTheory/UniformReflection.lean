module

public import IIR.Arithmetization.Consistency

@[expose] public section

set_option autoImplicit false

/-! Restrict reflection to a common family of matrices. The seven-clause version
preserves all sequents of T and the six-clause version preserves all sequents of the
base theory. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open OneMatrix (six)

variable {B : AxSet} {L : Fragment} {Γ : Seq n}

open Ordinal
theorem by_proofs {A B : AxSet}
    (p : ∀ q, Provable A (PR.WF q) ↔ Provable B (PR.WF q)) :
    o A = o B := by
  apply le_antisymm
  · apply o_le
    intro q h w
    exact line_le (S := B) ⟨h.1,(p q).mp h.2⟩ w
  · apply o_le
    intro q h w
    exact line_le (S := A) ⟨h.1,(p q).mpr h.2⟩ w

end SetLogic.Slice

/-! The least nonzero limit has a bounded characterisation. In a transitive subdomain
whose axiom leaves suffice for B, this criterion identifies the same set and gives
agreement on Natural. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open Seven PR
variable {w h : D} {L : Fragment}

theorem natural_iff (k : KPRules M) (e : Extensional M) :
    Natural M w ↔ Omega M w := by
  refine ⟨fun s => ?_,natural k e⟩
  obtain ⟨v,j,_⟩ := s.first
  refine ⟨⟨⟨fun _ a _ b => s.trans a b,fun x m _ a _ b => s.hereditary x m a b⟩,
    ⟨v,j⟩,?_⟩,?_⟩
  · intro x m
    obtain ⟨y,l,t⟩ := s.closed x m
    exact ⟨y,l,t.1⟩
  · intro x m a
    rcases s.cases x m with b|⟨y,l,t⟩
    · obtain ⟨z,p⟩ := a.2.1
      exact b z p
    · obtain ⟨z,p,yz⟩ := a.2.2 y l
      rcases t.2.2 z p with zy|rfl
      · exact no_self k e y (a.1.2 y l z zy y yz)
      · exact no_self k e z yz

theorem absolute_omega (em : Extensional M) (tr : Transitive M h) (v : {x // M.mem x h}) :
    Omega (onDomain M h) v ↔ Omega M v.val :=
  Seven.Recode.absolute (dOmega .bounded) em tr (cons v Fin.elim0)

end SetLogic.Origin

/-! The parameter records the code of the negated matrix and the original assignment.
Both the code and the original parameters can be recovered in any transitive domain
containing it. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open Seven Graph Recode
variable {A : F (n+3)} {ρ : Fin n → D} {p a : D}

def Param (A : F (n+3)) (M : Model D) (ρ : Fin n → D) (p : D) :=
  ∃ e a, Encoded M.mem (neg A) e ∧ Listed M.mem ρ a ∧ Graph.ordered M.mem p e a

theorem make_param (k : KPRules M) (r : Matrix A) (ρ : Fin n → D) :
    ∃ p, Param A M ρ p := by
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  obtain ⟨e,i⟩ := s.encode r.dual
  obtain ⟨a,l⟩ := s.environment ρ
  obtain ⟨p,j⟩ := s.link e a
  exact ⟨p,e,a,i,l,j⟩

theorem unpack_env (b : Listed M.mem ρ a) (th : Transitive M h) (ha : M.mem a h) :
    ∃ v : Members M h ρ, Listed (onDomain M h).mem (down v) ⟨a,ha⟩ := by
  induction b with
  | zero d =>
    let g : Members M h (Fin.elim0 : Fin 0 → D) := fun i => Fin.elim0 i
    refine ⟨g,?_⟩
    rw [show down g = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact .zero _
  | @push n σ c b x _ f ih =>
    have hx := left_part th ha f
    have hc := right_part th ha f
    obtain ⟨v,l⟩ := ih hc
    refine ⟨v.extend hx,?_⟩
    have u : down (v.extend hx) = cons ⟨x,hx⟩ (down v) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [u]
    exact .push l ((ordered_domain th _ _ _).mpr f)

theorem Param.below (b : Param A M ρ p) (em : Extensional M)
    (th : Transitive M h) (hp : M.mem p h) :
    ∃ v : Members M h ρ, Param A (onDomain M h) (down v) ⟨p,hp⟩ := by
  obtain ⟨e,a,i,l,t⟩ := b
  have he := left_part th hp t
  have ha := right_part th hp t
  obtain ⟨v,u⟩ := unpack_env l th ha
  exact ⟨v,⟨e,he⟩,⟨a,ha⟩,i.down em th he,u,(ordered_domain th _ _ _).mpr t⟩

end SetLogic.Slice

/-! Use the last universal variable to bound verification records for counterexamples.
The fixed four-place matrix uses only the original single-branch verification formula. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open Formula Seven Seven.Graph Seven.Recode

def dVerifyPair {v x y : Val n} (a : Formula.Index v) (b : Formula.Index x) (d : Formula.Index y) :
    Defines .bounded (n := n)
      (fun D M ρ => Graph.verify M.mem (v D M ρ) (x D M ρ) (y D M ρ)) :=
  ⟨_, (Seven.verify a.pos b.pos d.pos).cert, fun M _ ρ => by
    rw [a.read,b.read,d.read]; exact holds_verify M ρ a.pos b.pos d.pos⟩

def Bad (M : Model D) (t y x p : D) :=
  ∃ e, M.mem e t ∧ ∃ a, M.mem a t ∧ ∃ w, M.mem w t ∧
  ∃ v, M.mem v t ∧ ∃ Y, M.mem Y t ∧
    Graph.ordered M.mem p e a ∧ Graph.ordered M.mem w x a ∧ Graph.ordered M.mem v e w ∧
      Graph.verify M.mem v y Y

def dBad : Defines .bounded (n := 4) (fun _ M ρ => Bad M (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Bad
  repeat' first | apply dOrdered | apply dVerifyPair | formula_step

def reader : F 4 := neg dBad.form
theorem reader_mat : Matrix reader := Matrix.dual dBad.valid

theorem read_neg (em : Extensional M) (t y x p : D) :
    Sat M (cons t (three y x p)) reader ↔ ¬Bad M t y x p :=
  (sat_neg ..).trans (not_congr (dBad.spec M em (cons t (three y x p))))

theorem verification (v y Y : D) :
    Sat M (three Y y v) Origin.δ ↔ Graph.verify M.mem v y Y :=
  Seven.holds_verify M (three Y y v) 2 1 0

end SetLogic.Slice

/-! Keep the input and reply unchanged. Replace the last universal test by universal
exclusion of counterexample records. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open Seven Graph Recode
variable {A : F (n+3)} {ρ : Fin n → D} {p : D}

theorem Param.counter (b : Param A M ρ p) (k : KPRules M) (em : Extensional M)
    (x y : D) :
    (∃ t, Bad M t y x p) ↔ ∃ q, ¬Sat M (cons q (cons y (cons x ρ))) A := by
  obtain ⟨e,a,i,l,o⟩ := b
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  constructor
  · rintro ⟨t,f,_,c,_,w,_,v,_,Y,_,u,g,j,r⟩
    obtain ⟨ef,ac⟩ := ordered_unique o u
    obtain rfl := rep em ef
    obtain rfl := rep em ac
    obtain ⟨q,d⟩ := (Origin.witness k em j y).mp ⟨Y,(verification ..).mpr r⟩
    exact ⟨q,(sat_neg ..).mp ((s.reply_value em i (l.push g) y q).mp d)⟩
  · rintro ⟨q,r⟩
    obtain ⟨w,g⟩ := s.link x a
    obtain ⟨v,j⟩ := s.link e w
    have d := (s.reply_value em i (l.push g) y q).mpr ((sat_neg ..).mpr r)
    obtain ⟨Y,c⟩ := (Origin.witness k em j y).mpr ⟨q,d⟩
    let S := Horn.modelStock k
    refine ⟨S.finite [e,a,w,v,Y],e,S.member ?_,a,S.member ?_,w,S.member ?_,
      v,S.member ?_,Y,S.member ?_,o,g,j,(verification ..).mp c⟩ <;> simp

theorem Param.answers (b : Param A M ρ p) (k : KPRules M) (em : Extensional M)
    (x y : D) : (∀ t, Sat M (cons t (three y x p)) reader) ↔
      ∀ q, Sat M (cons q (cons y (cons x ρ))) A := by
  simpa only [read_neg em,not_exists,Classical.not_not] using
    not_congr (b.counter k em x y)

theorem Param.ask (b : Param A M ρ p) (k : KPRules M) (em : Extensional M) :
    Ask reader M (one p) ↔ Ask A M ρ :=
  forall_congr' fun x => exists_congr fun y => b.answers k em x y

end SetLogic.Slice

/-! One parameter stores the specified set z along with an arbitrary original formula
and assignment. Any witness to the three-block condition forces the parameter to admit
this decomposition. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open Formula Seven Seven.Graph Seven.Recode
def criteria : Body₂ 4 :=
  fun _ M ρ z p => Sat M (cons (ρ 0) (cons (ρ 1) (cons (ρ 2) (two z p)))) (test reader)

def dCriteria : Defines .bounded (unpacked criteria) := by
  let r : Ren 5 8 := cons 4 (cons 5 (three 6 2 0))
  refine ⟨_,(test_mat reader reader_mat).rename r,fun M _ ρ => ?_⟩
  rw [sat_ren]
  simp only [r,three,two,one,Horn.cons_map,OneMatrix.nil,unpacked,criteria]
  exact Iff.rfl

def dJoint := dParts (p := criteria) (Formula.Index.var 3) dCriteria
def fixed : F 4 := dJoint.form
theorem fixed_mat : Matrix fixed := dJoint.valid

variable {c z p : D}

theorem read_fixed (em : Extensional M) (o : Graph.ordered M.mem c z p) (t y x : D) :
    Sat M (cons t (three y x c)) fixed ↔
    Sat M (cons t (cons y (cons x (two z p)))) (test reader) := by
  refine (dJoint.spec M em (cons t (three y x c))).trans ?_
  constructor
  · rintro ⟨u,v,r,q⟩
    obtain ⟨a,b⟩ := ordered_unique o r
    obtain rfl := rep em a
    obtain rfl := rep em b
    exact q
  · exact fun q => ⟨z,p,o,q⟩

theorem paired (em : Extensional M) (o : Graph.ordered M.mem c z p) :
    Ask fixed M (one c) ↔ Ask (test reader) M (two z p) :=
  forall_congr' fun x => exists_congr fun y => forall_congr' fun t => read_fixed em o t y x

theorem paired_in (em : Extensional M) (o : Graph.ordered M.mem c z p) :
    Replies fixed M (one c) h ↔ Replies (test reader) M (two z p) h :=
  forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun _ => read_fixed em o t y x

end SetLogic.Slice

/-! Fix a four-place matrix. With six clauses KP proves the corresponding reflection,
while with seven clauses the same reflection yields reflection for every bounded
matrix above a given set. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open OneMatrix (six)
open Seven.Graph Seven.Recode

theorem one_eq (ρ : Fin 1 → D) : one (ρ 0) = ρ := by
  have g := env (n := 0) ρ
  rw [show ρ ∘ Fin.succ = Fin.elim0 from funext fun i => Fin.elim0 i] at g
  exact g

def leaf (L : Fragment) : F 0 := close (reflection L fixed)
theorem ax (L : Fragment) : T (leaf L) := T.reflect L _ fixed_mat

theorem left_read {A : F 4} (k : KPRules M) (em : Extensional M)
    (a : Matrix A) {p z : D} (i : Interior M h Seven.table)
    (l : M.mem z h) (r : M.mem p h) (w : Replies (test A) M (two z p) h) :
    Replies A M (one p) h := by
  have vp : Members M h (one p) := Members.extend (fun j => Fin.elim0 j) r
  exact recover k em a i (vp.extend l) w

theorem get_reflected {A : F 4} {L : Fragment}
    (s : TrueIn M (close (reflection L A))) (c : D) (p : Ask A M (one c)) :
    ∃ d, Interior M d L ∧ M.mem c d ∧ Replies A M (one c) d := by
  obtain ⟨d,i,v,w⟩ := (reflects A M (one c) L).mp ((sat_close M _).mp s (one c)) p
  exact ⟨d,i,v 0,w⟩

theorem add_set {A : F 4} {p : D} (z : D) (j : Ask A M (one p)) :
    Ask (test A) M (two z p) := promote (σ := two z p) j

theorem enter (k : KPRules M) (em : Extensional M)
    (s : TrueIn M (leaf Seven.table)) (z p : D) (j : Ask reader M (one p)) :
    ∃ d, Interior M d Seven.table ∧ M.mem z d ∧ M.mem p d ∧
      Replies reader M (one p) d := by
  obtain ⟨c,o⟩ := (kp_valid k).make_ordered z p
  obtain ⟨d,i,v,w⟩ := get_reflected (A := fixed) (L := Seven.table) s c
    ((paired em o).mpr (add_set z j))
  have l := left_part i.trans v o
  have r := right_part i.trans v o
  exact ⟨d,i,l,r,left_read k em reader_mat i l r ((paired_in em o).mp w)⟩

theorem reduce_ask (k : KPRules M) (em : Extensional M)
    {A : F (n+3)} {ρ : Fin n → D} {p : D}
    (a : Matrix A) (g : Param A M ρ p) (i : Interior M h Seven.table)
    (r : M.mem p h) (u : Replies reader M (one p) h) :
    Members M h ρ ∧ Replies A M ρ h := by
  obtain ⟨b,lw⟩ := g.below em i.trans r
  have e' := ext_domain em i.trans
  have k' := (kp_rules _).mp (Seven.all_KP k em i)
  have vp : Members M h (one p) := Members.extend (fun j => Fin.elim0 j) r
  have u' := (relative reader reader_mat i.trans vp).mpr u
  have t : Ask reader (onDomain M h) (one ⟨p,r⟩) :=
    Eq.mpr (congrArg (Ask reader (onDomain M h)) (one_eq (down vp))) u'
  exact ⟨b,(relative A a i.trans b).mp ((lw.ask k' e').mp t)⟩

theorem return_to {A : F (n+3)} (k : KPRules M) (em : Extensional M)
    (a : Matrix A) (s : TrueIn M (leaf Seven.table)) (ρ : Fin n → D) (z : D)
    (q : Ask A M ρ) :
    ∃ h, Interior M h Seven.table ∧ M.mem z h ∧ Members M h ρ ∧ Replies A M ρ h := by
  obtain ⟨p,g⟩ := make_param k a ρ
  obtain ⟨d,i,l,r,u⟩ := enter k em s z p ((g.ask k em).mpr q)
  exact ⟨d,i,l,reduce_ask k em a g i r u⟩

end SetLogic.Slice

/-! Replace arbitrary three-block reflection by one fixed four-place reflection.
Compare all derivations, including sequents with free variables. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open OneMatrix (six)
variable {B : AxSet} {Γ : Seq m} {L : Fragment}

def ReflectsAll (C : F 0) :=
  ∀ {j} {A : F (j+3)}, Matrix A → ∀ H : Fragment, Provable KP (imp C (close (reflection H A)))

theorem all_reflection : ReflectsAll (leaf Seven.table) := by
  intro j A a H
  apply completeKP (.imp (ax _).pure (T.reflect H _ a).pure)
  intro D M em k
  apply (sat_imp ..).mpr
  intro s
  apply (sat_close M _).mpr
  intro ρ
  apply (reflects ..).mpr
  intro q
  obtain ⟨z,_⟩ := k.inf
  obtain ⟨d,i,_,v,w⟩ := return_to k em a s ρ z q
  exact ⟨d,Seven.all_fragments k em i H,v,w⟩

inductive Add (B : AxSet) (C : F 0) : AxSet where
  | base {H : F 0} : B H → Add B C H
  | step : Add B C C

variable {C : F 0}

end SetLogic.Slice

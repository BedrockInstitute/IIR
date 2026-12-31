module

public import IIR.Arithmetization.OriginalRules

@[expose] public section

set_option autoImplicit false

/-! Expand B as a right-associated conjunction in the prescribed order. It includes
four elementary sentences, two address lookup clauses, tags 0 through 5, uniform
separation and collection, and five additional clauses. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open Seven Seven.Original

def initial {P : Rel 0} (t : Defines .unbounded P) : Defines .unbounded (n := 0)
    (fun D M ρ => basics M.mem ∧ look M.mem ∧ P D M ρ) := by
  simp only [basics, look, and_assoc]
  unfold Graph.exactPair Graph.allIn Graph.same Graph.sub
  repeat' first | exact t | apply nil | apply op | apply atAccess |
    (apply Defines.weaken; apply dSingle) | formula_step

def terminal : Defines .unbounded (n := 0)
    (fun _ M _ => uniform M.mem ∧ Additions M) := by
  simp only [uniform, and_assoc]
  unfold Graph.sub
  repeat' first | exact dAdditions | apply atAnswer | apply atReply | formula_step

def dB : Defines .unbounded (n := 0)
    (fun _ M _ => clauses M.mem ∧ Additions M) := by
  unfold clauses
  simp only [and_assoc]
  exact initial
    ((dLaw 0 (by decide)).conj
    ((dLaw 1 (by decide)).conj
    ((dLaw 2 (by decide)).conj
    ((dLaw 3 (by decide)).conj
    ((dLaw 4 (by decide)).conj
    ((dLaw 5 (by decide)).conj terminal))))))

def B : F 0 := dB.form

theorem pure_B : Pure B := dB.valid.isPure

theorem specification (e : Extensional M) :
    TrueIn M B ↔ LocalRules M ∧ Additions M :=
  (dB.spec M e Fin.elim0).trans (and_congr_left' ⟨gives e,extract⟩)

theorem extension (e : Extensional M) :
    TrueIn M B ↔ TrueIn M Original.B ∧ ∃ w, Omega M w := by
  rw [specification e, Original.specification e]
  exact and_congr_right (fun h => exact_additions h e)

theorem delivers : Delivers B := fun _ e h => ((specification e).mp h).1

theorem verified : Provable KP B := by
  apply completeKP pure_B
  intro D M e k
  apply (extension e).mpr
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  exact ⟨(Original.specification e).mpr s,exists_omega k e⟩

theorem any_leaves {L : Fragment} (g : Provable (leaves L) B) (C : F 0) :
    Provable (S₀ (Version.single.system L)) C ↔ Provable (S₀ basis) C :=
  leaf_system g delivers

end SetLogic.Origin

/-! Each node of a certified proof tree checks renaming, substitution, duality, the
full conclusion and the child nodes as required by its rule. Axiom leaves are
restricted to KP. Logical formulas may use Ad freely. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

inductive Certified : {n : Nat} → Seq n → Type
  | init {n : Nat} (A : F n) : Certified [A, neg A]
  | ax {n : Nat} {C : F 0} : Leaf C → Certified (n := n) [embed C]
  | sub {n : Nat} {Γ Δ : Seq n} : Inclusion Δ Γ → Certified Γ → Certified Δ
  | cut {n : Nat} (A : F n) {Γ} : Certified (A :: Γ) → Certified (neg A :: Γ) → Certified Γ
  | and {n : Nat} {A B : F n} {Γ} : Certified (A :: Γ) → Certified (B :: Γ) →
      Certified (.and A B :: Γ)
  | or {n : Nat} {A B : F n} {Γ} : Certified (A :: B :: Γ) → Certified (.or A B :: Γ)
  | all {n : Nat} {A : F (n+1)} {Γ} : Certified (A :: lift Γ) → Certified (.all A :: Γ)
  | ex {n : Nat} (A : F (n+1)) (x : Fin n) {Γ} : Certified (inst A x :: Γ) →
      Certified (.ex A :: Γ)
  | fresh {n : Nat} {Γ : Seq n} : Certified (lift Γ) → Certified Γ

namespace Certified
open Seven
variable {Γ : Seq n}

theorem complete (p : Deriv KP Γ) : Nonempty (Certified Γ) := by
  induction p with
  | init A => exact ⟨.init A⟩
  | ax f => exact ⟨.ax (Classical.choice (Leaf.lift f))⟩
  | sub s _ ih => exact ⟨.sub (Classical.choice (Inclusion.lift s)) (Classical.choice ih)⟩
  | cut A _ _ l r => exact ⟨.cut A (Classical.choice l) (Classical.choice r)⟩
  | and _ _ l r => exact ⟨.and (Classical.choice l) (Classical.choice r)⟩
  | or _ l => exact ⟨.or (Classical.choice l)⟩
  | all _ l => exact ⟨.all (Classical.choice l)⟩
  | ex A x _ l => exact ⟨.ex A x (Classical.choice l)⟩
  | fresh _ l => exact ⟨.fresh (Classical.choice l)⟩

def list : {n : Nat} → {Γ : Seq n} → Certified Γ → Fragment
  | _,_,.init _ => []
  | _,_,.ax v => [⟨_,v.sound⟩]
  | _,_,.sub _ t => list t
  | _,_,.cut _ l r => list l ++ list r
  | _,_,.and l r => list l ++ list r
  | _,_,.or t => list t
  | _,_,.all t => list t
  | _,_,.ex _ _ t => list t
  | _,_,.fresh t => list t

theorem replay (p : Certified Γ) : Deriv (leaves p.list) Γ := by
  induction p with
  | init A => exact .init A
  | ax f => exact .ax (.head _)
  | sub s _ ih => exact .sub s.sound ih
  | cut A l r t u =>
    exact .cut A
      (enlarge (fun _ e => List.mem_append_left r.list e) t)
      (enlarge (fun _ e => List.mem_append_right l.list e) u)
  | and l r t u =>
    exact .and
      (enlarge (fun _ e => List.mem_append_left r.list e) t)
      (enlarge (fun _ e => List.mem_append_right l.list e) u)
  | or _ t => exact .or t
  | all _ t => exact .all t
  | ex A x _ t => exact .ex A x t
  | fresh _ t => exact .fresh t

end Certified

end SetLogic.Origin

/-! Order strings first by length and then by the first differing bit, with zero
before one. Existence and uniqueness of a least string are used only in the
metatheory. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

inductive Lex : List Bool → List Bool → Prop
  | diff (u v) : Lex (false :: u) (true :: v)
  | same (b) {u v} : Lex u v → Lex (b :: u) (b :: v)

def Before (x y : List Bool) : Prop :=
  x.length < y.length ∨ (x.length = y.length ∧ Lex x y)

def First (P : List Bool → Prop) (x : List Bool) : Prop :=
  P x ∧ ∀ y, P y → x = y ∨ Before x y

theorem shortest (P : Nat → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨x,t⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases s : ∃ y, y < x ∧ P y
    · obtain ⟨y,u,v⟩ := s
      exact ih y u v
    · exact ⟨x,t,fun y g => Nat.le_of_not_lt fun v => s ⟨y,v,g⟩⟩

theorem first_at (k : Nat) (P : List Bool → Prop) (h : ∃ x, x.length = k ∧ P x) :
    ∃ x, x.length = k ∧ P x ∧ ∀ y, y.length = k → P y → x = y ∨ Lex x y := by
  induction k generalizing P with
  | zero =>
    obtain ⟨x,m,u⟩ := h
    obtain rfl := List.length_eq_zero_iff.mp m
    exact ⟨[],rfl,u,fun y e _ => .inl (List.length_eq_zero_iff.mp e).symm⟩
  | succ k ih =>
    have run (b : Bool) (p : ∃ x, List.length x = k ∧ P (b :: x)) := ih (fun x => P (b :: x)) p
    by_cases z : ∃ x, List.length x = k ∧ P (false :: x)
    · obtain ⟨x,m,u,t⟩ := run false z
      refine ⟨false :: x,by simp [m],u,?_⟩
      rintro (_|⟨b,y⟩) e v
      · cases e
      cases b
      · exact (t _ (Nat.succ.inj e) v).imp (congrArg _) (Lex.same false)
      · exact .inr (.diff x y)
    · have one : ∃ x, List.length x = k ∧ P (true :: x) := by
        obtain ⟨(_|⟨b,x⟩),m,v⟩ := h
        · cases m
        cases b
        · exact (z ⟨x,Nat.succ.inj m,v⟩).elim
        · exact ⟨x,Nat.succ.inj m,v⟩
      obtain ⟨x,m,u,t⟩ := run true one
      refine ⟨true :: x,by simp [m],u,?_⟩
      rintro (_|⟨b,y⟩) e v
      · cases e
      cases b
      · exact (z ⟨y,Nat.succ.inj e,v⟩).elim
      · exact (t _ (Nat.succ.inj e) v).imp (congrArg _) (Lex.same true)

theorem first (P : List Bool → Prop) (p : ∃ x, P x) : ∃ x, First P x := by
  obtain ⟨x,u⟩ := p
  obtain ⟨k,g,t⟩ := shortest (fun k => ∃ x, List.length x = k ∧ P x) ⟨_,x,rfl,u⟩
  obtain ⟨a,h,q,v⟩ := first_at k P g
  refine ⟨a,q,fun y e => ?_⟩
  rcases Nat.eq_or_lt_of_le (t y.length ⟨y,rfl,e⟩) with r|r
  · exact (v y r.symm e).imp_right (fun l => .inr ⟨h.trans r,l⟩)
  · exact .inr (.inl (h.symm ▸ r))

end SetLogic.Origin

/-! The numeric fields of a rule node give the context size, the arity of the
inference and any additional numeric parameters. Its subtrees encode the full
conclusion, rule arguments and certificates, followed by the premises from left to
right. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

namespace Certified

def wire : {n : Nat} → {Γ : Seq n} → Certified Γ → Wire
  | n,_,.init A => .node 0 [n,0] [conclusion [A, neg A],form A]
  | n,_,@Certified.ax _ C v => .node 1 [n,0] [conclusion (n := n) [embed C],form C,.node 0 [] [v.wire]]
  | n,Γ,.sub s t => .node 2 [n,1] [conclusion Γ,s.wire,wire t]
  | n,Γ,.cut A l r => .node 3 [n,2] [conclusion Γ,form A,wire l,wire r]
  | n,_,@Certified.and _ A B Γ l r => .node 4 [n,2] [conclusion (.and A B :: Γ),form A,form B,wire l,wire r]
  | n,_,@Certified.or _ A B Γ t => .node 5 [n,1] [conclusion (.or A B :: Γ),form A,form B,wire t]
  | n,_,@Certified.all _ A Γ t => .node 6 [n,1] [conclusion (.all A :: Γ),form A,wire t]
  | n,_,@Certified.ex _ A x Γ t => .node 7 [n,1,x.val] [conclusion (.ex A :: Γ),form A,wire t]
  | n,Γ,.fresh t => .node 8 [n,1] [conclusion Γ,wire t]

def bits {Γ : Seq n} (p : Certified Γ) : List Bool := p.wire.bits

end Certified

end SetLogic.Origin

/-! For each closed theorem of KP take the unique external proof tree whose complete
encoding is shortest and then lexicographically least. -/
namespace SetLogic.Origin
open SetLogic
variable {n : Nat}

open Seven

def accepted (C : F 0) (u : List Bool) : Prop := ∃ p : Certified [C], p.bits = u

def Earliest {C : F 0} (p : Certified [C]) := First (accepted C) p.bits

theorem inhabited {C : F 0} (h : Provable KP C) : ∃ p : Certified [C], Earliest p := by
  obtain ⟨p⟩ := Certified.complete h
  obtain ⟨u,s⟩ := first (accepted C) ⟨p.bits,p,rfl⟩
  obtain ⟨q,m⟩ := s.1
  subst u
  exact ⟨q,s⟩

noncomputable def chosen {C : F 0} (h : Provable KP C) : Certified [C] :=
  Classical.choose (inhabited h)

theorem selected_leaves {C : F 0} (h : Provable KP C) :
    Provable (leaves (chosen h).list) C := (chosen h).replay

end SetLogic.Origin

/-! In the single verification clause the bounds for the two components of p come
successively from p and its members. The package Y contains y, C and R. Both
environments and the components used to unpack each row are read from C. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open Seven

def δ : F 3 := (Seven.verify 2 1 0).form

theorem bounded : Matrix δ := (Seven.verify 2 1 0).cert

def fixed (L : Fragment) : Basis := ⟨L,δ,bounded⟩

theorem projection {p e a : D} (em : Extensional M) (h : Graph.ordered M.mem p e a)
    (x Y : D) : Sat M (three Y x p) δ ↔ ticket M.mem e x a Y :=
  Version.single.ticket_iff [] (fun _ _ _ r => rep em r ▸ id) h rfl x Y

theorem witness {p e a : D} (k : KPRules M) (em : Extensional M) (h : Graph.ordered M.mem p e a)
    (x : D) : (∃ Y, Sat M (three Y x p) δ) ↔ ∃ y, reply M.mem e y x a := by
  constructor
  · rintro ⟨Y,t⟩
    obtain ⟨y,_,f⟩ := ((projection em h x Y).mp t).reply
    exact ⟨y,f⟩
  · rintro ⟨y,q⟩
    obtain ⟨Y,t⟩ := (kp_valid k).present q
    exact ⟨Y,(projection em h x Y).mpr t⟩

end SetLogic.Origin

/-! Read L₀ in preorder from the first complete certified derivation of B. We compare
the resulting inside condition, extra axiom and closed consequences in both directions
with those for the seven-axiom table. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open Seven

noncomputable def L₀ : Fragment := (chosen verified).list

noncomputable def original : Basis := fixed L₀

theorem old_proof : Provable (leaves L₀) B := selected_leaves verified

theorem same_sentences (C : F 0) :
    Provable (S₀ original) C ↔ Provable (S₀ basis) C :=
  any_leaves old_proof C

end SetLogic.Origin

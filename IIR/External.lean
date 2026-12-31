module

public import IIR.SetTheory.Hierarchy

@[expose] public section

set_option autoImplicit false

/-! Recursive Mahlo reflection for arbitrary finite tuples of parameters, bounded
matrices and finite lists of KP axioms. These definitions use neither the semantics of
IIR nor program codes. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

def ask (A : F (n+2)) : F n := .all (.ex A)

def localAsk (L : Fragment) (A : F (n+2)) : F (n+1) :=
  .and (inside 0 L) (parameters (n := n) Fin.succ 0 (restrict 0 (wk (ask A))))

def principle (L : Fragment) (A : F (n+2)) : F 0 :=
  close (imp (ask A) (.ex (localAsk L A)))

inductive KPM : AxSet where
  | base {a : F 0} : KP a → KPM a
  | reflect {n : Nat} (L : Fragment) (A : F (n+2)) : Matrix A → KPM (principle L A)

def admissible (M : Model D) (d : D) := Transitive M d ∧ Models (onDomain M d) KP

def mahlo (M : Model D) (d : D) := Transitive M d ∧ Models (onDomain M d) KPM

def reflects (M : Model D) :=
  ∀ {n : Nat} (A : F (n+2)), Matrix A → ∀ ρ : Fin n → D, Move.ForAll A M ρ →
    ∃ d, admissible M d ∧ ∃ m : Members M d ρ, Move.ForAll A (onDomain M d) (Slice.down m)

theorem admissible.interior (t : admissible M d) (L : Fragment) : Interior M d L := by
  refine ⟨t.1,?_,fun c _ => (true_domain M d _).mp (t.2 c.property)⟩
  obtain ⟨x,⟨y,h⟩,s⟩ := ((kp_rules _).mp t.2).inf
  refine ⟨x.val,x.property,⟨y.val,h⟩,fun z i => ?_⟩
  obtain ⟨a,j,b⟩ := s ⟨z,t.1 x.property i⟩ i
  exact ⟨a.val,j,b⟩

theorem read_local (L : Fragment) (A : F (n+2)) (ρ : Fin n → D) :
    Sat M (cons d ρ) (localAsk L A) ↔ Interior M d L ∧
      ∃ m : Members M d ρ, Move.ForAll A (onDomain M d) (Slice.down m) := by
  rw [localAsk,Sat,sat_inside,sat_parameters,sat_restrict,scoped_wk]
  refine and_congr_right' ⟨fun p => ⟨p.1,?_⟩,?_⟩
  · exact (sat_domain M d (Slice.down p.1) (ask A)).mpr p.2
  · rintro ⟨m,g⟩
    exact ⟨m,(sat_domain M d (Slice.down m) (ask A)).mp g⟩

theorem read_principle (L : Fragment) (A : F (n+2)) :
    TrueIn M (principle L A) ↔ ∀ ρ, Move.ForAll A M ρ →
      ∃ d, Interior M d L ∧
        ∃ m : Members M d ρ, Move.ForAll A (onDomain M d) (Slice.down m) := by
  simp only [principle,sat_close,sat_imp]
  exact forall_congr' fun ρ => imp_congr Iff.rfl (exists_congr fun _ => read_local L A ρ)

theorem models (e : Extensional M) : Models M KPM ↔ Models M KP ∧ reflects M := by
  constructor
  · intro r
    have k : Models M KP := fun _ p => r (.base p)
    refine ⟨k,?_⟩
    intro n A a ρ p
    obtain ⟨b,h,v⟩ := (read_principle ..).mp (r (.reflect Seven.table A a)) ρ p
    exact ⟨b,⟨h.trans,Seven.all_KP ((kp_rules _).mp k) e h⟩,v⟩
  · rintro ⟨k,r⟩ _ ax
    cases ax with
    | base b => exact k b
    | reflect L A a =>
      apply (read_principle L A).mpr
      intro ρ b
      obtain ⟨d,h,x⟩ := r A a ρ b
      exact ⟨d,h.interior L,x⟩

end RecursiveMahlo

end IIR

namespace SetLogic.Sharing
variable {n : Nat}
def ignore (B : F (n+1)) := ren (up (Fin.succ : Fin n → Fin (n+1))) B
end SetLogic.Sharing

namespace SetLogic.Sharing
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {v : D} {n m : Nat}

open Slice Increment

variable {A : F n} {ρ : Fin n → D}

theorem parameters_bounded (r : Ren m n) (i : Fin n) (b : Matrix A) :
    Matrix (parameters r i A) := by
  induction m with
  | zero => exact b
  | succ _ ih => exact .both .pos (ih _)

def home (L : Fragment) (A : F n) : F (n+1) :=
  .and (inside 0 L) (parameters (n := n) Fin.succ 0 (restrict 0 (wk A)))

theorem home_bounded (L : Fragment) (b : SetLogic.Pure A) : Matrix (home L A) :=
  .both (matrix_inside ..) (parameters_bounded _ _ ((b.rename Fin.succ).within _))

theorem read_home (L : Fragment) :
    Sat M (cons v ρ) (home L A) ↔
      Interior M v L ∧ Members M v ρ ∧ Scoped M v ρ A := by
  rw [home,Sat,sat_inside,sat_parameters,sat_restrict,scoped_wk]
  exact Iff.rfl

end SetLogic.Sharing

/-! The axiom scheme takes an arbitrary finite list of KPM axioms to hold in each
transitive domain. The length of the chain is specified externally. -/
namespace IIR

namespace RecursiveMahlo
open SetLogic
variable {D : Type} {M : Model D} {n : Nat} {d : D}

theorem KPM.pure {a : F 0} (r : KPM a) : Pure a := by
  cases r with
  | base k => exact k.pure
  | reflect L A a =>
    have b : Pure (ask A) := .each (.some a.pure)
    exact (b.imp (.some (Sharing.home_bounded L b).pure)).closed

abbrev Part := List {a : F 0 // KPM a}

def insidePart (j : Fin n) : Part → F n
  | [] => inside j []
  | a :: L => .and (restrict j (embed a.val)) (insidePart j L)

def supports (M : Model D) (d : D) (L : Part) :=
  Interior M d [] ∧ ∀ a ∈ L, TrueIn (onDomain M d) a.val

theorem read_part (j : Fin n) (ρ : Fin n → D) (L : Part) :
    Sat M ρ (insidePart j L) ↔ supports M (ρ j) L := by
  induction L with
  | nil => simp [insidePart,supports,sat_inside]
  | cons a L ih =>
    rw [insidePart,Sat,sat_restrict,scoped_embed,← true_domain,ih]
    simp only [supports,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem bounded (j : Fin n) (L : Part) : Matrix (insidePart j L) := by
  induction L with
  | nil => exact matrix_inside _ _
  | cons a L ih => exact .both ((a.property.pure.rename _).within _) ih

/-- A request of index k describes k+1 domains satisfying the same
finite list L. Each smaller domain belongs to the preceding one. -/
def many (L : Part) : Nat → F 1
  | 0 => insidePart 0 L
  | k+1 => .and (insidePart 0 L) (bex 0 (ren (fun _ => 0) (many L k)))

def demand (k : Nat) (L : Part) : F 0 := .ex (many L k)

/-- At fixed k the reflection tests still range over all external finite
lists. Compressing those tests is a theorem of the calibration, not part of
the definition of a stage. -/
inductive stage (k : Nat) : AxSet where
  | base {a : F 0} : KP a → stage k a
  | levels (L : Part) : stage k (demand k L)

/-- External union of the stage theories. A finite proof can use finitely
many lengths and lists. This definition does not demand a sequence witnessing
all lengths inside the object theory. -/
def external : AxSet := fun a => ∃ k, stage k a

theorem pure_demand (k : Nat) (L : Part) : Pure (demand k L) := by
  have b : Matrix (many L k) := by
    induction k with
    | zero => exact bounded _ _
    | succ i h => exact .both (bounded _ _) (.some (h.rename _))
  exact .some b.pure

def chain (M : Model D) (P : D → Prop) : Nat → D → Prop
  | 0, d => P d
  | k+1, d => P d ∧ ∃ x, M.mem x d ∧ chain M P k x

theorem read_many (L : Part) (k : Nat) (d : D) :
    Sat M (one d) (many L k) ↔ chain M (fun x => supports M x L) k d := by
  induction k generalizing d with
  | zero => exact read_part 0 _ _
  | succ i h =>
    rw [many,Sat,read_part,sat_bex,chain]
    refine and_congr_right' (exists_congr fun x => and_congr_right' ?_)
    rw [sat_ren]
    have e : cons x (one d) ∘ (fun _ : Fin 1 => 0) = one x :=
      funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [e,h]

theorem read_demand (k : Nat) (L : Part) :
    TrueIn M (demand k L) ↔ ∃ d, chain M (fun x => supports M x L) k d :=
  exists_congr (read_many L k)

end RecursiveMahlo

end IIR

module

public import IIR.SetTheory.StrictIncrease

@[expose] public section

set_option autoImplicit false

/-! Fix a rule for two-block reflection. The rule itself has three quantifier blocks
and allows reflection of an established two-block sentence with arbitrary parameters. -/
namespace SetLogic.Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C E : F 0}

open Seven
variable (b : Basis)

def universal : Basis := Version.single.system table

variable {E : F 2}

end SetLogic.Triple

/-! Each record stores a domain and a set height. For a lower request, check the
actual premise in that domain and require a member of the domain as a reply. -/
namespace SetLogic.Rank
open Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C : F 0}

abbrev Total (M : Model D) (p : D) := Sat M (one p) universal.total

def dTwo {A : F 2} (a : Matrix A) {x y : Val n}
    (i : Formula.Index x) (j : Formula.Index y) :
    Defines .bounded (n := n)
      (fun D M ρ => Sat M (two (x D M ρ) (y D M ρ)) A) := by
  refine ⟨_,a.rename (two i.pos j.pos),fun M _ ρ => ?_⟩
  rw [sat_ren,i.read,j.read]
  simp only [two,one,Horn.cons_map,OneMatrix.nil]

end SetLogic.Rank

/-! Reflect three conditions together at the induction step. The smaller domain sees
earlier requests, the two-block property of the current parameter and the fixed
additional requirement. -/
namespace SetLogic.Rank
open Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C : F 0}

theorem cell_read (d a : D) :
    Sat M (two d a) (cell C) ↔
      M.mem a d ∧ Interior M d Seven.table ∧ Within M d C := by
  simp only [cell,Sat,sat_inside,sat_restrict,scoped_embed]
  exact Iff.rfl

end SetLogic.Rank

/-! Use the original single-branch matrix to reflect a two-block totality assertion
with any number of parameters. Check the same original problem again inside the
smaller domain. -/
namespace SetLogic.Move
open Rank
open Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C : F 0} {a d : D}

open Seven (Encoded Listed)
variable {ρ : Fin n → D} {B : F (n+2)} {p : D}
def ForAll (B : F (n+2)) (M : Model D) (ρ : Fin n → D) :=
  ∀ x, ∃ y, Sat M (cons y (cons x ρ)) B

def Program (B : F (n+2)) (M : Model D) (ρ : Fin n → D) (p : D) :=
  ∃ e l, Encoded M.mem B e ∧ Listed M.mem ρ l ∧ ordered M.mem p e l

theorem make (k : KPRules M) (b : Matrix B) (ρ : Fin n → D) :
    ∃ p, Program B M ρ p := by
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  obtain ⟨e,w⟩ := s.encode b
  obtain ⟨l,g⟩ := s.environment ρ
  obtain ⟨p,o⟩ := s.link e l
  exact ⟨p,e,l,w,g,o⟩

theorem Program.eq (u : Program B M ρ p) (k : KPRules M) (em : Extensional M) :
    Total M p ↔ ForAll B M ρ := by
  obtain ⟨e,l,w,g,o⟩ := u
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  exact forall_congr' fun x =>
    (Origin.witness k em o x).trans (exists_congr fun y => s.reply_value em w g x y)

theorem Program.lower (u : Program B M ρ p) (em : Extensional M) (t : Transitive M d)
    (i : M.mem p d) :
    ∃ m : Members M d ρ, Program B (onDomain M d) (down m) ⟨p,i⟩ := by
  obtain ⟨e,l,w,g,o⟩ := u
  have he := left_part t i o
  have hl := right_part t i o
  obtain ⟨m,h⟩ := unpack_env g t hl
  exact ⟨m,⟨e,he⟩,⟨l,hl⟩,w.down em t he,h,(Seven.ordered_domain t _ _ _).mpr o⟩

end SetLogic.Move

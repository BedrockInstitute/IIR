module

public import IIR.Direct.Reflection
public import IIR.Judgments.Closed

@[expose] public section

set_option autoImplicit false

/-! One ambient proof supplies its finite obligations. Pass a counterexample through precisely these worlds. -/

namespace Annotated.Layered.Direct
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open IIR.RecursiveMahlo (Part insidePart many demand external)
open SetLogic (F KP Matrix cons ren neg)
open StableTest (Sheet Present Scoped Closed)

variable {M : Frame} {d : Diagram M} {w : M.World} {k n : Nat} {L R : Part}

/-- Split off the part independent of the list. In particular the empty
fragment still demands transitivity and infinity. -/
theorem pieces (ρ : M.Env 1 w) :
    d.Holds ρ (insidePart 0 L) ↔ d.Holds ρ (SetLogic.inside 0 []) ∧
      ∀ a ∈ L, d.Holds ρ (SetLogic.restrict 0 (SetLogic.embed a.val)) := by
  induction L with
  | nil => exact ⟨fun h => ⟨h,fun _ t => False.elim (List.not_mem_nil t)⟩, And.left⟩
  | cons a L ih =>
    rw [insidePart,List.forall_mem_cons]
    exact ⟨fun h => ⟨(ih.mp h.2).1,h.1,(ih.mp h.2).2⟩,
      fun h => ⟨h.2.1,ih.mpr ⟨h.1,h.2.2⟩⟩⟩

theorem narrow (f : R ⊆ L) (ρ : M.Env 1 w) (p : d.Holds ρ (insidePart 0 L)) :
    d.Holds ρ (insidePart 0 R) := by
  obtain ⟨h,t⟩ := (pieces (d:=d) (L:=L) ρ).mp p
  exact (pieces (d:=d) (L:=R) ρ).mpr ⟨h,fun a b => t a (f b)⟩

theorem projectRows (f : R ⊆ L) (n : Nat) (ρ : M.Env 1 w) (p : d.Holds ρ (many L n)) :
    d.Holds ρ (many R n) := by
  induction n generalizing w with
  | zero => exact narrow (d:=d) f ρ p
  | succ n ih =>
    rw [many] at p ⊢
    refine ⟨narrow (d:=d) f ρ p.1,?_⟩
    apply (StableTest.Rise.someIn d ρ 0 _).mpr
    intro v e t
    refine (StableTest.Rise.someIn d ρ 0 (ren (fun _ => 0) (many L n))).mp p.2 e ?_
    intro u g x l h
    apply t g x l
    unfold Diagram.Holds at h ⊢
    rw [renamed] at h ⊢
    exact ih _ h

theorem project (f : R ⊆ L) (b : k ≤ n) (p : Present d w (demand n L)) :
    Present d w (demand k R) := by
  induction b with
  | refl =>
    apply (d.val (demand k R)).stable (w:=w) (ρ:=Fin.elim0)
    intro v e t
    apply StableTest.unpack (d:=d) (C:=many L k) (ρ:=Fin.elim0) (w:=v) (p.next e)
    intro u g x h
    apply t g
    apply IIR.Beth.Frame.Truth.pack _ x
    rw [show M.move g (M.move e (Fin.elim0 : M.Env 0 w)) = M.move g Fin.elim0 from
          funext fun j => Fin.elim0 j]
    exact projectRows (d:=d) f k _ h
  | @step n _ ih =>
    rw [demand,many] at p
    apply ih
    exact @StableTest.shorter M d w (many L n) (insidePart 0 L) @p

/-- Join only the finitely many requests of this derivation. No model
completeness or choice of a common domain for all derivations is used. -/
theorem compile (T : Sheet external) :
    ∃ (J : Sheet KP) (L : Part) (n : Nat), ∀ {M : Frame} (d : Diagram M) {w : M.World},
      Scoped J d w → Present d w (demand n L) → Scoped T d w := by
  induction T with
  | nil => exact ⟨[],[],0,fun _ _ _ _ _ t => False.elim (List.not_mem_nil t)⟩
  | cons a T ih =>
    obtain ⟨J,L,n,r⟩ := ih
    obtain ⟨C,k,c⟩ := a
    cases c with
    | base e =>
      refine ⟨⟨C,e⟩ :: J,L,n,?_⟩
      intro M d w s t a g
      rcases List.mem_cons.mp g with rfl | p
      · exact s _ (.head _)
      · exact r d (fun a b => s a (.tail _ b)) t a p
    | levels R =>
      refine ⟨J,L++R,max n k,?_⟩
      intro M d w s t a g
      rcases List.mem_cons.mp g with rfl | p
      · exact project (d:=d) (w:=w) (L:=L++R) (R:=R)
          (fun _ h => List.mem_append_right _ h) (Nat.le_max_right n k) t
      · exact r d s (project (d:=d) (w:=w) (L:=L++R) (R:=L)
          (fun _ h => List.mem_append_left _ h) (Nat.le_max_left n k) t) a p

def bad (A : F k) (C : F (k+1)) := F.and (ren Fin.succ A) (neg C)

theorem collect {A : F k} {C : F (k+1)}
    (p : SetLogic.Provable external (SetLogic.close (SetLogic.imp A (.all C)))) :
    ∃ (J : Sheet KP) (L : Part) (n : Nat), Closed (bad A C) J (many L n) := by
  obtain ⟨T,q⟩ := StableTest.finite p
  obtain ⟨J,L,n,s⟩ := compile T
  refine ⟨J,L,n,?_⟩
  intro M d w j x b ρ t
  have h : Present d w (demand n L) :=
    IIR.Beth.Frame.Truth.pack (d.val (many L n)) x b
  exact StableTest.collision (d:=d) A C ρ (StableTest.atBase q (s d j h).selected) t

end Annotated.Layered.Direct

namespace Annotated.Layered.Direct
open IIR.RecursiveMahlo (Part insidePart many external bounded)
open Mahlo.Canopy (Recipes WithTrees)
open StableTest StableTest.HeightTransfer
open SetLogic (F KP Matrix cons ren neg)

variable {k n : Nat} {B : F k} {L : Part} {P : Class} {J : Sheet KP}

theorem matrix (L : Part) (k : Nat) : Matrix (many L k) := by
  induction k with
  | zero => exact bounded _ _
  | succ i h => exact .both (bounded _ _) (.some (h.rename _))

section
variable [Book] [Recipes] [WithTrees] [WithComputation] [Charged 0]

/-- The carried matrix includes the old object and all old parameters.
A step in the chain only rolls back one existential marker. -/
theorem run (b : Matrix B) (h : UpTo n)
    (last : Roll (Store n) P (insidePart 0 L)) (t : EndAt P B (many L n)) : Dismiss B := by
  induction n generalizing P with
  | zero =>
    rw [many] at t
    exact groundAxis (last.opening b t)
  | succ n ih =>
    letI : Deep (n+1) := (h _ (Nat.le_refl _)).2
    letI : Deep n := (h n (Nat.le_succ _)).2
    letI : Charged n := (h n (Nat.le_succ _)).1
    rw [many] at t
    exact ih (fun j g => h j (Nat.le_succ_of_le g))
      ((access (i:=n) L).lift (pure L) (Rise.Names.table L))
      (last.back b (matrix L n) t)

/-- The last receiver satisfies precisely the requested KP sheet.
At n = 0 this still takes a real domain step. -/
theorem dismiss (b : Matrix B) (h : UpTo n) (r : Deep (n+1))
    (t : Closed B J (many L n)) : Dismiss B := by
  letI : Deep n := (h _ (Nat.le_refl _)).2
  letI : Charged n := (h _ (Nat.le_refl _)).1
  exact run (L:=L) b h ((access (i:=n) L).run (pure L) (Rise.Names.table L) J 0)
    (Paid.endAt (J:=J) (P:=Rise.Road J 0) (fun _ s => Rise.Supply.scope s) t)
end

end Annotated.Layered.Direct

namespace Annotated.Layered.Direct
open Mahlo.Canopy (Recipes WithTrees)
open IIR.RecursiveMahlo (external)
open SetLogic (F Matrix PR cons)
open SetLogic.PR.Arith (count TI v₁)
open StableTest NamesModel
open Annotated.Layered.Endpoint (start Args)
variable {q : PR 2}

section
variable [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
  [Recipes] [WithTrees] [WithComputation]

def Witness (q : PR 2) : Prop :=
  ∃ ρ : Args names (count q + 2) start, ρ 0 = omega start ∧
    ρ v₁ = graph q start ∧ HoldsAt q start ρ (PR.Good q)

theorem read (g : Witness q)
    (t : Dismiss (bad (PR.Good q) (TI (Fin.succ 0) (Fin.succ v₁) 0))) : Answers q := by
  obtain ⟨ρ,o,d,u⟩ := g
  have a : HoldsAt q start (cons (test q start) ρ) (TI (Fin.succ 0) (Fin.succ v₁) 0) := by
    apply (localAt q (TI (Fin.succ 0) (Fin.succ v₁) 0) start _).mpr
    exact stableOnce (PR.Good q) (TI (Fin.succ 0) (Fin.succ v₁) 0) t
      (w:=ground q start) rfl ρ (test q start) ((localAt q (PR.Good q) start ρ).mp u)
  have j := Subgraph.showing (w := start) (e := cons (test q start) ρ)
    (m := Fin.succ 0) (d := Fin.succ v₁) (b := 0) q o (by
      change GeneralIIR.Subgraph.Open.Image (Subgraph.machine q) (Subgraph.paired q) (w:=start) q (ρ v₁)
      rw [d]
      exact Subgraph.actualImage q q start) rfl
  exact Endpoint.read (j.recover a)
end

theorem release [Book] (u : Answers q) : Annotated.Model.Derives (Annotated.AccAll q) := by
  obtain ⟨t,h⟩ := u
  obtain ⟨e⟩ := h.has (Γ:=[]) (x:=()) ⟨.empty⟩
  exact ⟨t () [],⟨e.lower⟩⟩

open scoped Annotated.Layered.Starting

theorem lowerWith (g : ∀ [Book] [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules]
    [Recipes] [WithTrees] [WithComputation], Witness q)
    (p : SetLogic.Provable external (PR.WF q)) : Annotated.Wrap.Intrinsic q := by
  obtain ⟨J,L,n,z⟩ := collect (A:=PR.Good q) (C:=TI (Fin.succ 0) (Fin.succ v₁) 0) p
  letI := ledger (n+1) (n+1)
  letI : Charged 0 := ⟨Nat.succ_pos _⟩
  letI := Nova.Paid.syntaxPaid
  have r : Deep (n+1) := ⟨Nat.le_refl _⟩
  have f : HeightTransfer.UpTo n := fun j e => ⟨⟨Nat.lt_succ_of_le e⟩,⟨Nat.add_le_add_right (Nat.le_succ_of_le e) 2⟩⟩
  apply (Annotated.Wrap.translate q).mpr
  exact release (read g (dismiss (.both ((PR.matrix_good q).rename _) PR.Arith.mTI.dual) f r z))

end Annotated.Layered.Direct

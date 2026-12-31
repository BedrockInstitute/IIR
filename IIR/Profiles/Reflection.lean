module

public import IIR.Profiles.AdjacentLevels

@[expose] public section

set_option autoImplicit false

namespace MahloDomains.Shift

section
/-! Putting the entire old structure on top of a designated inner chain. -/
open SetLogic SetLogic.PR IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {i : Nat}

theorem trans (M : Model D) : Transitive (extra M) none := by
  rintro (_|x) (_|y) h k
  · exact False.elim h
  · exact False.elim h
  · exact False.elim k
  · trivial

theorem comes_out (i : Nat) (z : oldType M) :
    chain (old M) (supports (old M) · Fstar) i z →
    chain (extra M) (supports (extra M) · Fstar) i z.val := by
  have b : Matrix (many Fstar i) := by
    induction i with
    | zero => exact bounded _ _
    | succ i ih => exact .both (bounded _ _) (.some (ih.rename _))
  intro g
  have m := (read_many Fstar _ _).mpr g
  have t := (sat_domain (extra M) none (one z) (many Fstar i)).mp m
  have v := (b.absolute (trans M) (fun a => (one z a).property)).mp t
  have j : (fun a => (one z a).val) = one z.val :=
    funext fun a => Fin.cases rfl (fun x => Fin.elim0 x) a
  rw [j] at v
  exact (read_many ..).mp v

theorem inherits {A : AxSet} (h : Models M A) : Models (old M) A :=
  fun _ c => (on_sentence M _).mpr (h c)

theorem models (e : Extensional M) (k : Models M (add KPM i)) :
    Models (extra M) (Host i) := by
  have m : mahlo (extra M) none := ⟨trans M,inherits (fun _ a => k (.base a))⟩
  intro C r
  cases r with
  | base h => exact floor e ((kp_rules _).mp fun _ a => k (.base (.base a))) h
  | height =>
    refine (read_demand ..).mpr ⟨none,?_⟩
    cases i with
    | zero => exact mahlo.supports m
    | succ i =>
      obtain ⟨x,t⟩ := (read_demand i Fstar).mp (inherits k (.layers rfl Fstar))
      exact ⟨mahlo.supports m,x.val,x.property,comes_out i x t⟩

end

section
/-!
# Same primitive recursive tests for a single transitive extension
and its stronger ground theory
-/
open SetLogic SetLogic.PR IIR IIR.RecursiveMahlo SetLogic.Ordinal
variable {D : Type} {M : Model D} {i : Nat} {q : PR 2}

theorem recover (e : Extensional M) (k : KPRules M)
    (p : TrueIn (extra M) (PR.WF q)) :
    TrueIn M (PR.WF q) := by
  apply (on_sentence M _).mp
  have h := (kp_rules _).mp (inherits ((kp_rules _).mpr k))
  have b := ext_domain (ext e k) (trans M)
  apply (wf_arithmetic h b q).mpr
  intro w f
  have v := (Mixed.exact (ext e k) (floor e k) (trans M) f q).mp p
  intro Y u s
  refine v Y.val ?_ (fun x g => s x (fun y z => g y z))
  intro x p
  exact u ⟨x,(trans M) Y.property p⟩ p

theorem upper (p : Provable (Host i) (PR.WF q)) :
    Provable (add KPM i) (PR.WF q) := by
  apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ h => h.pure) _) (pure_wf q)
  intro W N e k
  have r := (kp_rules _).mp (fun _ a => k (.base (.base a)))
  exact recover e r (SetLogic.sound (models e k) p)

theorem same (i : Nat) (q : PR 2) :
    Provable (Host i) (PR.WF q) ↔ Provable (add KPM i) (PR.WF q) :=
  ⟨upper,lower⟩

theorem ordinal (i : Nat) : o (Host i) = o (add KPM i) := by
  apply le_antisymm
  · exact o_le fun _ h w => line_le ⟨h.1,upper h.2⟩ w
  · exact o_le fun _ h w => line_le ⟨h.1,lower h.2⟩ w

end

end MahloDomains.Shift

section
/-! The graph of a PR search predicate may be parameterized by a new
ambient set. Its interpretation is nevertheless forced on the old digits. -/
namespace MahloDomains.Mixed
open SetLogic SetLogic.PR SetLogic.PR.Arith SetLogic.Seven.Graph Fresh
variable {D : Type} {M : Model D} {d : D} {w : Digits M d}

theorem findOld (tr : Transitive M d) {P : D → Prop} :
    (∃ x, M.mem x w.val ∧ P x) ↔ ∃ x : Num M w, P (see x) := by
  constructor
  · rintro ⟨x,h,g⟩
    exact ⟨inside tr ⟨x,h⟩,g⟩
  · rintro ⟨x,g⟩
    exact ⟨see x,x.property,g⟩

theorem asked {q : PR 2} (f : Frame (onDomain M d) w) (t : Host M w.val)
    (tr : Transitive M d) {ρ : Fin (count q + 2) → D} (g : Sat M ρ (Good q)) :
    Sat M ρ (Search 0 v₁) ↔ HasWitness f.arithmetic q := by
  have m := t.unique (good_natural t.ext g)
  simp only [Search,sat_ball,sat_bex,cons_succ,m,allOld tr (w:=w),findOld tr (w:=w),HasWitness]
  exact forall_congr' fun x => exists_congr fun y =>
    (readShot t (ρ:=cons (see y) (cons (see x) ρ))
      (g:=up₂ v₁) (u:=up₂ 0) (x:=v₁) (y:=0) m).trans (align f t tr g x y)

theorem search (e : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d)
    (f : Frame (onDomain M d) w) (q : PR 2) :
    TrueIn M («Π₂» q) ↔ HasWitness f.arithmetic q := by
  let t := frameHost e b tr f
  rw [«Π₂», sat_close]
  constructor
  · intro h
    obtain ⟨η,_,hη⟩ := good_realized f.correct q
    have z : Sat M (Subtype.val ∘ η) (Good q) :=
      (Seven.absolute_expr tr η ⟨Good q,matrix_good q⟩).mp hη
    exact (asked f t tr z).mp ((sat_imp M _ _ _).mp (h _) z)
  · exact fun h ρ => (sat_imp M _ _ _).mpr fun g => (asked f t tr g).mpr h

theorem move (e : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d)
    (k : KPRules (onDomain M d)) (q : PR 2) :
    TrueIn M («Π₂» q) ↔ TrueIn (onDomain M d) («Π₂» q) := by
  have v := ext_domain e tr
  constructor
  · exact fun h => (search_arithmetic k v q).mpr fun _ f => (search e b tr f q).mp h
  · intro p
    obtain ⟨z,i⟩ := Origin.has_natural k v
    let f : Frame (onDomain M d) z := ⟨k,v,i⟩
    exact (search e b tr f q).mpr (use_search f.correct p)

end MahloDomains.Mixed

namespace MahloDomains.Shift
open SetLogic SetLogic.PR IIR IIR.RecursiveMahlo
variable {q : PR 2} {i : Nat}

theorem asked (i : Nat) (q : PR 2) :
    Provable (Host i) («Π₂» q) ↔ Provable (add KPM i) («Π₂» q) := by
  constructor
  · intro p
    apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ h => h.pure) _)
      (pure_search q)
    intro W N e k
    have r := (kp_rules _).mp (fun _ a => k (.base (.base a)))
    have m := (kp_rules _).mp (inherits ((kp_rules _).mpr r))
    exact (on_sentence N _).mp ((Mixed.move (ext e r) (floor e r) (trans N) m q).mp
      (SetLogic.sound (models e k) p))
  · intro p
    apply complete_extensional (.base .extensional) (fun _ a => pure a) (pure_search q)
    intro W N e k
    have b : Models N Floor.Theory := fun _ h => k (.base h)
    obtain ⟨x,t⟩ := (read_demand _ _).mp (k .height)
    obtain ⟨m,h⟩ := inner e b t
    have a : KPRules (onDomain N x) := (kp_rules _).mp fun _ r => m.2 (.base r)
    letI := a.nonempty
    exact (Mixed.move e b m.1 a q).mpr (SetLogic.sound h p)

end MahloDomains.Shift

end

/-!
# Local proof checking over a bounded host

The model checking the proof is not assumed to have full set induction.
The *child* does have it. Worlds are formed from their original finite
table, without assuming a truth predicate.
-/
namespace MahloDomains
open SetLogic SetLogic.Seven SetLogic.Seven.Graph SetLogic.Seven.Recode

structure Desk {D : Type} (M : Model D) (h : D) : Prop extends Signed.Basis M where
  whole : Seven.Valid M
  part : Interior M h Seven.table
  sep : ∀ {n : Nat} (A : F (n+1)), Matrix A → ∀ ρ,
    CanSeparate M (fun x => Sat M (cons x ρ) A)

namespace Desk
variable {D : Type} {M : Model D} {h : D}

/-- Check the bounded operations using the parent only. In particular
the child model's KP rules do not justify induction in the parent. -/
instance checking : CheckingTheory M (Desk M h) where
  table r := r.whole
  induction r _ := Floor.boundedInduction r.si
  sep r := r.sep
  col r := r.col

theorem world (r : Desk M h) : World M h (Desk M h) :=
  ⟨r, r.ext, r.part⟩

/- Project the bounded schemes directly. This keeps their two
definability lemmas independent of the choice used for numerical codes. -/
open SetLogic.Formula in
theorem separate (r : Desk M h) {n : Nat} {Q : Rel (n+1)} (a : Defines .bounded Q)
    (ρ : Fin n → D) : CanSeparate M (fun x => Q D M (cons x ρ)) := by
  have s := r.sep a.form a.valid ρ
  simpa only [a.spec M r.ext] using s

open SetLogic.Formula in
theorem collect (r : Desk M h) {n : Nat} {Q : Rel (n+2)} (a : Defines .bounded Q)
    (ρ : Fin n → D) : CanCollect M (fun x y => Q D M (cons y (cons x ρ))) :=
  Signed.internalCol r.toBasis a ρ

theorem oldKP (r : Desk M h) : KPRules (onDomain M h) :=
  (kp_rules _).mp ((Floor.admits r.si).mp r.part).2

end Desk
end MahloDomains

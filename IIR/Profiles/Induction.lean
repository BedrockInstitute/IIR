module

public import IIR.Profiles.Consistency

@[expose] public section

set_option autoImplicit false

/-!
# Arithmetic induction with parameters in the host

The order on the old digits is actual membership. Parameters of each
induction formula belong to M, and need not belong to its member h.
-/
namespace MahloDomains.Checks
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Formula MahloDomains.Fresh

def Arithmetic {D : Type} (M : Model D) (v : D) : Prop :=
  ∀ {n : Nat} (A : F (n+1)), Pure A → ∀ ρ : Fin n → D,
    (∀ x, M.mem x v → (∀ y, M.mem y v → M.mem y x → Sat M (cons y ρ) A) →
      Sat M (cons x ρ) A) → ∀ x, M.mem x v → Sat M (cons x ρ) A

variable {D X : Type} {M : Model D} {h : D} {w : Digits M h} {s : Scope D X}

theorem induction_on_num (tr : Transitive M h) (a : Arithmetic M w.val)
    {P : Num M w → Prop} (d : Express M .unbounded (Scope.one see) P)
    (step : ∀ x, (∀ y, M.mem (see y) (see x) → P y) → P x) (x) : P x := by
  obtain ⟨_,ρ,A,b,f⟩ := d.expose w.val
  refine (f x).mp (a A b.isPure ρ ?_ (see x) x.property)
  intro z hz ih
  exact (f (inside tr (w:=w) ⟨z,hz⟩)).mpr
    (step _ fun y hy => (f y).mp (ih _ y.property hy))

theorem bounded {P : X → Num M w → Prop} (tr : Transitive M h)
    (a : Express M .unbounded (s.extend see) (fun t => P t.1 t.2)) :
    Express M .unbounded s (fun x => ∀ y, P x y) := by
  have r : (s.extend see).map (s.extend (Subtype.val : Digits M w.val → D))
      (fun x => (x.1,inside (w := w) tr x.2)) := by
    rintro v (rfl|⟨b,h,e⟩)
    · exact .inl rfl
    · exact .inr ⟨b,h,fun y => e _⟩
  exact (Express.ball (p := fun x y => P x (inside tr y)) (a.reindex r)).transport
    (fun _ => ⟨fun h y => h (outside y),fun h y => h (inside tr y)⟩)

noncomputable section
variable (f : Frame (onDomain M h) w)

theorem rows {Q : Num M w → Prop} (tr : Transitive M h) (a : Arithmetic M w.val)
    (d : Express M .unbounded (Scope.one see) Q) :
    RowInduction f.ops Q := by
  intro V k
  refine induction_on_num tr a ?_
  unfold Row
  apply Express.imp
  · exact Express.mem (Scope.only _) (Scope.const _ (see k))
  apply bounded tr
  apply Express.imp
  · exact Express.mem (Scope.extend_last _ _) (Scope.const _ (see k))
  apply Express.imp
  · apply Express.pure
    apply old tr
    apply f.mark_name (Named.fixed f.ext _)
    apply f.name₂ Algebra.join
    · apply Named.of_var f.ext; exact .inr ⟨see,Scope.only _,fun _ => rfl⟩
    · apply Named.of_var f.ext; exact .inl rfl
  · exact d.reindex (Scope.from_one (Scope.extend_last _ _))

theorem accepts (tr : Transitive M h) (a : Arithmetic M w.val)
    {Q : Num M w → Prop} (d : Express M .unbounded (Scope.one see) Q)
    {P : Program} (g : Closed f.ops P Q) {b u : Num M w}
    (p : (hit P).eval f.ops (args b u)) : Q u :=
  hit_sound g (rows f tr a d) p

end
end MahloDomains.Checks

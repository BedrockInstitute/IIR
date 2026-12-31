module

public import IIR.UniverseModels.Carriers

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.LevelSemantics

section
/-! Closed-goal specialization. A budget placed on the same derivation
can still be used, with no extra formation or coding assumption. -/
open IIR Stratification.FiniteBounds SetLogic
variable {F : Nat → Prop} {n : Nat} {A : Type} {V : Space A} {q : PR 2}

theorem byTree (w : Thin.Laws F V (n+1)) {t : GeneralIIR.Term}
    (p : Tree Builder.finished.display (.term [] t t (Annotated.AccAll q)))
    (e : Covers F (heads p)) (h : annotation p ≤ n) :
    V.trueAt (.tm [] t.erase t.erase (IIR.AccAll q)) := by
  have z := preciseAt Builder.faithful w p e h
  change V.trueAt (.tm [] t.erase t.erase (Annotated.AccAll q).erase) at z
  rw [Annotated.eraseAccAll] at z
  exact z

theorem byHeight (w : Thin.Laws (fun _ => True) V (n+1)) (h : limited n q) :
    ∃ t, V.trueAt (.tm [] t t (IIR.AccAll q)) := by
  obtain ⟨a,e,b,_,k⟩ := h
  have w' := preciseAt Builder.faithful w b.formed (fun _ _ _ _ => True.intro)
    (Nat.le_trans (Nat.le_max_left ..) k)
  change V.trueAt (.tm [] b.code.erase b.code.erase a.code.erase) at w'
  rw [e,Annotated.eraseAccAll] at w'
  exact ⟨_,w'⟩

theorem byList {b : Nat} (w : ∀ L : List Nat, L.length ≤ b → Thin.Laws (fun x => x ∈ L) V (n+1))
    {t : GeneralIIR.Term} (p : Tree Builder.finished.display (.term [] t t (Annotated.AccAll q)))
    (e : Meets b p) (h : annotation p ≤ n) :
    V.trueAt (.tm [] t.erase t.erase (IIR.AccAll q)) := by
  obtain ⟨L,l,c⟩ := e
  exact byTree (w L l) p c h

end

end GeneralIIR.LevelSemantics

/-! The whole goal is small. Its own formation supplies a code at level
zero, so that its closed inhabitant can be moved to the bottom table
before applying the old representation theorem. -/
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch IIR.Reduce.Slice

noncomputable section
variable {D : Type} {M : Model D} {w : D} {n : Nat} {f : Frame M w}
variable {T S : Terms M w} {g : Back f (rules (machine f)) n}
variable {r : Levels} {key key' : Key (Digits M w)}
variable {I I' O O' x y z z' : Digits M w}

namespace Gate
variable {q : PR 2} {a u : IIR.Expr}

theorem bottom (s : Gate (machine f) (rules (machine f)) (n+2) T) :
    ∃ S, Track (machine f) (rules (machine f)) 0 S ∧ Extends (machine f) S s.outer ∧
      Q (machine f) s.outer (tower (machine f) 0) = TypeEq (machine f) S := by
  obtain ⟨k,e,g,t⟩ := s.actual
  obtain ⟨S,p,w,b⟩ := t.early (Nat.zero_lt_succ k)
  have z := (s.checks.below 0).mpr (by omega)
  exact ⟨S,p,w.chain (t.ext.chain s.kept),(s.kept.stable z).2.symm.trans b⟩

theorem small (s : Gate (machine f) (rules (machine f)) (n+2) T)
    (p : (Ambient.target s (exactMachine f)).Equal [] a a (.U 0))
    (v : (Ambient.target s (exactMachine f)).Equal [] u u a) :
    ∃ R, ∃ t : Track (machine f) (rules (machine f)) 0 R,
      (Stage.Ordinary.target t (exactMachine f)).Equal [] u u a := by
  obtain ⟨R,t,w,b⟩ := s.bottom
  refine ⟨R,t,Space.unit ?_⟩
  let V := Ambient.target s (exactMachine f)
  have env : V.Env [] V.zero V.zero := ⟨rfl,rfl⟩
  obtain ⟨i,o,x,y,h,k,l⟩ := p.1 env
  rw [Language.level] at o
  have e : some (tower (machine f) 0) = some i := o
  obtain rfl := Option.some.inj e
  change Q (machine f) s.outer _ _ _ at l
  rw [b] at l
  obtain ⟨j,d,c⟩ := v.1 env
  have eq := Option.some.inj (h.symm.trans d)
  subst j
  change LiftRel (Q (machine f) s.outer x) _ _ at c
  rw [← (w.stable l.1).2] at c
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨x,h,c⟩

theorem descend (s : Gate (machine f) (rules (machine f)) (n+2) T)
    (p : (Ambient.target s (exactMachine f)).Equal [] (IIR.AccAll q) (IIR.AccAll q) (.U 0))
    (v : (Ambient.target s (exactMachine f)).Equal [] u u (IIR.AccAll q)) :
    SetInduction M w (f.arithmetic.rel q) := by
  obtain ⟨R,t,e⟩ := s.small p v
  intro X _ progress i
  obtain ⟨x,r⟩ := Counting.num_total f i
  obtain ⟨z,g⟩ := Descent.atNumbers e (Stage.Counting.has_numeral t r)
  have basic : Basic (Arithmetic.actual f) (Lookup M X) := Seen.table (Arithmetic.actual f) (Epoch.E.fixed X)
  exact Stage.Access.represented t q basic progress r g

end Gate
end

end GeneralIIR.Joint

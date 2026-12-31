module

public import IIR.ReflectionTruth.FormulaCodes

@[expose] public section

set_option autoImplicit false

/-! Introduce bounded existence in an arbitrary context using a given witness. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def Meant (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (P : Bounded.Code k) (ρ : Fin k → Obj X) (w : Obj X) :=
  Has E (Bounded.val i j F M D P ρ) w

theorem Meant.push [Deep j] [Deep i] {v : Obj Y} (h : Meant E i j F M D₁ P ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (r : Arrow L E m) (v₀ : Here L (M.to m) v) (z : Way L (M.to m) (w ∘ m) v) :
    Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) P (change ρ m) v := by
  unfold Meant at h
  have t := ((semantics s P).valid (GeneralIIR.Tight.Section.Arrow.refl E) e).move r (w₀.pull r) v₀ z
    (h.pull r)
  change Has L (Bounded.val i j F M D₁ P ρ ∘ m) v at t
  rw [Bounded.shiftVal] at t
  exact t

theorem Meant.item [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (VTree.member i j F M D₁ x (ρ d)) w)
    (h : Meant E i j F M D₁ C₀ (SetLogic.cons x ρ) w) :
    Meant E i j F M D₁ (.seek d C₀) ρ w := by
  refine ((semantics s C₀).scope e).give (e d) w₀ x₀ p ?_
  rw [Bounded.entry]
  exact h

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Eliminate the existential over members into any stable conclusion. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

theorem Meant.choose [Deep j] [Deep i] (h : Meant E i j F M D₁ (.seek d C₀) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (p : Fixed E M l P₀)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (VTree.member i j (F ∘ m) (M.to m) (D₁ ∘ m) y (ρ d ∘ m)) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) C₀ (SetLogic.cons y (change ρ m)) v →
      Has L (P₀ ∘ m) v) : Has E P₀ w := by
  refine ((semantics s C₀).scope e).useAt (e d) w₀ p h ?_
  intro Y L m v y r v₀ z y₀ x₀ j₀
  rw [Bounded.shiftOpen,Bounded.entry] at j₀
  exact f r v₀ z y₀ x₀ j₀

theorem Meant.valid [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (P : Bounded.Code k) :
    Fixed E M j (Bounded.val i j F M D₁ P ρ) := (semantics s P).valid (.refl E) e

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Characterise bounded implication by the response to its premise at every future
position. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def into (P Q : Bounded.Code k) : Bounded.Code k := .deny (.meet P (.deny Q))

theorem Meant.mp [Deep j] [Deep i] (h : Meant E i j F M D₁ (into P Q) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (b : Meant E i j F M D₁ P ρ w) : Meant E i j F M D₁ Q ρ w :=
  s.site.arrive (Meant.valid s e P) (Meant.valid s e Q) w₀ h b

theorem Meant.intro [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) P (change ρ m) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) Q (change ρ m) v) :
    Meant E i j F M D₁ (into P Q) ρ w := by
  refine s.site.produce (Meant.valid s e P) (Meant.valid s e Q) w₀ ?_
  intro Y L m v r v₀ z d
  rw [Bounded.shiftVal] at d ⊢
  exact f r v₀ z d

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Apply the bounded universal to each given member of the specified domain. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def each (d : Fin k) (P : Bounded.Code (k+1)) : Bounded.Code k :=
  .deny (.seek d (.deny P))

theorem Meant.member [Deep i] [Deep j] (h : Meant E i j F M D₁ (each d C₀) ρ w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (VTree.member i j F M D₁ x (ρ d)) w) :
    Meant E i j F M D₁ C₀ (SetLogic.cons x ρ) w := by
  let u := Meant.valid s (e.more x₀) C₀
  refine u.extract w₀ (s.site.dismiss (s.site.fitsNo u.typed) w₀ ?_)
  intro Y L m v r v₀ z n
  let t := s.pull r
  let y := (s.memberAt x₀ (e d)).move r (w₀.pull r) v₀ z (p.pull r)
  let g := h.push s e w₀ r v₀ z
  let b := Meant.valid t (e.pull r) (.seek d (.deny C₀))
  refine t.site.against b.typed v₀ g (Meant.item t (e.pull r) v₀ (x₀.pull r) y ?_)
  change Has L (no (M.to m) (Bounded.val i j F M D₁ C₀ (SetLogic.cons x ρ) ∘ m)) v at n
  rw [Bounded.shiftVal,Bounded.consChange] at n
  exact n

theorem Meant.all [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ) (w₀ : Here E M w)
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (VTree.member i j (F ∘ m) (M.to m) (D₁ ∘ m) y (ρ d ∘ m)) v →
      Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) C₀ (SetLogic.cons y (change ρ m)) v) :
    Meant E i j F M D₁ (each d C₀) ρ w := by
  refine s.site.dismiss (Meant.valid s e (.seek d (.deny C₀))).typed w₀ ?_
  intro Y L m v r v₀ z n
  rw [Bounded.shiftVal] at n
  let b : Meant L i j (F ∘ m) (M.to m) (D₁ ∘ m) (.seek d (.deny C₀)) (change ρ m) v := n
  refine b.choose (s.pull r) (e.pull r) v₀ (s.pull r).site.stopped ?_
  intro Z K n u y a u₀ q y₀ y₁ d'
  let l := r.comp a
  let g := s.site.chain l (w₀.pull l) (v₀.pull a) u₀ (z.pull a) q
  exact (s.pull l).site.against (Meant.valid (s.pull l) ((e.pull l).more y₀) C₀).typed
    u₀ d' (f l u₀ g y₀ y₁)

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Reindex the interpretation of the parameters. Under each quantifier use the
corresponding extension of the renaming for relativisation. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def relabel : {k l : Nat} → SetLogic.Ren k l → Bounded.Code k → Bounded.Code l
  | _, _, f, .mem x y => .mem (f x) (f y)
  | _, _, f, .meet p q => .meet (relabel f p) (relabel f q)
  | _, _, f, .deny p => .deny (relabel f p)
  | _, _, f, .seek d p => .seek (f d) (relabel (SetLogic.up f) p)

omit [Book] [WithTrees] in
theorem rewire (P : Bounded.Code k) (f : SetLogic.Ren k l) (θ : Fin l → Obj X) :
    Bounded.val i j F M D₁ (relabel f P) θ = Bounded.val i j F M D₁ P (θ ∘ f) := by
  induction P generalizing l with
  | mem => rfl
  | meet _ _ a b => rw [relabel,Bounded.val,Bounded.val,a,b]
  | deny _ a => rw [relabel,Bounded.val,Bounded.val,a]
  | seek _ _ a =>
    rw [relabel,Bounded.val,Bounded.val]
    congr 1
    funext r v
    rw [a,SetLogic.cons_up]

def slot (P : Bounded.Code (k+2)) (f : SetLogic.Ren k l) :=
  relabel (SetLogic.up (SetLogic.up f)) P

omit [WithTrees] in
theorem inSlot (P : Bounded.Code (k+2)) (f : SetLogic.Ren k l)
    (θ : Fin l → Obj X) (x y : Obj X) :
    Meant E i j F M D₁ (slot P f) (SetLogic.cons y (SetLogic.cons x θ)) w ↔
    Has E (holds (binary i j F M D₁ P (θ ∘ f)) x y) w := by
  rw [Meant,slot,rewire,SetLogic.cons_up,SetLogic.cons_up,Bounded.binaryAt]

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! For the given subformula, obtain a relative existential reply in the specified
domain. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

variable {θ : Fin l → Obj X}

theorem oneSlot [Deep i] [Deep j] (s : Sense E i j F M D₁) (e : Env E i F θ)
    (w₀ : Here E M w) (x₀ : TermAt E x (Name i F)) (P : Bounded.Code (k+2))
    (f : SetLogic.Ren k l) (d : Fin l) :
    Meant E i j F M D₁ (.seek d.succ (slot P f)) (SetLogic.cons x θ) w ↔
    Has E (solves i j F M D₁ (binary i j F M D₁ P (θ ∘ f)) x (θ d)) w := by
  let v := Bounded.regular s P (ρ:=θ ∘ f) (fun a => e (f a))
  constructor
  · intro h
    refine h.choose s (e.more x₀) w₀ (v.answered x₀ (e d)) ?_
    intro Y L m u z r u₀ _ z₀ z₁ p
    refine (v.pull r).place (x₀.pull r) ((e d).pull r) u₀ z₀ z₁ ?_
    rw [Bounded.consChange,inSlot] at p
    rw [Bounded.binaryChange]
    exact p
  · intro h
    refine v.useChoice x₀ (e d) w₀ h
      (Meant.valid s (e.more x₀) (.seek d.succ (slot P f))) ?_
    intro Y L m u z r u₀ _ z₀ z₁ p
    rw [Bounded.shiftVal,Bounded.consChange]
    refine Meant.item (s.pull r) ((e.pull r).more (x₀.pull r)) u₀ z₀ z₁ ?_
    rw [inSlot]
    rw [Bounded.binaryChange] at p
    exact p

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Pointwise totality on members is equivalent to the two bounded quantifiers in the
code. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def column (P : Bounded.Code (k+2)) (f : SetLogic.Ren k l) (u v : Fin l) :=
  each u (.seek v.succ (slot P f))

theorem readColumn [Deep j] [Deep i] {θ : Fin l → Obj X} (s : Sense E i j F M D₁)
    (e : Env E i F θ) (w₀ : Here E M w) (P : Bounded.Code (k+2))
    (f : SetLogic.Ren k l) (u v : Fin l) :
    Meant E i j F M D₁ (column P f u v) θ w ↔
    AllSolved E i j F M D₁ (binary i j F M D₁ P (θ ∘ f)) (θ u) (θ v) w := by
  constructor
  · intro h Y L m a b r a₀ t b₀ b₁
    have q := h.push s e w₀ r a₀ t
    unfold column at q
    rw [Bounded.binaryChange]
    exact (oneSlot (s.pull r) (e.pull r) a₀ b₀ P f v).mp
      (q.member (s.pull r) (e.pull r) a₀ b₀ b₁)
  · intro h
    refine Meant.all s e w₀ ?_
    intro Y L m a b r a₀ t b₀ b₁
    have q := h r a₀ t b₀ b₁
    rw [Bounded.binaryChange] at q
    exact (oneSlot (s.pull r) (e.pull r) a₀ b₀ P f v).mpr q

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! With parameters and input fixed, distinguish replies in the old domain from
replies in the new bounding set. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def prior (P : Bounded.Code (k+2)) :=
  column P (fun i => i.succ.succ) 0 (Fin.succ 0)

def found (P : Bounded.Code (k+2)) :=
  column P (fun i => i.succ.succ.succ) (Fin.succ 0) 0

def storeIn (P : Bounded.Code (k+2)) :=
  Bounded.Code.seek (Fin.succ 0) (found P)

def account (P : Bounded.Code (k+2)) := into (prior P) (storeIn P)
def ledger (P : Bounded.Code (k+2)) := each 0 (account P)

theorem atPrior [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (P : Bounded.Code (k+2)) :
    Meant E i j F M D₁ (prior P) (SetLogic.cons x (SetLogic.cons z ρ)) w ↔
    AllSolved E i j F M D₁ (binary i j F M D₁ P ρ) x z w :=
  readColumn s ((e.more z₀).more x₀) w₀ P (fun i => i.succ.succ) 0 (Fin.succ 0)

theorem atFound [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (y₁ : TermAt E y (Name i F)) (P : Bounded.Code (k+2)) :
    Meant E i j F M D₁ (found P) (SetLogic.cons y (SetLogic.cons x (SetLogic.cons z ρ))) w ↔
    AllSolved E i j F M D₁ (binary i j F M D₁ P ρ) x y w :=
  readColumn s (((e.more z₀).more x₀).more y₁) w₀ P (fun i => i.succ.succ.succ) (Fin.succ 0) 0

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Recover the current collection quantifier from the premise for the member
presented here. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

theorem recover [Deep j] [Deep i] (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (p : Has E (VTree.member i j F M D₁ x z) w)
    (b : AtMembers E i j F M D₁ (binary i j F M D₁ b₁ ρ) z w)
    (h : Meant E i j F M D₁ (prior b₁) (SetLogic.cons x (SetLogic.cons z ρ)) w) :
    Meant E i j F M D₁ (storeIn b₁) (SetLogic.cons x (SetLogic.cons z ρ)) w := by
  let q := (e.more z₀).more x₀
  refine b x₀ p ((atPrior s e z₀ w₀ x₀ b₁).mp h) (Meant.valid s q (storeIn b₁)) ?_
  intro Y L m v y r v₀ _ y₀ y₁ a
  rw [Bounded.shiftVal,Bounded.consChange,Bounded.consChange]
  rw [Bounded.binaryChange] at a
  let d := s.pull r
  let g := (e.pull r).more (z₀.pull r)
  refine Meant.item d (g.more (x₀.pull r)) v₀ y₀ y₁ ?_
  exact (atFound d (e.pull r) (z₀.pull r) v₀ (x₀.pull r) y₀ b₁).mpr a

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Express internal collection by a bounded formula while its parameters are still
free. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

theorem atLedger [Deep i] [Deep j] (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (p : TogetherIn E i j F M D₁ z ρ w)
    (b : EveryInstance E i j F M D₁ b₁ z) :
    Meant E i j F M D₁ (ledger b₁) (SetLogic.cons z ρ) w := by
  refine Meant.all s (e.more z₀) w₀ ?_
  intro Y L m v x r v₀ t x₀ x₁
  rw [Bounded.consChange]
  refine Meant.intro (s.pull r) (((e.pull r).more (z₀.pull r)).more x₀) v₀ ?_
  intro Z K n u a u₀ g q
  rw [Bounded.consChange,Bounded.consChange] at q ⊢
  let j' := r.comp a
  let x₂ := ((s.pull r).memberAt x₀ (z₀.pull r)).move a (v₀.pull a) u₀ g (x₁.pull a)
  let k := s.site.chain j' (w₀.pull j') (v₀.pull a) u₀ (t.pull a) g
  exact recover (s.pull j') (e.pull j') (z₀.pull j') u₀ (x₀.pull a) x₂
    (b j' u₀ (e.pull j') (p.later s e z₀ w₀ j' u₀ k)) q

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Recover the assertion about relative members from the bounded formula, allowing
further questions at all later positions. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

theorem fromLedger [Deep i] [Deep j] (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (b : Meant E i j F M D₁ (ledger b₁) (SetLogic.cons z ρ) w) :
    AtMembers E i j F M D₁ (binary i j F M D₁ b₁ ρ) z w := by
  intro x x₀ x₁ q l d h a
  let p := e.more z₀
  have v := b.member s p w₀ x₀ x₁
  have u := v.mp s (p.more x₀) w₀ ((atPrior s e z₀ w₀ x₀ b₁).mpr q)
  refine u.choose s (p.more x₀) w₀ h ?_
  intro Y L m y z r y₀ g z' t j'
  refine a r y₀ g z' t ?_
  rw [Bounded.consChange,Bounded.consChange] at j'
  rw [Bounded.binaryChange]
  exact (atFound (s.pull r) (e.pull r) (z₀.pull r) y₀ (x₀.pull r) z' b₁).mp j'

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Bind the arguments one at a time, keeping the designated domain in the first
coordinate of the environment at each step. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def swap (k : Nat) : SetLogic.Ren (k+2) (k+2) :=
  SetLogic.cons (Fin.succ 0) (SetLogic.cons 0 (fun i => i.succ.succ))

def wrap (P : Bounded.Code (k+2)) := each 0 (relabel (swap k) P)

def foldCode : {k : Nat} → Bounded.Code (k+1) → Bounded.Code 1
  | 0, C => C
  | _+1, C => foldCode (wrap C)

omit [Recipes] [Book] [WithTrees] in
theorem swapAt (ρ : Fin k → Obj X) (x z : Obj X) :
    SetLogic.cons x (SetLogic.cons z ρ) ∘ swap k = SetLogic.cons z (SetLogic.cons x ρ) := by
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem Meant.first [Deep i] [Deep j] (v : Meant E i j F M D₁ (wrap b₁) (SetLogic.cons z ρ) w)
    (s : Sense E i j F M D₁) (e : Env E i F ρ)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (x₀ : TermAt E x (Name i F)) (g : Has E (VTree.member i j F M D₁ x z) w) :
    Meant E i j F M D₁ b₁ (SetLogic.cons z (SetLogic.cons x ρ)) w := by
  have u := v.member s (e.more z₀) w₀ x₀ g
  rw [Meant,rewire,swapAt] at u
  exact u

omit [WithTrees] in
theorem TogetherIn.more (t : TogetherIn E i j F M D₁ z ρ w)
    (g : Has E (VTree.member i j F M D₁ x z) w) :
    TogetherIn E i j F M D₁ z (SetLogic.cons x ρ) w := by
  intro a
  cases a using Fin.cases with
  | zero => exact g
  | succ b => exact t b

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Instantiate the universal closure starting from an environment with one entry. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def unitEnv (z : Obj X) := SetLogic.cons z (Fin.elim0 : Fin 0 → Obj X)

omit [WithTrees] in
theorem unitAt (z₀ : TermAt E z (Name i F)) : Env E i F (unitEnv z) :=
  Env.more (ρ:=(Fin.elim0 : Fin 0 → Obj X)) (fun v => Fin.elim0 v) z₀

omit [Recipes] [Book] [WithTrees] in
theorem singleChange (z : Obj X) (m : Y → X) :
    change (unitEnv z) m = unitEnv (z ∘ m) := by
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ z => exact Fin.elim0 z

theorem readAll [Deep i] [Deep j] (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w)
    (e : Env E i F ρ) (p : TogetherIn E i j F M D₁ z ρ w)
    (v : Meant E i j F M D₁ (foldCode C₀) (unitEnv z) w) :
    Meant E i j F M D₁ C₀ (SetLogic.cons z ρ) w := by
  induction k with
  | zero =>
    have q : ρ = Fin.elim0 := by funext a;exact Fin.elim0 a
    rw [q]
    exact v
  | succ k ih =>
    have d : Env E i F (ρ ∘ Fin.succ) := fun t => e t.succ
    have q : SetLogic.cons (ρ 0) (ρ ∘ Fin.succ) = ρ := by
      funext t
      cases t using Fin.cases <;> rfl
    have u := ih (C₀:=wrap C₀) d (fun t => p t.succ) v
    have h := u.first s d z₀ w₀ (e 0) (p 0)
    rw [q] at h
    exact h

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! To introduce universal closure it suffices to prove the formula at every later
position for every argument available there. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def Universal (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (P : Bounded.Code (k+1)) (z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {θ : Fin k → Obj Y},
    Arrow L E m → Here L (M.to m) v → Env L i (F ∘ m) θ →
    TogetherIn L i j (F ∘ m) (M.to m) (D ∘ m) (z ∘ m) θ v →
    Meant L i j (F ∘ m) (M.to m) (D ∘ m) P (SetLogic.cons (z ∘ m) θ) v

theorem Universal.step [Deep j] [Deep i] (h : Universal E i j F M D₁ b₁ z) (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) :
    Universal E i j F M D₁ (wrap b₁) z := by
  intro Y L m v θ r v₀ p d
  refine Meant.all (s.pull r) (p.more (z₀.pull r)) v₀ ?_
  intro Z K n u y a u₀ g y₀ j₀
  rw [Meant,Bounded.consChange,rewire,swapAt]
  let x := d.later (s.pull r) p (z₀.pull r) v₀ a u₀ g
  exact h (r.comp a) u₀ ((p.pull a).more y₀) (TogetherIn.more x j₀)

theorem Universal.deliver [Deep j] [Deep i] (h : Universal E i j F M D₁ C₀ z) (s : Sense E i j F M D₁)
    (z₀ : TermAt E z (Name i F)) (w₀ : Here E M w) :
    Meant E i j F M D₁ (foldCode C₀) (unitEnv z) w := by
  induction k with
  | zero =>
    exact h (.refl E) (θ:=Fin.elim0) w₀ (fun z => Fin.elim0 z) (fun z => Fin.elim0 z)
  | succ k ih =>
    exact ih (Universal.step h s z₀)

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A bounded code with one free parameter tests internal collection for the specified
bounded matrix. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {F O : Obj X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X}

namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def certificate (P : Bounded.Code (k+2)) := foldCode (ledger P)

theorem recite [Deep i] [Deep j] (s : Sense E i j F M D₁) (z₀ : TermAt E z (Name i F))
    (b : EveryInstance E i j F M D₁ b₁ z) (w₀ : Here E M w) :
    Meant E i j F M D₁ (certificate b₁) (unitEnv z) w := by
  have u : Universal E i j F M D₁ (ledger b₁) z := by
    intro Y L m v θ r v₀ p h
    exact atLedger (s.pull r) p (z₀.pull r) v₀ h (EveryInstance.pull b r)
  exact u.deliver s z₀ w₀

theorem readOut [Deep j] [Deep i] (s : Sense E i j F M D₁) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E M w) (e : Env E i F ρ) (h : TogetherIn E i j F M D₁ z ρ w)
    (u : Meant E i j F M D₁ (certificate b₁) (unitEnv z) w) :
    AtMembers E i j F M D₁ (binary i j F M D₁ b₁ ρ) z w :=
  fromLedger s e z₀ w₀ (readAll (C₀:=ledger b₁) s z₀ w₀ e h u)

def Everywhere (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (C : Bounded.Code 1) (z : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (M.to m) v →
    Meant L i j (F ∘ m) (M.to m) (D ∘ m) C (unitEnv (z ∘ m)) v

theorem exactTest [Deep i] [Deep j] (s : Sense E i j F M D₁) (z₀ : TermAt E z (Name i F))
    (P : Bounded.Code (k+2)) :
    Everywhere E i j F M D₁ (certificate P) z ↔ EveryInstance E i j F M D₁ P z := by
  constructor
  · intro u Y L m v θ r v₀ p d
    exact readOut (s.pull r) (z₀.pull r) v₀ p d (u r v₀)
  · intro g Y L m v r v₀
    exact recite (s.pull r) (z₀.pull r) (EveryInstance.pull g r) v₀

end LocalTruth
end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

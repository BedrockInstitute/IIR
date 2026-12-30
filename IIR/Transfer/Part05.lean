import IIR.Transfer.Part04

set_option autoImplicit false

section
/-! 外部合并只要求每一项登记。合并后不声称宽度本身也在原小域。 -/
namespace IIR

namespace Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j : Nat}
variable {A B C u v w x y z f g b : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Place.Row X}

namespace Dates
variable {R : Rate X} {W D V T F : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

structure Entries (E : Base X) (i : Nat) (W D A p : Obj X) : Prop where
  typed : Ready E i A p
  slots : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (classOf i A p ∘ m) →
      Hull.Has L (A ∘ m) (W ∘ m) (D ∘ m) (item i (A ∘ m) (p ∘ m) x)

theorem Entries.pull (u : Entries E i W D A p) (r : Arrow L E m) :
    Entries L i (W ∘ m) (D ∘ m) (A ∘ m) (p ∘ m) :=
  ⟨u.typed.pull r,fun j => u.slots (r.comp j)⟩

end Dates
end Survey
end Place
end Mahlo

end IIR

end

section
/-! 一张名单上同时拒绝新请求和旧请求，即可拒绝并列的请求。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}

theorem rejectJoint (s : View E i i M N π) (b : Form E I j)
    (v : TermAt E f (line I (queries i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y) (w₀ : Here E N w)
    (z : Has E (reject i M N π (candidates i M) (act f x) y) w)
    (r : Has E (reject i M N π (candidates i M) g y) w) :
    Has E (reject i M N π (candidates i M) (act (extended i M f g) x) y) w := by
  let k := (read s).namesTy
  let u := use b (queryType s.source) (extendedAt s b v h) x₀
  refine Registering.introduce s k u y₀ w₀ ?_
  intro Y L m l q l₀
  let t := s.pull q
  let y₁ := y₀.pull q
  have z₁ : Has L (reject i M N π (candidates i M) (act f x) y ∘ m) (w ∘ m) := z.pull q
  have r₁ : Has L (reject i M N π (candidates i M) g y ∘ m) (w ∘ m) := r.pull q
  rw [moveReject,actMove] at z₁
  rw [moveReject] at r₁
  rw [actMove,extendMove]
  apply (extendedRefusal t (b.wk q) (v.pull q) (h.pull q) (x₀.pull q)
    (itemAt (k.wk q) y₁ l₀) (w₀.pull q)).mpr
  exact ⟨Registering.take t (k.wk q) (use (b.wk q) (queryType t.source) (v.pull q) (x₀.pull q))
    y₁ (w₀.pull q) z₁ l₀, Registering.take t (k.wk q) (h.pull q) y₁ (w₀.pull q) r₁ l₀⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 原有未决请求被拒时，逐项的答复保证同一名单上有本题的相对见证。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}

def takeSome (i : Nat) (M : Room X) (f y : Obj X) := Guard.accepted i M (candidates i M) f y

theorem takeMove (i : Nat) (M : Room X) (f y : Obj X) (m : Y → X) :
    takeSome i M f y ∘ m = takeSome i (M.to m) (f ∘ m) (y ∘ m) := rfl

theorem takeAt (s : View E i i M N π) (h : TermAt E f (queries i M))
    (k : Ready E i (candidates i M) y) :
    TermAt E (takeSome i M f y) (localNames i M) :=
  acceptedTyped s.source (read s).namesTy h k

theorem Ticket.accept (t : Ticket E i M d π H (act (extended i M f g) x) y)
    (s : View E i i M d.room π) (b : Form E I j)
    (v : TermAt E f (line I (queries i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y)
    (l : Travels E d.room H) :
    Condition E i M d π H g y (takeSome i M (act f x) y) := by
  intro Y L m u σ w r u₀ p w₀ c e₀
  let U := (s.pull r).compose p.view
  let k := Registering.valid U (Guard.read U).namesTy (h.pull r) (y₀.pull r)
  let a₀ := use (b.wk r) (queryType U.source) (v.pull r) (x₀.pull r)
  rw [takeMove,actMove]
  apply (acceptedTruth U (Guard.read U).namesTy a₀ (y₀.pull r) w₀).mpr
  apply u₀.site.dismiss (Registering.valid U (Guard.read U).namesTy a₀ (y₀.pull r)).typed w₀
  intro Z K n z r₀ z₀ w₁ t₀
  let j₀ := r.comp r₀
  have b₀ := k.move r₀ (w₀.pull r₀) z₀ w₁ (e₀.pull r₀)
  rw [moveReject] at b₀
  have c₀ := l j₀ (p.view.maps r₀ (w₀.pull r₀)) (p.view.maps r₀ z₀)
    (p.view.future r₀ (w₀.pull r₀) z₀ w₁) (c.pull r₀)
  rw [moveReject,actMove] at t₀
  apply t j₀ (u₀.pull r₀) (p.pull r₀) z₀ c₀
  rw [actMove,extendMove]
  exact rejectJoint (U.pull r₀) (b.wk j₀) (v.pull j₀) (h.pull j₀) (x₀.pull j₀)
    (y₀.pull j₀) z₀ t₀ b₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在原语言内对每个输入要求名单中有解。允许输入列表宽于域中任何已经登记的内部宽度。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}

def roster (i : Nat) (M : Room X) (A f y : Obj X) :=
  abs (takeSome i (M.to Prod.fst) (act (next f) (act (next A) Prod.snd)) (next y))

def serves (i : Nat) (M : Room X) (W A f y : Obj X) :=
  everyName i M W (roster i M A f y)

theorem rosterMove (i : Nat) (M : Room X) (A f y : Obj X) (m : Y → X) :
    roster i M A f y ∘ m = roster i (M.to m) (A ∘ m) (f ∘ m) (y ∘ m) := rfl

theorem servesMove (i : Nat) (M : Room X) (W A f y : Obj X) (m : Y → X) :
    serves i M W A f y ∘ m = serves i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) := rfl

variable (s : View E i i M N π) (b : Form E W i)
    (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Ready E i (candidates i M) y)
include s b v h y₀

theorem rosterAt : TermAt E (roster i M A f y) (line W (localNames i M)) := by
  let a₀ := (read s).namesTy.wk b.drop
  let v₀ := use (b.wk b.drop) a₀ (v.pull b.drop) b.var
  let u := use a₀ ((queryType s.source).wk b.drop) (h.pull b.drop) v₀
  exact funLam b (localWords s.source).namesTy (takeAt (s.pull b.drop) u (y₀.pull b.drop))

theorem servesAt : TermAt E (serves i M W A f y) (localNames i M) :=
  everyTyped s b (rosterAt s b v h y₀)

theorem rosterBeta (x₀ : TermAt E x W) :
    EqAt E (act (roster i M A f y) x) (takeSome i M (act f (act A x)) y) (localNames i M) := by
  let a₀ := (read s).namesTy.wk b.drop
  let v₀ := use (b.wk b.drop) a₀ (v.pull b.drop) b.var
  let u := use a₀ ((queryType s.source).wk b.drop) (h.pull b.drop) v₀
  exact Script.beta b ((localWords s.source).namesTy.wk b.drop)
    (takeAt (s.pull b.drop) u (y₀.pull b.drop)) x₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 一张在所有新语境都能取用的名单，将外部逐笔答复变为一个实际的全称守卫。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}

def Owed (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (W A f g y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (W ∘ m) →
    Ticket L i (M.to m) (d.to m) (π ∘ m) (H ∘ m)
      (act (extended i (M.to m) (f ∘ m) (g ∘ m)) (act (A ∘ m) x)) (y ∘ m)

theorem Condition.recode (c : Condition E i M d π H f x y)
    (s : View E i i M d.room π)
    (y₀ : TermAt E y (localNames i M)) (z₀ : TermAt E z (localNames i M))
    (h : EqAt E z y (localNames i M)) :
    Condition E i M d π H f x z := by
  intro Y L m u σ w r u₀ j w₀ a₁ b₁
  let V := (s.pull r).compose j.view
  exact (((original V (y₀.pull r)).recode (along V) (z₀.pull r) (h.pull r)).atPoint w₀).mpr
    (c r u₀ j w₀ a₁ b₁)

theorem Owed.one (t : Owed E i M d π H W A f g y)
    (s : View E i i M d.room π) (b : Form E W i)
    (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M))) (g₀ : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H) (x₀ : TermAt E x W) :
    Condition E i M d π H g y (act (roster i M A f y) x) := by
  let e := (read s).namesTy
  let d₁ := use b e v x₀
  let d₂ := use e (queryType s.source) h d₁
  let f₁ := use b (localWords s.source).namesTy (rosterAt s b v h y₀) x₀
  intro Y L m u σ w r
  exact Condition.recode (Ticket.accept (t (.refl E) x₀) s e h g₀ d₁ y₀ l) s
    (takeAt s d₂ y₀) f₁ (rosterBeta s b v h y₀ x₀) r

theorem Owed.pull (t : Owed E i M d π H W A f g y) (r : Arrow L E m) :
    Owed L i (M.to m) (d.to m) (π ∘ m) (H ∘ m)
      (W ∘ m) (A ∘ m) (f ∘ m) (g ∘ m) (y ∘ m) :=
  fun j => t (r.comp j)

theorem Owed.full (t : Owed E i M d π H W A f g y)
    (s : View E i i M d.room π) (b : Form E W i)
    (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M))) (g₀ : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H) :
    Condition E i M d π H g y (serves i M W A f y) := by
  intro Y L m u σ w r u₀ j w₀ q₀ z
  let k := (s.pull r).compose j.view
  rw [servesMove]
  apply assembly k (b.wk r) (rosterAt k (b.wk r) (v.pull r) (h.pull r) (y₀.pull r)) w₀
  intro Z K n x v₀ x₀
  let a₁ := r.comp v₀
  have g₁ : Has K (reject i (M.to m) u.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (g ∘ m) (y ∘ m) ∘ n) (w ∘ n) := z.pull v₀
  rw [moveReject] at g₁
  rw [rosterMove]
  exact Owed.one (Owed.pull t a₁) (s.pull a₁) (b.wk a₁) (v.pull a₁)
    (h.pull a₁) (g₀.pull a₁) (y₀.pull a₁) (l.pull a₁) x₀
    (.refl K) (u₀.pull v₀) (j.pull v₀) (w₀.pull v₀) (q₀.pull v₀) g₁

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 原小场将全拒绝解释成每个位置的否定。外场可从已保真的小全称与否定恢复同一解释。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}

def counterList (i : Nat) (M : Room X) (I g : Obj X) :=
  everyName i M I (opposites i (family i M.pt) (bright i) g)

theorem rawRange (s : Sense E i j (Name i F) N D)
    (k : Form E I i) (h : TermAt E g (line I (Name i F))) :
    Model.Range E i j F N D I g (hi D g) := by
  refine ⟨k,h,?_⟩
  intro Y L m x r x₀
  rw [hiMove]
  exact Model.identity (s.pull r) (use (k.wk r) (s.syntaxTy.wk r) (h.pull r) x₀)

theorem countList (s : Model.Laws E i j (family i M.pt) (bright i) N D)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E N w) :
    Has E (Place.right D (counterList i M I g)) w ↔
      Has E (gather I (denied N (hi D g))) w :=
  (((rawRange s.target k h).flip s).all s).atPoint w₀

theorem rawList (s : View E i i M N π)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E N w) :
    Has E (meaning i M N π (counterList i M I g)) w ↔
      Has E (meaning i M N π (plainFamily i (family i M.pt) (bright i) I g)) w := by
  let b := along s
  let u := litAlong s
  exact (countList (Model.original b u) k h w₀).trans (stopRule b u k h w₀).symm

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 名单中有解的守卫在外场提供真正的相对存在，量化名单的每个实际地址。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}

theorem listMove (i : Nat) (M : Room X) (I g : Obj X) (m : Y → X) :
    counterList i M I g ∘ m = counterList i (M.to m) (I ∘ m) (g ∘ m) := rfl

theorem Interpretation.refused (s : Interpretation E i M a π c G)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E c.room w)
    (v : Has E (gather I (denied c.room (hi G g))) w) :
    Force E i M a π (c.entry w) (plainFamily i (family i M.pt) (bright i) I g) := by
  let z := s.positions.actual w₀
  let r := Model.outer z.origin.source s
  let t := ((rawRange s.names k h).flip r).all r
  have b : Force E i M a π (c.entry w) (counterList i M I g) :=
    (s.here t.code w₀).mp ((t.atPoint w₀).mpr v)
  apply Force.implies b
  intro Y L m d σ w l _ e w₁ x
  rw [listMove] at x
  rw [familyAlong]
  exact (rawList ((z.origin.pull l).compose e.view) (k.wk l) (h.pull l) w₁).mp x

theorem Interpretation.some (s : Interpretation E i M a π c G)
    (h : TermAt E f (queries i M)) (y₀ : Ready E i (candidates i M) y)
    (w₀ : Here E c.room w)
    (t : Force E i M a π (c.entry w) (takeSome i M f y)) :
    Has E (someAt c.room (classOf i (candidates i M) y)
      (hi G (listedAt i (candidates i M) f y))) w := by
  let k := s.names.namesTy
  let v := s.positions.actual w₀
  let u := arity k y₀
  let l := listedTyped v.origin.source k h y₀
  let z := holdOffAt v.view h y₀
  let d := s.names.guards u l
  have n₀ := (s.invert z w₀).mp ((s.here (takeAt v.view h y₀) w₀).mpr t)
  apply s.names.site.dismiss (d.stops s.names.site).fits w₀
  intro Y L m v r v₀ b g
  apply (s.names.site.pull r).refute (s.names.light r (z.pull r)).typed (w₀.pull r) (n₀.pull r) v₀ b
  apply (s.reads r (z.pull r) v₀).mpr
  have e := (s.pull r).refused (u.wk r) (l.pull r) v₀
  unfold holdOff refusal
  rw [familyAlong]
  intro Z K n t σ r₀
  exact e g r₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 消去相对存在时，交还实项在原域的地址，且在取项的同一位置交还原关系。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem listEq (s : Interpretation E i M a π c G) (h : TermAt E f (queries i M))
    (y₀ : Ready E i (candidates i M) y) (w₀ : Here E c.room w)
    (x₀ : TermAt E x (classOf i (candidates i M) y))
    (z : Has E (Place.right (hi G (listedAt i (candidates i M) f y)) x) w) :
    Force E i M a π (c.entry w) (act f (item i (candidates i M) y x)) := by
  let k := s.names.namesTy
  let p := (s.positions.actual w₀).origin.source
  let u := use (arity k y₀) s.names.syntaxTy (listedTyped p k h y₀) x₀
  let v := use k s.names.syntaxTy h (itemAt k y₀ x₀)
  apply (s.here v w₀).mp
  exact z.byEq (s.names.guardEq u v (listedBeta p k h y₀ x₀) w₀)

theorem ledgerMove (i : Nat) (A f y : Obj X) (m : Y → X) :
    listedAt i A f y ∘ m = listedAt i (A ∘ m) (f ∘ m) (y ∘ m) := rfl

theorem Interpretation.useSome (s : Interpretation E i M a π c G)
    (h : TermAt E f (queries i M)) (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (w₀ : Here E c.room w) (t : Force E i M a π (c.entry w) (takeSome i M f y))
    (q₀ : Fixed E c.room j P)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      TermAt L x (candidates i M ∘ m) → Hull.Has L (candidates i M ∘ m) (W ∘ m) (A ∘ m) x →
      Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v) (act (f ∘ m) x) →
      Has L (P ∘ m) v) : Has E P w := by
  let k := s.names.namesTy
  let p := (s.positions.actual w₀).origin.source
  let d := s.names.guards (arity k y₀.typed) (listedTyped p k h y₀.typed)
  apply d.obtainSome s.names.site q₀ w₀ (s.some h y₀.typed w₀ t)
  intro Y L m v z r v₀ e z₀ g
  let y₁ := y₀.typed.pull r
  rw [hiMove,ledgerMove] at g
  exact u r v₀ e (itemAt (k.wk r) y₁ z₀) (y₀.slots r z₀)
    (listEq (s.pull r) (h.pull r) y₁ v₀ z₀ g)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 外场中每个已登记输入用原名单中的登记名字作答。在有界矩阵上是成员关系与原矩阵的同址合取。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem Interpretation.solved (s : Interpretation E i M a π c G)
    (u : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (w₀ : Here E c.room w) (x₀ : TermAt E x (candidates i M))
    (t : Force E i M a π (c.entry w) (takeSome i M (act f x) y)) :
    Has E (solves i (i+1) (localNames i M) c.room G R x (domain i M W A)) w := by
  let b := (s.positions.actual w₀).origin.source
  let l := s.lit b
  let k := House.occupants s.names l u
  let d := use s.names.namesTy (queryType b) h x₀
  refine s.useSome d y₀ w₀ t (p₀.answered x₀ k.code) ?_
  intro Y L m v z r v₀ _ z₀ o g
  let p₁ := p₀.pull r
  apply p₁.place (x₀.pull r) (k.code.pull r) v₀ z₀
  · rw [familyAlong]
    exact House.enter p₁.interpret (l.pull r) (u.pull r) z₀ v₀ o
  · exact ((q₀.replies r (x₀.pull r)).correct (.refl _) v₀ z₀).mp g

theorem acceptedAtRow (s : Valid E i M a π p)
    (b : Form E W i) (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Ready E i (candidates i M) y) (x₀ : TermAt E x W)
    (t : Force E i M a π p (serves i M W A f y)) :
    Force E i M a π p (takeSome i M (act f (act A x)) y) := by
  let z := rosterAt s.view b v h y₀
  let d := (read s.view).namesTy
  let e := use d (queryType s.origin.source) h (use b d v x₀)
  intro Y L m u σ r
  exact rewriteForce s (use b (localWords s.origin.source).namesTy z x₀)
    (takeAt s.view e y₀) (rosterBeta s.view b v h y₀ x₀)
    (Force.each s b z t (.refl E) x₀) r

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 按原集合的相等关系将登记地址处的答复推广到子域中任一成员，保留当时的位置。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem sameAnswers (u : Regular E i j F N D R)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E N w) (b : Has E (similar i j F N D x y) w)
    (h : Has E (solves i j F N D R y z) w) :
    Has E (solves i j F N D R x z) w := by
  let d := u.interpret
  apply u.useChoice y₀ z₀ w₀ h (u.answered x₀ z₀)
  intro Y L m v t r v₀ k t₀ e f
  let a₁ := (d.similarAt x₀ y₀).move r (w₀.pull r) v₀ k (b.pull r)
  let d₁ := d.pull r
  exact (u.pull r).place (x₀.pull r) (z₀.pull r) v₀ t₀ e
    (u.respect r (y₀.pull r) t₀ (x₀.pull r) t₀ v₀
      (d₁.sym (x₀.pull r) (y₀.pull r) v₀ a₁) (d₁.self t₀ v₀) f)

theorem fromAddresses (u : Regular E i j F N D R)
    (v : Shows E i j F N D W (unrestricted j) A z) (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v' l : Obj Y}, Arrow L E m →
      Here L (N.to m) v' → Way L (N.to m) (w ∘ m) v' → TermAt L l (W ∘ m) →
      Has L (solves i j (F ∘ m) (N.to m) (D ∘ m) (R ∘ m) (act (A ∘ m) l) (z ∘ m)) v') :
    AllSolved E i j F N D R z z w := by
  intro Y L m v' y r v₀ k y₀ e
  let d := u.interpret
  let v₁ := v.pull r
  refine v₁.casesAt (d.pull r) y₀ v₀ ((u.pull r).answered y₀ v₁.code) e ?_
  intro Z K n u' l g u₀ q l₀ _ b
  let p := r.comp g
  have o := (v.pull p).actual (d.pull p) l₀
  exact sameAnswers (u.pull p) (y₀.pull g) o (v.code.pull p) u₀ b
    (h p u₀ (d.site.chain p (w₀.pull p) (v₀.pull g) u₀ (k.pull g) q) l₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在原二元关系下，通用名单的一项全称守卫使传递子域满足二段式。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu Survey Survey.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {r : World (X × Term)}

open Survey.Dates
variable {W V A C : Obj X}
variable {T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}

theorem Inquiry.pull (h : Inquiry E i j M a π c I f R) (r : Arrow L E m) :
    Inquiry L i j (M.to m) (a.to m) (π ∘ m) (c.to m) (I ∘ m) (f ∘ m) (R ∘ m) :=
  ⟨h.inputs.wk r,fun u => h.replies (r.comp u)⟩

theorem domainMove (i : Nat) (M : Room X) (W A : Obj X) (m : Y → X) :
    domain i M W A ∘ m = domain i (M.to m) (W ∘ m) (A ∘ m) := by
  unfold domain
  rw [familyAlong,topMove]
  rfl

theorem Interpretation.closed (s : Interpretation E i M a π c G)
    (u : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (w₀ : Here E c.room w)
    (t : Force E i M a π (c.entry w) (serves i M W A f y)) :
    AllSolved E i (i+1) (localNames i M) c.room G R (domain i M W A) (domain i M W A) w := by
  let d := s.positions.actual w₀
  let l := s.lit d.origin.source
  refine fromAddresses p₀ (House.occupants s.names l u) w₀ ?_
  intro Y L m v x r v₀ e x₀
  let k := s.pull r
  let g := k.positions.actual v₀
  let b := u.pull r
  obtain ⟨_,a₁⟩ := (k.positions.later (w₀.pull r) v₀).mp e
  have h₁ : Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v)
      (serves i M W A f y ∘ m) :=
    fun j => a₁.force (d.pull r) g (Force.pull t r) j
  rw [servesMove] at h₁
  have z := use b.base.small k.names.namesTy b.names x₀
  rw [domainMove]
  exact k.solved b (h.pull r) (y₀.pull r) (q₀.pull r) (p₀.pull r) v₀ z
    (acceptedAtRow g b.base.small b.names (h.pull r) (y₀.typed.pull r) x₀ h₁)

end Outer
end Mahlo.VTree.Guard

end IIR

end

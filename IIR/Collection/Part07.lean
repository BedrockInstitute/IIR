import IIR.Collection.Part06

set_option autoImplicit false

section
/-! 现场判断只在每个回投上检验小条件下的原守卫。可继续回投，并容许路径逐点互达。 -/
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

def Live (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X)
    (p : World X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (p.field.to m) b σ →
    Here L b.room w → Has L (p.test ∘ m) (atW σ w) →
    Has L (meaning i (M.to m) b.room (Place.raw σ (p.route π ∘ m)) (x ∘ m)) w

theorem Live.pull (z : Live E i M π p x) (r : Arrow L E m) :
    Live L i (M.to m) (π ∘ m) (p.to m) (x ∘ m) :=
  fun o => z (r.comp o)

theorem Step.preserve (s : Step E i M a π p q σ)
    (u : Valid E i M a π p) (v : Valid E i M a π q)
    (x₀ : TermAt E x (localNames i M)) (z : Live E i M π p x) :
    Live E i M π q x := by
  intro Y L m b τ y r b₀ h y₀ t
  let k := (s.pull r).at h
  exact (k.transfer (u.pull r) (v.pull r) (x₀.pull r) y₀).mp
    (z r b₀ k.old y₀ (k.keep (.refl _) y₀ t))

theorem Valid.collectOne (s : Valid E i M a π p)
    (x₀ : TermAt E x (candidates i M)) (z : Live E i M π p (act p.prior x)) :
    Stop E i M π p := by
  refine singleDue s.view (read s.view).namesTy s.prompt x₀ ?_
  intro Y L m e g r b₀ h Z K n v j v₀ w
  rw [meaningMove]
  exact z (r.comp j) (b₀.pull j) (h.obeys.pull j) v₀ w

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 对任一参数加入新问题，保持旧场、路径、锚点及前件。 -/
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

def askMore (i : Nat) (M : Room X) (p : World X) (f x : Obj X) : World X :=
  { p with prior := act (extended i M f p.prior) x }

theorem Valid.asks (v : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    Valid E i M a π (askMore i M p f x) :=
  { v with prompt := use b (queryType v.origin.source) (extendedAt v.view b h v.prompt) x₀ }

theorem includeAt (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (t₀ : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (candidates i M)) (w₀ : Here E N w)
    (r : Has E (meaning i M N π (act (act f x) y)) w ∨
      Has E (meaning i M N π (act g y)) w) :
    Has E (meaning i M N π (act (act (extended i M f g) x) y)) w := by
  let c := (read s).namesTy
  let k := (localWords s.source).namesTy
  let l := (original s (use c k (use b (queryType s.source) h x₀) y₀)).row
  let d := (original s (use c k t₀ y₀)).row
  exact ((extendedReads s b h t₀ x₀ y₀).atPoint w₀).mpr (grant s.target l d w₀ r)

theorem askPrior (i : Nat) (M : Room X) (p : World X) (f x : Obj X) (m : Y → X) :
    (askMore i M p f x).prior ∘ m =
      act (extended i (M.to m) (f ∘ m) (p.prior ∘ m)) (x ∘ m) := by
  change act _ _ ∘ m = _
  rw [actMove,extendMove]

theorem Valid.advances (v : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    Step E i M a π p (askMore i M p f x) unitRow := by
  refine ⟨v.self.ride,v.self.advance,v.self.keeps,?_⟩
  intro Y L m d σ y w r _ k y₀ w₀ t
  rw [askPrior]
  exact includeAt ((v.origin.pull r).compose k.view) (b.wk r) (h.pull r)
    (v.prompt.pull r) (x₀.pull r) y₀ w₀ (.inr t)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 任何后继位置只要确有一项新答复，就能用那一项付清旧题增补后的挑战。 -/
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

theorem contributes (s : Valid E i M a π p) (v : Valid E i M a π q)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I)
    (e : Admits E i M a π (askMore i M p f x).prior q.prior)
    (y₀ : TermAt E y (candidates i M))
    (d₀ : Live E i M π q (act (act f x) y)) : Stop E i M π q := by
  apply v.collectOne y₀
  intro Y L m d σ w r z a₀ w₀ k
  let l := (v.connect.obeys.pull r).compose a₀
  let v₀ := (v.view.pull r).compose a₀.view
  refine e r z l (y₀.pull r) w₀ ?_
  rw [askPrior]
  exact includeAt v₀ (b.wk r) (h.pull r) (s.prompt.pull r)
    (x₀.pull r) (y₀.pull r) w₀ (.inl (d₀ r z a₀ w₀ k))

theorem contributeLater {q : World Y} {y : Obj Y}
    (s : Valid E i M a π p) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I)
    (r : Arrow L E m) (v : Valid L i (M.to m) (a.to m) (π ∘ m) q)
    (e : Admits L i (M.to m) (a.to m) (π ∘ m)
      ((askMore i M p f x).prior ∘ m) q.prior)
    (y₀ : TermAt L y (candidates i M ∘ m))
    (d₀ : Live L i (M.to m) (π ∘ m) q (act (act (f ∘ m) (x ∘ m)) y)) :
    Stop L i (M.to m) (π ∘ m) q := by
  rw [askPrior] at e
  exact contributes (s.pull r) v (b.wk r) (h.pull r) (x₀.pull r) e y₀ d₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 用后继位置的实际终结构造稳定读法。全答只许引用后到候选上的稳定读数。 -/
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

def Refute (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    Live L i (M.to m) (π ∘ m) q (x ∘ m) →
    Stop L i (M.to m) (π ∘ m) q

def Force (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    Refute L i (M.to m) (a.to m) (π ∘ m) q (x ∘ m) →
    Stop L i (M.to m) (π ∘ m) q

def NoAnswer (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (f : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y} {y : Obj Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    TermAt L y ((candidates i M) ∘ m) → Force L i (M.to m) (a.to m) (π ∘ m) q (act (f ∘ m) y) →
    Stop L i (M.to m) (π ∘ m) q

def All (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (I f : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y} {y : Obj Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    TermAt L y (I ∘ m) → NoAnswer L i (M.to m) (a.to m) (π ∘ m) q (act (f ∘ m) y) →
    Stop L i (M.to m) (π ∘ m) q

theorem liveForce (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (h : Live E i M π p x) :
    Force E i M a π p x := by
  intro Y L m q σ r v e k
  exact k (.refl _) v v.self (e.preserve (s.pull r) v (x₀.pull r) (Live.pull h r))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在增补问题后，任一后到答案都迫使当地终结。此处可使用稳定读数，无需求出当前候选。 -/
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

theorem rejectsNew (s : Valid E i M a π p) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    NoAnswer E i M a π (askMore i M p f x) (act f x) := by
  intro Y L m q σ y r v e y₀ c
  refine c (.refl _) v v.self ?_
  intro Z K n t τ j₀ z d z₀
  let l := (e.pull j₀).compose d ((s.asks b h x₀).pull (r.comp j₀)) (v.pull j₀) z
  intro B U α d₁ f₁ a₀ b₀ l₀
  exact contributeLater s b h x₀ (r.comp j₀) z l.admits (y₀.pull j₀) z₀ a₀ b₀ l₀

theorem All.test (c : All E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    Stop E i M π (askMore i M p f x) :=
  c (.refl _) (s.asks b h x₀) (s.advances b h x₀) x₀ (rejectsNew s b h x₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 全答在任意开放参数代换后给标准 IIR 反射签名的全部初始任务。保留旧的整份拒绝。 -/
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

def constantGrid (H : Place.Row X) : Grid X := fun x _ => H x

def asked (i : Nat) (M : Room X) (π : Place.Row X) (p : World X) (f : Obj X) : Rate X :=
  assignments i M (p.route π) (constantGrid p.test) (candidates i M)
    (extended i M f p.prior)

theorem All.later (c : All E i M a π p I f) (r : Arrow L E m) :
    All L i (M.to m) (a.to m) (π ∘ m) (p.to m) (I ∘ m) (f ∘ m) := by
  intro Z K n t τ y j
  exact c (r.comp j)

theorem All.team (c : All E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) :
    Team E i p.field (candidates i M) I (asked i M π p f) := by
  intro Y L m x r x₀
  let t := s.pull r
  have g : Stop L i (M.to m) (π ∘ m)
      (askMore i (M.to m) (p.to m) (f ∘ m) x) :=
    All.test (All.later c r) t (b.wk r) (h.pull r) x₀
  change due i (p.field.to m) (candidates i M ∘ m)
    (submit i (M.to m) (p.route π ∘ m) (p.test ∘ m)
      (candidates i M ∘ m) (act (extended i M f p.prior ∘ m) x)) L id
  rw [extendMove]
  exact g

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 从当前实位置的稳定全答直接生成登记小域。附原任意二元有界矩阵的实例。 -/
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

open Survey.Dates

def script (i : Nat) (M : Room X) (c : Bounded.Code (k+2)) (ρ : Fin k → Obj X) :=
  relation i M c ρ Prod.snd

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 将二元析取和恒假守卫分别做成原演算内的一项。 -/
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

open Survey.Dates

def join (i : Nat) (M : Room X) : Obj X :=
  abs (abs (eitherGuard i (M.to (Prod.fst ∘ Prod.fst)) (next Prod.snd) Prod.snd))

def blank (i : Nat) (M : Room X) :=
  negate i (family i M.pt) (bright i) (empty i (family i M.pt))

theorem joinAt (s : View E i i M N π) :
    TermAt E (join i M) (line (localNames i M) (line (localNames i M) (localNames i M))) := by
  let b := (localWords s.source).namesTy
  let r := b.wk b.drop
  exact funLam b ((funSpace b b).level (Nat.max_self _)) (funLam r r
    (eitherAt (s.pull (b.drop.comp r.drop)) (b.var.pull r.drop) r.var).code)

theorem blankAt (s : View E i i M N π) : TermAt E (blank i M) (localNames i M) :=
  ((original s (emptyAt (localWords s.source).syntaxTy)).not (along s) (litAlong s)).code

theorem inputs (s : Valid E i M a π p) (c : Bounded.Code (k+2))
    (r : Env E i (localNames i M) ρ) :
    Survey.Dates.Inputs E i M p.prior (script i M c ρ) (join i M) (blank i M) :=
  let d : Form E (candidates i M) (i+1) := (read s.view).namesTy
  ⟨s.prompt,relationAt s.origin.source c r d d.var,joinAt s.view,blankAt s.view⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 任意原矩阵在稳定全答下取实际登记域。共同登记旧题、新题、逐点析取和空答。 -/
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

open Survey.Dates

theorem matrixAtlas (s : Valid E i M a π p) (c : Bounded.Code (k+2))
    (r : Env E i (localNames i M) ρ)
    (h : All E i M a π p (candidates i M) (script i M c ρ))
    (y₀ : Ready E i (candidates i M) y) :
    ∃ T b o W B A C D, Atlas E i M p.field (p.route π) T b o W B A C D
      (asked i M π p (script i M c ρ)) ∧
      Loaded E i M W A C p.prior (script i M c ρ) (join i M) (blank i M) ∧
      Recorded E i W B A (candidates i M) y :=
  let k := inputs s c r
  makeAtlas s.localSite s.view y₀ (All.team h s (read s.view).namesTy k.ask) k

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在任意后继原场逐点读出登记的析取和恒假。 -/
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

theorem joinReads (s : View E i i M N π) (x₀ : TermAt E x (localNames i M))
    (y₀ : TermAt E y (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words M))
      (act (act (join i M) x) y)
      (optionRow i N (meaning i M N π x) (meaning i M N π y)) := by
  let b := (localWords s.source).namesTy
  let c := (funSpace b b).level (Nat.max_self _)
  let r := b.wk b.drop
  let k := (eitherAt (s.pull (b.drop.comp r.drop)) (b.var.pull r.drop) r.var).code
  have h := Script.beta b (c.wk b.drop) (funLam r r k) x₀
  have h₁ := (eitherAt (s.pull b.drop) (x₀.pull b.drop) b.var).code
  refine (eitherAt s x₀ y₀).recode (along s)
    (use b b (use b c (joinAt s) x₀) y₀) ?_
  intro _ _ z
  exact (applyEq b r h y₀ y₀.same z).trans (Script.beta b r h₁ y₀ z)

theorem blankNo (s : View E i i M N π) (w₀ : Here E N w)
    (h : Has E (meaning i M N π (blank i M)) w) : Halt E N w := by
  let b := original s (emptyAt (localWords s.source).syntaxTy)
  let r := b.not (along s) (litAlong s)
  exact (along s).site.against b.row.typed w₀ ((r.atPoint w₀).mp h) (trueAt (along s) w₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 外场中的拒绝与肯定对实际行进保持。 -/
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

def opposite (i : Nat) (M : Room X) (x : Obj X) :=
  negate i (family i M.pt) (bright i) x

theorem oppositeOn (s : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words M))
      (opposite i M x) (Place.no N (meaning i M N π x)) :=
  (original s x₀).not (along s) (litAlong s)

theorem Refute.pull (h : Refute E i M a π p x) (r : Arrow L E m) :
    Refute L i (M.to m) (a.to m) (π ∘ m) (p.to m) (x ∘ m) :=
  fun j => h (r.comp j)

theorem Force.pull (h : Force E i M a π p x) (r : Arrow L E m) :
    Force L i (M.to m) (a.to m) (π ∘ m) (p.to m) (x ∘ m) :=
  fun j => h (r.comp j)

theorem Step.refute (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : Refute E i M a π p x) :
    Refute E i M a π q x := by
  intro Y L m t τ r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

theorem Step.force (z : Step E i M a π p q σ)
    (s : Valid E i M a π p) (v : Valid E i M a π q) (h : Force E i M a π p x) :
    Force E i M a π q x := by
  intro Y L m t τ r t₀ b
  exact h r t₀ ((z.pull r).compose b (s.pull r) (v.pull r) t₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 实位置上的正负同时成立会使每项旧拒绝失效。由此先证肯定否定式的必要条件。 -/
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

theorem clash (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M))
    (pos : Live E i M π p x) (neg : Live E i M π p (opposite i M x)) :
    Stop E i M π p := by
  let b := (localWords s.origin.source).namesTy
  let h := emptyAt b
  let g := use (read s.view).namesTy b s.prompt h
  apply s.collectOne h
  intro Y L m d σ w r d₀ z w₀ y
  let u := (s.view.pull r).compose z.view
  let j := oppositeOn u (x₀.pull r)
  let t := (j.atPoint w₀).mp (neg r d₀ z w₀ y)
  let v := u.target.against (original u (x₀.pull r)).row.typed w₀ t (pos r d₀ z w₀ y)
  exact (original u (g.pull r)).row.crash u.target w₀ v

theorem contrary (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M))
    (pos : Live E i M π p x) : Refute E i M a π p (opposite i M x) := by
  intro Y L m q σ r v z b
  exact clash v (x₀.pull r) (z.preserve (s.pull r) v (x₀.pull r) (Live.pull pos r)) b

theorem denies (x₀ : TermAt E x (localNames i M))
    (f : Force E i M a π p (opposite i M x)) : Refute E i M a π p x := by
  intro Y L m q σ r v z b
  exact f r v z (contrary v (x₀.pull r) b)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 保守扩张可叠放。经程序表示的投影与原投影对旧场的判断给出相同结果。 -/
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

variable {δ η : Place.Row X}

theorem stack (j : Enlarges E i a d σ τ) (l : Enlarges E i d e δ η) :
    Enlarges E i a e (Place.raw δ σ) (Place.raw τ η) := by
  let f := j.down.view
  let g := l.start.compose j.start
  let h := j.down.compose l.down
  have z : Parallel E d.room a.room (Place.raw (Place.raw τ η) δ) τ :=
    ⟨fun r w => l.back.forward r (j.start.maps r w),fun r w => l.back.backward r
      (j.start.maps r w)⟩
  exact ⟨h,g,(z.aim f (fun r w => l.down.view.maps r (g.maps r w))
    j.start.maps).follow j.back f.source (fun r w => h.view.maps r (g.maps r w))
    (fun r w => f.maps r (j.start.maps r w)) (fun _ w => w)⟩

theorem matchGraph (k : Projection E i d e σ) :
    Parallel E d.room e.room (eval (graph σ)) σ :=
  eqPass k.src.site k.asLink.obeys.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)

theorem sameReject (s : View E i i M N σ) (t : View E i i M N τ)
    (j : Parallel E M N σ τ) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) (w₀ : Here E N w) :
    Has E (reject i M N σ (candidates i M) f x) w ↔
      Has E (reject i M N τ (candidates i M) f x) w :=
  let c := (read s).namesTy
  let g := refusalTyped s.source c h b
  (refusalTruth s c h b w₀).symm.trans
    ((parallelMeaning s t j g (.refl _) w₀).trans (refusalTruth t c h b w₀))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 将实际取得的应答对任意投影打开，在给定现场检查拒绝与终结。 -/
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

def Ticket (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (f x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i l → Projection L i (d.to m) l σ →
    Here L l.room w → Has L (H ∘ m) (atW σ w) →
    Has L (reject i (M.to m) l.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (f ∘ m) (x ∘ m)) w → Halt L l.room w

theorem Ticket.read (s : View E i i M d.room π) (b : Projection E i d e θ)
    (c : Travels E d.room H) (h : TermAt E f (queries i M))
    (j : Ready E i (candidates i M) x)
    (k : bought i e (submit i M π H (candidates i M) f) θ x E id) :
    Ticket E i M e (Place.raw θ π) (Place.raw θ H) f x := by
  intro Y L m l σ w r l₀ z w₀ t o
  let d₁ := (b.pull r).view
  let a₁ := (s.pull r).compose d₁
  let v := z.asLink.obeys
  let u := matchGraph z
  have g := d₁.future (.refl _) (z.view.old w₀) (v.view.old w₀) (u.backward (.refl _) w₀)
  have z₀ := c r (d₁.old (z.view.old w₀)) (d₁.old (v.view.old w₀)) g t
  have y := sameReject (a₁.compose v.view) (a₁.compose z.view)
    (u.aim a₁ v.view.maps z.view.maps) (h.pull r) (j.pull r) w₀
  exact k r l₀ z.asLink (.refl _) w₀ z₀ (y.mpr o)

end Outer
end Mahlo.VTree.Guard

end IIR

end

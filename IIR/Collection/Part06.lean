import IIR.Collection.Part05

set_option autoImplicit false

section
/-! 只从自由扩张中的全候选真存在提取小名单，覆盖每个原位置。候选族本身不要求小。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {R R' : Place.Row X} {G G' : Grid X}

def offered (i : Nat) (M N : Room X) (π : Place.Row X) (f : Obj X) :=
  hi (Registering.tests i M N π) f

theorem offeredAt (s : View E i i M N π) (j : Form E A (i+1))
    (h : TermAt E f (question i M A)) :
    Batch E N (i+1) i A (offered i M N π f) := by
  let d := read s
  refine ⟨j,?_⟩
  intro Y L m x r x₀
  exact d.light r (use (j.wk r) (d.syntaxTy.wk r) (h.pull r) x₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 将当前拒绝和新请求编成同一个名字。每个原位置都按对两重否定的反驳读取析取。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def eitherGuard (i : Nat) (M : Room X) (x y : Obj X) :=
  let F := family i M.pt
  let t := bright i
  negate i F t (conjoin i F t (negate i F t x) (negate i F t y))

def optionRow (i : Nat) (M : Room X) (P Q : Place.Row X) :=
  Place.no M (both i (Place.no M P) (Place.no M Q))

theorem original (s : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words M)) x (meaning i M N π x) :=
  ⟨x₀,fixed (along s) x₀,fun ⦃_ _ _ _⦄ _ _ => Iff.rfl⟩

theorem eitherAt (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words M)) (eitherGuard i M x y)
      (optionRow i N (meaning i M N π x) (meaning i M N π y)) :=
  let z := along s
  let h := litAlong s
  (((original s x₀).not z h).and z h ((original s y₀).not z h)).not z h

end Mahlo.VTree.Guard

end IIR

end

section
/-! 守卫析取的两条引入与向任意稳定断言的消去。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

variable {R : Place.Row X}
theorem grant (s : Site E i M) (p₀ : Fixed E M i P) (q₀ : Fixed E M i Q)
    (w₀ : Here E M w) (v : Has E P w ∨ Has E Q w) :
    Has E (optionRow i M P Q) w := by
  let h := p₀.flip s
  let t := q₀.flip s
  refine s.dismiss (s.meetAt h t).typed w₀ ?_
  intro Y L m y l y₀ e z
  obtain ⟨a,b⟩ := (paired (h.pull l) (t.pull l) y₀).mp z
  rcases v with u | u
  · exact (s.pull l).against (p₀.typed.pull l) y₀ a (p₀.move l (w₀.pull l) y₀ e (u.pull l))
  · exact (s.pull l).against (q₀.typed.pull l) y₀ b (q₀.move l (w₀.pull l) y₀ e (u.pull l))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 每个候选同时检验两项。以后取得的候选可直接代入同一开放公式。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def mixLine (i : Nat) (M : Room X) (f g : Obj X) :=
  abs (eitherGuard i (M.to Prod.fst) (act (next f) Prod.snd) (act (next g) Prod.snd))

theorem mixAt (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (v : TermAt E g (question i M A)) :
    TermAt E (mixLine i M f g) (question i M A) := by
  let c := (localWords s.source).namesTy
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  let z := use (b.wk b.drop) (c.wk b.drop) (v.pull b.drop) b.var
  exact funLam b c (eitherAt (s.pull b.drop) k z).code

theorem mixedAt (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (v : TermAt E g (question i M A))
    (x₀ : TermAt E x A) :
    Represents E i (family i M.pt) N (forwards N π (words M)) (act (mixLine i M f g) x)
      (optionRow i N (meaning i M N π (act f x)) (meaning i M N π (act g x))) := by
  let c := (localWords s.source).namesTy
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  let z := use (b.wk b.drop) (c.wk b.drop) (v.pull b.drop) b.var
  exact (eitherAt s (use b c h x₀) (use b c v x₀)).recode (along s)
    (use b c (mixAt s b h v) x₀) (Script.beta b (c.wk b.drop)
      (eitherAt (s.pull b.drop) k z).code x₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 同一合格候选在当前条件下能答。只用这个名字造宽度为一的实付名单。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def Reflects (E : Base X) (N : Room X) (H P : Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (N.to m) v → Has L (H ∘ m) v → Has L (P ∘ m) v

theorem singlePaid (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (x₀ : TermAt E x A)
    (u : Reflects E N H (meaning i M N π (act f x))) :
    Backed E i M N π H A f (unary i A x) := by
  let g := offeredAt s b h
  let o := singleAt b x₀
  let k := singleHit b x₀
  intro Y L m v r v₀ z
  rw [← moveReject]
  let w := s.target.pull r
  let e := respect (g.pull r) v₀ ((itemAt b o k.1).pull r) (x₀.pull r) (k.2.pull r)
  exact ((bitsAt g o).pull r).witness w v₀ (k.1.pull r) ((u r v₀ z).byEq e.rev)

def Qualified (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (f x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {e : Field Y} {g : Obj Y},
    Arrow L E m → Ground L i e → Link L i (d.to m) e g →
    Reflects L e.room (Place.raw (eval g) (H ∘ m))
      (meaning i (M.to m) e.room (Place.raw (eval g) (π ∘ m)) (act (f ∘ m) (x ∘ m)))

theorem singleDue (s : View E i i M d.room π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (x₀ : TermAt E x A)
    (q : Qualified E i M d π H f x) :
    due i d A (submit i M π H A f) E id := by
  refine dueAt s b h ?_
  intro Y L m e g r z t
  exact ⟨_,singleAt (b.wk r) (x₀.pull r),singlePaid ((s.pull r).compose t.obeys.view)
    (b.wk r) (h.pull r) (x₀.pull r) (q r z t)⟩

end Mahlo.VTree.Guard

end IIR

end

section
/-! 拒绝一条挑战与旧题的析取，恰好同时拒绝二者。在任意实投影的位置上使用。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

theorem notOptions (s : Site E i M) (p : Fixed E M i P) (q : Fixed E M i Q)
    (w₀ : Here E M w) :
    Has E (Place.no M (optionRow i M P Q)) w ↔
      Has E (Place.no M P) w ∧ Has E (Place.no M Q) w := by
  let x := p.flip s
  let y := q.flip s
  let k := s.meetAt x y
  exact Iff.trans ⟨fun t => k.extract w₀ t,fun t => s.positive k.typed k.move w₀ t⟩
    (paired x y w₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 给每个开放参数 x 与候选 y 编成 B(y,x) 或旧题 Γ(y)。两层函数均由原演算形成。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def extended (i : Nat) (M : Room X) (f g : Obj X) :=
  abs (mixLine i (M.to Prod.fst) (act (next f) Prod.snd) (next g))

theorem extendMove (i : Nat) (M : Room X) (f g : Obj X) (m : Y → X) :
    extended i M f g ∘ m = extended i (M.to m) (f ∘ m) (g ∘ m) := rfl

theorem extendedAt (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M)) :
    TermAt E (extended i M f g) (line I (queries i M)) := by
  let c := queryType s.source
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  exact funLam b c (mixAt (s.pull b.drop) ((read s).namesTy.wk b.drop) k (v.pull b.drop))

theorem extendedBeta (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x I) :
    EqAt E (act (extended i M f g) x) (mixLine i M (act f x) g) (queries i M) := by
  let c := queryType s.source
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  let t := mixAt (s.pull b.drop) ((read s).namesTy.wk b.drop) k (v.pull b.drop)
  exact Script.beta b (c.wk b.drop) t x₀

theorem extendedReads (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (candidates i M)) :
    Represents E i (family i M.pt) N (forwards N π (words M))
      (act (act (extended i M f g) x) y)
      (optionRow i N (meaning i M N π (act (act f x) y)) (meaning i M N π (act g y))) := by
  let a := (read s).namesTy
  let c := (localWords s.source).namesTy
  let e := extendedBeta s b h v x₀
  exact (mixedAt s a (use b (queryType s.source) h x₀) v y₀).recode (along s)
    (use a c (use b (queryType s.source) (extendedAt s b h v) x₀) y₀)
    (applyEq a (c.wk a.drop) e y₀ y₀.same)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在真实位置拒绝增补任务，等价于同时拒绝旧题和原有界矩阵。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

theorem extendedRefusal (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (v : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (candidates i M)) (w₀ : Here E N w) :
    Has E (Place.no N (meaning i M N π (act (act (extended i M f g) x) y))) w ↔
      Has E (Place.no N (meaning i M N π (act (act f x) y))) w ∧
      Has E (Place.no N (meaning i M N π (act g y))) w := by
  let d := (read s).namesTy
  let z := (localWords s.source).namesTy
  let a := extendedReads s b h v x₀ y₀
  refine Iff.trans (s.target.exchange (fixed (along s) a.code).typed a.row.typed w₀
    fun j z => a.reads j z) ?_
  exact notOptions s.target (original s (use d z (use b (queryType s.source) h x₀) y₀)).row
    (original s (use d z v y₀)).row w₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 外场保留实投影、锚点、小条件和一份可随候选求值的旧题。终结由原语法中的真实名单给出。 -/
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

structure World (X : Type) where
  field : Field X
  path : Obj X
  anchor : Obj X
  test : Place.Row X
  prior : Obj X

variable {p q r : World X}
def World.to (p : World X) (m : Y → X) : World Y :=
  ⟨p.field.to m,p.path ∘ m,p.anchor ∘ m,p.test ∘ m,p.prior ∘ m⟩

def World.route (p : World X) (π : Place.Row X) := Place.raw (eval p.path) π

structure Valid (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p : World X) : Prop where
  origin : View E i i M a.room π
  localSite : Ground E i p.field
  connect : Link E i a p.field p.path
  root : Here E a.room p.anchor
  small : Fits E p.field.room i p.test
  rising : Travels E p.field.room p.test
  above : Reflects E p.field.room p.test
    (Place.raw (eval p.path) (Place.right a.room.rel p.anchor))
  prompt : TermAt E p.prior (queries i M)

theorem Valid.pull (s : Valid E i M a π p) (t : Arrow L E m) :
    Valid L i (M.to m) (a.to m) (π ∘ m) (p.to m) :=
  ⟨s.origin.pull t,s.localSite.pull t,s.connect.pull t,s.root.pull t,s.small.pull t,
    s.rising.pull t,fun j => s.above (t.comp j),s.prompt.pull t⟩

theorem Valid.view (s : Valid E i M a π p) :
    View E i i M p.field.room (p.route π) := s.origin.compose s.connect.obeys.view

def Stop (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X) (p : World X) :=
  due i p.field (candidates i M)
    (submit i M (p.route π) p.test (candidates i M) p.prior) E id

theorem Valid.terminal (s : Valid E i M a π p) :
    Say E (i+1) (fun L m => Stop L i (M.to m) (π ∘ m) (p.to m)) := by
  refine (askAt s.view (read s.view).namesTy s.localSite.toInOrder s.prompt s.small).congr ?_
  intro Y L m h
  exact Iff.rfl

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 前进要保留旧条件在真实回投下的效力。旧题可以扩充，只要求在各个后到场中逐项蕴涵。 -/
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

def Admits (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (f g : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y} {x w : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (a.to m) b σ →
    TermAt L x (candidates i M ∘ m) → Here L b.room w →
    Has L (meaning i (M.to m) b.room (Place.raw σ (π ∘ m)) (act (f ∘ m) x)) w →
    Has L (meaning i (M.to m) b.room (Place.raw σ (π ∘ m)) (act (g ∘ m) x)) w

theorem Admits.pull (h : Admits E i M a π f g) (z : Arrow L E m) :
    Admits L i (M.to m) (a.to m) (π ∘ m) (f ∘ m) (g ∘ m) :=
  fun y => h (z.comp y)

structure Step (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p q : World X) (σ : Place.Row X) : Prop where
  ride : Ride E i a p.field q.field p.path q.path σ
  advance : Way E a.room p.anchor q.anchor
  keeps : Reflects E q.field.room q.test (Place.raw σ p.test)
  admits : Admits E i M a π p.prior q.prior

theorem Step.pull (h : Step E i M a π p q σ) (z : Arrow L E m) :
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) (q.to m) (σ ∘ m) :=
  ⟨h.ride.pull z,h.advance.pull z,fun j => h.keeps (z.comp j),Admits.pull h.admits z⟩

theorem Valid.self (h : Valid E i M a π p) : Step E i M a π p p unitRow :=
  ⟨.unit h.connect,h.origin.target.stay (.refl _) h.root,fun _ _ t => t,fun _ _ _ _ _ z => z⟩

theorem Step.compose (h : Step E i M a π p q σ) (z : Step E i M a π q t τ)
    (b : Valid E i M a π p) (c : Valid E i M a π q) (d : Valid E i M a π t) :
    Step E i M a π p t (Place.raw τ σ) :=
  ⟨h.ride.compose z.ride,b.origin.target.chain (.refl _) b.root c.root d.root h.advance z.advance,
   fun r x y => h.keeps r (z.ride.projection.view.maps r x) (z.keeps r x y),
   fun r w j x l y => z.admits r w j x l (h.admits r w j x l y)⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 两条回投只要求在公共起场中逐点互达。前件的保留在所有继续回投之后仍可用。 -/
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

structure Paths (E : Base X) (i : Nat) (a : Field X) (p q : World X)
    (d : Field X) (σ τ : Place.Row X) : Prop where
  old : Projection E i p.field d σ
  now : Projection E i q.field d τ
  sync : Parallel E a.room d.room (Place.raw σ (eval p.path)) (Place.raw τ (eval q.path))
  keep : Reflects E d.room (Place.raw τ q.test) (Place.raw σ p.test)

variable {δ : Place.Row X}

theorem Paths.pull (s : Paths E i a p q d σ τ) (r : Arrow L E m) :
    Paths L i (a.to m) (p.to m) (q.to m) (d.to m) (σ ∘ m) (τ ∘ m) :=
  ⟨s.old.pull r,s.now.pull r,s.sync.pull r,fun k => s.keep (r.comp k)⟩

theorem Paths.after (s : Paths E i a p q d σ τ) (z : Projection E i d e δ) :
    Paths E i a p q e (Place.raw δ σ) (Place.raw δ τ) :=
  ⟨s.old.compose z,s.now.compose z,
   ⟨fun k y => s.sync.forward k (z.view.maps k y),fun k y => s.sync.backward k (z.view.maps k y)⟩,
   fun k y => s.keep k (z.view.maps k y)⟩

theorem Step.at (s : Step E i M a π p q σ) (z : Projection E i q.field d τ) :
    Paths E i a p q d (Place.raw τ σ) τ :=
  ⟨s.ride.projection.compose z,z,
   ⟨fun k y => s.ride.sync.forward k (z.view.maps k y),
    fun k y => s.ride.sync.backward k (z.view.maps k y)⟩,
   fun k y => s.keeps k (z.view.maps k y)⟩

theorem Paths.coded (s : Paths E i a p q d σ τ) (v : Valid E i M a π p)
    (t₀ : Valid E i M a π q) :
    Paths E i a p q d (eval (graph σ)) τ := by
  let k := s.old
  let h := k.asLink.obeys
  let z := eqPass k.src.site h.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)
  let b := v.connect.obeys.view
  refine ⟨h,s.now,(z.aim b h.view.maps k.view.maps).follow s.sync v.origin.target
    (b.compose h.view).maps (b.compose k.view).maps (t₀.connect.obeys.view.compose s.now.view).maps,?_⟩
  intro Y L m y r y₀ e
  exact v.rising r (k.view.maps r y₀) (h.view.maps r y₀) (z.backward r y₀) (s.keep r y₀ e)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在一张相同名单上，拒绝后来加强的任务即拒绝原任务。两次回答投回到源位置可以只有互达证。 -/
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

theorem Paths.transfer (s : Paths E i a p q d σ τ) (u : Valid E i M a π p)
    (v : Valid E i M a π q) (x₀ : TermAt E x (localNames i M)) (w₀ : Here E d.room w) :
    Has E (meaning i M d.room (Place.raw σ (p.route π)) x) w ↔
      Has E (meaning i M d.room (Place.raw τ (q.route π)) x) w := by
  let l := u.connect.obeys.view.compose s.old.view
  let r := v.connect.obeys.view.compose s.now.view
  exact parallelMeaning (u.view.compose s.old.view) (v.view.compose s.now.view)
    (s.sync.aim u.origin l.maps r.maps) x₀ (.refl _) w₀

theorem Paths.quiet (s : Paths E i a p q d σ τ) (u : Valid E i M a π p)
    (v : Valid E i M a π q) (z₀ : Ground E i d)
    (h : Admits E i M a π p.prior q.prior)
    (p₀ : Ready E i (candidates i M) x) (w₀ : Here E d.room w)
    (r : Has E (reject i M d.room (Place.raw τ (q.route π))
      (candidates i M) q.prior x) w) :
    Has E (reject i M d.room (Place.raw σ (p.route π))
      (candidates i M) p.prior x) w := by
  let b := (read u.view).namesTy
  let f₀ := u.prompt
  let g₀ := v.prompt
  let l := u.view.compose s.old.view
  let j := v.view.compose s.now.view
  refine (absent l b f₀ p₀ w₀).mpr ?_
  intro Y L m y t o y₀ t₀ e g
  let a₀ := itemAt (b.wk o) (p₀.pull o) y₀
  let k := use (b.wk o) ((localWords u.origin.source).namesTy.wk o) (f₀.pull o) a₀
  let x₁ := ((s.pull o).transfer (u.pull o) (v.pull o) k t₀).mp g
  exact (absent j b g₀ p₀ w₀).mp r o y₀ t₀ e (h o (z₀.pull o) ((v.connect.obeys.compose s.now).pull o) a₀ t₀ x₁)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 后继可把自己的每次实问交给原位置。取回它的实际扩张与名单，在任意再后继利用拒绝保持。 -/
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

theorem Paths.payAt (s : Paths E i a p q d σ τ)
    (u : Valid E i M a π p) (v : Valid E i M a π q)
    (d₀ : Ground E i d) (l : Admits E i M a π p.prior q.prior)
    (x₀ : Ready E i (candidates i M) x)
    {w : Obj Y} (r : Arrow L E m) (w₀ : Here L (d.room.to m) w)
    (b : Has L (reject i M d.room (Place.raw τ (q.route π))
      (candidates i M) q.prior x ∘ m) w) :
    Has L (reject i M d.room (Place.raw σ (p.route π))
      (candidates i M) p.prior x ∘ m) w := by
  rw [moveReject] at b ⊢
  exact (s.pull r).quiet (u.pull r) (v.pull r) (d₀.pull r) (Admits.pull l r)
    (x₀.pull r) w₀ b

theorem Step.pay (s : Step E i M a π p q σ)
    (u : Valid E i M a π p) (v : Valid E i M a π q)
    (z : Stop E i M π p) : Stop E i M π q := by
  intro Y L m d f r d₀ d₁
  let k := (s.pull r).at d₁.obeys
  obtain ⟨e,e₀,t,b,e₁,x,x₀,h⟩ := z r d₀ k.old.asLink
  refine ⟨e,e₀,t,b,e₁,x,x₀,?_⟩
  let j := (k.coded (u.pull r) (v.pull r)).after e₁.link.obeys
  intro Z K n c g o c₀ c₁ T B y w l w₀ w₁ no'
  let h₀ := (j.pull o).after c₁.obeys
  let i₀ := r.comp o
  refine h o c₀ c₁ l w₀ (h₀.keep l w₀ w₁) ?_
  exact h₀.payAt (u.pull i₀) (v.pull i₀) c₀ (Admits.pull s.admits i₀) (x₀.pull o)
    l w₀ no'

end Outer
end Mahlo.VTree.Guard

end IIR

end

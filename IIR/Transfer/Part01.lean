import IIR.Collection.Part09

set_option autoImplicit false

section
/-! 一份对合题的应答可以给出原名单拒绝时该项的现场实证。 -/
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

theorem gain (s : View E i i M d.room π) (b : Form E I j)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : Ready E i (candidates i M) y)
    (l : Travels E d.room H) (t : Ticket E i M d π H (act (marked i M f g) x) y) :
    Condition E i M d π H g y (act f x) := by
  intro Y L m u σ w r u₀ p w₀ c e₀
  let U := (s.pull r).compose p.view
  let a₀ := use (b.wk r) (localWords U.source).namesTy (v.pull r) (x₀.pull r)
  let q := (original U a₀).row
  let k := Registering.valid U (read U).namesTy (h.pull r) (y₀.pull r)
  apply q.extract w₀
  apply u₀.site.dismiss (u₀.site.fitsNo q.typed) w₀
  intro Z K n z r₀ z₀ w₁ t₀
  let j₀ := r.comp r₀
  let W := U.pull r₀
  have b₀ := k.move r₀ (w₀.pull r₀) z₀ w₁ (e₀.pull r₀)
  rw [moveReject] at b₀
  have c₀ := l j₀ (p.view.maps r₀ (w₀.pull r₀)) (p.view.maps r₀ z₀)
    (p.view.future r₀ (w₀.pull r₀) z₀ w₁) (c.pull r₀)
  rw [noMove,meaningMove,actMove] at t₀
  apply t j₀ (u₀.pull r₀) (p.pull r₀) z₀ c₀
  rw [actMove,markMove]
  exact lost W (b.wk j₀) (v.pull j₀) (h.pull j₀) (x₀.pull j₀) (y₀.pull j₀) z₀ t₀ b₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 原有界全称逐点读回每个开放实例。由整体稳定真值取得任意实际实例。 -/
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

def everyName (i : Nat) (M : Room X) (I f : Obj X) :=
  universal i (family i M.pt) (bright i) I f

theorem everyMove (i : Nat) (M : Room X) (I f : Obj X) (m : Y → X) :
    everyName i M I f ∘ m = everyName i (M.to m) (I ∘ m) (f ∘ m) := rfl

theorem everyTyped (s : View E i i M N π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) :
    TermAt E (everyName i M I f) (localNames i M) :=
  universalAt (along s).syntaxTy (litAlong s).typed b v

theorem part (s : View E i i M N π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (x₀ : TermAt E x I) (w₀ : Here E N w)
    (h : Has E (meaning i M N π (everyName i M I f)) w) :
    Has E (meaning i M N π (act f x)) w :=
  ((read s).guards b v).apply w₀ ((every (along s) (litAlong s) b v w₀).mp h) x₀

theorem assembly (s : View E i i M N π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
      Arrow L E m → TermAt L x (I ∘ m) →
      Has L (meaning i (M.to m) (N.to m) (π ∘ m) (act (f ∘ m) x)) (w ∘ m)) :
    Has E (meaning i M N π (everyName i M I f)) w := by
  apply (every (along s) (litAlong s) b v w₀).mpr
  apply ((read s).guards b v).bring w₀
  intro Y L m x r x₀
  exact h r x₀

theorem Force.each (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (h : Force E i M a π p (everyName i M I f)) :
    Each E i M a π p I f := by
  intro Y L m x r x₀
  apply Force.implies (Force.pull h r)
  intro Z K n d σ w j _ t w₀ q₀
  let u := r.comp j
  rw [actMove]
  rw [everyMove,everyMove] at q₀
  exact part ((s.origin.pull u).compose t.view) (b.wk u) (v.pull u) (x₀.pull j) w₀ q₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 对同一名单取得的各项条件合成原全称的一份条件。 -/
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

def Series (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (I f g y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (I ∘ m) →
    Ticket L i (M.to m) (d.to m) (π ∘ m) (H ∘ m)
      (act (marked i (M.to m) (f ∘ m) (g ∘ m)) x) (y ∘ m)

theorem Series.all (s : View E i i M d.room π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H)
    (t : Series E i M d π H I f g y) :
    Condition E i M d π H g y (everyName i M I f) := by
  intro Y L m u σ w r u₀ j w₀ q₀ z
  let k := (s.pull r).compose j.view
  rw [everyMove]
  apply assembly k (b.wk r) (v.pull r) w₀
  intro Z K n x a₀ x₀
  let a₁ := r.comp a₀
  have g₀ : Has K (reject i (M.to m) u.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (g ∘ m) (y ∘ m) ∘ n) (w ∘ n) := z.pull a₀
  rw [moveReject] at g₀
  have h₁ : Condition K i (M.to (m ∘ n)) (d.to (m ∘ n)) (π ∘ (m ∘ n)) (H ∘ (m ∘ n))
      (g ∘ (m ∘ n)) (y ∘ (m ∘ n)) (act (f ∘ (m ∘ n)) x) :=
    gain (E := K) (M := M.to (m ∘ n)) (I := I ∘ (m ∘ n)) (f := f ∘ (m ∘ n)) (g := g ∘ (m ∘ n))
      (x := x) (y := y ∘ (m ∘ n)) (s.pull a₁) (b.wk a₁) (v.pull a₁) (h.pull a₁) x₀ (y₀.pull a₁)
    (l.pull a₁) (t a₁ x₀)
  exact h₁ (.refl K) (u₀.pull a₀) (j.pull a₀) (w₀.pull a₀) (q₀.pull a₀) g₀

theorem series (s : View E i i M d.room π) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) (h : TermAt E g (queries i M))
    (y₀ : Ready E i (candidates i M) y) (l : Travels E d.room H)
    (c : Projection E i d e σ)
    (q : Settled E i e M π σ I (constantGrid H) (candidates i M) (marked i M f g) y) :
    Series E i M e (Place.raw σ π) (Place.raw σ H) I f g y := by
  intro Y L m x r x₀
  rw [← markMove]
  exact Ticket.read (E := L) (M := M.to m) (d := d.to m) (e := e.to m)
    (H := H ∘ m) (π := π ∘ m) (θ := σ ∘ m) (x := y ∘ m)
    (f := act (marked i M f g ∘ m) x) (s.pull r) (c.pull r) (l.pull r)
    (use (b.wk r) ((queryType s.source).wk r) ((markAt s b v h).pull r) x₀)
    (y₀.pull r) (q r x₀)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 把任意小类型上的逐项强迫变为一张共同名单。拒绝全称时取得当前场的单次实际答复。 -/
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

theorem Each.pull (h : Each E i M a π p I f) (r : Arrow L E m) :
    Each L i (M.to m) (a.to m) (π ∘ m) (p.to m) (I ∘ m) (f ∘ m) :=
  fun j => h (r.comp j)

theorem Step.each (z : Step E i M a π p q σ) (s : Valid E i M a π p)
    (t : Valid E i M a π q) (h : Each E i M a π p I f) : Each E i M a π q I f := by
  intro Y L m x r v
  exact (z.pull r).force (s.pull r) (t.pull r) (h r v)

theorem Each.one (c : Each E i M a π p I f)
    (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M)))
    (r : Refute E i M a π p (everyName i M I f)) :
    Response E i M p.field (p.route π) p.test p.prior := by
  have t : Covered E i p.field M (p.route π) I (constantGrid p.test)
      (candidates i M) (marked i M f p.prior) :=
    fun j x₀ => All.team (Each.answers c s b v) s b (againAt s.view b v) j x₀
  have q₀ : Questions E i p.field I (constantGrid p.test) :=
    fun j _ => ⟨s.small.pull j,s.rising.pull j⟩
  obtain ⟨d,σ,τ,x,d₀,l,x₀,g⟩ := Registering.combine s.localSite s.view
    (read s.view).namesTy b (markAt s.view b v s.prompt) q₀ t
  have z := l.down
  apply Response.before l
  exact r.reclaim s (everyTyped s.view b v) d₀ z x₀
    (Series.all (s.view.compose z.view) b v s.prompt x₀ (rawGrows z.view s.rising)
      (series s.view b v s.prompt x₀ s.rising z g))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 所有小域上的有界全称与外场稳定真值相互保持。无需预先给出各选择的共同收集。 -/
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

theorem unfocus (s : Valid E i M a π p) (h : Projection E i p.field d σ)
    (v : Valid E i M a π (focus p d σ H)) (z : Response E i M d
      ((focus p d σ H).route π) H p.prior) :
    Response E i M d (Place.raw σ (p.route π)) H p.prior := by
  let q := s.connect.obeys.compose h
  let r := (matchGraph q).aim s.origin q.asLink.obeys.view.maps q.view.maps
  obtain ⟨e,η,δ,x,e₀,b,x₀,k⟩ := z
  let g := b.down.view
  have u : Parallel E M e.room (Place.raw η ((focus p d σ H).route π))
      (Place.raw η (Place.raw σ (p.route π))) :=
    ⟨fun l y => r.forward l (g.maps l y),fun l y => r.backward l (g.maps l y)⟩
  exact ⟨e,η,δ,x,e₀,b,x₀,Ticket.route (v.view.compose g)
    ((s.view.compose h.view).compose g) u s.prompt x₀ k⟩

theorem Each.respond (c : Each E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I i) (v : TermAt E f (line I (localNames i M)))
    (r : Refute E i M a π p (everyName i M I f)) :
    Stop E i M π p := by
  apply s.stops
  intro Y L m d σ j d₀ h
  let t := s.pull j
  obtain ⟨w,z⟩ := focusStep t d₀ h (h.view.form t.small) (rawGrows h.view t.rising)
    (fun _ _ y => y)
  apply unfocus t h w
  apply Each.one (z.each t w (Each.pull c j)) w (b.wk j) (v.pull j)
  rw [← everyMove]
  exact z.refute t w (Refute.pull r j)

theorem allSmall (s : Valid E i M a π p) (b : Form E I i)
    (v : TermAt E f (line I (localNames i M))) :
    Force E i M a π p (everyName i M I f) ↔ Each E i M a π p I f := by
  refine ⟨fun h => Force.each s b v h,?_⟩
  intro c Y L m q σ j t z k
  rw [everyMove] at k
  exact Each.respond (z.each (s.pull j) t (Each.pull c j)) t (b.wk j) (v.pull j) k

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 同一后继上同时保留两项局部事实。 -/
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

def meetName (i : Nat) (M : Room X) (x y : Obj X) :=
  conjoin i (family i M.pt) (bright i) x y

theorem meetMove (i : Nat) (M : Room X) (x y : Obj X) (m : Y → X) :
    meetName i M x y ∘ m = meetName i (M.to m) (x ∘ m) (y ∘ m) := rfl

theorem meetAt (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    TermAt E (meetName i M x y) (localNames i M) :=
  conjoinAt (along s) x₀ y₀ (litAlong s).typed

theorem readMeet (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (z : Here E N w) :
    Has E (meaning i M N π (meetName i M x y)) w ↔
    Has E (meaning i M N π x) w ∧ Has E (meaning i M N π y) w :=
  joined (along s) x₀ y₀ (litAlong s) z

theorem Live.meet (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (c : Live E i M π p x) (b : Live E i M π p y) :
    Live E i M π p (meetName i M x y) := by
  intro Y L m d σ w r d₀ h w₀ z
  rw [meetMove]
  exact (readMeet ((s.view.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mpr
    ⟨c r d₀ h w₀ z,b r d₀ h w₀ z⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在每个实际场中，合取的稳定读法恰是两项读法的合取。 -/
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

theorem conjunction (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Force E i M a π p (meetName i M x y) ↔
    Force E i M a π p x ∧ Force E i M a π p y := by
  constructor
  · intro b
    refine ⟨Force.implies b ?_, Force.implies b ?_⟩
    · intro Y L m d σ w r _ h w₀ t
      rw [meetMove] at t
      exact ((readMeet ((s.origin.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).1
    · intro Y L m d σ w r _ h w₀ t
      rw [meetMove] at t
      exact ((readMeet ((s.origin.pull r).compose h.view) (x₀.pull r) (y₀.pull r) w₀).mp t).2
  · rintro ⟨c,b⟩ Y L m q σ r t h k
    apply c r t h
    intro Z K n u τ j v l a₀
    apply b (r.comp j) v ((h.pull j).compose l (s.pull (r.comp j)) (t.pull j) v)
    intro W B o w δ g e f y₁
    let d := (r.comp j).comp g
    have z : Live B i (M.to ((m ∘ n) ∘ o)) (π ∘ ((m ∘ n) ∘ o)) w (x ∘ ((m ∘ n) ∘ o)) :=
      f.preserve (v.pull g) e (x₀.pull d) (Live.pull a₀ g)
    apply k (j.comp g) e ((l.pull g).compose f (t.pull (j.comp g)) (v.pull g) e)
    exact Live.meet e (x₀.pull d) (y₀.pull d) z y₁

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 外场的小条件只按其逐点意义读入，用原演算检查前进性以及到锚点的蕴涵。 -/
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

def Conditions (E : Base X) (a d : Field X) (x y t : Obj X) :=
  Travels E d.room (eval t) ∧ Reflects E d.room (eval t)
    (Place.raw (eval x) (Place.right a.room.rel y))

theorem asFits (v : Site E i N) (h : TermAt E f (line N.pt (hold (U i)))) :
    Fits E N i (eval f) := by
  intro Y L m w r w₀
  exact use (v.points.wk r) (univ L i) (h.pull r) w₀

theorem check (h : Link E i a d x) (y₀ : Here E a.room y)
    (b : TermAt E f (line d.room.pt (hold (U i)))) :
    Say E i (fun L m => Conditions L (a.to m) (d.to m) (x ∘ m) (y ∘ m) (f ∘ m)) := by
  let t := h.obeys.dst.site
  have l : Fits E d.room i (eval f) := asFits t b
  have g : Fits E d.room i (Place.raw (eval x) (Place.right a.room.rel y)) := by
    intro Y L m w r w₀
    exact h.obeys.src.site.passage r (y₀.pull r) (h.obeys.view.maps r w₀)
  refine ((sayTravels t l).pair (sayBinds t l g)).congr ?_
  intro Y L m r
  exact Iff.rfl

def Quoted (E : Base X) (i : Nat) (p : World X) :=
  ∃ f, TermAt E f (line p.field.room.pt (hold (U i))) ∧ p.test = eval f

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 把实际字段打包为大一级的一个位置，锚点仍取自原场。 -/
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

structure Positions (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (L : Base Y) (m : Y → X) (q : World Y) : Prop where
  code : Parcel.Code E (i+1) L m
  point : Valid L i (M.to m) (a.to m) (π ∘ m) q
  quoted : Quoted L i q
  full : ∀ {Z : Type} {K : Base Z} {n : Z → X} {p : World Z},
    Arrow K E n → Valid K i (M.to n) (a.to n) (π ∘ n) p → Quoted K i p →
    ∃ l, Arrow K L l ∧ m ∘ l = n ∧ q.to l = p

set_option maxHeartbeats 800000 in
theorem positions (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (q : World Y), Positions E i M a π L m q := by
  obtain ⟨Y,L,m,d,x,r⟩ := permit a₀
  let b := a₀.site.points.wk r.path
  let f := (funSpace (r.here.site.points.wk b.drop) (univ b.bind i)).level
    (Nat.max_eq_right (Nat.le_succ _))
  let j := b.drop.comp f.drop
  let h := r.path.comp j
  obtain ⟨_,l⟩ := check (r.projects.pull j) (b.var.pull f.drop) f.var
  let z := (l.read l.form.drop).mp ⟨_,l.form.var⟩
  let g := queryType (s.source.pull (h.comp l.form.drop))
  let u := l.form.drop.comp g.drop
  let v := j.comp u
  let o := h.comp u
  let w : World ((((Y × Term) × Term) × Term) × Term) :=
    ⟨d.to (Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst),
      x ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst,
      Prod.snd ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst,
      eval (Prod.snd ∘ Prod.fst ∘ Prod.fst),Prod.snd⟩
  let c := r.code.comp ((Parcel.sealedAt b).ascend.comp
    (Parcel.Code.join f ((Parcel.sealedAt l.form).ascend.comp (Parcel.sealedAt g))))
  refine ⟨_,g.bind,_,w,c,⟨s.pull o,r.here.pull v,r.projects.pull v,
    b.var.pull (f.drop.comp u),asFits (r.here.site.pull v) (f.var.pull u),
    Travels.pull z.1 g.drop,fun j' => z.2 (g.drop.comp j'),g.var⟩,
    ⟨_,f.var.pull u,rfl⟩,?_⟩
  intro Z K n p j₀ p₀ t
  obtain ⟨y,y₀,h₀⟩ := t
  obtain ⟨k,k₀,rfl,h₁,h₂⟩ := r.present j₀ p₀.localSite p₀.connect
  let r₁ := Mahlo.along k₀ b p₀.root
  have y₁ : TermAt K y (line (d.to k).room.pt (hold (U i))) := by rw [h₁]; exact y₀
  let r₂ := Mahlo.along r₁ f y₁
  have y₂ : Conditions K (a.to (m ∘ k)) (d.to k) (x ∘ k) p.anchor y := by
    rw [h₁,h₂]
    unfold Conditions
    rw [← h₀]
    exact ⟨p₀.rising,p₀.above⟩
  obtain ⟨_,t₀⟩ := (l.read r₂).mpr y₂
  let r₃ := Mahlo.along r₂ l.form t₀
  let r₄ := Mahlo.along r₃ g p₀.prompt
  refine ⟨_,r₄,rfl,?_⟩
  change World.mk (d.to k) (x ∘ k) p.anchor (eval y) p.prior = p
  rw [h₁,h₂,← h₀]

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 量化所有原层后继场与到给定场的合法投影。编译在大一级完成。 -/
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

abbrev Demand (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Place.Row Y → Prop

def inspectAt (R : Demand X) (m : Y → X) (d : Field Y) (σ : Place.Row Y) : Question Y :=
  fun K n => R K (m ∘ n) (d.to n) (σ ∘ n)

def channels (i : Nat) (a : Field X) (R : Demand X) : Question X :=
  fun L m => ∀ {Z : Type} {K : Base Z} {n : Z → _} {d : Field Z} {σ : Place.Row Z},
    Arrow K L n → Ground K i d → Projection K i (a.to (m ∘ n)) d σ → R K (m ∘ n) d σ

theorem scan (a₀ : InOrder E i a) (R : Demand X)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
      Say L (i+1) (inspectAt R m d σ))
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
      R L m d (eval (graph σ)) → R L m d σ) :
    Say E (i+1) (channels i a R) := by
  obtain ⟨Y,L,m,d,x,b⟩ := permit a₀
  refine (b.code.ask (h b.path b.here b.projects.obeys)).congr ?_
  intro Z K n r
  constructor
  · intro p U J o e τ t e₀ q
    apply g (r.comp t) e₀ q
    obtain ⟨l,j,z,δ,η⟩ := b.present (r.comp t) e₀ q.asLink
    have a₁ := p t j z
    change R J (m ∘ l) (d.to l) (eval (x ∘ l)) at a₁
    rwa [z,δ,η] at a₁
  · intro p U J o l t j z
    have k := b.projects.obeys.pull j
    change Projection J i (a.to (m ∘ l)) (d.to l) (eval x ∘ l) at k
    change R J (m ∘ l) (d.to l) (eval x ∘ l)
    rw [z] at k ⊢
    exact p t (b.here.pull j) k

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 两份旧请求的包含由全部实参和所有后继投影上的逐点蕴涵判定。 -/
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

def ForInputs (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (f g I : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (I ∘ m) → Binds L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (act (f ∘ m) x))
      (meaning i (M.to m) (N.to m) (π ∘ m) (act (g ∘ m) x))

def Supports (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) (f g : Obj X) :=
  ForInputs E i M N π f g (candidates i M)

theorem appliedAt (s : View E i i M N π) (f₀ : TermAt E f (queries i M))
    (x₀ : TermAt E x (candidates i M)) : TermAt E (act f x) (localNames i M) :=
  use (read s).namesTy (read s).syntaxTy f₀ x₀

theorem byInput (s : View E i i M N π) (b : Form E I (i+1))
    (f₀ : TermAt E f (line I (localNames i M))) (g₀ : TermAt E g (line I (localNames i M))) :
    Say E (i+1) (fun L m => ForInputs L i (M.to m) (N.to m) (π ∘ m)
        (f ∘ m) (g ∘ m) (I ∘ m)) := by
  let v := s.pull b.drop
  let r := remap v (use (b.wk b.drop) (read v).syntaxTy (f₀.pull b.drop) b.var)
    (use (b.wk b.drop) (read v).syntaxTy (g₀.pull b.drop) b.var)
  refine (Say.each b r.ascend (.refl)).congr ?_
  intro Y L m _
  exact Iff.rfl

theorem diagnose (s : View E i i M N π)
    (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M)) :
    Say E (i+1) (fun L m => Supports L i (M.to m) (N.to m) (π ∘ m) (f ∘ m) (g ∘ m)) := by
  exact byInput s (I:=candidates i M) (read s).namesTy f₀ g₀

theorem Supports.swap (s : View E i i M N π) (t : View E i i M N σ)
    (r : Parallel E M N π σ) (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M))
    (h : Supports E i M N π f g) : Supports E i M N σ f g := by
  intro Y L m x j x₀ Z K n w o w₀
  let v := s.pull j
  let u := t.pull j
  let k := r.pull j
  have l := parallelMeaning v u k (appliedAt v (f₀.pull j) x₀) o w₀
  have b := parallelMeaning v u k (appliedAt v (g₀.pull j) x₀) o w₀
  exact fun z => b.mp (h j x₀ o w₀ (l.mpr z))

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 用原演算回答两份旧请求是否在所有投影上单向保持。 -/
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

def compareIn (i : Nat) (M : Room X) (π : Place.Row X) (f g : Obj X) : Demand X :=
  fun L m d σ => Supports L i (M.to m) d.room (Place.raw σ (π ∘ m)) (f ∘ m) (g ∘ m)

theorem inspectCompare (M : Room X) (π : Place.Row X) (f g : Obj X) (m : Y → X)
    (d : Field Y) (σ : Place.Row Y) (i : Nat) :
    Eq (α:=Question Y) (inspectAt (compareIn i M π f g) m d σ)
    (fun L n => Supports L i ((M.to m).to n) (d.room.to n)
      (Place.raw σ (π ∘ m) ∘ n) ((f ∘ m) ∘ n) ((g ∘ m) ∘ n)) := rfl

theorem allQueries (s : View E i i M a.room π) (a₀ : InOrder E i a)
    (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M)) :
    Say E (i+1) (channels i a (compareIn i M π f g)) := by
  apply scan a₀
  · intro Y L m d σ r _ h
    rw [inspectCompare]
    exact diagnose (f:=f ∘ m) (g:=g ∘ m)
      ((s.pull r).compose h.view) (f₀.pull r) (g₀.pull r)
  · intro Y L m d σ r _ h
    let v := s.pull r
    exact Supports.swap (v.compose h.asLink.obeys.view) (v.compose h.view)
      ((matchGraph h).aim v h.asLink.obeys.view.maps h.view.maps) (f₀.pull r) (g₀.pull r)

theorem admitsAt (s : View E i i M a.room π) (a₀ : InOrder E i a)
    (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M)) :
    Say E (i+1) (fun L m => Admits L i (M.to m) (a.to m) (π ∘ m) (f ∘ m) (g ∘ m)) := by
  refine (allQueries s a₀ f₀ g₀).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n d σ x w j d₀ k x₀ w₀ z
    exact h j d₀ k (.refl _) x₀ (.refl _) w₀ z
  · intro h Z K n d σ j d₀ k U J l x b x₀ V B o w c w₀
    rw [meaningMove,meaningMove]
    exact h ((j.comp b).comp c) (d₀.pull (b.comp c)) (k.pull (b.comp c)) (x₀.pull c) w₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

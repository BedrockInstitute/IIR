import IIR.Closure.Part07

set_option autoImplicit false

section
/-! 合成两次延伸。新增覆盖不改位置语义，重编码只对每个查询点用一次 β。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

theorem forwardAgain {R₀ : Review X}
    (l : Link E i a d f) (u : Extend E i d e x y)
    (b : Enlarges E i e c unitRow unitRow)
    (p : Refund E i a A R₀) (h : Form E A (i+1)) (k : Ready E i A q)
    (t : bought i c R₀ (raw (eval x) (eval f)) q E id) :
    ∃ x' y', Extend E i d c x' y' ∧
      bought i c R₀ (raw (eval x') (eval f)) q E id := by
  let j := u.back
  have g : Enlarges E i d c (eval x) (eval y) :=
    ⟨j.down.compose b.down,b.start.compose j.start,j.back⟩
  let z := g.asExtend
  let t₀ := g.down
  let s := l.obeys
  let m := z.link.obeys
  refine ⟨_,_,z,Refund.change p h (s.compose t₀) (s.compose m) ?_ k t⟩
  intro Y L n w r w₀
  let a₀ := s.src.site.points
  let d₀ := s.dst.site.points.wk r
  let h₀ := expandGraph t₀.src.site t₀.dst.site t₀.view.maps r w₀
  exact applyEq d₀ (a₀.wk (r.comp d₀.drop))
    (l.term.pull r).same (t₀.view.maps r w₀) h₀.rev

def Present (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component b₀ m x) f →
    ∃ y u v t, TermAt L y (T ∘ m) ∧ Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) y ∧
      Extend L i (component b₀ m x) (component b₀ m y) u v ∧
      Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t ∧
      R L m (component b₀ m y) (raw (eval u) (eval f)) t

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐次按原位拒绝结算时，在同一小域补一次登记，从而在任意新场仍能兑现。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem normalize (r : Reminder E i M a π T b₀ W D C)
    (g : Blocks E i M W B C) (s : View E i i M a.room π)
    (v : Projection E i a d σ)
    (h : Form E A (i+1)) (k : TermAt E f (question i M A))
    (t : Scoped E i M W V C A f) (b : Fits E d.room i H) (b₁ : Travels E d.room H)
    (u : Present E i d T b₀ W B D V A (submit i M (raw σ π) H A f)) :
    Pending E i d T b₀ W B D V A (submit i M (raw σ π) H A f) := by
  intro Y L m x j q₀ x₀ x₁ l
  obtain ⟨y,f₀,f₁,p,y₀,y₁,z,e,w₀⟩ := u q₀ x₀ x₁ l
  let s₁ := s.pull q₀
  let h₀ := h.wk q₀
  let k₀ := k.pull q₀
  have v₀ := v.pull q₀
  let a₀ := l.obeys.compose z.link.obeys
  let c := Blocks.receipt (g.pull q₀) s₁.source h₀ k₀ (t.pull q₀) e
  let c₀ := refusalTyped s₁.source h₀ k₀ e.typed
  obtain ⟨y',y'₀,y'₁,e',w'⟩ :=
    Reminder.atProjection (r.pull q₀) s₁ c₀ c y₀ y₁ (v₀.compose a₀)
  let z₀ := s₁.compose v₀.view
  let a₁ := b₁.pull q₀
  have j₀ : Refund L i (d.to m) (A ∘ m)
      (submit i (M.to m) (raw (σ ∘ m) (π ∘ m)) (H ∘ m) (A ∘ m) (f ∘ m)) := (Registering.basis z₀ h₀ k₀).refund (b.pull q₀) a₁
  obtain ⟨_,_,n,o⟩ := forwardAgain l z e' j₀ h₀ e.typed
    (Understood.promote z₀ a₀ e'.down h₀ k₀ e.typed a₁ w' w₀)
  exact ⟨y',_,_,p,y'₀,y'₁,n,e,o⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 实登名单、场及守卫同处单个小域，原任务族仍只用单份触发前件。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

structure Logbook (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Row X) (T : Obj X) (b : Field (X × Term)) (l : Family X)
    (W B A C D : Obj X) (R : Rate X) : Prop
    extends Clock E i a T b l W B A C D (localNames i M) R where
  original : View E i i M a.room π
  alerts : Reminder E i M a π T b W D C
  blocks : Blocks E i M W B C

theorem Logbook.pull (h : Logbook E i M a π T b₀ l₀ W B A C D R) (r : Arrow L E m) :
    Logbook L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (l₀ ∘ changed m) (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (rateAt R m) :=
  ⟨h.toClock.pull r,h.original.pull r,Reminder.pull h.alerts r,Blocks.pull h.blocks r⟩

theorem Slots.log (p : Slots E i O (localNames i M) T B A C D)
    (k : Display E i a T b₀ l₀) (s : Ground E i a) (v : View E i i M a.room π)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R) :
    Code E i O (fun L m W y =>
      Logbook L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m)
        W (answers (B ∘ m) y) (answers (A ∘ m) y) (answers (C ∘ m) y) (answers (D ∘ m) y)
        (rateAt R m)) := by
  let g := p.reminder k s.toInOrder v
  let z := Code.both p.output (p.clock k s r) (Code.both p.output g (p.blocks v.source))
  refine z.deduce ?_
  intro Y L m W y t a h
  obtain ⟨u,b,c⟩ := h (.refl _)
  exact ⟨u,v.pull t,b,c⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把任一登记名单的宽度码和条目码放入两个原层变量。先核验由这两个变量给出的名单确已登记。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

structure Cabinet (E : Base X) (i : Nat) (W B V A : Obj X) : Prop where
  basis : Basis E i W B
  data : Form E A (i+1)
  decode : TermAt E V (line W A)

def compactMenu (i : Nat) (A V B k f : Obj X) := tag i A (act B k) (moves V f)

namespace Cabinet
variable {k : Obj X}
variable (s : Cabinet E i W B V A)
include s

theorem pull (r : Arrow L E m) :
    Cabinet L i (W ∘ m) (B ∘ m) (V ∘ m) (A ∘ m) :=
  ⟨s.basis.pull r,s.data.wk r,s.decode.pull r⟩

theorem width (t : TermAt E k W) : Form E (act B k) i :=
  use s.basis.small (univ E i) s.basis.read t

theorem indices (t : TermAt E k W) : Form E (line (act B k) W) i :=
  (funSpace (s.width t) s.basis.small).level (Nat.max_self _)

theorem stock (t : TermAt E k W) (z : TermAt E f (line (act B k) W)) :
    Recorded E i W B V A (compactMenu i A V B k f) := by
  let j := s.width t
  let h := s.basis.small
  let p := VTree.compose j h s.data s.decode z
  let e := tagBeta s.data j p
  refine ⟨tagAt s.data j p, ⟨_,t,e.rev⟩,?_⟩
  intro Y L m x r x₀
  let y := x₀.conv (e.pull r)
  let a := use (j.wk r) (h.wk r) (z.pull r) y
  let o := composeBeta (j.wk r) (h.wk r) (s.data.wk r)
    (s.decode.pull r) (z.pull r) y
  exact ⟨_,a, o.rev.thenEq (tagged (s.data.wk r) (j.wk r) (p.pull r) y).rev⟩

end Cabinet
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 反向从开放变量上的条目读回小域上的一整列。只需逐个候选项的判断等式，不要求名单的 η。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem Cabinet.compress (s : Cabinet E i W B V A)
    (t : Recorded E i W B V A q) :
    ∃ k f, TermAt E k W ∧ TermAt E f (line (act B k) W) ∧
      Includes E i A q (compactMenu i A V B k f) := by
  obtain ⟨k,k₀,eq⟩ := t.width
  let j := s.width k₀
  let c := s.basis.small
  let x₀ := j.var.conv (eq.pull j.drop)
  obtain ⟨g,g₀,g₁⟩ := t.slots j.drop x₀
  let m₀ := funLam j c g₀
  let d := VTree.compose j c s.data s.decode m₀
  let l := tagBeta s.data j d
  refine ⟨_,_,k₀,m₀,?_⟩
  intro Y L m x r x₁
  let k' := j.wk r
  let z := x₁.conv (eq.rev.pull r)
  let v := z.conv (l.rev.pull r)
  let h := r.pair j
  let e := Script.beta k' ((c.wk j.drop).wk h) (g₀.pull h) z
  let g' := use k' (c.wk r) (m₀.pull r) z
  let a := arrowEq (c.wk r) (s.data.wk r) (s.decode.pull r).same g' e
  let b₁ := composeBeta k' (c.wk r) (s.data.wk r) (s.decode.pull r) (m₀.pull r) z
  let b₂ := tagged (s.data.wk r) k' (d.pull r) z
  let b₃ := g₁.pull (Mahlo.along r j z)
  exact ⟨_,v, (b₂.thenEq (b₁.thenEq (a.thenEq b₃))).rev⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在固定场上把已完成的一项任务改附到覆盖原名单的新名单。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem substituteMenu {j : Obj X} (u : View E i i M a.room π)
    (s : Ground E i d) (v : Projection E i a d σ) (h : Form E A (i+1))
    (t₀ : TermAt E f (question i M A)) (p₀ : Ready E i A q) (w : Ready E i A j)
    (b : Includes E i A q j)
    (k : submit i M π H A f E id d σ q) :
    submit i M π H A f E id d σ j := by
  let z := u.compose v.view
  let o := OpenMap.identity s.toInOrder
  have g : Parallel E M d.room (raw σ π) (raw unitRow (raw σ π)) :=
    ⟨fun r x₀ => u.source.stay r (z.maps r x₀),
     fun r x₀ => u.source.stay r (z.maps r x₀)⟩
  intro Y L m x r x₀ h₀ a₀
  let e := z.pull r
  have a₁ : Has L (reject i M d.room (raw σ π) A f j ∘ m) x := a₀
  rw [moveReject] at a₁
  refine k r x₀ h₀ ?_
  change Has L (reject i M d.room (raw σ π) A f q ∘ m) x
  rw [moveReject]
  exact restrictMenu e (o.pull r) (s.name.pull r) e (g.pull r)
    (h.wk r) (t₀.pull r) (p₀.pull r) (w.pull r) (b.pull r) x₀ a₁

def Billed (E : Base X) (i : Nat) (d : Field X) (σ : Row X)
    (W B V A : Obj X) (R : Review X) :=
  ∃ q, Recorded E i W B V A q ∧ R E id d σ q

def invoice (i : Nat) (d : Field X) (σ : Row X)
    (W B V A : Obj X) (R : Review X) : Question X :=
  fun L m => Billed L i (d.to m) (σ ∘ m) (W ∘ m) (B ∘ m)
    (V ∘ m) (A ∘ m) (after R m)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一次本地应答只量化同一小域中的一个宽度码和一族条目码。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

theorem oneInvoice (s : Cabinet E i W B V A)
    (u : View E i i M a.room π) (z : Ground E i d) (v : Projection E i a d σ)
    (h : TermAt E f (question i M A)) (g : Fits E a.room i H) :
    Say E i (invoice i d σ W B V A (submit i M π H A f)) := by
  let t := s.basis.small
  let j := (s.pull t.drop).indices t.var
  let r := t.drop.comp j.drop
  let k := (s.pull r).stock (t.var.pull j.drop) j.var
  let l := v.pull r
  let c := valid ((u.pull r).compose l.view) (s.data.wk r) (h.pull r) k.typed
  let p := denialAt (z.toInOrder.pull r) l (g.pull r) c.typed
  refine (Say.reply t (Say.reply j p (.refl)) (.refl)).congr ?_
  intro Y L m e
  let a₀ := s.pull e
  let j₀ := u.pull e
  let z₀ := z.pull e
  let h₀ := h.pull e
  let q := v.pull e
  constructor
  · rintro ⟨y,b,f',a',m'⟩
    let x := a₀.stock b a'
    refine ⟨_,x,?_⟩
    intro Z K n y₀ l' t₀ d₀ w
    have p₀ := m' l' t₀ d₀
    apply p₀
    rw [moveReject]
    change Has K (reject i _ _ _ _ _ _ ∘ n) _ at w
    rw [moveReject] at w
    exact w
  · rintro ⟨q',v₀,v₁⟩
    obtain ⟨b,d',c₀,t',a'⟩ := a₀.compress v₀
    let x := a₀.stock c₀ t'
    have paid : submit i (M.to m) (π ∘ m) (H ∘ m) (A ∘ m) (f ∘ m)
        L id (d.to m) (σ ∘ m) q' :=
      fun e x => v₁ e x
    refine ⟨_,c₀,_,t',?_⟩
    intro Z K n y₀ l' t₀ d₀ w
    apply substituteMenu (H:=H ∘ m) j₀ z₀ q a₀.data h₀ v₀.typed x.typed a' paid l' t₀ d₀
    change Has K (reject i _ _ _ _ _ _ ∘ n) _
    rw [moveReject]
    rw [moveReject] at w
    exact w

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 合规的再投影答可在本地结算。恒等投影写入对象语法后先处理一次 β。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}
open Registering

variable {R₀ : Review X}

theorem localAnswer (u : Refund E i a A R₀) (s : Form E A (i+1))
    (b : Ground E i d) (k : Projection E i a d π)
    (v : Ready E i A q) (h : bought i d R₀ π q E id) :
    R₀ E id d π q := by
  let g := Link.unit b.toInOrder
  let l := k.compose g.obeys
  have r : EqualMap E d.room d.room (eval (graph unitRow)) unitRow :=
    expandGraph b.site b.site (Projection.unit b.toInOrder).view.maps
  let f := eqPass b.site g.obeys.view.maps (Projection.unit b.toInOrder).view.maps r
  have e : Parallel E a.room d.room (raw (eval (graph unitRow)) π) π :=
    f.aim k.view g.obeys.view.maps (Projection.unit b.toInOrder).view.maps
  refine u (.refl _) b k v ?_
  intro Y L m x t x₀ z
  let d₀ := b.pull t
  let y := v.pull t
  exact z (.refl L) x₀ (d₀.site.stay (.refl _) x₀)
    ⟨_,_,_,_,_,d₀,OpenMap.identity d₀.toInOrder,x₀,x₀.same,
      l.pull t,e.pull t,y,Includes.stay (s.wk t) y,h t d₀ (g.pull t)⟩

theorem Display.shuttle (h : Display E i d T b₀ l₀)
    {x y : Obj Y} (r : Arrow L E m) (k : TermAt L x (T ∘ m))
    (t : TermAt L y (T ∘ m)) (e : EqAt L x y (T ∘ m))
    {z : Obj Y} {a : Field Y} (p : Link L i a (component b₀ m x) z) :
    Copy L i a (component b₀ m x) (component b₀ m y) z z := by
  obtain ⟨g,l⟩ := h.changeAge r k t e
  exact ⟨g,l,fun s w => (p.obeys.view.maps s (g.down.view.maps s w)).same⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在给定后继场上索取填好延伸条件的一笔原位应答。两个位置之间的投影和回填都由小函数给出。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {R₀ : Review X}

def paidAt (i : Nat) (W B V A : Obj X) (R : Review X) (σ : Row X) : Report X :=
  fun L m e u => Billed L i e (raw (eval u) (σ ∘ m)) (W ∘ m)
    (B ∘ m) (V ∘ m) (A ∘ m) (after R m)

def payment (i : Nat) (d e : Field X) (W B V A : Obj X)
    (R : Review X) (σ : Row X) : Question X :=
  fun L m => gain i d (paidAt i W B V A R σ) L m (e.to m)

theorem oneExtension {P₀ : Report X} (s₀ : InOrder E i d)
    (z : Ground E i e)
    (tests : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f g : Obj Y}, Arrow L E m →
      Extend L i (d.to m) (e.to m) f g → Say L i (atLink P₀ m (e.to m) f)) :
    Say E i (readAt (gain i d P₀) id e) := by
  let t := s₀.site
  let p := (funSpace z.site.points t.points).level (Nat.max_self _)
  let y := ((funSpace t.points z.site.points).level (Nat.max_self _)).wk p.drop
  let o := p.drop.comp y.drop
  let y₀ := z.toInOrder.pull o
  let d₀ := s₀.pull o
  let b := Enlarges.ask d₀ y₀ (byLine d₀.site y₀.site (p.var.pull y.drop))
    (byLine y₀.site d₀.site y.var)
  have k := Say.together (Q:=atLink P₀
      (Prod.fst ∘ Prod.fst) (e.to (Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst)) b (.refl)
    (fun j v => tests (o.comp j) ⟨p.var.pull (y.drop.comp j),y.var.pull j,v⟩)
  refine (Say.reply p (Say.reply y k (.refl)) (.refl)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨f,p₀,g,v₀,j,w⟩
    exact ⟨f,g,⟨p₀,v₀,j⟩,w⟩
  · rintro ⟨f,g,j,w⟩
    exact ⟨f,j.out,g,j.enter,j.back,w⟩

theorem paymentAt (s : Cabinet E i W B V A)
    (u : View E i i M a.room π) (z : Ground E i e) (v : Projection E i a d σ)
    (h : TermAt E f (question i M A)) (g : Fits E a.room i H) :
    Say E i (payment i d e W B V A (submit i M π H A f) σ) := by
  refine oneExtension (P₀:=paidAt i W B V A (submit i M π H A f) σ) v.dst z ?_
  intro Y L m t b k j
  refine (oneInvoice (s.pull k) (u.pull k) (z.pull k)
    ((v.pull k).compose j.link.obeys) (h.pull k) (g.pull k)).congr ?_
  intro Z K n x
  exact Iff.rfl

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 每个已登记年龄和任意有效回投都能在另一个已登记年龄结算。该全称仍是小问题。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {R₀ : Review X}

def age (b : Field (X × Term)) (D : Obj X) (m : Y → X) (x : Obj Y) :=
  component b m (act (D ∘ m) x)

def settle (i : Nat) (b : Field (X × Term)) (D W B V A : Obj X)
    (R : Review X) : Report X :=
  fun L m d f => ∃ y, TermAt L y (W ∘ m) ∧
    payment i d (age b D m y) (W ∘ m) (B ∘ m)
      (V ∘ m) (A ∘ m) (after R m) (eval f) L id

def screening (i : Nat) (a : Field X) (b : Field (X × Term)) (D W B V A : Obj X)
    (R : Review X) : Question X :=
  fun L m => ∀ {Z : Type} {K : Base Z} {n : Z → _} {x f : Obj Z},
    Arrow K L n → TermAt K x (W ∘ m ∘ n) →
    Link K i (a.to (m ∘ n)) (age b D (m ∘ n) x) f →
    settle i b D W B V A R K (m ∘ n) (age b D (m ∘ n) x) f

theorem smallSettle (s : Cabinet E i W B V A)
    (d₀ : Display E i c T b₀ l₀) (p₀ : TermAt E D (line W T))
    (u : View E i i M a.room π) (k : Link E i a d g)
    (h : TermAt E f (question i M A)) (z : Fits E a.room i H) :
    Say E i (atLink (settle i b₀ D W B V A (submit i M π H A f)) id d g) := by
  let t := s.basis.small
  let j := use (t.wk t.drop) (d₀.form.wk t.drop) (p₀.pull t.drop) t.var
  let p := paymentAt (s.pull t.drop) (u.pull t.drop)
    (d₀.atSite t.drop j) (k.obeys.pull t.drop) (h.pull t.drop) (z.pull t.drop)
  refine (Say.reply t p (.refl)).congr ?_
  intro Y L m r
  exact Iff.rfl

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在年龄码上取全称时，同时问实际的回投函数。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {P₀ : Report X}
def everyAge (i : Nat) (a : Field X) (b : Field (X × Term))
    (D W : Obj X) (P₀ : Report X) : Question X :=
  fun L m => ∀ {Z : Type} {K : Base Z} {n : Z → _} {x f : Obj Z},
    Arrow K L n → TermAt K x (W ∘ m ∘ n) →
    Link K i (a.to (m ∘ n)) (age b D (m ∘ n) x) f →
    P₀ K (m ∘ n) (age b D (m ∘ n) x) f

theorem smallLinks (d₀ : Display E i d T b₀ l₀) (u : InOrder E i a)
    (t : Form E W i) (v : TermAt E D (line W T))
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
      Arrow L E m → TermAt L x (W ∘ m) → Link L i (a.to m) (age b₀ D m x) f →
      Say L i (atLink P₀ m (age b₀ D m x) f)) :
    Say E i (everyAge i a b₀ D W P₀) := by
  let y := use (t.wk t.drop) (d₀.form.wk t.drop) (v.pull t.drop) t.var
  let z := d₀.atSite t.drop y
  let k := (funSpace z.site.points (u.site.points.wk t.drop)).level (Nat.max_self _)
  let w := z.toInOrder.pull k.drop
  let r := t.drop.comp k.drop
  let j := Projection.ask (u.pull r) w (byLine (u.pull r).site w.site k.var)
  have h := Say.assuming (Q:=atLink P₀ (Prod.fst ∘ Prod.fst) (age b₀ D
      (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)) Prod.snd) j (.refl)
    (fun n e => q (r.comp n) (t.var.pull (k.drop.comp n)) ⟨k.var.pull n,e⟩)
  refine (Say.each t (Say.each k h (.refl)) (.refl)).congr ?_
  intro Y L m e
  constructor
  · intro b Z K n x f g x₀ l
    exact b g x₀ (.refl _) l.term (.refl _) l.obeys
  · intro b Z K n x g x₀ U V o f k f₀ S D l z v
    exact b (g.comp (k.comp z)) (x₀.pull (k.comp z)) ⟨f₀.pull z,v⟩

theorem smallScreening (s : Cabinet E i W B V A)
    (d₀ : Display E i c T b₀ l₀) (p₀ : TermAt E D (line W T))
    (u : View E i i M a.room π) (k : InOrder E i a)
    (h : TermAt E f (question i M A)) (z : Fits E a.room i H) :
    Say E i (screening i a b₀ D W B V A (submit i M π H A f)) := by
  refine smallLinks (P₀:=settle i b₀ D W B V A (submit i M π H A f))
    d₀ k s.basis.small p₀ ?_
  intro Y L m x g r _ v
  refine (smallSettle (s.pull r) (d₀.pull r) (p₀.pull r) (u.pull r) v
    (h.pull r) (z.pull r)).congr ?_
  intro Z K n l
  exact Iff.rfl

end Dates
end Survey
end Place

end IIR.Mahlo

end

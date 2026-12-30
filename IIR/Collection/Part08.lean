import IIR.Collection.Part07

set_option autoImplicit false

section
/-! 沿可互达的回投转移已登记的购买结果。回投路径无需判断相等。 -/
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

theorem Ticket.transport (s : View E i i M d.room π)
    (b : Projection E i d e σ) (t : Projection E i d e τ)
    (u : Parallel E d.room e.room σ τ)
    (c : Travels E d.room H) (h : TermAt E f (queries i M))
    (j : Ready E i (candidates i M) x)
    (k : Ticket E i M e (Place.raw σ π) (Place.raw σ H) f x) :
    Ticket E i M e (Place.raw τ π) (Place.raw τ H) f x := by
  intro Y L m l δ w r l₀ z w₀ g o
  let a₁ := (b.pull r).compose z
  let a₂ := (t.pull r).compose z
  have p₀ : Parallel L (d.room.to m) l.room
      (Place.raw δ (σ ∘ m)) (Place.raw δ (τ ∘ m)) :=
    ⟨fun v y => u.forward (r.comp v) (z.view.maps v y),
     fun v y => u.backward (r.comp v) (z.view.maps v y)⟩
  have y := sameReject ((s.pull r).compose a₁.view) ((s.pull r).compose a₂.view)
    (p₀.aim (s.pull r) a₁.view.maps a₂.view.maps) (h.pull r) (j.pull r) w₀
  exact k r l₀ z w₀ (c r (a₂.view.old w₀) (a₁.view.old w₀)
    (u.backward r (z.view.old w₀)) g) (y.mpr o)

def Response (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π H : Place.Row X)
    (f : Obj X) :=
  ∃ e σ τ x, Ground E i e ∧ Enlarges E i d e σ τ ∧ Ready E i (candidates i M) x ∧
    Ticket E i M e (Place.raw σ π) (Place.raw σ H) f x

theorem Response.before (z : Enlarges E i d e σ τ)
    (h : Response E i M e (Place.raw σ π) (Place.raw σ H) f) :
    Response E i M d π H f := by
  obtain ⟨_,_,_,_,a₀,u,v,q⟩ := h
  exact ⟨_,_,_,_,a₀,stack z u,v,q⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 在任一实际投影收取一次保守扩张。反向把这样取得的答复交还原判断。 -/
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

theorem Valid.recovers (s : Valid E i M a π p) (z : Stop E i M π p)
    (d₀ : Ground E i d) (h : Projection E i p.field d σ) :
    Response E i M d (Place.raw σ (p.route π)) (Place.raw σ p.test) p.prior := by
  obtain ⟨e,e₀,t,b,j,x,x₀,g⟩ := z (.refl _) d₀ h.asLink
  let v := h.asLink.obeys
  let w := j.link.obeys
  have q : Ticket E i M e (Place.raw (Place.raw (eval t) (eval (graph σ))) (p.route π))
      (Place.raw (Place.raw (eval t) (eval (graph σ))) p.test) p.prior x := Ticket.read s.view (v.compose w) s.rising s.prompt x₀ g
  have u : Parallel E p.field.room e.room
      (Place.raw (eval t) (eval (graph σ))) (Place.raw (eval t) σ) :=
    ⟨fun r y => (matchGraph h).forward r (w.view.maps r y),
      fun r y => (matchGraph h).backward r (w.view.maps r y)⟩
  exact ⟨e,_,_,_,e₀,j.back,x₀,
    Ticket.transport s.view (v.compose w) (h.compose w) u s.rising s.prompt x₀ q⟩

theorem Valid.stops (s : Valid E i M a π p)
    (r : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i b → Projection L i (p.field.to m) b σ →
      Response L i (M.to m) b (Place.raw σ (p.route π ∘ m))
        (Place.raw σ (p.test ∘ m)) (p.prior ∘ m)) : Stop E i M π p := by
  intro Y L m b h j b₀ v
  obtain ⟨e,σ,τ,x,e₀,l,x₀,t⟩ := r j b₀ v.obeys
  let c := l.asExtend
  let b₁ := v.obeys.view
  have q : Ticket L i (M.to m) e (Place.raw (eval (graph σ)) (Place.raw (eval h) (p.route π ∘ m)))
      (Place.raw (eval (graph σ)) (Place.raw (eval h) (p.test ∘ m))) (p.prior ∘ m) x :=
    Ticket.transport ((s.view.pull j).compose b₁)
    l.down c.link.obeys ⟨(matchGraph l.down).backward,(matchGraph l.down).forward⟩
    (H := Place.raw (eval h) (p.test ∘ m))
    (fun ⦃_ _ _ _ _⦄ y i k z => s.rising (j.comp y) (b₁.maps y i) (b₁.maps y k) (b₁.future y i k z))
    (s.prompt.pull j) x₀ t
  refine ⟨e,e₀,_,_,c,x,x₀,?_⟩
  intro Z K n d g o d₀ u T B α w y w₀ h₀ a₀
  let path := Place.raw (eval g) (Place.raw (eval (graph σ)) (eval h) ∘ n)
  change Has B (reject i (M.to (m ∘ n)) d.room (Place.raw path (p.route π ∘ m ∘ n))
    (candidates i M ∘ m ∘ n) (p.prior ∘ m ∘ n) (x ∘ n) ∘ α) w at a₀
  rw [moveReject] at a₀
  exact q (o.comp y) (d₀.pull y) (u.obeys.pull y) w₀ h₀ a₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 把任一实投影及其开子条件转为外场后继。仍以原锚点为起点。 -/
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

def focus (p : World X) (d : Field X) (σ H : Place.Row X) : World X :=
  ⟨d,graph (Place.raw σ (eval p.path)),p.anchor,H,p.prior⟩

theorem focusStep (s : Valid E i M a π p) (d₀ : Ground E i d)
    (h : Projection E i p.field d σ) (b : Fits E d.room i H) (l : Travels E d.room H)
    (c : Reflects E d.room H (Place.raw σ p.test)) :
    Valid E i M a π (focus p d σ H) ∧ Step E i M a π p (focus p d σ H) σ := by
  let g := s.connect.obeys.compose h
  let v := g.asLink
  let t := s.origin.target
  let k := matchGraph g
  refine ⟨⟨s.origin,d₀,v,s.root,b,l,?_,s.prompt⟩,
    ⟨⟨s.connect,v,h,⟨k.backward,k.forward⟩⟩,t.stay (.refl _) s.root,c,s.self.admits⟩⟩
  intro Y L m w r w₀ x₀
  exact t.chain r (s.root.pull r) (g.view.maps r w₀) (v.obeys.view.maps r w₀)
    (s.above r (h.view.maps r w₀) (c r w₀ x₀)) (k.backward r w₀)

theorem rawGrows (s : View E i i M N π) (h : Travels E M H) :
    Travels E N (Place.raw π H) := by
  intro Y L m w v r w₀ v₀ k
  exact h r (s.maps r w₀) (s.maps r v₀) (s.future r w₀ v₀ k)

theorem bothFits (s : Fits E M i H) (b : Fits E M i P) :
    Fits E M i (both i H P) := by
  intro Y L m w r w₀
  exact (timesForm (s r w₀) (b r w₀)).level (Nat.max_self _)

theorem bothGrows (s : Fits E M i H) (b : Fits E M i P)
    (u : Travels E M H) (v : Travels E M P) : Travels E M (both i H P) := by
  intro Y L m w y r w₀ y₀ k z
  obtain ⟨x₀,h⟩ := Able.split (s r w₀) (b r w₀) z
  exact Able.paired (s r y₀) (b r y₀) (u r w₀ y₀ k x₀) (v r w₀ y₀ k h)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 从受限后继收回应答，恢复到原来给定的投影写法。 -/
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

theorem Ticket.route (s : View E i i M d.room σ) (t : View E i i M d.room τ)
    (u : Parallel E M d.room σ τ) (h : TermAt E f (queries i M))
    (j : Ready E i (candidates i M) x) (k : Ticket E i M d σ H f x) :
    Ticket E i M d τ H f x := by
  intro Y L m l δ w r l₀ z w₀ g o
  have v : Parallel L (M.to m) l.room (Place.raw δ (σ ∘ m)) (Place.raw δ (τ ∘ m)) :=
    ⟨fun c y => u.forward (r.comp c) (z.view.maps c y),
     fun c y => u.backward (r.comp c) (z.view.maps c y)⟩
  have y := sameReject ((s.pull r).compose z.view) ((t.pull r).compose z.view)
    v (h.pull r) (j.pull r) w₀
  exact k r l₀ z w₀ g (y.mpr o)

theorem focusPaid (s : Valid E i M a π p) (h : Projection E i p.field d σ)
    (v : Valid E i M a π (focus p d σ H)) (z : Stop E i M π (focus p d σ H)) :
    Response E i M d (Place.raw σ (p.route π)) H p.prior := by
  let q := s.connect.obeys.compose h
  let r := (matchGraph q).aim s.origin q.asLink.obeys.view.maps q.view.maps
  obtain ⟨e,η,δ,x,e₀,b,x₀,k⟩ := v.recovers z v.localSite (.unit v.localSite.toInOrder)
  let g := b.down.view
  have u : Parallel E M e.room (Place.raw η ((focus p d σ H).route π))
      (Place.raw η (Place.raw σ (p.route π))) :=
    ⟨fun l y => r.forward l (g.maps l y),fun l y => r.backward l (g.maps l y)⟩
  exact ⟨e,η,δ,x,e₀,b,x₀,Ticket.route (v.view.compose g)
    ((s.view.compose h.view).compose g) u s.prompt x₀ k⟩

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 若任何出现实证的后继都会终结，则在能保持该实证的每个开条件下取得一份共同名单。 -/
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

def Works (E : Base X) (i : Nat) (M : Room X) (d : Field X)
    (π H : Place.Row X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (d.to m) b σ →
    Here L b.room w → Has L (H ∘ m) (atW σ w) →
    Has L (meaning i (M.to m) b.room (Place.raw σ (π ∘ m)) (x ∘ m)) w

theorem Refute.pays (r : Refute E i M a π p x) (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (d₀ : Ground E i d)
    (h : Projection E i p.field d σ) (b : Fits E d.room i H) (l : Travels E d.room H)
    (c : Reflects E d.room H (Place.raw σ p.test))
    (g : Works E i M d (Place.raw σ (p.route π)) H x) :
    Response E i M d (Place.raw σ (p.route π)) H p.prior := by
  obtain ⟨v,z⟩ := focusStep s d₀ h b l c
  apply focusPaid s h v
  apply r (.refl _) v z
  intro Y L m e τ w j e₀ t w₀ y
  let u := (z.pull j).at t
  exact (u.transfer (s.pull j) (v.pull j) (x₀.pull j) w₀).mp (g j e₀ t w₀ y)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 名单可取更大的共同名单。若原条件只能双否定地取回，拒绝的保持仍足以令当前位置终结。 -/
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

theorem rejectSmall (s : View E i i M N π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) (c : Ready E i (candidates i M) y)
    (j : Includes E i (candidates i M) x y)
    (w₀ : Here E N w) (z : Has E (reject i M N π (candidates i M) f y) w) :
    Has E (reject i M N π (candidates i M) f x) w := by
  let k := (Guard.read s).namesTy
  refine Registering.introduce s k h b w₀ ?_
  intro Y L m u r u₀
  have t : Has L (reject i M N π (candidates i M) f y ∘ m) (w ∘ m) := z.pull r
  rw [moveReject] at t
  exact Registering.prior (s.pull r) (k.wk r) (h.pull r) (b.pull r) (c.pull r)
    (j.pull r) (w₀.pull r) t u₀

theorem Ticket.relay (t : Ticket E i M d π (both i H P) f x)
    (s : View E i i M d.room π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x)
    (h₀ : Fits E d.room i H) (l : Travels E d.room H) (u : Fits E d.room i P)
    (e₀ : Ground E i e) (z : Projection E i d e σ) (w₀ : Here E e.room w)
    (a₀ : Has E H (atW σ w))
    (g : Has E (reading e.room σ P) w)
    (j : Has E (reject i M e.room (Place.raw σ π) (candidates i M) f x) w) :
    Halt E e.room w := by
  let q := z.view
  let k := Registering.valid (s.compose q) (Guard.read s).namesTy h b
  refine e₀.site.against (e₀.site.fitsNo (q.form u)) w₀ g (e₀.site.dismiss (q.form u) w₀ ?_)
  intro Y L m y r y₀ y₁ o
  have n := k.move r (w₀.pull r) y₀ y₁ (j.pull r)
  rw [moveReject] at n
  have v := l r (q.maps r (w₀.pull r)) (q.maps r y₀)
    (q.future r (w₀.pull r) y₀ y₁) (a₀.pull r)
  exact t r (e₀.pull r) (z.pull r) y₀
    (Able.paired (h₀ r (q.maps r y₀)) (u r (q.maps r y₀)) v o) n

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 给一张原名单，取它尚未回答旧问题的那个原守卫。它与逐项拒绝在每个实位置相等价。 -/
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

def holdOff (i : Nat) (M : Room X) (f x : Obj X) := refusal i M (candidates i M) f x

theorem holdOffAt (s : View E i i M N π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) : TermAt E (holdOff i M f x) (localNames i M) :=
  refusalTyped s.source (read s).namesTy h b

def block (i : Nat) (M N : Room X) (π : Place.Row X) (f x : Obj X) :=
  meaning i M N π (holdOff i M f x)

theorem blockAt (s : View E i i M N π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) : Fixed E N i (block i M N π f x) :=
  (original s (holdOffAt s h b)).row

theorem blocked (s : View E i i M N π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) (w₀ : Here E N w) :
    Has E (block i M N π f x) w ↔ Has E (reject i M N π (candidates i M) f x) w :=
  refusalTruth s (read s).namesTy h b w₀

def Condition (E : Base X) (i : Nat) (M : Room X) (d : Field X)
    (π H : Place.Row X) (f x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i l → Projection L i (d.to m) l σ →
    Here L l.room w → Has L (H ∘ m) (atW σ w) →
    Has L (reject i (M.to m) l.room (Place.raw σ (π ∘ m))
      (candidates i M ∘ m) (f ∘ m) (x ∘ m)) w →
    Has L (meaning i (M.to m) l.room (Place.raw σ (π ∘ m)) (y ∘ m)) w

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 登记任意单个原守卫。保留的是沿任意投影的双否定读回。 -/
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

def Preserved (E : Base X) (i : Nat) (M : Room X) (d e : Field X)
    (π θ : Place.Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y},
    Arrow L E m → Ground L i l → Projection L i (e.to m) l σ →
      Kept L (d.room.to m) l.room (Place.raw σ (θ ∘ m)) i i
        (meaning i (M.to m) (d.room.to m) (π ∘ m) (x ∘ m))
        (meaning i (M.to m) l.room (Place.raw (Place.raw σ (θ ∘ m)) (π ∘ m)) (x ∘ m))

theorem preserved (d₀ : Ground E i d) (s : View E i i M d.room π)
    (v : TermAt E x (localNames i M)) :
    ∃ e θ τ, Ground E i e ∧ Enlarges E i d e θ τ ∧ Preserved E i M d e π θ x := by
  obtain ⟨e,u,t,e₀,j,l⟩ := insertName d₀ s v
  exact ⟨e,_,_,e₀,j.back,l⟩

theorem Condition.opened (s : View E i i M d.room π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) (h₀ : Fits E d.room i H)
    (j : Projection E i d e θ) (v : Preserved E i M d e π θ (holdOff i M f x))
    (c : Condition E i M d π H f x y) :
    Works E i M e (Place.raw θ π) (Place.raw θ (both i H (block i M d.room π f x))) y := by
  intro Y L m l σ w r l₀ u w₀ z
  let z₀ := (j.pull r).compose u
  let a₀ := z₀.view.old w₀
  let b₀ := blockAt s h b
  obtain ⟨g,t⟩ := Able.split (h₀ r a₀) (b₀.typed r a₀) z
  have q := (v r l₀ u).liftAt z₀.view w₀ t
  exact c r l₀ z₀ w₀ g ((blocked ((s.pull r).compose z₀.view) (h.pull r)
    (b.pull r) w₀).mp q)

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 把拒绝旧名单后取得的新名单并回原问题。新名单可在更大的场中取得。 -/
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

theorem reunite (s : View E i i M d.room π) (h : TermAt E f (queries i M))
    (b : Ready E i (candidates i M) x) (h₀ : Fits E d.room i H) (l : Travels E d.room H)
    (j : Enlarges E i d e θ τ) (v : Preserved E i M d e π θ (holdOff i M f x))
    (c : Response E i M e (Place.raw θ π)
      (Place.raw θ (both i H (block i M d.room π f x))) f) :
    Response E i M d π H f := by
  obtain ⟨a,δ,η,y,a₀,g,y₀,t⟩ := c
  let b₀ := blockAt s h b
  let w := stack j g
  let V := w.down.view
  obtain ⟨z,z₀,m₁,m₂⟩ := Menu.together (read s).namesTy b y₀
  refine ⟨a,_,_,z,a₀,w,z₀,?_⟩
  intro Y L m u σ r k u₀ o r₀ p₀ e₀
  let q := (w.down.pull k).compose o
  let c₀ := (s.pull k).compose q.view
  let x₁ := rejectSmall c₀ (h.pull k) (b.pull k) (z₀.pull k) (m₁.pull k) r₀ e₀
  let y₁ := rejectSmall c₀ (h.pull k) (y₀.pull k) (z₀.pull k) (m₂.pull k) r₀ e₀
  let j₀ := (g.down.pull k).compose o
  have r₁ := (v k u₀ j₀).here r₀
  have t₀ := r₁.mpr ((blocked c₀ (h.pull k) (b.pull k) r₀).mpr x₁)
  have t₁ : Ticket L i (M.to m) (a.to m) (Place.raw (Place.raw δ θ) π ∘ m)
      (both i (Place.raw (Place.raw δ θ) H ∘ m)
        (Place.raw (Place.raw δ θ) (block i M d.room π f x) ∘ m)) (f ∘ m) (y ∘ m) :=
    fun o₀ => t (k.comp o₀)
  exact t₁.relay ((s.compose V).pull k) (h.pull k) (y₀.pull k) ((V.form h₀).pull k)
    ((rawGrows V l).pull k) ((V.form b₀.typed).pull k) u₀ o r₀ p₀ t₀ y₁

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 当拒绝名单就给出实证时，拒绝该实证的外场必须实际应答。 -/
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

theorem Refute.reclaim (r : Refute E i M a π p y) (s : Valid E i M a π p)
    (y₀ : TermAt E y (localNames i M)) (d₀ : Ground E i d)
    (h : Projection E i p.field d σ) (b : Ready E i (candidates i M) x)
    (c : Condition E i M d (Place.raw σ (p.route π)) (Place.raw σ p.test) p.prior x y) :
    Response E i M d (Place.raw σ (p.route π)) (Place.raw σ p.test) p.prior := by
  let V := h.view
  let t := s.view.compose V
  let f := s.prompt
  let u := V.form s.small
  have l : Travels E d.room (Place.raw σ p.test) := rawGrows V s.rising
  let k := blockAt t f b
  obtain ⟨e,θ,τ,e₀,j,v⟩ := preserved d₀ t (holdOffAt t f b)
  let B := j.down.view
  have z := bothGrows u k.typed l k.move
  apply reunite t f b u l j v
  apply r.pays s y₀ e₀ (h.compose j.down) (B.form (bothFits u k.typed)) (rawGrows B z)
  · intro Y L m w o w₀ g
    exact (Able.split (u o (B.maps o w₀)) (k.typed o (B.maps o w₀)) g).1
  · exact Condition.opened t f b u j.down v c

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 若原肯定守卫一出现就有付款，它的拒单在所有投影上都给出原否定守卫。 -/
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

variable {δ η : Place.Row X} {l : Field X}

theorem oppositeCase (s : View E i i M d.room π)
    (x₀ : TermAt E x (localNames i M)) (h : TermAt E f (queries i M))
    (h₀ : Fits E d.room i H) (c : Travels E d.room H)
    (j : Projection E i d e θ) (v : Preserved E i M d e π θ x)
    (g : Projection E i e l δ) (b : Ready E i (candidates i M) y)
    (t : Ticket E i M l (Place.raw (Place.raw δ θ) π)
      (Place.raw (Place.raw δ θ) (both i H (meaning i M d.room π x))) f y) :
    Condition E i M l (Place.raw (Place.raw δ θ) π) (Place.raw (Place.raw δ θ) H)
      f y (opposite i M x) := by
  let V := (j.compose g).view
  let a₁ := V.form h₀
  let a₂ := V.form (original s x₀).row.typed
  let Q := Place.raw δ θ
  let Z := s.compose V
  have z : Travels E l.room (Place.raw Q H) := rawGrows V c
  intro Y L m u ξ w r u₀ o w₀ q₁ q₂
  let S := (Z.pull r).compose o.view
  let w₁ := original S (x₀.pull r)
  let w₂ := oppositeOn S (x₀.pull r)
  apply (w₂.atPoint w₀).mpr
  apply u₀.site.dismiss w₁.row.typed w₀
  intro T B n w' k w'₀ e₀ l₀
  let a₀ := r.comp k
  let g₁ := o.pull k
  let g₂ := (g.pull a₀).compose g₁
  let b₀ := u₀.pull k
  rw [meaningMove] at l₀
  have p' := ((v a₀ b₀ g₂).here w'₀).mpr l₀
  have q' := z a₀ (o.view.maps k (w₀.pull k)) (o.view.maps k w'₀)
    (o.view.future k (w₀.pull k) w'₀ e₀) (q₁.pull k)
  have r' := (Registering.valid S (read S).namesTy (h.pull r) (b.pull r)).move k
    (w₀.pull k) w'₀ e₀ (q₂.pull k)
  rw [moveReject] at r'
  have t₀ : Ticket B i (M.to (m ∘ n)) (l.to (m ∘ n)) (Place.raw Q π ∘ m ∘ n)
      (both i (Place.raw Q H ∘ m ∘ n)
        (Place.raw Q (meaning i M d.room π x) ∘ m ∘ n)) (f ∘ m ∘ n) (y ∘ m ∘ n) :=
    fun t' => t (a₀.comp t')
  exact t₀.relay (Z.pull a₀) (h.pull a₀) (b.pull a₀) (a₁.pull a₀) (z.pull a₀)
    (a₂.pull a₀) b₀ g₁ w'₀ q' p' r'

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 实证不可得的条件正好强迫原否定式。原场和登记场间无需反射所有判断。 -/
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

theorem bothRefused (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M))
    (r : Refute E i M a π p x) (n₀ : Refute E i M a π p (opposite i M x))
    (d₀ : Ground E i d) (h : Projection E i p.field d σ) :
    Response E i M d (Place.raw σ (p.route π)) (Place.raw σ p.test) p.prior := by
  let V := h.view
  let t := s.view.compose V
  let u := V.form s.small
  have l : Travels E d.room (Place.raw σ p.test) := rawGrows V s.rising
  let k := (original t x₀).row
  obtain ⟨e,θ,τ,e₀,j,v⟩ := preserved d₀ t x₀
  let B := j.down.view
  have z := bothGrows u k.typed l k.move
  let P := both i (Place.raw σ p.test) (meaning i M d.room (Place.raw σ (p.route π)) x)
  have first : Response E i M e (Place.raw θ (Place.raw σ (p.route π)))
      (Place.raw θ P) p.prior := by
    apply r.pays s x₀ e₀ (h.compose j.down) (B.form (bothFits u k.typed)) (rawGrows B z)
    · intro Y L m w o w₀ g
      exact (Able.split (u o (B.maps o w₀)) (k.typed o (B.maps o w₀)) g).1
    · intro Y L m l δ w o l₀ t w₀ g
      let W := ((j.down.pull o).compose t).view
      exact (v o l₀ t).liftAt W w₀
        (Able.split (u o (W.old w₀)) (k.typed o (W.old w₀)) g).2
  obtain ⟨b,δ,η,y,b₀,i₀,y₀,t₀⟩ := first
  apply Response.before (stack j i₀)
  exact n₀.reclaim s (oppositeOn s.view x₀).code b₀ (h.compose (stack j i₀).down) y₀
    (oppositeCase t x₀ s.prompt u l j.down v i₀.down y₀ t₀)

theorem negative (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M)) :
    Force E i M a π p (opposite i M x) ↔ Refute E i M a π p x := by
  refine ⟨fun k => denies x₀ k,?_⟩
  intro h Y L m q σ r v z k
  apply v.stops
  intro Z K n d τ j d₀ t
  exact bothRefused (v.pull j) (x₀.pull (r.comp j))
    (Refute.pull (z.refute (s.pull r) v (Refute.pull h r)) j) (Refute.pull k j) d₀ t

end Outer
end Mahlo.VTree.Guard

end IIR

end

section
/-! 受支持的实际蕴涵沿全部未来传递，因而保持外场的稳定真值。 -/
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

def Entails (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (x y : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
    Here L d.room w → Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (x ∘ m)) w →
    Has L (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (y ∘ m)) w

theorem Force.implies (v : Force E i M a π p x)
    (h : Entails E i M a π x y) : Force E i M a π p y := by
  intro Y L m q σ r t g k
  apply v r t g
  intro Z K n q₀ τ j z l u
  apply k j z l
  intro W B b d η w o d₀ e w₀ h₀
  exact h ((r.comp j).comp o) d₀ ((z.connect.obeys.pull o).compose e)
    w₀ (u o d₀ e w₀ h₀)

theorem rewriteForce (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M))
    (h : EqAt E x y (localNames i M)) (t : Force E i M a π p x) :
    Force E i M a π p y := by
  apply Force.implies t
  intro Y L m d σ w r _ z w₀ q₀
  let V := (s.origin.pull r).compose z.view
  exact (((original V (y₀.pull r)).recode (along V) (x₀.pull r) (h.pull r)).atPoint w₀).mp q₀

end Outer
end Mahlo.VTree.Guard

end IIR

end

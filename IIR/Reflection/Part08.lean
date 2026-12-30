import IIR.Reflection.Part07

set_option autoImplicit false

section
/-! 标记后的真后继场可重用任一已访问阶段的原覆盖。通过当前场
    的覆盖消去共场的局部答复，再以两坐标读回实际投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}
variable {c : Cases X} {e : Field X} {τ : Row X} {t U : Obj X}

namespace Visit
variable {k : Obj X}
variable (v₀ : Visit E i a W d o r s c e τ t)
variable (z₀ : Amid E i e.room (component d id t).room (witnessAt i a W d o τ t)
    U π σ f g)
include v₀ z₀

theorem agreed (u₀ : Here E (Terrain.build U f g) u)
    (x₀ : Here E e.room x) (l : Way E e.room (atW π u) x) :
    Reaches E i a (locate d o id t (atW σ u)) (address i W d o id (atW τ x)) := by
  let b₀ := z₀.indices.left (.refl _) u₀
  let h := v₀.dest.view
  let y := v₀.hallOf.moving.read (.refl _) (h.maps (.refl _) b₀) (h.maps (.refl _) x₀)
  exact Reaches.next (v₀.hallOf.chosen (.refl _) v₀.held (z₀.indices.right (.refl _) u₀))
    (v₀.spot (.refl _) b₀) (v₀.spot (.refl _) x₀)
    (Linked.reaches (z₀.indices.ok (.refl _) u₀)) (y.mp (h.future (.refl _) b₀ x₀ l))

theorem localStop (j₀ : TermAt E k (component d id t).cases.ix)
    (u₀ : Here E (Terrain.build U f g) u)
    (d₀ : Has E (no (Terrain.build U f g) (right (liftCases (component d id t).cases σ).hits k)) u) :
    Halt E (Terrain.build U f g) u := by
  let y := z₀.indices.left (.refl _) u₀
  let w := z₀.indices.right (.refl _) u₀
  obtain ⟨J,J₀,b⟩ := v₀.focus (.refl _) v₀.held w (.refl _) j₀
  obtain ⟨t',k₀,p⟩ := v₀.dest.passage (.refl _) J₀
  let n₀ := v₀.ground.site
  apply (z₀.endAt.read (.refl _) u₀).mpr
  apply v₀.ground.dense (.refl _) k₀ y
  refine n₀.dismiss (v₀.ground.quoted.fits k₀) y ?_
  intro Y L m x a₀ x₀ l r₀
  let v := v₀.pull a₀
  let z := z₀.pull a₀
  let io := v.agreed z (u₀.pull a₀) x₀ l
  refine b a₀ (v₀.dest.view.maps a₀ x₀) (p a₀ x₀ r₀) io (n₀.bottom a₀ x₀) ?_ ?_
  · intro Z K n h q
    exact (v.pull h).rejected (z.pull h) (j₀.pull (a₀.comp h)) (u₀.pull (a₀.comp h))
      (d₀.pull (a₀.comp h)) (x₀.pull h) (l.pull h) q
  · intro Z K n h q
    exact v.dest.view.finish h (x₀.pull h) q

theorem bank : Bank E i (Terrain.build U f g) (liftCases (component d id t).cases σ) :=
  ⟨z₀.site,v₀.register z₀,fun h => (v₀.pull h).localStop (z₀.pull h)⟩

theorem sign : ∃ c', Ground E i ⟨Terrain.build U f g,c'⟩ ∧
    Projection E i (component d id t) ⟨Terrain.build U f g,c'⟩ σ := by
  obtain ⟨l,k,w,h⟩ := (v₀.bank z₀).signed
  have a₀ : Carry E (Terrain.build U f g) (component d id t).cases
      (liftCases (component d id t).cases σ) σ :=
    fun _ u => ⟨_,u,fun _ _ y => y⟩
  exact ⟨_,⟨k.order,z₀.marked,w⟩,
    ⟨(v₀.hallOf.view (.refl _) v₀.held).obeys.dst,k.order,z₀.second v₀.back,
      Carry.seq a₀ h (fun _ y => y)⟩⟩

end Visit
end Survey
end Place

end IIR.Mahlo

end

section
/-! 已登记的一次访问带回该轮真菜单，不把合并的菜单视为原答复。
    对照母场的两条路径保持逐点互达。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}
variable {c : Cases X} {e : Field X} {τ : Row X} {t U : Obj X}

open VTree Menu

def Cashed (E : Base X) (i : Nat) (a e : Field X) (H : Row X)
    (A : Obj X) (R : Review X) (q x : Obj X) :=
  ∃ k π u η p, Ground E i k ∧ OpenMap E i e.room k.room π ∧
    Here E k.room u ∧ EqAt E (atW π u) x e.room.pt ∧
    Projection E i a k η ∧ Parallel E a.room k.room η (raw π H) ∧
    Ready E i A p ∧ Includes E i A p q ∧ R E id k η p

theorem Projection.actualSync {b z : Field X} {φ φ' : Row X}
    (h : Projection E i a b φ) (k : Projection E i a b φ')
    (u : EqualMap E a.room b.room φ' φ) (v : Projection E i b z σ) :
    Parallel E a.room z.room (raw (eval (graph σ)) φ) (raw σ φ') := by
  let t := v.asLink.obeys
  let e₀ := eqPass v.src.site t.view.maps v.view.maps
    (expandGraph v.src.site v.dst.site v.view.maps)
  let f₀ := e₀.aim h.view t.view.maps v.view.maps
  let g₀ := eqPass h.src.site h.view.maps k.view.maps (EqualMap.rev u)
  have b₀ : Parallel E a.room z.room (raw σ φ) (raw σ φ') :=
    ⟨fun w l => g₀.forward w (v.view.maps w l),fun w l => g₀.backward w (v.view.maps w l)⟩
  exact f₀.follow b₀ h.src.site (h.compose t).view.maps
    (h.compose v).view.maps (k.compose v).view.maps

theorem Visit.spend {R : Review X} {p q w' : Obj X}
    (v₀ : Visit E i a W d o r s c e τ t)
    (w₀ : TermAt E w W)
    (j₀ : Act E i a (component d id w) (component d id t) A R
      (index o id w) (index o id t) u w' p)
    (l : Includes E i A p q)
    (x₀ : Here E e.room x)
    (seen : Seen E i a (component d id t) (address i W d o id (atW τ x)).site
      (index o id t) (address i W d o id (atW τ x)).map) :
    Cashed E i a e (raw τ (exit i W d o)) A R q x := by
  obtain ⟨z,z₁,k⟩ := Linked.over (v₀.spot (.refl _) x₀) seen
  obtain ⟨U,α,β,f₁,f₂,p₀⟩ := v₀.setup
  obtain ⟨v,v₁,k₀,_⟩ := p₀.indices.lift (.refl _) x₀ z₁ k
  obtain ⟨C,bank,proj⟩ := v₀.sign p₀
  let h := v₀.hallOf
  let x₁ := (h.view (.refl _) w₀).obeys.compose j₀.enlarge.back.down
  let x₂ := (h.view (.refl _) v₀.held).obeys
  let x₃ := x₁.compose proj.asLink.obeys
  let y := x₁.actualSync x₂ j₀.aligned proj
  have x₄ : MapTo E a.room (Terrain.build U f₁ f₂) (raw α (raw τ (exit i W d o))) :=
    fun e' b' => h.exitView.maps e' (v₀.dest.view.maps e' (p₀.indices.left e' b'))
  exact ⟨_,_,_,_,_,bank,p₀.openAt v₀.rows,v₁,k₀,x₃,
    y.follow (v₀.aligned p₀) h.home.site x₃.view.maps (x₂.compose proj).view.maps x₄,
    j₀.menu,l,j₀.answer (.refl _) bank proj.asLink⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 合并后可任指一个任务。实际后继中一旦到达所问任务，即获得
    该次应答和它的局部见证。这里只使用投影登记的覆盖。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}
variable {c : Cases X} {e : Field X} {τ : Row X} {t U : Obj X}

open VTree Menu
variable {R : Rate X} {y : Twin X} {q J : Obj X}
variable {D : Field Y} {θ : Row Y} {b₀ x₀ : Obj Y}

theorem Schedule.visit (p : Schedule E i a A I R W d o y q r s c J w)
    (h : Arrow L E m) (b : TermAt L b₀ (I ∘ m))
    (g : Ground L i D) (k : Projection L i ((endOf i W d r s c).to m) D θ)
    (v : Here L D.room x₀)
    (hit : challengeAt i a W d o y L m b₀ (atW θ x₀)) :
    Cashed L i (a.to m) D (raw θ (exit i W d o ∘ m))
      (A ∘ m) (task R m b₀) (q ∘ m) x₀ := by
  obtain ⟨t,t₀,e₀⟩ := hit
  obtain ⟨z,u₀,v₀,j,paid,ch⟩ := p.work.nextStep h t₀ b
  let u := Visit.mk (p.hallOf.pull h) z g k (fun v' => p.recover (h.comp v'))
  exact u.spend t₀ paid ch v e₀

def Split (E : Base X) (i : Nat) (a e : Field X) (H : Row X)
    (A : Obj X) (R : Review X) (q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
     Arrow L E m → Here L (e.room.to m) x →
     (∀ {Z : Type} {K : Base Z} {n : Z → Y} {z : Obj Z},
       Arrow K L n → Here K (e.room.to (m ∘ n)) z →
       Way K (e.room.to (m ∘ n)) (x ∘ n) z →
       Cashed K i (a.to (m ∘ n)) (e.to (m ∘ n)) (H ∘ m ∘ n)
         (A ∘ m ∘ n) (after R (m ∘ n)) (q ∘ m ∘ n) z →
       Halt K (e.room.to (m ∘ n)) z) → Halt L (e.room.to m) x

theorem Schedule.split (p : Schedule E i a A I R W d o y q r s c J w)
    (h : Arrow L E m) (b : TermAt L b₀ (I ∘ m))
    (g : Ground L i D) (k : Projection L i ((endOf i W d r s c).to m) D θ) :
    Split L i (a.to m) D (raw θ (exit i W d o ∘ m))
      (A ∘ m) (task R m b₀) (q ∘ m) := by
  obtain ⟨u,l,u₀⟩ := p.recur h b
  obtain ⟨j,v,j₀⟩ := k.passage (.refl _) l
  intro Z K n x e₀ t₀ z
  let g₀ := g.pull e₀
  let j₁ := v.pull e₀
  refine g.dense e₀ j₁ t₀ (g₀.site.dismiss (g₀.quoted.fits j₁) t₀ ?_)
  intro T F o' y₀ r₀ y₁ y₂ hit
  let m₀ := e₀.comp r₀
  let m₁ := h.comp m₀
  let y₃ := k.view.maps m₀ y₁
  let t := (p.asks.read m₁ (b.pull m₀) y₃).mp (u₀ m₀ y₃ (j₀ m₀ y₁ hit))
  exact z r₀ y₁ y₂ (p.visit m₁ (b.pull m₀) (g.pull m₀) (k.pull m₀) y₁ t)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 一组应答的最终检查只要能从逐位置的局部答复恢复，即可共同缴付。
    小菜单随实际调度构造，对收据方法和最终投影都不作唯一性要求。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

open VTree Menu
variable {R : Rate X} {e : Field X} {q t : Obj X}

def Refund (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {η : Row Y} {u : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (a.to m) b η →
    Ready L i (A ∘ m) u → Split L i (a.to m) b η (A ∘ m) (after R m) u → R L m b η u

def Reusable (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
      Refund L i (a.to m) (A ∘ m) (task R m j)

def Wages (E : Base X) (i : Nat) (e : Field X) (I : Obj X) (R : Rate X)
    (π : Row X) (q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
      bought i (e.to m) (task R m j) (π ∘ m) (q ∘ m) L id

theorem Schedule.wages {c : Cases X} {J : Obj X} {y : Twin X}
    (p : Schedule E i a A I R W d o y q r s c J w) (v : Reusable E i a A I R) :
    Wages E i (endOf i W d r s c) I R (exit i W d o) q := by
  intro Y L m j h j₀ Z K n k u z g l
  let e₀ := h.comp z
  exact v h j₀ z g ((p.start.down.pull e₀).compose l.obeys)
    (p.work.whole.pull e₀)
    (p.split e₀ (j₀.pull z) g l.obeys)

theorem batch (b : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (u : Team E i a A I R) (v : Reusable E i a A I R) :
    ∃ e π σ q, Ground E i e ∧ Enlarges E i a e π σ ∧
      Ready E i A q ∧ Wages E i e I R π q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := schedule b h k u
  exact ⟨_,_,_,_,p.complete,p.start,p.work.whole,p.wages v⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 多路拒绝的重读只需映回真实子菜单。母场条件仅要求前进保持；
    完成一整族共同请求时，任意新否定先经实际开放切片再承接。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

open VTree Menu
variable {B₀ : Refusals X} {e : Field X} {q : Obj X}

def transfer (B : Refusals X) (m : Y → X) : Refusals Y :=
  fun n => B (m ∘ n)

structure Recoverable (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (B : Refusals X) :
    Prop extends Handles E i a A B where
  moves : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {θ : Row Y} {q : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (a.to m) b θ →
    Ready L i (A ∘ m) q → Travels L b.room (B m b θ q)
  slice : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b k : Field Y} {θ π η : Row Y}
    {q p u : Obj Y}, Arrow L E m → Ground L i b → Projection L i (a.to m) b θ →
    Ready L i (A ∘ m) q → Ground L i k → OpenMap L i b.room k.room π →
    Projection L i (a.to m) k η → Parallel L (a.room.to m) k.room η (raw π θ) →
    Ready L i (A ∘ m) p → Includes L i (A ∘ m) p q → Here L k.room u →
    Has L (B m b θ q) (atW π u) → Has L (B m k η p) u

theorem Recoverable.pull (h : Recoverable E i a A B₀) (e₀ : Arrow L E m) :
    Recoverable L i (a.to m) (A ∘ m) (transfer B₀ m) :=
  ⟨⟨fun k => h.available (e₀.comp k),fun {_ _ n d₀ π₀ x₀} t => h.compatible (m:=m ∘ n) (d:=d₀) (π:=π₀) (x:=x₀) t⟩,
   fun k => h.moves (e₀.comp k),fun k => h.slice (e₀.comp k)⟩

theorem Recoverable.settle (o₁ : Recoverable E i a A B₀)
    (h₁ : Fits E a.room i H) (h₂ : Travels E a.room H)
    (b : Ground E i e) (k : Projection E i a e σ) (q₀ : Ready E i A q)
    (x₀ : Here E e.room x) (hx : Has E H (atW σ x)) (bx : Has E (B₀ id e σ q) x)
    (c : Cashed E i a e σ A (resolve H B₀) q x) : Halt E e.room x := by
  obtain ⟨z,π,α,η,p,zz,r,u₀,eq,j,η₀,p₀,ins,answer⟩ := c
  let s := b.site
  have tp : Fits E e.room i (raw σ H) := fun _ _ _ _ d₀ t => h₁ d₀ (k.view.maps d₀ t)
  let y₀ := r.maps (.refl _) u₀
  let y₁ := k.view.maps (.refl _) y₀
  let y₂ := j.view.maps (.refl _) u₀
  let hxy := s.sameAt tp x₀ y₀ eq.rev
  let hy : Has E H (atW σ (atW π α)) := hx.byEq hxy
  let hu := h₂ (.refl _) y₁ y₂ (η₀.backward (.refl _) u₀) hy
  let ty := o₁.available (.refl _) b k q₀
  let by' := bx.byEq (s.sameAt ty x₀ y₀ eq.rev)
  let bu := o₁.slice (.refl _) b k q₀ zz r j η₀ p₀ ins u₀ by'
  let u₁ := answer (.refl _) u₀ hu bu
  exact (r.reflect (.refl _) u₀ u₁).byEq (s.sameAt s.stops y₀ x₀ eq)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 对实际开放映射可重读的否定，凡有逐次许可的小族均有公共答复。
    检验过程不预设选择原理或对任一证明存在性的判定。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Term)} {o : Obj (X × Term)}

open VTree Menu
variable {B₀ : Refusals X} {e : Field X} {q : Obj X}

theorem Recoverable.refund (b : Recoverable E i a A B₀) (u : Fits E a.room i H)
    (v : Travels E a.room H) : Refund E i a A (resolve H B₀) := by
  intro Y L m e θ q j e₀ t q₀ p
  intro Z K n x k x₀ h z
  let g := b.moves j e₀ t q₀
  refine p k x₀ ?_
  intro T F o' y l y₀ w c
  let m₂ := k.comp l
  let m₃ := j.comp m₂
  let nx := t.view.maps m₂ (x₀.pull l)
  let ny := t.view.maps m₂ y₀
  let r₀ := t.view.future m₂ (x₀.pull l) y₀ w
  let a₀ := v m₃ nx ny r₀ (h.pull l)
  let bv := g m₂ (x₀.pull l) y₀ w (z.pull l)
  have by₀ : Has F (B₀ (m ∘ (n ∘ o')) (e.to (n ∘ o')) (θ ∘ n ∘ o')
      (q ∘ n ∘ o')) y := by
    rw [b.compatible (m:=m) (d:=e) (π:=θ) (x:=q) (n ∘ o')]
    exact bv
  exact (b.pull m₃).settle (u.pull m₃) (v.pull m₃)
    (e₀.pull m₂) (t.pull m₂) (q₀.pull m₂) y₀ a₀ by₀ c

abbrev Lists (X : Type) :=
  ∀ {Y : Type}, (Y → X) → Obj Y → Field Y → Row Y → Obj Y → Row Y

def report (B : Lists X) (m : Y → X) (j : Obj Y) : Refusals Y :=
  fun n => B (m ∘ n) (j ∘ n)

def posting (h : Grid X) (B : Lists X) : Rate X :=
  fun L m j => resolve (right (h ∘ m) j) (report B m j) L id

structure Payable (E : Base X) (i : Nat) (a : Field X) (A I : Obj X)
    (h : Grid X) (B : Lists X) : Prop where
  condition : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) → Fits L (a.room.to m) i (right (h ∘ m) j) ∧
      Travels L (a.room.to m) (right (h ∘ m) j) ∧
      Recoverable L i (a.to m) (A ∘ m) (report B m j)

theorem Payable.reusable {B : Lists X} (p : Payable E i a A I G B) :
    Reusable E i a A I (posting G B) := by
  intro Y L m j r₀ j₀
  obtain ⟨u,v,s₀⟩ := p.condition r₀ j₀
  exact s₀.refund u v

end Survey
end Place

end IIR.Mahlo

end

section
/-! 同层命题码的一行。原子的解释由投影给出，子式使用目标位置的真值。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

/-- 一行询问在原子和子式同时成立时失败。 -/
def refuse (i : Nat) (M : Room X) (D : Grid X) (f g : Obj X) : Grid X :=
  fun q u => no M (both i (Place.right (hi D f) (hold u))
    (Place.right (hi (words M) g) (hold u))) q

def verdict (i : Nat) (M : Room X) (D : Grid X) (I f g : Obj X) : Place.Row X :=
  gather I (refuse i M D f g)

def sentence (i : Nat) (M : Room X) (D : Grid X) (I f g : Obj X) : Obj X :=
  abs (Registry.column (verdict i M D I f g))

variable (s : Sense E i i F M D) (k : Form E I i) (p : TermAt E f (line I F))
    (u : TermAt E g (line I (family i M.pt)))
include s k p u

theorem cells : Batch E M i i I (refuse i M D f g) := by
  refine ⟨k,?_⟩
  intro Y L m a r a₀
  let q := s.site.pull r
  let b := q.meetAt ((s.guards k p).item r a₀)
    (((localWords s.site).guards k u).item r a₀)
  exact (q.negative b.typed b.move).levelAt (Nat.max_self _)

theorem result : Fixed E M i (verdict i M D I f g) :=
  ((cells s k p u).valid s.site).levelAt (Nat.max_self _)

theorem sentenceAt : TermAt E (sentence i M D I f g) (family i M.pt) :=
  chooseType s.site.points (Registry.inside s.site (result s k p u).typed)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 以原演算中的名字递归编译命题。任意同层位置投影都能在目标上重新解释。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def rule (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grove.Handler X :=
  fun q a _ t => sentence i M D (classOf i F (hold a)) (guardAt i F (hold a))
    (restrict i (i+1) (classOf i F (hold a)) (hold t)) q

def interpret (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Obj X :=
  Grove.iterate (i+1) (i+1) (label i F) (span i F) (family i M.pt) (rule i F M D)

def values (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) : Grid X :=
  hi (words M) (interpret i F M D)

theorem coincident {N : Room Y} {D' : Grid Y} {I' f' g' : Obj Y}
    (i : Nat) (M : Room X) (D : Grid X) (q : X) (v : Y)
    (h₀ : M.pt q = N.pt v) (hᵣ : M.rel q = N.rel v) (hₛ : M.stop q = N.stop v)
    (h : D q = D' v) (h₁ : I q = I' v) (h₂ : f q = f' v) (h₃ : g q = g' v) :
    sentence i M D I f g q = sentence i N D' I' f' g' v := by
  simp only [sentence,Registry.column,abs,verdict,gather,refuse,Place.no,both,Place.right,hi,
    words,closedAt,h₀,hᵣ,hₛ,h,h₁,h₂,h₃]

theorem ruleAt (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (a b t : Obj X) :
    Grove.applied (rule i F M D) a b t =
      sentence i M D (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) t) := by
  funext q
  unfold Grove.applied rule
  exact coincident i M D q q rfl rfl rfl rfl rfl rfl rfl

variable (s : Sense E i i F M D)
include s

theorem branches (a₀ : TermAt E a (label i F))
    (t₀ : TermAt E t (line (act (span i F) a) (family i M.pt))) :
    TermAt E (restrict i (i+1) (classOf i F a) t) (line (classOf i F a) (family i M.pt)) := by
  let h := s.syntaxTy
  let k := famTy s.site.points
  exact restrictAt (arity h a₀) k (t₀.conv
    (funEq ((spine h).field a₀) (spanBeta h a₀) k.same))

theorem step : Grove.Step E (i+1) (label i F) (span i F) (family i M.pt)
    (rule i F M D) := by
  intro Y L m a b t r a₀ _ t₀
  let v := s.pull r
  let P := v.syntaxTy
  have h : Grove.applied (rule i F M D ∘ m) a b t =
      sentence i (M.to m) (D ∘ m) (classOf i (F ∘ m) a) (guardAt i (F ∘ m) a)
        (restrict i (i+1) (classOf i (F ∘ m) a) t) := by
    funext q
    unfold Grove.applied rule
    simp only [Function.comp_apply]
    exact coincident i M D (m q) q rfl rfl rfl rfl rfl rfl rfl
  rw [h]
  exact sentenceAt v (arity P a₀) (gateAt P a₀) (branches v a₀ t₀)

theorem interpretAt : TermAt E (interpret i F M D) (line (Name i F) (family i M.pt)) :=
  (spine s.syntaxTy).iterates (famTy s.site.points) (step s)

theorem decode : Sense E i i (Name i F) M (values i F M D) := by
  refine ⟨s.namesTy,s.site,Nat.le_refl _,?_⟩
  intro Y L m x r x₀
  exact (localWords s.site).light r
    (use (s.namesTy.wk r) (famTy (s.site.points.wk r)) ((interpretAt s).pull r) x₀)

omit s in
theorem along (u : View E i i M N π) :
    Sense E i i (family i M.pt) N (forwards N π (words M)) :=
  ⟨famTy u.source.points,u.target,Nat.le_refl _,
    fun r f => (forwardsAt (localWords u.source) u (Nat.le_refl i)).item r f⟩

omit s in
theorem read (u : View E i i M N π) :
    Sense E i i (localNames i M) N
      (values i (family i M.pt) N (forwards N π (words M))) := decode (along u)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 命题码与各孩子的判断计算，使用原来的 W 消去及单位参数的回收。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def nested (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  restrict i (i+1) (Ix i F x) (Grove.moves (interpret i F M D) (tail i F x))

def clause (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  verdict i M D (Ix i F x) (gate i F x) (nested i F M D x)

variable (s : Sense E i i F M D)
include s

theorem foldBeta (a₀ : TermAt E a (label i F))
    (b₀ : TermAt E b (Grove.branch (i+1) (label i F) (span i F) a)) :
    EqAt E (act (interpret i F M D) (raw i F a b))
      (sentence i M D (classOf i F a) (guardAt i F a)
        (restrict i (i+1) (classOf i F a) (Grove.moves (interpret i F M D) b)))
      (family i M.pt) := by
  rw [← ruleAt i F M D a b (Grove.moves (interpret i F M D) b)]
  exact (spine s.syntaxTy).iteratesBeta (famTy s.site.points) (step s) a₀ b₀

theorem nestedAt (x₀ : TermAt E x (Name i F)) :
    TermAt E (nested i F M D x) (line (Ix i F x) (family i M.pt)) :=
  let k := spine s.syntaxTy
  let r := k.heading x₀
  branches s r (compose (k.field r) s.namesTy (famTy s.site.points) (interpretAt s)
    (k.familyBelow x₀))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 任意有型命题码均可展开一层。回到原码所用的是对象恒等消去。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def formula (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  Place.right (values i F M D) x

def content (o : Obj X) : Place.Row X := fun q v => o q ⬝ v

theorem typed (s : Site E i M) (p : TermAt E f (family i M.pt)) :
    Fits E M i (content f) := by
  intro Y L m u r h
  exact mapType (s.points.wk r) (p.pull r) h

theorem equalWords (s : Site E i M) (p : TermAt E f (family i M.pt)) (h : EqAt E f g (family i M.pt)) (w₀ : Here E M w) :
    Has E (Place.right (words M) f) w ↔ Has E (Place.right (words M) g) w := by
  refine s.edit (typed s p) (typed s (h.right (famTy s.points) p)) w₀ ?_
  intro Y L m u r h₀
  exact arrowEq (s.points.wk r) (univ L i) (h.pull r) h₀ h₀.same

theorem readingAt (s : Site E i M) (k : Fixed E M i P)
    (p : TermAt E f (family i M.pt)) (e : EqAt E f (abs (Registry.column P)) (family i M.pt))
    (w₀ : Here E M w) : Has E (Place.right (words M) f) w ↔ Has E P w := by
  refine Iff.trans ?_ (k.reflectAt s w₀)
  refine s.edit (typed s p) k.typed w₀ ?_
  intro Y L m v r v₀
  let v₁ := s.pull r
  exact (arrowEq v₁.points (univ L i) (e.pull r) v₀ v₀.same).thenEq
    (letType v₁.points (Registry.inside v₁ (k.typed.pull r)) v₀)

variable (s : Sense E i i F M D)
include s

theorem fixed (x₀ : TermAt E x (Name i F)) :
    Fixed E M i (formula i F M D x) :=
  (decode s).light (Arrow.refl _) x₀

theorem linked (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E M w) (e₀ : Able E (Grove.equate (i+1) (Name i F) x z)) :
    Has E (formula i F M D x) w ↔ Has E (formula i F M D z) w :=
  Grove.bothPaths s.namesTy
    ((fixed (s.pull s.namesTy.drop) s.namesTy.var).typed.use (w₀.pull s.namesTy.drop))
    x₀ z₀ e₀

theorem expand (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D x) w ↔ Has E (clause i F M D x) w := by
  let p := spine s.syntaxTy
  let z₀ := p.reconstruction x₀
  let k := result s (size s.syntaxTy x₀) (gates s.syntaxTy x₀) (nestedAt s x₀)
  refine (linked s z₀ x₀ w₀ (p.restore x₀)).symm.trans ?_
  let q := use s.namesTy (famTy s.site.points) (interpretAt s) z₀
  exact readingAt s.site k q (foldBeta s (p.heading x₀) (p.familyBelow x₀)) w₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 一层的消去和引入都对未来时刻与实际分枝量化。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {G H G' H' : Grid X}
def Reject (E : Base X) (M : Room X) (I : Obj X) (G H : Grid X) (w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    TermAt L a (I ∘ m) → Has L (Place.right (G ∘ m) a) v →
    Has L (Place.right (H ∘ m) a) v → Halt L (M.to m) v

def lineOf (i : Nat) (M : Room X) (G H : Grid X) : Grid X :=
  fun q u => Place.no M (both i (Place.right G (hold u)) (Place.right H (hold u))) q

theorem blanks (s : Site E i M) (p : Batch E M i i I G) (t : Batch E M i i I H) :
    Batch E M i i I (lineOf i M G H) := by
  refine ⟨p.size,?_⟩
  intro Y L m a r a₀
  let u := s.pull r
  let b := u.meetAt (p.item r a₀) (t.item r a₀)
  exact (u.negative b.typed b.move).levelAt (Nat.max_self _)

theorem criterion (s : Site E i M) (p : Batch E M i i I G)
    (t : Batch E M i i I H) (w₀ : Here E M w) :
    Has E (gather I (lineOf i M G H)) w ↔ Reject E M I G H w := by
  let b := blanks s p t
  constructor
  · intro z Y L m v a r v₀ j a₀ y u
    let p₀ := p.item r a₀
    let q₀ := t.item r a₀
    let g := (s.pull r).meetAt p₀ q₀
    let k := (b.pull r).apply (w₀.pull r) (z.pull r) a₀
    exact (s.pull r).refute g.typed (w₀.pull r) k v₀ j ((paired p₀ q₀ v₀).mpr ⟨y,u⟩)
  · intro h
    refine b.bring w₀ ?_
    intro Y L m a r a₀
    let p₀ := p.item r a₀
    let q₀ := t.item r a₀
    let g := (s.pull r).meetAt p₀ q₀
    refine (s.pull r).dismiss g.typed (w₀.pull r) ?_
    intro Z K n v u v₀ j z
    have y := (paired (p₀.pull u) (q₀.pull u) v₀).mp z
    exact h (r.comp u) v₀ j (a₀.pull u) y.1 y.2

end Mahlo.VTree.Guard

end IIR

end

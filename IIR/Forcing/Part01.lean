import IIR.Universes.Part14

set_option autoImplicit false

section
/-! 保留当前约束、改用任意后继旧位置的往返。只沿真实判断计算律移项。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem toSeat (u₀ : Desk E i M A u) (w₀ : Here E M w) (g₀ : Stamp E i M A Γ)
    (e : Way E M (old i M A u) w) (d : Entails E M A Γ (notes i M A u)) :
    Way E (room i M A) u (seat i M A w Γ) := by
  let v₀ := s.atSeat w₀ g₀
  let h := s.site.sameAt (s.site.paths (s.first u₀)) (s.first v₀) w₀ (s.former w₀ g₀)
  exact (s.road u₀ v₀).mpr ⟨e.byEq h.rev,
    (s.agrees (s.stamp v₀) g₀ (s.latter w₀ g₀)).chain d⟩

theorem receipt (w₀ : Here E M w) (g₀ : Stamp E i M A Γ)
    (b : Halt E (room i M A) (seat i M A w Γ)) :
    ∃ p, Ready E i A p ∧ Has E (bill i M A Γ p) w := by
  let u := s.atSeat w₀ g₀
  obtain ⟨p,p₀,d⟩ := (s.stop u).mp b
  let c := s.agrees g₀ (s.stamp u) (s.latter w₀ g₀).rev
  let z := s.exchange g₀ (s.stamp u) (s.first u) p₀ c d
  exact ⟨p,p₀,z.byEq (s.site.sameAt (s.amount g₀ p₀).typed
    (s.first u) w₀ (s.former w₀ g₀))⟩

theorem atFuture (p : Fits E M l R₀) (u₀ : Desk E i M A u)
    (k₀ : Has E (Place.no (room i M A) (Place.raw (prior i M A) R₀)) u)
    (w₀ : Here E M w) (e : Way E M (old i M A u) w) (c : Has E R₀ w) :
    ∃ t, Ready E i A t ∧ Has E (bill i M A (notes i M A u) t) w := by
  let d := s.stamp u₀
  let v₀ := s.atSeat w₀ d
  let z := s.toSeat u₀ w₀ d e Entails.stay
  let b := c.byEq (s.site.sameAt p (s.first v₀) w₀ (s.former w₀ d)).rev
  exact s.receipt w₀ d (s.enlarged.refute (s.view.form p) u₀ k₀ v₀ z b)
end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 拒绝一个旧小断言时，每次取得的名单可以依赖未来点、到达证和该点的实际答复。
    将三次依赖和并成单一名单，以后可在任意实参上取回拒绝。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

def Obstructs (E : Base X) (i : Nat) (M : Room X) (A Γ w p : Obj X)
    (R : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v : Obj Y⦄,
  Arrow L E m → Here L (M.to m) v → Way L (M.to m) (w ∘ m) v →
    Has L (R ∘ m) v → Has L (ask i M A Γ p ∘ m) v → Halt L (M.to m) v

theorem uniform (p : Fits E M i R₀) (u₀ : Desk E i M A u)
    (k₀ : Has E (Place.no (room i M A) (Place.raw (prior i M A) R₀)) u) :
    ∃ q, Ready E i A q ∧ Obstructs E i M A (notes i M A u) (old i M A u) q R₀ := by
  let j := s.site.points
  let j₁ := s.site.passage j.drop ((s.first u₀).pull j.drop) j.var
  let e := j.drop.comp j₁.drop
  let w₀ := j.var.pull j₁.drop
  let j₂ := p e w₀
  let r := e.comp j₂.drop
  let t := s.pull r
  obtain ⟨q,q₀,b⟩ := t.atFuture (p.pull r) (u₀.pull r) (k₀.pull r) (w₀.pull j₂.drop)
    ⟨_,j₁.var.pull j₂.drop⟩ ⟨_,j₂.var⟩
  let q₁ := merged (s.objects.wk e) j₂ q₀
  let q₂ := merged (s.objects.wk j.drop) j₁ q₁
  let q₃ := merged s.objects j q₂
  refine ⟨_,q₃,?_⟩
  rintro Y L m v a v₀ ⟨x,x₀⟩ ⟨y,y₀⟩ d
  let a₁ := along a j v₀
  let a₂ := along a₁ j₁ x₀
  let a₃ := along a₂ j₂ y₀
  let e₁ := partOf (s.objects.wk e) j₂ q₀ a₂ y₀
  let e₂ := partOf (s.objects.wk j.drop) j₁ q₁ a₁ x₀
  let e₃ := partOf s.objects j q₂ a v₀
  let reject := (e₁.chain (e₂.chain e₃)).restrict
    ((s.page (s.stamp u₀)).pull a) (q₀.pull a₃) (q₃.pull a) v₀ d
  exact (s.site.pull a).against ((t.question (s.stamp u₀ |>.pull r) q₀).typed.pull a₃)
    v₀ (b.pull a₃) reject

theorem block (p : Fits E M i R₀) (u₀ : Desk E i M A u)
    (g₀ : Stamp E i M A Γ) (q₀ : Ready E i A q)
    (e : Obstructs E i M A Γ (old i M A u) q R₀)
    (v₀ : Here E M v) (m : Way E M (old i M A u) v) (d : Has E (ask i M A Γ q) v) :
    Has E (Place.no M R₀) v := by
  refine s.site.dismiss p v₀ ?_
  intro Y L n x r x₀ b h
  exact e r x₀ (s.site.chain r ((s.first u₀).pull r) (v₀.pull r) x₀ (m.pull r) b)
    h ((s.question g₀ q₀).move r (v₀.pull r) x₀ b (d.pull r))

end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 已得到的两张名单无须检验重合，直接用带单位分量的布尔合并。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

theorem Includes.same (h : Form E A (i+1)) (p₀ : Ready E i A p) (q₀ : Ready E i A q)
    (d₀ : EqAt E p q (label i A)) : Includes E i A p q := by
  intro Y L m a r a₀
  let t := (tags (h.wk r)).total
  let x := arity (h.wk (r.comp t.drop)) t.var
  let d := (Grove.reflChange (Arrow.refl L)).more t (p₀.pull r) (q₀.pull r) (d₀.pull r)
  let b₀ := a₀.conv (d.atType x)
  let e := d.more x a₀ b₀ a₀.same
  let z := r.comp (t.drop.comp x.drop)
  exact ⟨_,b₀,e.onValue (h.wk z) (itemAt (h.wk z) (t.var.pull x.drop) x.var)⟩

def pick (l : Nat) (A x y b : Obj X) : Obj X :=
  fun r => choose l (lam fun _ => A r) (x r) (y r) (b r)

theorem pickAt (h : Form E A l) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (b₀ : TermAt E b (hold Write.bool)) : TermAt E (pick l A x y b) A :=
  (byBit (constant (bit E) h) (x₀.conv (constBeta (bit E) (trueBit E) h).rev)
    (y₀.conv (constBeta (bit E) (falseBit E) h).rev) b₀).conv (constBeta (bit E) b₀ h)

theorem pickBeta (h : Form E A l) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (r : Bool) :
    EqAt E (pick l A x y (forget 0 i (hold Write.bool) (up 0 i (hold Write.bool) (Place.side r))))
      (if r then x else y) A := by
  let t := bit E
  let a := Place.sideAt E r
  let e := Registry.plus (j := i) t a
  let b := project t (one E i) e
  let f := pickAt (h.wk t.drop) (x₀.pull t.drop) (y₀.pull t.drop) t.var
  let v := sameBody t (h.wk t.drop) f b a (retract t a)
  let z := constant t h
  let l₀ := x₀.conv (constBeta t (trueBit E) h).rev
  let r₀ := y₀.conv (constBeta t (falseBit E) h).rev
  refine v.thenEq ?_
  cases r
  · exact ((((bitLaw E l false).arg z).arg l₀).arg r₀).eq.conv (constBeta t (falseBit E) h)
  · exact ((((bitLaw E l true).arg z).arg l₀).arg r₀).eq.conv (constBeta t (trueBit E) h)

theorem together (h : Form E A (i+1)) (p₀ : Ready E i A p) (q₀ : Ready E i A q) :
    ∃ c, Ready E i A c ∧ Includes E i A p c ∧ Includes E i A q c := by
  let u := (timesForm (bit E) (one E i)).level (Nat.zero_max i)
  let l := (tags h).total
  let t := pickAt (l.wk u.drop) (p₀.pull u.drop) (q₀.pull u.drop)
    (project (bit u.bind) (one u.bind i) u.var)
  let v := merged h u t
  refine ⟨_,v,?_,?_⟩
  · let b := Registry.plus (j := i) (bit E) (trueBit E)
    let d := partOf h u t (Arrow.refl E) b
    exact (Includes.same h p₀ (t.pull (b.insert u)) (pickBeta l p₀ q₀ true).rev).chain d
  · let b := Registry.plus (j := i) (bit E) (falseBit E)
    let d := partOf h u t (Arrow.refl E) b
    exact (Includes.same h q₀ (t.pull (b.insert u)) (pickBeta l p₀ q₀ false).rev).chain d
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 任意旧小覆盖在新位置仍覆盖。另有逐张名单的提升，
    只要这张名单的旧约束足以推出 P 就能给出 P 的投影真值。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem coverAt (p : Fits E M i R₀) (t : Cover E M R₀) (u₀ : Desk E i M A u)
    (k : Has E (Place.no (room i M A) (Place.raw (prior i M A) R₀)) u) :
    Halt E (room i M A) u := by
  obtain ⟨q,q₀,b⟩ := s.uniform p u₀ k
  let g := s.stamp u₀
  refine (s.stop u₀).mpr ⟨q,q₀,s.site.dismiss (s.question g q₀).typed (s.first u₀) ?_⟩
  intro Y L m v r v₀ d h
  let c := s.pull r
  exact c.site.against (c.site.fitsNo (p.pull r)) v₀ (t r v₀)
    (c.block (p.pull r) (u₀.pull r) (g.pull r) (q₀.pull r)
      (fun ⦃_ _ _ _⦄ j => b (r.comp j)) v₀ d h)

theorem preserves (p : Fits E M i R₀) (t : Cover E M R₀) :
    Cover E (room i M A) (Place.raw (prior i M A) R₀) := by
  intro Y L m u r u₀
  let v := s.pull r
  refine v.enlarged.dismiss (v.enlarged.fitsNo (v.view.form (p.pull r))) u₀ ?_
  intro Z K n x g x₀ _ k
  exact (v.pull g).coverAt (p.pull (r.comp g)) (fun ⦃_ _ _ _⦄ j => t ((r.comp g).comp j)) x₀ k

theorem reserved : Reserved E i (i+1) M (room i M A) (prior i M A) := by
  refine ⟨s.view,Nat.le_succ i,?_⟩
  intro Y L m k r k₀
  let z := s.pull r
  exact z.preserves (Registry.typed z.site k₀) (Registry.usable z.site k₀)

end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 按每个候选的真实检验加强约束，同时保留原约束。
    编码层只需出现旧位置上的小真值，无需判定检验。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

namespace Shelf
variable (s : Shelf E i M A)
include s

theorem encode (p : Batch E M (i+1) i A G) :
    Stamp E i M A (quoted G) := Registry.byIndex s.site p

theorem encodeAt (p : Batch E M (i+1) i A G) (a₀ : TermAt E a A)
    (w₀ : Here E M w) :
    Has E (Place.right (entries M (quoted G)) a) w ↔ Has E (Place.right G a) w := by
  constructor
  · intro k
    let c := s.current (s.encode p) a₀
    refine s.site.obtainAt (p.part a₀) w₀ c k ?_
    intro Y L m v r v₀ _ h
    exact h.byEq (Registry.byIndexBeta (s.site.pull r) (p.pull r) (a₀.pull r) v₀)
  · intro k
    let t := (s.page (s.encode p)).part a₀
    refine t.extract w₀ (s.site.dismiss (s.site.fitsNo t.typed) w₀ ?_)
    intro Y L m v r v₀ d n
    let u := s.pull r
    let a' := a₀.pull r
    let p' := p.pull r
    let h := (p.part a₀).move r (w₀.pull r) v₀ d (k.pull r)
    let c := u.current (u.encode p') a'
    refine u.site.against (t.typed.pull r) v₀ n (u.site.dismiss (u.site.fitsNo c) v₀ ?_)
    intro Z K l z e z₀ f q
    let b := (p'.part a').move e (v₀.pull e) z₀ f (h.pull e)
    exact (u.site.pull e).against (c.pull e) z₀ q
      (b.byEq (Registry.byIndexBeta (u.site.pull e) (p'.pull e) (a'.pull e) z₀).rev)

end Shelf
end Menu
end VTree

end IIR.Mahlo

end

section
/-! 同时正式拒绝每个候选。若以后任意一个候选成功，
    单项名单就足以令新位置终止。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

namespace Menu
variable {p q c J H : Obj X}

open Place.Registry (info entries)
variable {G H₀ : Grid X} {R₀ : Row X} {Γ Δ Θ : Obj X}

def unary (i : Nat) (A a : Obj X) :=
  tag i A (hold (unit i)) (simple a)

theorem singleAt (h : Form E A (i+1)) (a₀ : TermAt E a A) :
    Ready E i A (unary i A a) :=
  tagAt h (one E i) (funLam (one E i) h (a₀.pull (one E i).drop))

theorem singleHit (h : Form E A (i+1)) (a₀ : TermAt E a A) :
    TermAt E (hold (star i)) (classOf i A (unary i A a)) ∧
    EqAt E (item i A (unary i A a) (hold (star i))) a A := by
  let z := one E i
  let f := funLam z h (a₀.pull z.drop)
  let k := Script.sole E i
  exact ⟨k.conv (tagBeta h z f).rev,
    (tagged h z f k).thenEq (Script.beta z (h.wk z.drop) (a₀.pull z.drop) k)⟩

end Menu
end VTree

end IIR.Mahlo

end

section
/-! 对任意稳定并尊重名字等同的二元检验，实作小域收集的前后件。
    揭示存在时可取任意额外稳定目标，免于预选一项见证。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

def holds (C : Matrix X) (x y : Obj X) := Place.right (slice C x) y

structure Regular (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (C : Matrix X) : Prop where
  interpret : Sense E i j F M D
  fixed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Fixed L (M.to m) j (holds (C ∘ m) x y)
  respect : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y u v w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    TermAt L u (Name i (F ∘ m)) → TermAt L v (Name i (F ∘ m)) → Here L (M.to m) w →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) x u) w →
    Has L (similar i j (F ∘ m) (M.to m) (D ∘ m) y v) w →
    Has L (holds (C ∘ m) x y) w → Has L (holds (C ∘ m) u v) w

def belongs (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (a : Obj X) : Grid X :=
  fun r y => member i j F M D (hold y) a r

def accepted (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (C : Matrix X) (x b : Obj X) :=
  guardPair j (belongs i j F M D b) (slice C x)
def solves (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (C : Matrix X) (x b : Obj X) :=
  someAt M (Name i F) (accepted i j F M D C x b)

def AllSolved (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (C : Matrix X) (a b w : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v x : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L x (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (M.to m) (D ∘ m) x (a ∘ m)) v →
    Has L (solves i j (F ∘ m) (M.to m) (D ∘ m) (C ∘ m) x (b ∘ m)) v

namespace Regular
variable (p : Regular E i j F M D₀ C)
include p

theorem pull (r : Arrow L E m) : Regular L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) :=
  ⟨p.interpret.pull r,fun v => p.fixed (r.comp v),fun v => p.respect (r.comp v)⟩

theorem atPoint (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F)) :
    Fixed E M j (holds C x y) := p.fixed (Arrow.refl E) x₀ y₀

theorem choices (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) :
    Batch E M (i+1) j (Name i F) (accepted i j F M D₀ C x b) := by
  refine ⟨p.interpret.namesTy,?_⟩
  intro Y L m y r y₀
  let s := p.interpret.pull r
  exact s.site.meetAt (s.memberAt y₀ (b₀.pull r)) (p.fixed r (x₀.pull r) y₀)

theorem answered (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) :
    Fixed E M (max j (max (i+1) j)) (solves i j F M D₀ C x b) :=
  (p.choices x₀ b₀).anyRow p.interpret.site

theorem place (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w)
    (y₀ : TermAt E y (Name i F)) (e : Has E (member i j F M D₀ y b) w)
    (f : Has E (holds C x y) w) : Has E (solves i j F M D₀ C x b) w :=
  (p.choices x₀ b₀).witness p.interpret.site w₀ y₀
    ((paired (p.interpret.memberAt y₀ b₀) (p.atPoint x₀ y₀) w₀).mpr ⟨e,f⟩)

theorem useChoice (x₀ : TermAt E x (Name i F)) (b₀ : TermAt E b (Name i F)) (w₀ : Here E M w)
    (h : Has E (solves i j F M D₀ C x b) w) (k : Fixed E M d T)
    (t : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y}, Arrow L E m →
      Here L (M.to m) v → Way L (M.to m) (w ∘ m) v → TermAt L y (Name i (F ∘ m)) →
      Has L (member i j (F ∘ m) (M.to m) (D₀ ∘ m) y (b ∘ m)) v →
      Has L (holds (C ∘ m) (x ∘ m) y) v → Has L (T ∘ m) v) : Has E T w := by
  refine (p.choices x₀ b₀).obtainSome p.interpret.site k w₀ h ?_
  intro Y L m v y r v₀ z y₀ g
  let a := (p.interpret.pull r).memberAt y₀ (b₀.pull r)
  let w := (paired a (p.fixed r (x₀.pull r) y₀) v₀).mp g
  exact t r v₀ z y₀ w.1 w.2

end Regular
end VTree

end IIR.Mahlo

end

section
/-! 二元式解释只需逐对保留。在推收集前件时把新名字的相对见证
    局部换成像中的一个旧名，结论量化全体实际旧名。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

structure Reflects (E : Base X) (i l j : Nat) (F O : Obj X) (M N : Room X)
    (D₀ D₁ : Grid X) (π : Row X) (φ e : Obj X) (C C' : Matrix X) : Prop where
  shift : Shift E i l j F O M N D₀ D₁ π φ e
  valid : Regular E (i+1) j O N D₁ C'
  pairwise : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) →
    Kept L (M.to m) (N.to m) (π ∘ m) l j (holds (C ∘ m) x y)
      (holds (C' ∘ m) (act (e ∘ m) x) (act (e ∘ m) y))

def crossing (B : Matrix X) (e x : Obj X) : Grid X :=
  fun r y => B r (e r ⬝ x r) (e r ⬝ y)

namespace Reflects
variable (h : Reflects E i l j F O M N D₀ D₁ π φ e C C')
include h

theorem pull (r : Arrow L E m) :
    Reflects L i l j (F ∘ m) (O ∘ m) (M.to m) (N.to m)
      (D₀ ∘ m) (D₁ ∘ m) (π ∘ m) (φ ∘ m) (e ∘ m) (C ∘ m) (C' ∘ m) :=
  ⟨h.shift.pull r,h.valid.pull r,fun d => h.pairwise (r.comp d)⟩

theorem moves (x₀ : TermAt E x (Name i F)) :
    Moves E M N π (i+1) l j (Name i F) (slice C x) (crossing C' e x) :=
  ⟨h.shift.source.namesTy,fun r y₀ => h.pairwise r (x₀.pull r) y₀⟩

theorem exchange (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name (i+1) O)) (w₀ : Here E N w)
    (z₀ : TermAt E z (Name i F))
    (k : Has E (similar (i+1) j O N D₁ y (act e z)) w)
    (b : Has E (holds C' (act e x) y) w) :
    Has E (someAt N (Name i F) (crossing C' e x)) w := by
  let q := h.shift
  let t := q.map x₀
  let r := h.valid.respect (Arrow.refl _) t y₀ t (q.map z₀) w₀ (q.target.self t w₀) k b
  exact (h.moves x₀).second.witness q.target.site w₀ z₀ r

theorem candidates (x₀ : TermAt E x (Name i F))
    (p : Lit E O N D₁ t) (w₀ : Here E N w)
    (k : Has E (solves (i+1) j O N D₁ C' (act e x) (residence i F O t e)) w) :
    Has E (someAt N (Name i F) (crossing C' e x)) w := by
  let q := h.shift
  let c := (h.moves x₀).second.anyRow q.target.site
  refine h.valid.useChoice (q.map x₀) (q.occupants p).code w₀ k c ?_
  intro Y L m v y r v₀ _ y₀ d f
  let s := h.pull r
  refine s.shift.caseAt (p.pull r) y₀ v₀ (c.pull r) d ?_
  intro Z K n u z a u₀ l z₀ t'
  let g := (s.valid.atPoint (s.shift.map (x₀.pull r)) y₀).move a
    (v₀.pull a) u₀ l (f.pull a)
  exact (s.pull a).exchange (x₀.pull (r.comp a)) (y₀.pull a) u₀ z₀ t' g

end Reflects
end VTree

end IIR.Mahlo

end

section
/-! 在一个真实输入指标上，收集前件经过守卫给相对答复。
    以全体旧名作为候选的后继位置，可把答复限制在单一小名单。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
open Place.Registry (pad up forget retract)
namespace VTree

variable {I : Obj X}

open Place
open Place.Registry (testAt quoted column innerCode inside)
variable {M : Room X} {D₀ : Grid X} {o w : Obj X}

variable {N : Room X} {D₁ : Grid X} {φ e : Obj X} {π R₀ : Row X}

variable {C B' C' : Matrix X} {G H : Grid X} {T : Row X}

theorem AllSolved.pull (u : AllSolved E i j F M D₀ C a b w) (r : Arrow L E m) :
    AllSolved L i j (F ∘ m) (M.to m) (D₀ ∘ m) (C ∘ m) (a ∘ m) (b ∘ m) (w ∘ m) := by
  intro Z K n v x e
  exact u (r.comp e)

namespace Inner
def later (i : Nat) (M : Room X) (F : Obj X) := Menu.room i M (Name i F)
def back (i : Nat) (M : Room X) (F : Obj X) := Menu.prior i M (Name i F)

end Inner
end VTree

end IIR.Mahlo

end

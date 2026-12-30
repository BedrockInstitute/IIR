import IIR.Reflection.Part12

set_option autoImplicit false

section
/-! 内部名单需要两重凭据。宽度在已有小宇宙中有实际码，每个条目也都由旧地址给出。
    两项都按原语境的判断相等记录，因而允许对开放参数再作代入。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

def Internal (E : Base X) (i : Nat) (W B I : Obj X) : Prop :=
  Hull.Has E (hold (U i)) W B I

structure Recorded (E : Base X) (i : Nat) (W B D A p : Obj X) : Prop where
  typed : Ready E i A p
  width : Internal E i W B (classOf i A p)
  slots : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (classOf i A p ∘ m) →
      Hull.Has L (A ∘ m) (W ∘ m) (D ∘ m) (item i (A ∘ m) (p ∘ m) x)

theorem transfer {s t : Obj X} (h : Hull.Has E A W D s) (e : EqAt E s t A) :
    Hull.Has E A W D t := by
  obtain ⟨u,k,v⟩ := h
  exact ⟨u,k,v.thenEq e⟩

theorem Internal.pull (h : Internal E i W B I) (r : Arrow L E m) :
    Internal L i (W ∘ m) (B ∘ m) (I ∘ m) := by
  obtain ⟨u,k,v⟩ := h
  exact ⟨_,k.pull r,v.pull r⟩
theorem Internal.change (h : Internal E i W B I) (e : Same E I J i) :
    Internal E i W B J := transfer h e

theorem Recorded.pull (h : Recorded E i W B D A p) (r : Arrow L E m) :
    Recorded L i (W ∘ m) (B ∘ m) (D ∘ m) (A ∘ m) (p ∘ m) :=
  ⟨h.typed.pull r,h.width.pull r,fun v => h.slots (r.comp v)⟩

structure Basis (E : Base X) (i : Nat) (W B : Obj X) : Prop where
  small : Form E W i
  read : TermAt E B (family i W)
  series : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J : Obj Y},
    Arrow L E m → Form L J i → Internal L i (W ∘ m) (B ∘ m) J →
      Internal L i (W ∘ m) (B ∘ m) (Trails.list i J)
  sum : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J : Obj Y} {v : Family Y},
    Arrow L E m → (k : Form L J i) → Internal L i (W ∘ m) (B ∘ m) J →
      Form k.bind v i → Internal k.bind i (W ∘ m ∘ Prod.fst) (B ∘ m ∘ Prod.fst) v →
      Internal L i (W ∘ m) (B ∘ m) (sumOf i J (abs v))

theorem Basis.pull (h : Basis E i W B) (r : Arrow L E m) :
    Basis L i (W ∘ m) (B ∘ m) :=
  ⟨h.small.wk r,h.read.pull r,fun t => h.series (r.comp t),fun t => h.sum (r.comp t)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 旧地址的任意一组实有名单可以合并，且合并后每一项仍有真实地址。
    对任意指标使用依赖和的两投影，不借用先验分布式选择。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

theorem Recorded.collect (P : Basis E i W B) (h : Form E A (i+1))
    (k : Form E I i) (c : Internal E i W B I)
    (r : Recorded k.bind i (next W) (next B) (next D) (next A) p₀) :
    Recorded E i W B D A (Menu.merge i A I p₀) := by
  let g := Menu.shape h k r.typed
  let θ := P.sum (Arrow.refl _) k c g.tail r.width
  let x₀ := enumeration h k r.typed
  let v := merged h k r.typed
  refine ⟨v,θ.change (tagBeta h g.total x₀).rev,?_⟩
  intro Y L m x s t
  let t' := t.conv ((tagBeta h g.total x₀).pull s)
  let f := g.pull s
  let y := f.left t'
  let z := f.right t'
  let l := along s k y
  let u := r.slots l z
  let u₀ := listing h k r.typed
  let e := Script.beta f.total ((h.wk s).wk f.total.drop)
    (u₀.pull (g.unpacking.comp (s.pair g.total))) t'
  have e' := tagged (h.wk s) f.total (x₀.pull s) t'
  exact transfer u (e.rev.thenEq e'.rev)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内部资格和应答分列。沿每个已到前缀发出的名单都是已登记的，合并的公共名单同样已登记。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

def PaidAlong (E : Base X) (i : Nat) (a : Field X) (A I : Obj X) (R : Rate X)
    (W B D T : Obj X) (d : Field (X × Term)) (l : Obj (X × Term)) (y : Twin X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y}, Arrow L E m →
    TermAt L x (T ∘ m) → TermAt L j (I ∘ m) →
    let z := onTwo y m x j
    ∃ u v t, Act L i (a.to m) (component d m x) (component d m z) (A ∘ m)
      (task R m j) (index l m x) (index l m z) u v t ∧
      Recorded L i (W ∘ m) (B ∘ m) (D ∘ m) (A ∘ m) t

theorem logged (P₀ : Basis E i W B) (h : Form E I i) (c : Internal E i W B I)
    (k : Form E A (i+1)) (a₀ : Office E i a T d₀ o) (b₁ : Internal E i W B T)
    (j₀ : TermAt (h.wk a₀.small.drop).bind s (again T))
    (r : PaidAlong E i a A I R W B D T d₀ o s) :
    ∃ q, Running E i a A I R T d₀ o s q ∧ Recorded E i W B D A q := by
  let j := h.wk a₀.small.drop
  let r₀ := a₀.small.drop.comp j.drop
  obtain ⟨f,g,v,p',t⟩ := r r₀ (a₀.small.var.pull j.drop) j.var
  let m₁ := Recorded.collect (D := next D) (P₀.pull a₀.small.drop) (k.wk a₀.small.drop) j
    (c.pull a₀.small.drop) t
  let m₂ := Recorded.collect (D := D) P₀ k a₀.small b₁ m₁
  refine ⟨_,⟨a₀,h,k,m₂.typed,j₀,?_⟩,m₂⟩
  intro Y L m x j₁ r₁ x₀ j₂
  let b₂ := along r₁ a₀.small x₀
  let b₃ := along b₂ j j₂
  let e₁ := partOf (k.wk a₀.small.drop) j p'.menu b₂ j₂
  let e₂ := partOf k a₀.small m₁.typed r₁ x₀
  exact ⟨j₀.pull b₃,_,_,_,p'.pull b₃,e₁.chain e₂⟩

theorem atTrails (P₀ : Basis E i W B) (h : Form E I i) (c : Internal E i W B I)
    (k : Form E A (i+1)) (a₀ : Office E i a (Trails.list i I) d₀ o)
    (r : PaidAlong E i a A I R W B D (Trails.list i I) d₀ o (consTrail i I)) :
    ∃ q, Running E i a A I R (Trails.list i I) d₀ o (consTrail i I) q ∧
      Recorded E i W B D A q :=
  logged P₀ h c k a₀ (P₀.series (.refl _) h c) (consTrailAt h) r

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从一个真实的大输出读多类值。每个投影有右逆，不要求两类值共用同一小码。
    后续签名可读取已发生的投影，不依赖另一类值的实现。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

/-- 大输出可以容纳一类值，并在开放代入下逐点读回。 -/
structure Port (E : Base X) (i : Nat) (O A f g : Obj X) : Prop where
  big : Form E O (i+1)
  target : Form E A (i+1)
  pick : TermAt E f (line O A)
  put : TermAt E g (line A O)
  back : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (A ∘ m) → EqAt L (act (f ∘ m) (act (g ∘ m) x)) x (A ∘ m)

namespace Port

theorem pull (p : Port E i O A f g) (r : Arrow L E m) :
    Port L i (O ∘ m) (A ∘ m) (f ∘ m) (g ∘ m) :=
  ⟨p.big.wk r,p.target.wk r,p.pick.pull r,p.put.pull r,fun a => p.back (r.comp a)⟩

theorem projected (p : Port E i O A f g) (c : Hull.Marked E i O W D) :
    Hull.Marked E i A W (answers f D) :=
  ⟨Hull.core p.target,c.carrier,VTree.compose (show Form E W i from c.carrier) p.big p.target
    p.pick (show TermAt E D (line W O) from c.readout)⟩

theorem includeOne (p : Port E i O A f g) (c : Hull.Marked E i O W D)
    (x₀ : TermAt E x A) (v : Hull.Has E O W D (act g x)) :
    Hull.Has E A W (answers f D) x := by
  obtain ⟨w,w₀,r⟩ := v
  let s := VTree.composeBeta (show Form E W i from c.carrier) p.big p.target p.pick
    (show TermAt E D (line W O) from c.readout) w₀
  exact ⟨_,w₀,s.thenEq ((arrowEq p.big p.target p.pick.same (Hull.point c w₀) r).thenEq
    (p.back (.refl E) x₀))⟩

theorem cooperate (p : Port E i O A f g) (c : Hull.Marked E i O W D)
    (h : Form E I i) (v : TermAt E z (line I W)) :
    EqAt E (answers f (answers D z)) (answers (answers f D) z) (line I A) := by
  let a := h.drop
  have w₀ : Form E W i := c.carrier
  have d₀ : TermAt E D (line W O) := c.readout
  let t := use (h.wk a) (w₀.wk a) (v.pull a) h.var
  let y₀ := VTree.composeBeta (h.wk a) (w₀.wk a) (p.big.wk a) (d₀.pull a) (v.pull a) h.var
  let r := use (h.wk a) (p.big.wk a)
    ((VTree.compose h w₀ p.big d₀ v).pull a) h.var
  let y₁ := VTree.composeBeta (w₀.wk a) (p.big.wk a) (p.target.wk a)
    (p.pick.pull a) (d₀.pull a) t
  exact lamEq h (p.target.wk a)
    ((arrowEq (p.big.wk a) (p.target.wk a) (p.pick.pull a).same r y₀).thenEq y₁.rev)

end Port
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把同时闭包的分支按所需结论组合。这里的见证是原 IIR 语法的签名项，
    每一结论对该分支所在的整体载体成立。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

/-- 原语境任意代入、同一批的载体及解码。 -/
def Postcondition (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Prop

/-- 在任意较大的合并签名中回收该分支的结论。 -/
def Code (E : Base X) (i : Nat) (O : Obj X) (R : Postcondition X) : Prop :=
  ∃ s, Hull.Sig E i O s ∧
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {W D : Obj Y},
      Arrow L E m → Hull.Active L i (O ∘ m) W D (s ∘ m) → R L m W D

def atNext (P : Postcondition X) : Postcondition X :=
  fun L m W D => ∀ {Z : Type} {K : Base Z} {n : Z → _},
    Arrow K L n → P K (m ∘ n) (W ∘ n) (D ∘ n)

namespace Code
variable {P Q : Postcondition X}
theorem derive (o : Form E O (i+1)) (p : Code E i O P) :
    ∃ W D, Hull.Marked E i O W D ∧ atNext P E id W D := by
  obtain ⟨s,s₀,u⟩ := p
  let c := Hull.root o s₀
  exact ⟨_,_,c.carrier,fun r => u r (c.pull r)⟩

theorem both (o : Form E O (i+1)) (p : Code E i O P) (q : Code E i O Q) :
    Code E i O (fun L m W D => P L m W D ∧ Q L m W D) := by
  obtain ⟨s,s₀,u⟩ := p
  obtain ⟨t,t₀,v⟩ := q
  refine ⟨_,Hull.combine o s₀ t₀,?_⟩
  intro Y L m W D r c
  obtain ⟨c₀,c₁⟩ := Hull.split c (s₀.pull r) (t₀.pull r)
  exact ⟨u r c₀,v r c₁⟩

theorem deduce (p : Code E i O P)
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X} {W D : Obj Y}, Arrow L E m →
      Hull.Marked L i (O ∘ m) W D → atNext P L m W D → Q L m W D) :
    Code E i O Q := by
  obtain ⟨s,s₀,u⟩ := p
  exact ⟨_,s₀,fun r c => q r c.carrier fun a => u (r.comp a) (c.pull a)⟩

theorem birth (p : Port E i O A f g) (x₀ : TermAt E x A) :
    Code E i O (fun L m W D => Hull.Has L (A ∘ m) W (answers (f ∘ m) D) (x ∘ m)) := by
  let y := use p.target p.big p.put x₀
  exact ⟨_,Hull.stop p.big y,fun r c =>
    (p.pull r).includeOne c.carrier (x₀.pull r) (Hull.finish c (y.pull r))⟩

theorem input {H : Postcondition (X × Term)}
    (o : Form E O (i+1)) (h : Form E I i) (p : Code h.bind i (O ∘ Prod.fst) H) :
    Code E i O (fun L m W D =>
      ∀ {x}, TermAt L x (I ∘ m) → H L (fun z => (m z,x z)) W D) := by
  obtain ⟨s,s₀,u⟩ := p
  refine ⟨_,Hull.addLam o h s₀,?_⟩
  intro Y L m W D r c x x₀
  exact u (along r h x₀) (Hull.input (Q := fun z => s (m z.1,z.2)) c (h.wk r) (s₀.pull (r.pair h)) x₀)

end Code

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 前项调用可以只看大输出中的一个投影。整族旧码在开放变量处组合成一份小函数，
    原签名直接使用它，不要求函数外延。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

namespace Code

theorem prev {H : Postcondition (X × Term)}
    (p : Port E i O A f g) (v : Code p.target.bind i (O ∘ Prod.fst) H) :
    Code E i O (fun L m W D =>
      ∀ {x}, TermAt L x (A ∘ m) →
        Hull.Has L (A ∘ m) W (answers (f ∘ m) D) x →
        H L (fun z => (m z,x z)) W D) := by
  obtain ⟨s,s₀,u⟩ := v
  let o := p.big
  let h := p.target
  let σ := use (o.wk o.drop) (h.wk o.drop) (p.pick.pull o.drop) o.var
  let ℓ := s₀.pull (along o.drop h σ)
  refine ⟨_,Hull.request o ℓ,?_⟩
  intro Y L m W D r c x x₀ e
  obtain ⟨w,w₀,y⟩ := e
  let p₁ := p.pull r
  let b := Hull.point c.carrier w₀
  let t := use p₁.big p₁.target p₁.pick b
  let c₀ := Hull.single (Q := fun z => s (m z.1, f (m z.1) ⬝ z.2)) c (ℓ.pull (r.pair o)) w₀
  let y' := (VTree.composeBeta c.small p₁.big p₁.target p₁.pick c.decode w₀).rev.thenEq y
  exact u (along r h x₀)
    (Hull.replaceAt (u := act (f ∘ m) (act D w)) (Q := fun z => s (m z.1,z.2)) c₀ p₁.target (s₀.pull (r.pair h)) t x₀ y')

theorem many {H : Postcondition (X × Term)}
    (p : Port E i O A f g) (k : Form E I i)
    (v : Code (Hull.famTy p.target k).bind i (O ∘ Prod.fst) H) :
    Code E i O (fun L m W D =>
      ∀ {x} (j : Form L (I ∘ m) i), TermAt L x (line (I ∘ m) (A ∘ m)) →
        Hull.Each j (A ∘ m) W (answers (f ∘ m) D) x →
        H L (fun z => (m z,x z)) W D) := by
  obtain ⟨s,s₀,u⟩ := v
  let o := Hull.famTy p.big k
  let h := Hull.famTy p.target k
  let σ := VTree.compose (k.wk o.drop) (p.big.wk o.drop) (p.target.wk o.drop)
    (p.pick.pull o.drop) o.var
  let ℓ := s₀.pull (along o.drop h σ)
  refine ⟨_,Hull.askLam p.big k ℓ,?_⟩
  intro Y L m W D r c x j x₀ e
  let p₁ := p.pull r
  obtain ⟨w,w₀,y⟩ := Hull.gather (p₁.projected c.carrier) (k.wk r) x₀ e
  let b := Hull.readAll c.carrier (k.wk r) w₀
  let t := VTree.compose (k.wk r) p₁.big p₁.target p₁.pick b
  let c₀ := Hull.batch c (k.wk r) (ℓ.pull (r.pair o)) w₀
  let y' := (p₁.cooperate c.carrier (k.wk r) w₀).thenEq y
  exact u (along r h x₀)
    (Hull.replaceAt (u := answers (f ∘ m) (answers D w)) (Q := fun z => s (m z.1,z.2)) c₀ (h.wk r) (s₀.pull (r.pair h)) t x₀ y')

end Code
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在同一大输出里产生内部名单的两项闭包。依赖和的分枝直接在参数的开放语境里给码。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

namespace Code
theorem basis (p : Port E i O (hold (U i)) f g) :
    Code E i O (fun L m W D => Basis L i W (answers (f ∘ m) D)) := by
  let h := p.target
  have v : Form h.bind Prod.snd i := h.var
  let a := p.pull h.drop
  let l := Hull.famTy a.target v
  let b := prev p (birth a (Trails.listAt v))
  let c := prev p (many a v (birth (a.pull l.drop) (sumWell (v.wk l.drop) l.var)))
  refine (both p.big b c).deduce ?_
  intro Y L m W D r k q
  refine ⟨k.carrier,((p.pull r).projected k).readout,?_,?_⟩
  · intro Z K n J e J₀ u
    exact (q e).1 J₀ u
  · intro Z K n J u e J₀ t a₀ b₀
    refine (q e).2 J₀ t J₀ (chooseType J₀ a₀) ?_
    exact b₀.change (letType (J₀.wk J₀.drop) (a₀.wk (J₀.drop.pair J₀)) J₀.var).rev

end Code
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 真实大输出用原 Σ 相乘，有限个分量可在同一套小码上工作。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

namespace Port

theorem fields {a b : Family X} (o : Form E O (i+1)) (h : Form E A (i+1))
    (u : TermAt o.bind a (next A)) (v : TermAt h.bind b (next O))
    (j : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (A ∘ m) → EqAt L (fun z => a (m z,b (m z,x z))) x (A ∘ m)) :
    Port E i O A (abs a) (abs b) := by
  refine ⟨o,h,funLam o h u,funLam h o v,?_⟩
  intro Y L m x r x₀
  let t := use (h.wk r) (o.wk r) ((funLam h o v).pull r) x₀
  let e := beta (h.wk r) ((o.wk r).wk (h.wk r).drop) (v.pull (r.pair h)) x₀
  let b₀ := v.pull (along r h x₀)
  let d := arrowEq (o.wk r) (h.wk r) ((funLam o h u).pull r).same t e
  let w := beta (o.wk r) ((h.wk r).wk (o.wk r).drop) (u.pull (r.pair o)) b₀
  exact d.thenEq (w.thenEq (j r x₀))

theorem across (p : Port E i O A f g) (s : Port E i A B u v) :
    Port E i O B (answers u f) (answers g v) := by
  refine ⟨p.big,s.target,VTree.compose p.big p.target s.target s.pick p.pick,
    VTree.compose s.target s.big p.big p.put s.put,?_⟩
  intro Y L m x r x₀
  let h := p.pull r
  let k := s.pull r
  let x₁ := use k.target h.target k.put x₀
  let x₂ := use k.target h.big
    (VTree.compose k.target k.big h.big h.put k.put) x₀
  let x₃ := use h.big h.target h.pick x₂
  let a₀ := VTree.composeBeta k.target k.big h.big h.put k.put x₀
  let e := (arrowEq h.big h.target h.pick.same x₂ a₀).thenEq (h.back (.refl _) x₁)
  exact (VTree.composeBeta h.big k.big k.target k.pick h.pick x₂).thenEq
    ((arrowEq k.big k.target k.pick.same x₃ e).thenEq (s.back r x₀))

def pair (i : Nat) (A B : Obj X) : Obj X :=
  fun z => (times (i+1) (i+1) (A z) (B z)).ty

theorem left (h : Form E A (i+1)) (k : Form E B (i+1)) (v₀ : TermAt E v B) :
    ∃ f g, Port E i (pair i A B) A f g := by
  let t := (timesForm h k).level (Nat.max_self _)
  let u := project (h.wk t.drop) (k.wk t.drop) t.var
  let w := pairOf (h.wk h.drop) (k.wk h.drop) h.var (v₀.pull h.drop)
  refine ⟨_,_,fields t h u w ?_⟩
  intro Y L m x r x₀
  exact firstBeta (h.wk r) (constant (h.wk r) (k.wk r)) x₀
    ((v₀.pull r).conv (constBeta (h.wk r) x₀ (k.wk r)).rev)

theorem right (h : Form E A (i+1)) (k : Form E B (i+1)) (u₀ : TermAt E u A) :
    ∃ f g, Port E i (pair i A B) B f g := by
  let t := (timesForm h k).level (Nat.max_self _)
  let a := h.wk t.drop
  let b := k.wk t.drop
  let u := (proj₂ a (constant a b) t.var).conv (constBeta a (project a b t.var) b)
  let w := pairOf (h.wk k.drop) (k.wk k.drop) (u₀.pull k.drop) k.var
  refine ⟨_,_,fields t k u w ?_⟩
  intro Y L m x r x₀
  let e := constBeta (h.wk r) (u₀.pull r) (k.wk r)
  exact (secondBeta (h.wk r) (constant (h.wk r) (k.wk r)) (u₀.pull r)
    (x₀.conv e.rev)).conv e

end Port
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 四个大输出放在一张原签名上。各分量的缺省元只为给出同步的右逆。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

structure Slots (E : Base X) (i : Nat) (O F T B A C D : Obj X) : Prop where
  branch : ∃ p, Port E i O (hold (U i)) B p
  title : ∃ p, Port E i O (Name i F) A p
  entry : ∃ p, Port E i O F C p
  whenAt : ∃ p, Port E i O T D p

namespace Slots

theorem output (p : Slots E i O F T B A C D) : Form E O (i+1) :=
  p.entry.elim fun _ h => h.big

/-- 每一类均可重新选择，在别的三类上放缺省元。 -/
theorem allocate (a : Form E F (i+1)) (k : Form E T (i+1))
    (y₀ : TermAt E y F) (z₀ : TermAt E z T) :
    ∃ O B A C D, Slots E i O F T B A C D := by
  let h := univ E i
  let j := VTree.names a
  let j₀ := VTree.emptyAt a
  obtain ⟨_,_,p⟩ := Port.left h j j₀
  obtain ⟨_,_,q⟩ := Port.right h j (Script.one E i)
  obtain ⟨_,_,r⟩ := Port.left a k z₀
  obtain ⟨_,_,s⟩ := Port.right a k y₀
  obtain ⟨_,_,u⟩ := Port.left p.big s.big (pairOf a k y₀ z₀)
  obtain ⟨_,_,v⟩ := Port.right p.big s.big (pairOf h j (Script.one E i) j₀)
  exact ⟨_,_,_,_,_,⟨_,u.across p⟩,⟨_,u.across q⟩,⟨_,v.across r⟩,⟨_,v.across s⟩⟩

end Slots
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 名字登记后，全部子名、守卫和分枝宽度在同一批内逐一登记。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

/-- 域内真实名字的后继许可。 -/
structure Branches (E : Base X) (i : Nat) (W B A C F : Obj X) : Prop where
  base : Basis E i W B
  form : Form E F (i+1)
  names : TermAt E A (line W (Name i F))
  expr : TermAt E C (line W F)
  arities : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) x →
      Internal L i (W ∘ m) (B ∘ m) (Ix i (F ∘ m) x)
  parts : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) x →
      TermAt L j (Ix i (F ∘ m) x) →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) (act (child i (F ∘ m) x) j) ∧
      Hull.Has L (F ∘ m) (W ∘ m) (C ∘ m) (act (gate i (F ∘ m) x) j)

theorem Branches.pull (p : Branches E i W B A C F) (r : Arrow L E m) :
    Branches L i (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (F ∘ m) :=
  ⟨p.base.pull r,p.form.wk r,p.names.pull r,p.expr.pull r,
    fun a => p.arities (r.comp a),fun a => p.parts (r.comp a)⟩

theorem Slots.branches (p : Slots E i O F T B A C D) :
    Code E i O (fun L m W v =>
      Branches L i W (answers (B ∘ m) v) (answers (A ∘ m) v) (answers (C ∘ m) v) (F ∘ m)) := by
  obtain ⟨_,k⟩ := p.branch
  obtain ⟨_,h⟩ := p.title
  obtain ⟨_,q⟩ := p.entry
  let a := q.target
  let r := h.target.drop
  let b := VTree.size (a.wk r) h.target.var
  let d := r.comp b.drop
  let m₁ := use (b.wk b.drop) (h.target.wk d)
    ((VTree.children (a.wk r) h.target.var).pull b.drop) b.var
  let m₂ := use (b.wk b.drop) (q.target.wk d)
    ((VTree.gates (a.wk r) h.target.var).pull b.drop) b.var
  let t := Code.both (h.big.wk d)
    (Code.birth (h.pull d) m₁) (Code.birth (q.pull d) m₂)
  let c := Code.prev h (Code.both (h.big.wk r)
    (Code.birth (k.pull r) b) (Code.input (h.big.wk r) b t))
  refine (Code.both h.big (Code.basis k) c).deduce ?_
  intro Y L m W v u x g₀
  exact ⟨(g₀ (.refl _)).1,a.wk u,((h.pull u).projected x).readout,
    ((q.pull u).projected x).readout,fun s t₀ b₀ => ((g₀ s).2 t₀ b₀).1,
    fun s t₀ b₀ j => ((g₀ s).2 t₀ b₀).2 j⟩
end Dates
end Survey
end Place

end IIR.Mahlo

end

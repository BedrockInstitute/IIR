import IIR.Subdomain.Part04

set_option autoImplicit false

section
/-! 两张已登记名单按各自宽度作不交和。用依赖布尔消去在原规则内逐项保留两边的地址。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

namespace Duplex
variable {p : Obj X}

def motive (i : Nat) (I J W : Obj X) :=
  line (act (either i (next I) (next J)) Prod.snd) (next W)

def pickAt (i : Nat) (I J W f g x : Obj X) : Obj X :=
  fun r => Script.choose i (abs (motive i I J W) r) (f r) (g r) (x r)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W i)
include a₀ b₀ w₀

theorem motiveTy : Form (bit E).bind (motive i I J W) i :=
  (funSpace (mapType (bit _) ((branchType a₀ b₀).pull (bit E).drop) (bit E).var)
    (w₀.wk (bit E).drop)).level (Nat.max_self i)

variable (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include p₀ q₀

theorem atBit (x₀ : TermAt E x (hold Write.bool)) :
    TermAt E (pickAt i I J W f g x) (line (act (either i I J) x) W) := by
  let c := bit E
  let d := motiveTy a₀ b₀ w₀
  let l := branchType a₀ b₀
  let v := funEq (mapType c l (trueBit E)) (chooseSide a₀ b₀ true) w₀.same
  let u := funEq (mapType c l (falseBit E)) (chooseSide a₀ b₀ false) w₀.same
  exact (byBit (chooseType c d)
    ((p₀.conv v.rev).conv (letType c d (trueBit E)).rev)
    ((q₀.conv u.rev).conv (letType c d (falseBit E)).rev) x₀).conv (letType c d x₀)

theorem atTag (r : Bool) :
    EqAt E (pickAt i I J W f g (side r)) (if r then f else g)
      (line (act (either i I J) (side r)) W) := by
  let c := bit E
  let d := motiveTy a₀ b₀ w₀
  let l := branchType a₀ b₀
  let v := funEq (mapType c l (trueBit E)) (chooseSide a₀ b₀ true) w₀.same
  let u := funEq (mapType c l (falseBit E)) (chooseSide a₀ b₀ false) w₀.same
  let e := (p₀.conv v.rev).conv (letType c d (trueBit E)).rev
  let k := (q₀.conv u.rev).conv (letType c d (falseBit E)).rev
  cases r
  · exact ((((bitLaw E i false).arg (chooseType c d)).arg e).arg k).eq.conv
      (letType c d (falseBit E))
  · exact ((((bitLaw E i true).arg (chooseType c d)).arg e).arg k).eq.conv
      (letType c d (trueBit E))

end Duplex
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 两边实指标的注入、选址及其计算律，保留开放语境的判断等式。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

namespace Duplex
def code (i : Nat) (I J : Obj X) (r : Bool) (x : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i I J) q).pair (side r q) (x q)
def labelOf (i : Nat) (I J x : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i I J) q).fst (x q)
def valueOf (i : Nat) (I J x : Obj X) : Obj X :=
  fun q => (sum 0 i (hold Write.bool) (either i I J) q).snd (x q)
def chooseBy (i : Nat) (I J W f g x : Obj X) :=
  act (pickAt i I J W f g (labelOf i I J x)) (valueOf i I J x)

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W i)
include a₀ b₀

theorem inject (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    TermAt E (code i I J r x) (coproduct i I J) :=
  pack (bit E) (branchType a₀ b₀) (sideAt E r) (x₀.conv (chooseSide a₀ b₀ r).rev)

variable (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include p₀ q₀ w₀

theorem selectAt (x₀ : TermAt E x (coproduct i I J)) :
    TermAt E (chooseBy i I J W f g x) W := by
  let t := bit E
  let d := branchType a₀ b₀
  let v := proj₁ t d x₀
  exact use (mapType t d v) w₀ (atBit a₀ b₀ w₀ p₀ q₀ v) (proj₂ t d x₀)

theorem selectBeta (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    EqAt E (chooseBy i I J W f g (code i I J r x)) (act (if r then f else g) x) W := by
  let t := bit E
  let d := branchType a₀ b₀
  let o := sideAt E r
  let h := x₀.conv (chooseSide a₀ b₀ r).rev
  let y₀ := inject a₀ b₀ r x₀
  let u₀ := proj₁ t d y₀
  let v₀ := firstBeta t d o h
  let h₀ := sameBody t (motiveTy a₀ b₀ w₀)
    (atBit (a₀.wk t.drop) (b₀.wk t.drop) (w₀.wk t.drop) (p₀.pull t.drop)
      (q₀.pull t.drop) t.var) o u₀ v₀.rev
  let e := (proj₂ t d y₀).conv (imageSame t d u₀ v₀)
  exact arrowEq (mapType t d o) w₀ (h₀.rev.thenEq (atTag a₀ b₀ w₀ p₀ q₀ r))
    e (secondBeta t d o h)

end Duplex
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 名单的任意开放实项都有地址时，在通用指标处一次取证即可打包成逐项同码的程序。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

namespace Duplex
variable {p : Obj X}

structure Source (E : Base X) (i : Nat) (W V A p f : Obj X) : Prop where
  typed : TermAt E f (line (classOf i A p) W)
  source : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y}, Arrow L E m →
    TermAt L j (classOf i A p ∘ m) →
      EqAt L (act (V ∘ m) (act (f ∘ m) j)) (item i (A ∘ m) (p ∘ m) j) (A ∘ m)

theorem source (d : Cabinet E i W B V A) (p₀ : Recorded E i W B V A p) :
    ∃ f, Source E i W V A p f := by
  let t := arity d.data p₀.typed
  obtain ⟨b,b₀,c₀⟩ := p₀.slots t.drop t.var
  let w := d.basis.small
  refine ⟨_,funLam t w b₀,?_⟩
  intro Y L m j r j₀
  let o := d.pull r
  let e := Script.beta (t.wk r) ((w.wk t.drop).wk (r.pair t)) (b₀.pull (r.pair t)) j₀
  let u := use (t.wk r) o.basis.small ((funLam t w b₀).pull r) j₀
  exact (arrowEq o.basis.small o.data o.decode.same u e).thenEq
    (c₀.pull (Mahlo.along r t j₀))

def package (i : Nat) (I V A f : Obj X) := tag i A I (moves V f)

theorem packed (d : Cabinet E i W B V A)
    (h : Form E I i) (r : Internal E i W B I) (e : TermAt E f (line I W)) :
    Recorded E i W B V A (package i I V A f) := by
  let z := VTree.compose h d.basis.small d.data d.decode e
  let t := tagBeta d.data h z
  refine ⟨tagAt d.data h z,r.change t.rev,?_⟩
  intro Y L m x l x₀
  let a := d.pull l
  let u := x₀.conv (t.pull l)
  exact ⟨_,use (h.wk l) a.basis.small (e.pull l) u,
    (composeBeta (h.wk l) a.basis.small a.data a.decode (e.pull l) u).rev.thenEq
      (tagged a.data (h.wk l) (z.pull l) u).rev⟩

end Duplex
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从一张名单到合并名单的逐项包含，只要求每个旧指标有新指标使地址程序判断相等。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X} {p : Obj X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

namespace Duplex
def select (i : Nat) (I J W f g : Obj X) :=
  abs (chooseBy i (next I) (next J) (next W) (next f) (next g) Prod.snd)

theorem embeds (d : Cabinet E i W B V A) (p₀ : Recorded E i W B V A p)
    (s : Source E i W V A p f) (h : Form E I i) (k : TermAt E g (line I W))
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y}, Arrow L E m →
      TermAt L j (classOf i A p ∘ m) →
        ∃ x, TermAt L x (I ∘ m) ∧ EqAt L (act (g ∘ m) x) (act (f ∘ m) j) (W ∘ m)) :
    Includes E i A p (package i I V A g) := by
  intro Y L m j r j₀
  obtain ⟨x,x₀,e⟩ := v r j₀
  let a := d.pull r
  let z := h.wk r
  let u := a.basis.small
  let t := VTree.compose z u a.data a.decode (k.pull r)
  let b := use (arity a.data (p₀.typed.pull r)) u (s.typed.pull r) j₀
  refine ⟨_,x₀.conv (tagBeta a.data z t).rev,?_⟩
  exact (s.source r j₀).rev.thenEq ((arrowEq u a.data a.decode.same b e.rev).thenEq
    ((composeBeta z u a.data a.decode (k.pull r) x₀).rev.thenEq (tagged a.data z t x₀).rev))

variable (a₀ : Form E I i) (b₀ : Form E J i) (w₀ : Form E W i)
  (p₀ : TermAt E f (line I W)) (q₀ : TermAt E g (line J W))
include a₀ b₀ w₀ p₀ q₀
theorem selected :
    TermAt E (select i I J W f g) (line (coproduct i I J) W) := by
  let d := coprodWell a₀ b₀
  let r := d.drop
  exact funLam d w₀ (selectAt (a₀.wk r) (b₀.wk r) (w₀.wk r)
    (p₀.pull r) (q₀.pull r) d.var)

theorem outputs (r : Bool) (x₀ : TermAt E x (if r then I else J)) :
    ∃ y, TermAt E y (coproduct i I J) ∧
      EqAt E (act (select i I J W f g) y) (act (if r then f else g) x) W := by
  let d := coprodWell a₀ b₀
  let k := d.drop
  let h := inject a₀ b₀ r x₀
  let v := selectAt (a₀.wk k) (b₀.wk k) (w₀.wk k) (p₀.pull k) (q₀.pull k) d.var
  exact ⟨_,h,(Script.beta d (w₀.wk k) v h).thenEq (selectBeta a₀ b₀ w₀ p₀ q₀ r x₀)⟩

end Duplex
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 对两张有地址的实际名单，不交和给出的新名单也有地址，且旧条目逐一保留。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X} {p : Obj X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

theorem Recorded.together (a : Recorded E i W B V A p) (b : Recorded E i W B V A q)
    (d : Cabinet E i W B V A) (c : FiniteWidths E i W B) :
    ∃ v, Recorded E i W B V A v ∧ Includes E i A p v ∧ Includes E i A q v := by
  obtain ⟨f,k⟩ := Duplex.source d a
  obtain ⟨g,l⟩ := Duplex.source d b
  let u := arity d.data a.typed
  let v := arity d.data b.typed
  let w := d.basis.small
  let t := Duplex.selected u v w k.typed l.typed
  let h := coprodWell u v
  refine ⟨_,Duplex.packed d h (c.plus (.refl E) u a.width v b.width) t,
    Duplex.embeds d a k h t ?_,Duplex.embeds d b l h t ?_⟩
  · intro Y L m j r j₀
    exact Duplex.outputs (u.wk r) (v.wk r) (w.wk r) (k.typed.pull r) (l.typed.pull r) true j₀
  · intro Y L m j r j₀
    exact Duplex.outputs (u.wk r) (v.wk r) (w.wk r) (k.typed.pull r) (l.typed.pull r) false j₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 对承诺于以后任何链接的付款，允许把实际链接换成任意投影。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X} {p : Obj X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

namespace Duplex
variable {R₀ : Review X}

theorem allAt (p : Refund E i a A R₀) (u : Form E A (i+1))
    (h : Projection E i a d π) (v : Ready E i A q)
    (b : bought i d R₀ π q E id)
    {e : Field Y} {ν : Row Y} (r : Arrow L E m) (s : Ground L i e)
    (k : Projection L i (d.to m) e ν) :
    R₀ L m e (raw ν (π ∘ m)) (q ∘ m) := by
  let g := k.asLink
  let t := g.obeys
  let v₀ := v.pull r
  have c : EqualMap L (d.room.to m) e.room (eval (graph ν)) ν :=
    expandGraph k.src.site k.dst.site k.view.maps
  let l := eqPass k.src.site t.view.maps k.view.maps c
  let h₀ := h.pull r
  let a₀ := l.aim h₀.view t.view.maps k.view.maps
  refine p r s (h₀.compose k) v₀ ?_
  intro Z K n x z x₀ f
  let s₀ := s.pull z
  let j := v₀.pull z
  exact f (.refl K) x₀ (s₀.site.stay (.refl _) x₀)
    ⟨_,_,_,_,_,s₀,OpenMap.identity s₀.toInOrder,x₀,x₀.same,
      (h₀.compose t).pull z,a₀.pull z,j,Includes.stay (u.wk (r.comp z)) j,
      b (r.comp z) s₀ (g.pull z)⟩

theorem stack (l : Enlarges E i a d π σ) (r : Enlarges E i d e H τ) :
    Enlarges E i a e (raw H π) (raw σ τ) := by
  let p := l.down.view
  let k := l.start
  let h := r.down.view
  let u := r.start
  refine ⟨l.down.compose r.down,u.compose k,?_,?_⟩
  · intro Y L m x q x₀
    let y := k.maps q x₀
    let v := h.maps q (u.maps q y)
    exact p.source.chain q (p.maps q v) (p.maps q y) x₀
      (p.future q v y (r.back.forward q y)) (l.back.forward q x₀)
  · intro Y L m x q x₀
    let y := k.maps q x₀
    let v := h.maps q (u.maps q y)
    exact p.source.chain q x₀ (p.maps q y) (p.maps q v) (l.back.backward q x₀)
      (p.future q y v (r.back.backward q y))

end Duplex
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 求解内场的停止时，先保留每个登记年龄上的实际扩张，最后才抽象成对象内链接。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

structure Landing (E : Base X) (i : Nat) (s : Booklet X) (y : Obj X) : Prop where
  age : TermAt E y s.token
  booked : Hull.Has E s.token s.width s.date y

namespace Landing
variable (p : Landing E i s y)
include p

theorem pull (r : Arrow L E m) : Landing L i (s.to m) (y ∘ m) := by
  obtain ⟨_,u,v⟩ := p.booked
  exact ⟨p.age.pull r,_,u.pull r,v.pull r⟩

theorem ground (k : Built E i s) : Ground E i (component s.ground id y) :=
  k.book.display.atSite (.refl _) p.age

end Landing

def Denied (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (d : Field X) (σ : Row X) (q : Obj X) :=
  denial d σ (s.given z) (denials i s z d (raw σ (s.view z)) q) E id

def EndBelow (E : Base X) (i : Nat) (s : Booklet X) (z : Slip X)
    (a : Field X) (σ : Row X) :=
  ∃ x θ τ q, Landing E i s x ∧ Enlarges E i a (component s.ground id x) θ τ ∧
      Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q ∧
      Denied E i s z (component s.ground id x) (raw θ σ) q

theorem Warrant.denied (p : Warrant E i s z₀) (k : Built E i s) (b : Ground E i d)
    (j : Projection E i (s.atHome z₀) d π)
    (t : Projection E i (s.atHome z₀) d σ)
    (e : Parallel E (s.atHome z₀).room d.room π σ)
    (u : Ready E i (deck i s.width) q) (h : Denied E i s z₀ d π q) :
    Denied E i s z₀ d σ q := by
  let l := k.book.original.compose p.via.obeys.view
  let g := e.aim l j.view.maps t.view.maps
  let a := k.baseOK.menuType.data
  let y := k.book.names.toBranches.issueAt p.note
  intro Y L m w r w₀ b₀ h₀
  let v := b.pull r
  let v₀ := OpenMap.identity v.toInOrder
  exact h r w₀ (p.persist r (t.view.maps r w₀) (j.view.maps r w₀) (e.backward r w₀) b₀)
    (restrictMenu ((l.compose t.view).pull r) v₀ v.name
      ((l.compose j.view).pull r) (g.pull r) (a.wk r) (y.pull r)
      (u.pull r) (u.pull r) (Includes.stay (a.wk r) (u.pull r)) w₀ h₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原位上只需逐登记后的实际投影取得一次付款，再用既有的登记规则提升到每个后继。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

theorem Warrant.finish (p : Warrant E i s z₀) (k : Built E i s)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y} {σ : Row Y},
      Arrow L E m → Landing L i (s.to m) y →
        Projection L i ((s.atHome z₀).to m) (component s.ground m y) σ →
        EndBelow L i (s.to m) (z₀.to m) (component s.ground m y) σ) :
    Ends E i s z₀ := by
  refine k.book.fromHere p.via.obeys p.note (p.fits k) p.persist ?_
  intro Y L m y f r y₀ y₁ l
  obtain ⟨x,u,v,q,d,n,t,j⟩ := h r ⟨y₀,y₁⟩ l.obeys
  let g := d.ground (k.pull r)
  let e := n.asExtend
  let a := n.down
  let b := e.link.obeys
  let z := eqPass a.src.site a.view.maps b.view.maps
    (EqualMap.rev (expandGraph a.src.site g.site a.view.maps))
  refine ⟨_,_,_,_,d.age,d.booked,e,t,?_⟩
  intro Z K k' w t' w₀ o o'
  exact (p.pull r).denied (k.pull r) g (l.obeys.compose a) (l.obeys.compose b)
    (z.aim l.obeys.view a.view.maps b.view.maps) t.typed j t' w₀ o o'

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在当前登记年龄索取一张付款凭据，对所有以后投影逐条件有效。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove
variable {h : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

structure Rise (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (v : Obj X) (σ τ : Row X) (q : Obj X) : Prop where
  landed : Landing E i s v
  toAge : Enlarges E i a (component s.ground id v) σ τ
  list : Recorded E i s.width s.kinds (printCard i s.width) (deck i s.width) q

theorem Rise.pull (h : Rise E i s a v σ τ q) (r : Arrow L E m) :
    Rise L i (s.to m) (a.to m) (v ∘ m) (σ ∘ m) (τ ∘ m) (q ∘ m) :=
  ⟨h.landed.pull r,h.toAge.pull r,h.list.pull r⟩

def PaidAbove (E : Base X) (i : Nat) (s : Booklet X) (a : Field X)
    (π H : Row X) (f q : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Row Y}, Arrow L E m →
    Ground L i d → Projection L i (a.to m) d σ →
      claim i s.base π H s.width s.text f L m d σ (q ∘ m)

theorem ReadyAt.bill (p : ReadyAt E i s (component s.ground id y) π H f)
    (k : Built E i s) (h : Landing E i s y)
    (l : View E i i s.base (component s.ground id y).room π) :
    ∃ v θ τ q, Rise E i s (component s.ground id y) v θ τ q ∧
      PaidAbove E i s (component s.ground id v) (raw θ π) (raw θ H) f q := by
  let j := h.ground k
  let o := Link.unit j.toInOrder
  obtain ⟨v,u,g,q,v₀,v₁,e,t,n⟩ := p.paid (.refl E) h.age h.booked o
  let d := o.obeys.compose e.link.obeys
  let r := e.back
  have eq : EqualMap E (component s.ground id y).room (component s.ground id v).room
      (raw (eval u) (eval (graph unitRow))) (eval u) := by
    intro Y L m w a w₀
    exact expandGraph j.site j.site (Projection.unit j.toInOrder).view.maps a
      (e.link.obeys.view.maps a w₀)
  let c := k.baseOK.menuType.data
  refine ⟨_,_,_,_,⟨⟨v₀,v₁⟩,r,t⟩,?_⟩
  intro Y L m w σ a w₀ w₁ Z K n' x b x₀ a₀ b₀
  exact Duplex.allAt (p.refund k l) c r.down t.typed
    (Refund.change (p.refund k l) c d r.down eq t.typed n)
    a w₀ w₁ b x₀ a₀ b₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

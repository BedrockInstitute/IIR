import IIR.Closure.Part09

set_option autoImplicit false

section
/-! 守卫中的每个直接子式都已登记，所有局部原子在任意旧点的真假类型有分枝码。 -/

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

def Split (E : Base X) (i : Nat) (M : Room X) (W B C : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y},
    Arrow L E m → TermAt L u (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) u →
    Internal L i (W ∘ m) (B ∘ m) (Ix i (family i (M.pt ∘ m)) u) ∧
    ∀ {j}, TermAt L j (Ix i (family i (M.pt ∘ m)) u) →
      Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
        (act (child i (family i (M.pt ∘ m)) u) j) ∧
      ∀ {v}, Here L (M.to m) v →
        Internal L i (W ∘ m) (B ∘ m)
          (atW (right (words (M.to m)) (act (gate i (family i (M.pt ∘ m)) u) j)) v)

theorem Split.pull (p : Split E i M W B C) (r : Arrow L E m) :
    Split L i (M.to m) (W ∘ m) (B ∘ m) (C ∘ m) :=
  fun t => p (r.comp t)

theorem Slots.splitAt (p : Slots E i O (localNames i M) T B A C D)
    (s : Site E i M) :
    Code E i O (fun L m W y =>
      Split L i (M.to m) W (answers (B ∘ m) y) (answers (C ∘ m) y)) := by
  obtain ⟨_,q⟩ := p.branch
  obtain ⟨_,h⟩ := p.entry
  let a := famTy s.points
  let r := h.target.drop
  let b := VTree.size (a.wk r) h.target.var
  let d := r.comp b.drop
  let m₁ := use (b.wk b.drop) (h.target.wk d)
    ((VTree.children (a.wk r) h.target.var).pull b.drop) b.var
  let m₂ := use (b.wk b.drop) (a.wk d)
    ((VTree.gates (a.wk r) h.target.var).pull b.drop) b.var
  let k := s.points.wk d
  let w := ((localWords s).light d m₂).typed k.drop k.var
  let t := Code.both (h.big.wk d)
    (Code.birth (h.pull d) m₁)
    (Code.input (h.big.wk d) k (Code.birth (q.pull (d.comp k.drop)) w))
  let c := Code.prev h (Code.both (h.big.wk r)
    (Code.birth (q.pull r) b) (Code.input (h.big.wk r) b t))
  refine c.deduce ?_
  intro Y L m W y _ _ e Z K n x f x₀ x₁
  obtain ⟨u,j⟩ := e f x₀ x₁
  exact ⟨u,fun v => ⟨(j v).1,fun y => (j v).2 y⟩⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 零、一、二、自然数和二项和同表登记。以任意实际候选构造已登记的单项名单。 -/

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

structure FiniteWidths (E : Base X) (i : Nat) (W B : Obj X) : Prop where
  none : Internal E i W B (void i)
  one : Internal E i W B (hold (unit i))
  two : Internal E i W B (flag i)
  numbers : Internal E i W B (Infinite.num i)
  plus : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I J : Obj Y},
    Arrow L E m → Form L I i → Internal L i (W ∘ m) (B ∘ m) I →
      Form L J i → Internal L i (W ∘ m) (B ∘ m) J →
      Internal L i (W ∘ m) (B ∘ m) (coproduct i I J)

theorem FiniteWidths.pull (c : FiniteWidths E i W B) (r : Arrow L E m) :
    FiniteWidths L i (W ∘ m) (B ∘ m) :=
  ⟨c.none.pull r,c.one.pull r,c.two.pull r,c.numbers.pull r,fun s => c.plus (r.comp s)⟩

theorem Code.widths (p : Port E i O (hold (U i)) B u) :
    Code E i O (fun L m W y => FiniteWidths L i W (answers (B ∘ m) y)) := by
  let q := Code.both p.big (Code.birth p (voidType E i)) (Code.birth p (one E i))
  let t := Code.both p.big (Code.birth p (flagType E i)) (Code.birth p (Infinite.numType E i))
  let k := p.target
  let h := k.wk k.drop
  let w := p.pull (k.drop.comp h.drop)
  let a := coprodWell (i:=i) (k.var.pull h.drop) h.var
  let v := Code.prev p (Code.prev (p.pull k.drop) (Code.birth w a))
  refine (Code.both p.big (Code.both p.big q t) v).deduce ?_
  intro Y L m W y _ _ e
  obtain ⟨⟨a,b⟩,c,d⟩ := (e (.refl _)).1
  exact ⟨a,b,c,d,fun r t t₀ u u₀ => (e r).2 t t₀ u u₀⟩

theorem Cabinet.single (s : Cabinet E i W B V A)
    (h : Internal E i W B (hold (unit i))) (x₀ : TermAt E x W) :
    Recorded E i W B V A (Menu.unary i A (act V x)) := by
  let z := one E i
  let f := use s.basis.small s.data s.decode x₀
  let q := funLam z s.data (f.pull z.drop)
  let e := tagBeta s.data z q
  refine ⟨singleAt s.data f,h.change e.rev,?_⟩
  intro Y L m j r j₀
  let u := j₀.conv (e.pull r)
  let b := tagged (s.data.wk r) (z.wk r) (q.pull r) u
  let c := Script.beta (z.wk r) ((s.data.wk z.drop).wk (r.pair z))
    ((f.pull z.drop).pull (r.pair z)) u
  exact ⟨_,x₀.pull r,(b.thenEq c).rev⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原生名字外给任一元问题、二元关系和逐点析取。整批输入在同一份签名中回收。 -/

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

structure Inputs (E : Base X) (i : Nat) (M : Room X) (f g h y : Obj X) : Prop where
  old : TermAt E f (line (Name i (localNames i M)) (localNames i M))
  ask : TermAt E g (line (Name i (localNames i M))
    (line (Name i (localNames i M)) (localNames i M)))
  join : TermAt E h (line (localNames i M) (line (localNames i M) (localNames i M)))
  empty : TermAt E y (localNames i M)

structure Loaded (E : Base X) (i : Nat) (M : Room X) (W A C f g h y : Obj X) : Prop where
  old : Scoped E i M W A C (Name i (localNames i M)) f
  ask : ScopedPair E i M W A A C (Name i (localNames i M)) (Name i (localNames i M)) g
  join : ScopedPair E i M W C C C (localNames i M) (localNames i M) h
  empty : Hull.Has E (localNames i M) W C y

variable {j₀ : Obj X}
theorem Inputs.pull (c : Inputs E i M f g j₀ y) (r : Arrow L E m) :
    Inputs L i (M.to m) (f ∘ m) (g ∘ m) (j₀ ∘ m) (y ∘ m) :=
  ⟨c.old.pull r,c.ask.pull r,c.join.pull r,c.empty.pull r⟩

theorem Loaded.pull (c : Loaded E i M W A C f g j₀ y) (r : Arrow L E m) :
    Loaded L i (M.to m) (W ∘ m) (A ∘ m) (C ∘ m)
      (f ∘ m) (g ∘ m) (j₀ ∘ m) (y ∘ m) := by
  obtain ⟨_,s,z⟩ := c.empty
  exact ⟨Scoped.pull c.old r,ScopedPair.pull c.ask r,ScopedPair.pull c.join r,
    ⟨_,s.pull r,z.pull r⟩⟩

theorem Slots.load (p : Slots E i O (localNames i M) T B A C D) (h : Inputs E i M f g j₀ y) :
    Code E i O (fun L m W z =>
      Loaded L i (M.to m) W (answers (A ∘ m) z) (answers (C ∘ m) z)
        (f ∘ m) (g ∘ m) (j₀ ∘ m) (y ∘ m)) := by
  obtain ⟨_,a⟩ := p.title
  obtain ⟨_,c⟩ := p.entry
  let k := Code.both p.output (Code.unary a c h.old) (Code.binary a a c h.ask)
  let q := Code.both p.output (Code.binary c c c h.join) (Code.birth c h.empty)
  refine (Code.both p.output k q).deduce ?_
  intro Y L m W z _ _ u
  obtain ⟨⟨a₀,b₀⟩,c₀,t₀⟩ := u (.refl _)
  exact ⟨a₀,b₀,c₀,t₀⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 世界、条件、守卫和响应程序统一登记，原域服务仍对实际回投生效。 -/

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

structure Atlas (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Row X) (T : Obj X) (b : Field (X × Term)) (l : Family X)
    (W B A C D : Obj X) (R : Rate X) : Prop
    extends Logbook E i M a π T b l W B A C D R where
  stages : Charges E i M a π T b W B C D
  parts : Split E i M W B C
  widths : FiniteWidths E i W B

theorem Atlas.pull (h : Atlas E i M a π T b₀ l₀ W B A C D R) (r : Arrow L E m) :
    Atlas L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (l₀ ∘ changed m) (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (rateAt R m) :=
  ⟨h.toLogbook.pull r,h.stages.pull r,Split.pull h.parts r,h.widths.pull r⟩

theorem Slots.atlas (p : Slots E i O (localNames i M) T B A C D)
    (k : Display E i a T b₀ l₀) (s : Ground E i a) (v : View E i i M a.room π)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R) :
    Code E i O (fun L m W y =>
      Atlas L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m)
        W (answers (B ∘ m) y) (answers (A ∘ m) y) (answers (C ∘ m) y) (answers (D ∘ m) y)
        (rateAt R m)) := by
  obtain ⟨_,q⟩ := p.branch
  let h := Code.both p.output (p.log k s v r) (p.charges k s.toInOrder v)
  let t := Code.both p.output (p.splitAt v.source) (Code.widths q)
  refine (Code.both p.output h t).deduce ?_
  intro Y L m W z _ _ u
  obtain ⟨⟨a₀,b₀⟩,c₀,t₀⟩ := u (.refl _)
  exact ⟨a₀,b₀,c₀,t₀⟩

theorem makeAtlas (s : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (k : Inputs E i M f g u y) :
    ∃ T b o W B A C D, Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t := by
  obtain ⟨T,b,o,h⟩ := display s.toInOrder
  obtain ⟨_,l,_⟩ := h.embed (.refl _) s (.unit s.toInOrder)
  let d := (localWords v.source).syntaxTy
  obtain ⟨O,B,A,C,D,p⟩ := Slots.allocate (names d) h.form (emptyAt d) l
  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,j⟩ := p.title
  let z := Code.both p.output (p.atlas h s v r)
    (Code.both p.output (p.load k) (Code.record a₀ j p₀))
  obtain ⟨_,_,_,e⟩ := z.derive p.output
  exact ⟨_,_,_,_,_,_,_,_,e (.refl _)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 单点名单计算式。每个实地址只需一次给出对应守卫的真值便可排除拒绝。 -/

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
open Place.Registry (up forget)

def onlyOne (i : Nat) (W x : Obj X) :=
  Menu.unary i (deck i W) (act (printCard i W) x)

variable (s : Branches E i W B A C (localNames i M)) (t₀ : TermAt E f (line W W))
  (x₀ : TermAt E x W)
include s t₀ x₀

theorem oneHit (k : View E i i M N π) (w₀ : Here E N w)
    (h : Has E (reject i M N π (deck i W) (issue i W C f) (onlyOne i W x)) w) :
    Has E (Place.no N (meaning i M N π (act C (act f x)))) w := by
  let d := s.base.menuType
  let y := use s.base.small d.data d.decode x₀
  let y₀ := singleAt d.data y
  let a := singleHit d.data y
  let r := Registering.take k d.data (s.issueAt t₀) y₀ w₀ h a.1
  let u := itemAt d.data y₀ a.1
  let c := arrowEq d.data s.form (s.issueAt t₀).same u (a.2.thenEq (s.base.printBeta x₀))
  let z := Place.Registry.plus (j:=i+1) s.base.small x₀
  let j := s.issueBeta t₀ z
  let p := project s.base.small (one E (i+1)) z
  let e := arrowEq s.base.small s.base.small t₀.same p
    (Place.Registry.retract (j:=i+1) s.base.small x₀)
  let b := arrowEq s.base.small s.form s.expr.same (use s.base.small s.base.small t₀ p) e
  exact (Registering.change k (use d.data s.form (s.issueAt t₀) u)
    (use s.base.small s.form s.expr (use s.base.small s.base.small t₀ x₀))
      ((c.thenEq j).thenEq b) w₀).mp r

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 对全部实际登记的回投，有一个候选在激活处现场满足，即可由宽一的实登名单产生终结。 -/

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

def ActiveHere (E : Base X) (i : Nat) (M : Room X) (d : Field X)
    (π H : Row X) (T : Obj X) (b : Field (X × Term)) (W D x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y} {σ : Row Y} {v : Obj Y},
    Arrow L E m → TermAt L j (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) j →
    Projection L i (d.to m) (component b m j) σ → Here L (component b m j).room v →
    Has L (H ∘ m) (atW σ v) →
      Has L (meaning i (M.to m) (component b m j).room (raw σ (π ∘ m)) (x ∘ m)) v

theorem Atlas.hit (c : Atlas E i M a π T b₀ l₀ W B A C D R)
    (p : Projection E i a d σ) (z : TermAt E f (line W W))
    (h : Fits E d.room i H) (w : Travels E d.room H)
    (x₀ : TermAt E x W)
    (k : ActiveHere E i M d (raw σ π) H T b₀ W D (act C (act f x))) :
    last i M d (raw σ π) H T b₀ W B C D f E id := by
  refine c.toLogbook.fromHere p z h w ?_
  intro Y L m y l r y₀ y₁ u
  let j := c.pull r
  let v := u.obeys.dst
  let e := Extend.refl v
  let s := j.names.base.menuType.single j.widths.one (x₀.pull r)
  refine ⟨y,_,_,_,y₀,y₁,e,s,?_⟩
  intro Z K n t q t₀ z₀ n₀
  let b := r.comp q
  let c₀ := c.pull b
  let U₀ := (u.obeys.compose e.link.obeys).pull q
  let a₁ := (c₀.original.compose (p.pull b).view).compose U₀.view
  let v₀ := c₀.names.toBranches
  let g := use v₀.base.small v₀.form v₀.expr
    (use v₀.base.small v₀.base.small (z.pull b) (x₀.pull b))
  unfold Registering.checks at n₀
  rw [moveReject] at n₀
  obtain ⟨r₀,r₁,r₂⟩ := y₁
  refine a₁.target.against (fixed (Guard.along a₁) g).typed t₀
    (oneHit v₀ (z.pull b) (x₀.pull b) a₁ t₀ n₀) ?_
  exact k b (y₀.pull q) ⟨_,r₁.pull q,r₂.pull q⟩ U₀ t₀ z₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 内场前进所用的逐点蕴涵。基础语境的下一次开放代换保留在量词之下。 -/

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

def Binds (E : Base X) (N : Room X) (P Q : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (N.to m) v → Has L (P ∘ m) v → Has L (Q ∘ m) v

variable {P₀ Q₀ P₁ : Row X}

theorem Binds.pull (c : Binds E N P₀ Q₀) (r : Arrow L E m) :
    Binds L (N.to m) (P₀ ∘ m) (Q₀ ∘ m) := fun h => c (r.comp h)
theorem Binds.compose (s : Binds E N P₀ Q₀) (t : Binds E N Q₀ P₁) :
    Binds E N P₀ P₁ := fun r v h => t r v (s r v h)
theorem Binds.stay : Binds E N P₀ P₀ := fun _ _ p => p

def bindsAt (N : Room X) (P Q : Row X) : Question X :=
  fun L m => Binds L (N.to m) (P ∘ m) (Q ∘ m)

theorem sayBinds (s : Site E i N) (h : Fits E N i P₀) (k : Fits E N i Q₀) :
    Say E i (bindsAt N P₀ Q₀) := by
  let j := s.points
  let l := Say.arrow (Say.embody (h j.drop j.var)) (Say.embody (k j.drop j.var))
  refine (Say.each j l (.refl)).congr ?_
  intro Y L m r
  constructor
  · intro c Z K n v b v₀
    exact c b v₀ (.refl K)
  · intro c Z K n v b v₀ U J u e
    exact c (b.comp e) (v₀.pull e)

def Forwards (E : Base X) (i : Nat) (M N : Room X) (π : Row X)
    (C f g W : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (W ∘ m) →
    Binds L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (act (C ∘ m) (act (f ∘ m) t)))
      (meaning i (M.to m) (N.to m) (π ∘ m) (act (C ∘ m) (act (g ∘ m) t)))

theorem Branches.code (u : Branches E i W B A C (localNames i M))
    (j : TermAt E f (line W W)) (z : TermAt E x W) :
    TermAt E (act C (act f x)) (localNames i M) :=
  use u.base.small u.form u.expr (use u.base.small u.base.small j z)

theorem remap (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Say E i (fun L m => Binds L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) (N.to m) (π ∘ m) (y ∘ m))) := by
  let r := Guard.along s
  let c := sayBinds (P₀:=meaning i M N π x) (Q₀:=meaning i M N π y)
    s.target (fixed r x₀).typed (fixed r y₀).typed
  refine c.congr ?_
  intro Y L m v
  unfold bindsAt
  rw [meaningMove,meaningMove]

theorem sayForwards (s : View E i i M N π)
    (b : Branches E i W B A C (localNames i M))
    (u : TermAt E f (line W W)) (v : TermAt E g (line W W)) :
    Say E i (fun L m => Forwards L i (M.to m) (N.to m) (π ∘ m)
      (C ∘ m) (f ∘ m) (g ∘ m) (W ∘ m)) := by
  let k := b.base.small
  let x := b.pull k.drop
  let t := remap (s.pull k.drop) (x.code (u.pull k.drop) k.var) (x.code (v.pull k.drop) k.var)
  refine (Say.each k t (.refl)).congr ?_
  intro Y L m r
  exact Iff.rfl

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 表扩张只问已登记年龄的所有实际回投。依赖的量词仍在小层。 -/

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

def readAcross (i : Nat) (M : Room X) (π : Row X) (W C f g : Obj X) : Report X :=
  fun L m e t => Forwards L i (M.to m) e.room (raw (eval t) (π ∘ m))
      (C ∘ m) (f ∘ m) (g ∘ m) (W ∘ m)

def Expands (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Row X)
    (b : Field (X × Term)) (W C D f g : Obj X) :=
  everyAge i a b D W (readAcross i M π W C f g) E id

theorem Expands.pull (p : Expands E i M a π b₀ W C D f g) (r : Arrow L E m) :
    Expands L i (M.to m) (a.to m) (π ∘ m) (b₀.to (changed m)) (W ∘ m) (C ∘ m)
      (D ∘ m) (f ∘ m) (g ∘ m) := by
  intro Z K n t u h t₀ l
  exact p (r.comp h) t₀ l

theorem Expands.stay : Expands E i M a π b₀ W C D f f := by
  intro Y L m z g _ _ _ Z K n t _ _
  exact Binds.stay

theorem Expands.compose (p : Expands E i M a π b₀ W C D f g)
    (q : Expands E i M a π b₀ W C D g v) :
    Expands E i M a π b₀ W C D f v := by
  intro Y L m z g r z₀ l Z K n t h t₀
  exact Binds.compose (p r z₀ l h t₀) (q r z₀ l h t₀)

theorem Logbook.sayExpansion (c : Logbook E i M a π T b₀ l₀ W B A C D R)
    (u : TermAt E f (line W W)) (v : TermAt E g (line W W)) :
    Say E i (fun L m => Expands L i (M.to m) (a.to m) (π ∘ m) (b₀.to (changed m))
      (W ∘ m) (C ∘ m) (D ∘ m) (f ∘ m) (g ∘ m)) := by
  suffices j : Say E i (everyAge i a b₀ D W (readAcross i M π W C f g))
      from j.congr (fun _ => .rfl)
  refine smallLinks c.display c.home.toInOrder c.names.base.small c.ages ?_
  intro Y L m x z r _ k
  let d := c.pull r
  exact (sayForwards (d.original.compose k.obeys.view) d.names.toBranches
    (u.pull r) (v.pull r)).congr (fun _ => .rfl)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从条款登记的显式投影回到语义投影。只用投影逐点互达，条件沿方向前进。 -/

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

theorem Forwards.pull (p : Forwards E i M N π C f g W) (r : Arrow L E m) :
    Forwards L i (M.to m) (N.to m) (π ∘ m) (C ∘ m) (f ∘ m) (g ∘ m) (W ∘ m) :=
  fun j => p (r.comp j)

theorem Forwards.swap (p : Forwards E i M N π C f g W)
    (s : View E i i M N π) (v : View E i i M N σ)
    (l : Parallel E M N π σ)
    (b : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W)) :
    Forwards E i M N σ C f g W := by
  intro Y L m x r x₀ Z K n y k y₀
  let j := b.pull r
  let a := parallelMeaning (s.pull r) (v.pull r) (l.pull r) (j.code (f₀.pull r) x₀)
  let c := parallelMeaning (s.pull r) (v.pull r) (l.pull r) (j.code (g₀.pull r) x₀)
  exact fun h => (c k y₀).mp (p r x₀ k y₀ ((a k y₀).mpr h))

theorem Expands.atProjection (p : Expands E i M a π b₀ W C D f g)
    (s : View E i i M a.room π)
    (b : Branches E i W B A C (localNames i M))
    (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
    (x₀ : TermAt E x W) (k : Projection E i a (age b₀ D id x) σ) :
    Forwards E i M (age b₀ D id x).room (raw σ π) C f g W := by
  let h := k.asLink
  let v := eqPass k.src.site h.obeys.view.maps k.view.maps
    (expandGraph k.src.site k.dst.site k.view.maps)
  intro Y L m t r t₀ Z K n y z y₀ k₀
  exact Forwards.swap (p (.refl E) x₀ h) (s.compose h.obeys.view) (s.compose k.view)
    (v.aim s h.obeys.view.maps k.view.maps) b f₀ g₀ r t₀ z y₀ k₀

theorem Binds.refusal {P₀ P₁ : Row X}
    (p : Binds E M P₀ P₁) (s : Site E i M)
    (l : Fits E M i P₀) (k : Fits E M i P₁)
    (t : Here E M x) (u : Has E (Place.no M P₁) x) :
    Has E (Place.no M P₀) x := by
  refine s.dismiss l t ?_
  intro Y L m y r y₀ v h
  exact (s.pull r).refute (k.pull r) (t.pull r) (u.pull r) y₀ v (p r y₀ h)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 逐个登记候选的蕴涵，反向搬运同一名单的整体拒绝。 -/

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

theorem refuseMenu
    (l : View E i i M N π) (k : Form E A (i+1))
    (f₀ : TermAt E f (question i M A)) (g₀ : TermAt E g (question i M A))
    (t₀ : Here E N t) (q₀ : Ready E i A q)
    (d : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → TermAt L v (A ∘ m) →
      Has L (Place.no (N.to m) (meaning i (M.to m) (N.to m) (π ∘ m) (act (g ∘ m) v))) (t ∘ m) →
      Has L (Place.no (N.to m) (meaning i (M.to m) (N.to m) (π ∘ m) (act (f ∘ m) v))) (t ∘ m))
    (h : Has E (reject i M N π A g q) t) : Has E (reject i M N π A f q) t := by
  refine Registering.introduce l k f₀ q₀ t₀ ?_
  intro Y L m x r x₀
  have e := h.pull r
  change Has L (reject i M N π A g q ∘ m) _ at e
  rw [moveReject] at e
  exact d r (itemAt (k.wk r) (q₀.pull r) x₀)
    (Registering.take (l.pull r) (k.wk r) (g₀.pull r) (q₀.pull r) (t₀.pull r) e x₀)

variable (s : Branches E i W B A C (localNames i M))
  (f₀ : TermAt E f (line W W)) (g₀ : TermAt E g (line W W))
  (j₀ : Forwards E i M N π C f g W)
  (k : View E i i M N π) (t₀ : Here E N t)
include s f₀ g₀ j₀ k t₀

theorem Forwards.oneNo (v₀ : TermAt E v (deck i W))
    (h : Has E (Place.no N (meaning i M N π (act (issue i W C g) v))) t) :
    Has E (Place.no N (meaning i M N π (act (issue i W C f) v))) t := by
  let b := s.base.menuType
  let a := project s.base.small (one E (i+1)) v₀
  let u := use b.data s.form (s.issueAt f₀) v₀
  let w := use b.data s.form (s.issueAt g₀) v₀
  let q := (Registering.change k w (s.code g₀ a) (s.issueBeta g₀ v₀) t₀).mp h
  refine (Registering.change k u (s.code f₀ a) (s.issueBeta f₀ v₀) t₀).mpr ?_
  exact Binds.refusal (j₀ (.refl E) a) k.target (fixed (Guard.along k) (s.code f₀ a)).typed
    (fixed (Guard.along k) (s.code g₀ a)).typed t₀ q

omit s f₀ g₀ j₀ k t₀ in
theorem issueMove (i : Nat) (W C f : Obj X) (m : Y → X) :
    issue i W C f ∘ m = issue i (W ∘ m) (C ∘ m) (f ∘ m) := rfl

theorem Forwards.backward (q₀ : Ready E i (deck i W) q)
    (h : Has E (reject i M N π (deck i W) (issue i W C g) q) t) :
    Has E (reject i M N π (deck i W) (issue i W C f) q) t := by
  let b := s.base.menuType
  refine refuseMenu k b.data (s.issueAt f₀) (s.issueAt g₀) t₀ q₀ ?_ h
  intro Y L m v r v₀ e
  rw [issueMove] at e ⊢
  exact Forwards.oneNo (M:=M.to m) (N:=N.to m) (π:=π ∘ m) (v:=v) (s.pull r) (f₀.pull r) (g₀.pull r) (Forwards.pull j₀ r) (k.pull r)
    (t₀.pull r) v₀ e

end Dates
end Survey
end Place

end IIR.Mahlo

end

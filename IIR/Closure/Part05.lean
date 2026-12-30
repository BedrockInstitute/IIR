import IIR.Closure.Part04

set_option autoImplicit false

section
/-! 同一投影上，任意已登记守卫均可在任意登记年龄缴付全部重读所需的覆盖。 -/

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

def Reminder (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Row X) (T : Obj X) (b : Field (X × Term)) (W D C : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u t f : Obj Y},
    Arrow L E m → TermAt L u (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) u →
    TermAt L t (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) t →
    Link L i (a.to m) (component b m t) f →
      Remembered L i (M.to m) (component b m t) (raw (eval f) (π ∘ m))
        (T ∘ m) (b.to (changed m)) (W ∘ m) (D ∘ m) u

theorem Code.remember (v : Port E i O (localNames i M) C x) (j : Port E i O T D y)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W z => Reminder L i (M.to m) (a.to m) (π ∘ m)
      (T ∘ m) (b₀.to (changed m)) W (answers (D ∘ m) z) (answers (C ∘ m) z)) := by
  let s := v.target
  let d := j.target.wk s.drop
  let r := s.drop.comp d.drop
  let b := Code.rememberAt (j.pull r) (h.pull r)
    (h.atSite r d.var) (t.pull r) (u.pull r) (s.var.pull d.drop)
  refine (Code.prev v (Code.prev (j.pull s.drop) b)).deduce ?_
  intro Y L m W z _ _ h' Z K n u t f j t₀ w₀ z₀ z₁ g
  exact h' j t₀ w₀ z₀ z₁ g

theorem Slots.reminder (p : Slots E i O (localNames i M) T B A C D)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W z => Reminder L i (M.to m) (a.to m) (π ∘ m)
      (T ∘ m) (b₀.to (changed m)) W (answers (D ∘ m) z) (answers (C ∘ m) z)) := by
  obtain ⟨_,c⟩ := p.entry
  obtain ⟨_,v⟩ := p.whenAt
  exact Code.remember c v h t u

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 小域收取一整行已登记的守卫，所得语法为逐项拒绝。 -/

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

def Blocks (E : Base X) (i : Nat) (M : Room X) (W B C : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {I g : Obj Y}, Arrow L E m →
    (k : Form L I i) → Internal L i (W ∘ m) (B ∘ m) I →
    TermAt L g (line I (localNames i (M.to m))) →
    Hull.Each k (localNames i (M.to m)) (W ∘ m) (C ∘ m) g →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m)
      (plainFamily i (family i (M.pt ∘ m)) (bright i) I g)

theorem Code.plainRow (k : Port E i O (hold (U i)) B u)
    (q : Port E i O (localNames i M) C x) (s : Site E i M) :
    Code E i O (fun L m W z =>
      Blocks L i (M.to m) W (answers (B ∘ m) z) (answers (C ∘ m) z)) := by
  let a := k.target
  have j : Form a.bind Prod.snd i := a.var
  let b := q.pull a.drop
  let v := Hull.famTy b.target j
  let r := a.drop.comp v.drop
  let h := (localWords (s.pull r)).syntaxTy
  let l := j.wk v.drop
  let z := VTree.make h l (ignoreAt l h (alwaysOn (s.pull r)).typed) v.var
  let c := Code.prev k (Code.many b j (Code.birth (b.pull v.drop) z))
  refine c.deduce ?_
  intro Y L m W y _ _ e Z K n I g p₀ k₀ k₁ f₀ f₁
  exact e p₀ k₀ k₁ k₀ f₀ f₁

theorem Slots.blocks (p : Slots E i O (localNames i M) T B A C D) (s : Site E i M) :
    Code E i O (fun L m W z =>
      Blocks L i (M.to m) W (answers (B ∘ m) z) (answers (C ∘ m) z)) := by
  obtain ⟨_,j⟩ := p.branch
  obtain ⟨_,v⟩ := p.entry
  exact Code.plainRow j v s

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把按真实函数登记的重读证移到复合投影。只要求对应像点两向可达。 -/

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

theorem Understood.along (h : Understood E i M d e π t)
    (u : View E i i M d.room π) (v : View E i i M d.room σ)
    (j : View E i i d.room e.room unitRow)
    (p : Parallel E M d.room π σ) (k : TermAt E t (localNames i M)) :
    Understood E i M d e σ t := by
  intro Y L m q θ r g a₀
  let f := (j.pull r).compose a₀.view
  let s := u.pull r
  let z := v.pull r
  let y := k.pull r
  have p' : Parallel L (M.to m) q.room
      (raw θ (π ∘ m)) (raw θ (σ ∘ m)) :=
    ⟨fun n w => p.forward (r.comp n) (f.maps n w),
     fun n w => p.backward (r.comp n) (f.maps n w)⟩
  exact f.revise (h r g a₀) (fixed (Guard.along z) y)
    (fixed (Guard.along (z.compose f)) y)
    (fun c k => parallelMeaning s z (p.pull r) y c k)
    (fun c k => parallelMeaning (s.compose f) (z.compose f) p' y c k)

theorem Reminder.atProjection (h : Reminder E i M a π T b₀ W D C)
    (s : View E i i M a.room π) (f : TermAt E x (localNames i M))
    (l : Hull.Has E (localNames i M) W C x) (t₀ : TermAt E t T)
    (k : Hull.Has E T W D t) (p : Projection E i a (component b₀ id t) σ) :
    Remembered E i M (component b₀ id t) (raw σ π) T b₀ W D x := by
  let b := p.asLink
  obtain ⟨y,y₀,z,j,u⟩ := h (.refl _) f l t₀ k b
  let v := b.obeys.view
  let q := eqPass p.src.site v.maps p.view.maps (expandGraph p.src.site p.dst.site p.view.maps)
  exact ⟨y,y₀,z,j,Understood.along u (s.compose v) (s.compose p.view) j.down.view
    (q.aim s v.maps p.view.maps) f⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 布尔消去在开放语境中给出合取的两向读法。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable (s : Sense E i i F M D) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F)) (w₀ : Here E M w)
include s x₀ y₀ w₀

theorem byChoice (x₁ : Has E (formula i F M D x) w) (y₁ : Has E (formula i F M D y) w)
    (a₀ : TermAt E a (hold Write.bool)) :
    Has E (formula i F M D (act (chooseName i F x y) a)) w := by
  let c := s.choicesAt x₀ y₀
  let h := bit E
  let z := decode s
  let V : Family X := atW (Place.right (values i F M D ∘ Prod.fst)
    (act (chooseName i F x y ∘ Prod.fst) Prod.snd)) (next w)
  have e : Form h.bind V i :=
    (z.light h.drop (use (h.wk h.drop) (s.namesTy.wk h.drop) (c.pull h.drop) h.var)).typed.use
      (w₀.pull h.drop)
  refine Place.bySides e ?_ a₀
  intro r
  let t := use h s.namesTy c (sideAt E r)
  have b : TermAt E (if r then x else y) (Name i F) := by cases r <;> simp [x₀,y₀]
  have l : Has E (formula i F M D (if r then x else y)) w := by cases r <;> simp [x₁,y₁]
  exact l.byEq (z.guardEq t b (s.chooseNameBeta x₀ y₀ r) w₀).rev

end Mahlo.VTree.Guard

end IIR

end

section
/-! 合取的守卫码只用原小分枝与一次全称。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Place.Registry (pad up forget retract)
def options (i : Nat) (F x y : Obj X) :=
  spread 0 i (hold Write.bool) (chooseName i F x y)
def conjoin (i : Nat) (F t x y : Obj X) :=
  universal i F t (pad 0 i (hold Write.bool)) (options i F x y)

variable (s : Sense E i i F M D) (x₀ : TermAt E x (Name i F))
    (y₀ : TermAt E y (Name i F))
include s x₀ y₀

theorem optionsAt : TermAt E (options i F x y) (line (pad 0 i (hold Write.bool)) (Name i F)) :=
  spreadAt (bit E) s.namesTy (s.choicesAt x₀ y₀)

theorem conjoinAt (u : TermAt E t F) : TermAt E (conjoin i F t x y) (Name i F) :=
  universalAt s.syntaxTy u ((timesForm (bit E) (one E i)).level (Nat.zero_max _)) (optionsAt s x₀ y₀)

theorem atBoth (a₀ : TermAt E a (pad 0 i (hold Write.bool))) (w₀ : Here E M w)
    (x₁ : Has E (formula i F M D x) w) (y₁ : Has E (formula i F M D y) w) :
    Has E (formula i F M D (act (options i F x y) a)) w := by
  let c := s.choicesAt x₀ y₀
  let d := project (bit E) (one E i) a₀
  let o := use (timesForm (bit E) (one E i)) s.namesTy (optionsAt s x₀ y₀) a₀
  let e := spreadBeta (bit E) s.namesTy c a₀
  let r := (decode s).guardEq o (use (bit E) s.namesTy c d) e w₀
  exact (byChoice s x₀ y₀ w₀ x₁ y₁ d).byEq r.rev

theorem onSide (w₀ : Here E M w) (r : Bool)
    (h : Has E (gather (pad 0 i (hold Write.bool)) (hi (values i F M D) (options i F x y))) w) :
    Has E (formula i F M D (if r then x else y)) w := by
  let k := (timesForm (bit E) (one E i)).level (Nat.zero_max _)
  let c := s.choicesAt x₀ y₀
  let d := sideAt E r
  let a₀ := Registry.plus (j := i) (bit E) d
  let o := optionsAt s x₀ y₀
  let t := ((decode s).guards k o).apply w₀ h a₀
  let e := spreadBeta (bit E) s.namesTy c a₀
  let p := arrowEq (bit E) s.namesTy c.same (project (bit E) (one E i) a₀) (retract (bit E) d)
  have b : TermAt E (if r then x else y) (Name i F) := by cases r <;> simp [x₀,y₀]
  exact t.byEq ((decode s).guardEq (use k s.namesTy o a₀) b
    ((e.thenEq p).thenEq (s.chooseNameBeta x₀ y₀ r)) w₀)

theorem joined (p : Lit E F M D t) (w₀ : Here E M w) :
    Has E (formula i F M D (conjoin i F t x y)) w ↔
    Has E (formula i F M D x) w ∧ Has E (formula i F M D y) w := by
  let k := (timesForm (bit E) (one E i)).level (Nat.zero_max _)
  let o := optionsAt s x₀ y₀
  refine (every s p k o w₀).trans ?_
  constructor
  · intro h
    exact ⟨onSide s x₀ y₀ w₀ true h,onSide s x₀ y₀ w₀ false h⟩
  · rintro ⟨u,v⟩
    refine ((decode s).guards k o).bring w₀ ?_
    intro Y L m a r a₀
    change Has L (Place.right (values i F M D ∘ m) (act (options i F x y ∘ m) a)) _
    rw [valueMove]
    change Has L (Place.right (values i (F ∘ m) (M.to m) (D ∘ m))
        (act (options i (F ∘ m) (x ∘ m) (y ∘ m)) a)) _
    have h := u.pull r
    have z := v.pull r
    change Has L (Place.right (values i F M D ∘ m) (x ∘ m)) _ at h
    change Has L (Place.right (values i F M D ∘ m) (y ∘ m)) _ at z
    rw [valueMove] at h z
    exact atBoth (s.pull r) (x₀.pull r) (y₀.pull r) a₀ (w₀.pull r) h z

end Mahlo.VTree.Guard

end IIR

end

section
/-! 用局部公式表出开放断言，随任意进一步代入保真。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

structure Represents (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (x : Obj X) (P : Place.Row X) : Prop where
  code : TermAt E x (Name i F)
  row : Fixed E M i P
  reads : Equivalent E M (formula i F M D x) P

namespace Represents
variable (p : Represents E i F M D x P)
include p
theorem pull (r : Arrow L E m) :
    Represents L i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (P ∘ m) := by
  refine ⟨p.code.pull r,p.row.pull r,?_⟩
  rw [← move]
  intro Z K n v e h
  exact p.reads (r.comp e) h

theorem atPoint (w₀ : Here E M w) : Has E (formula i F M D x) w ↔ Has E P w :=
  p.reads (Arrow.refl _) w₀

variable (s : Sense E i i F M D)
include s

theorem recode (y₀ : TermAt E y (Name i F)) (h : EqAt E y x (Name i F)) :
    Represents E i F M D y P := by
  refine ⟨y₀,p.row,?_⟩
  intro Y L m v r v₀
  rw [move]
  let q := (decode (s.pull r)).guardEq (y₀.pull r) (p.code.pull r) (h.pull r) v₀
  exact Iff.trans ⟨fun z => z.byEq q,fun z => z.byEq q.rev⟩ ((p.pull r).atPoint v₀)

variable (h : Lit E F M D t)
include h

theorem not : Represents E i F M D (negate i F t x) (Place.no M P) := by
  refine ⟨negateAt s.syntaxTy h.typed p.code,p.row.flip s.site,?_⟩
  intro Y L m v r v₀
  rw [move,negateMove,noMove]
  let z := s.pull r
  let e := p.pull r
  exact (negative z (h.pull r) e.code v₀).trans
    (z.site.exchange (fixed z e.code).typed e.row.typed v₀ fun l w₀ => e.reads l w₀)

theorem and (q : Represents E i F M D y Q) :
    Represents E i F M D (conjoin i F t x y) (both i P Q) := by
  refine ⟨conjoinAt s p.code q.code h.typed,s.site.meetAt p.row q.row,?_⟩
  intro Y L m v r v₀
  rw [move]
  let u := p.pull r
  let z := q.pull r
  exact (joined (s.pull r) u.code z.code (h.pull r) v₀).trans
    ((and_congr (u.atPoint v₀) (z.atPoint v₀)).trans (paired u.row z.row v₀).symm)

end Represents
end Mahlo.VTree.Guard

end IIR

end

section
/-! 用原演算中的一个开放子项同时解释整族全称。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

structure Range (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I g : Obj X) (G : Grid X) : Prop where
  size : Form E I i
  terms : TermAt E g (line I (Name i F))
  atArg : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i (F ∘ m) (M.to m) (D ∘ m)
      (act (g ∘ m) a) (Place.right (G ∘ m) a)

namespace Range
variable {G : Grid X} (p : Range E i F M D I g G)
include p

theorem batch : Batch E M i i I G := ⟨p.size,fun r a₀ => (p.atArg r a₀).row⟩
theorem pull (r : Arrow L E m) :
    Range L i (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (g ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,p.terms.pull r,fun u => p.atArg (r.comp u)⟩

theorem exchange (r : Arrow L E m) {a v : Obj Y}
    (a₀ : TermAt L a (I ∘ m)) (v₀ : Here L (M.to m) v) :
    Has L (Place.right (hi (values i F M D) g ∘ m) a) v ↔
    Has L (Place.right (G ∘ m) a) v := by
  change Has L (Place.right (values i F M D ∘ m) (act (g ∘ m) a)) v ↔ _
  rw [valueMove]
  exact (p.atArg r a₀).atPoint v₀

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s
theorem atWorld (w₀ : Here E M w) :
    Has E (gather I (hi (values i F M D) g)) w ↔ Has E (gather I G) w := by
  let b := (decode s).guards p.size p.terms
  constructor
  · intro z
    exact p.batch.bring w₀ fun r a₀ => (p.exchange r a₀ (w₀.pull r)).mp
      ((b.pull r).apply (w₀.pull r) (z.pull r) a₀)
  · intro z
    exact b.bring w₀ fun r a₀ => (p.exchange r a₀ (w₀.pull r)).mpr
      ((p.batch.pull r).apply (w₀.pull r) (z.pull r) a₀)

include h
theorem all : Represents E i F M D (universal i F t I g) (gather I G) := by
  refine ⟨universalAt s.syntaxTy h.typed p.size p.terms,
    (p.batch.valid s.site).levelAt (Nat.max_self _),?_⟩
  intro Y L m v r v₀
  rw [move]
  let z := p.pull r
  exact (every (s.pull r) (h.pull r) z.size z.terms v₀).trans (z.atWorld (s.pull r) v₀)

end Range
end Mahlo.VTree.Guard

end IIR

end

section
/-! 存在以逐项否定、全称、再否定形成，保留原有的停止语义。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def implication (i : Nat) (F t x y : Obj X) :=
  negate i F t (conjoin i F t x (negate i F t y))
def witness (i : Nat) (F t I g : Obj X) :=
  negate i F t (universal i F t I (opposites i F t g))

variable (s : Sense E i i F M D) (h : Lit E F M D t)
include s h
theorem Represents.implies (p : Represents E i F M D x P) (q : Represents E i F M D y Q) :
    Represents E i F M D (implication i F t x y) (arrowTo i M P Q) :=
  (p.and s h (q.not s h)).not s h

variable {G : Grid X}
theorem Range.flip (p : Range E i F M D I g G) :
    Range E i F M D I (opposites i F t g) (denied M G) := by
  refine ⟨p.size,oppositesAt s.syntaxTy h.typed p.size p.terms,?_⟩
  intro Y L m a r a₀
  rw [substituted]
  let u := s.pull r
  let e := h.pull r
  let z := p.pull r
  let o := oppositesAt u.syntaxTy e.typed z.size z.terms
  exact ((p.atArg r a₀).not u e).recode u
    (use z.size u.namesTy o a₀) (opposite u.syntaxTy e.typed z.size z.terms a₀)

theorem Range.existsAt (p : Range E i F M D I g G) :
    Represents E i F M D (witness i F t I g) (someAt M I G) :=
  ((p.flip s h).all s h).not s h

end Mahlo.VTree.Guard

end IIR

end

section
/-! 开放分枝在通用指标处成项。实例化只用原判断计算。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

abbrev Panel (X : Type) := X → Term → Term
def atIndex (B : Panel X) (a : Obj X) : Obj X := fun q => B q (a q)
def assemble (B : Panel X) : Obj X := fun q => lam (B q)

structure Indexed (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I : Obj X) (B : Panel X) (G : Grid X) : Prop where
  size : Form E I i
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (B ∘ m) a) (Place.right (G ∘ m) a)

namespace Indexed
variable {B : Panel X} {G : Grid X} (p : Indexed E i F M D I B G)
include p

theorem pull (r : Arrow L E m) :
    Indexed L i (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (B ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,fun u => p.item (r.comp u)⟩

variable (s : Sense E i i F M D)
include s

theorem range : Range E i F M D I (assemble B) G := by
  let k := p.size
  let b := (p.item k.drop k.var).code
  have q : TermAt E (assemble B) (line I (Name i F)) := funLam k s.namesTy b
  refine ⟨k,q,?_⟩
  intro Y L m a r a₀
  let h := k.wk r
  let u := s.pull r
  let e := ((p.pull r).item h.drop h.var).code
  exact (p.item r a₀).recode u (use h u.namesTy (q.pull r) a₀)
    (Script.beta h (u.namesTy.wk h.drop) e a₀)

end Indexed
end Mahlo.VTree.Guard

end IIR

end

section
/-! 对子名逐个读取守卫，把门和条件的合取汇成有界存在。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def applied (g : Obj X) : Panel X := fun q a => g q ⬝ a
def together (i : Nat) (F t : Obj X) (A B : Panel X) : Panel X :=
  fun q a => conjoin i (next F) (next t) (Function.uncurry A) (Function.uncurry B) (q,a)
def boundedSome (i : Nat) (F t I : Obj X) (A B : Panel X) :=
  witness i F t I (assemble (together i F t A B))

theorem conjoinMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    conjoin i F t x y ∘ m = conjoin i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := rfl

theorem togetherAt (i : Nat) (F t : Obj X) (A B : Panel X) (a : Obj X) :
    atIndex (together i F t A B) a =
      conjoin i F t (atIndex A a) (atIndex B a) := by
  exact conjoinMove i (next F) (next t) (Function.uncurry A) (Function.uncurry B)
    (fun q => (q,a q))

theorem splitGuard (i : Nat) (G H : Grid X) (a : Obj X) :
    Place.right (guardPair i G H) a = both i (Place.right G a) (Place.right H a) := rfl

variable (s : Sense E i i F M D) (h : Lit E F M D t)
variable {A B : Panel X} {G H : Grid X}
include s

theorem identity (x₀ : TermAt E x (Name i F)) :
    Represents E i F M D x (formula i F M D x) :=
  ⟨x₀,fixed s x₀,by intro _ _ _ _ _ _; exact Iff.rfl⟩

theorem gatesRead (k : Form E I i) (f₀ : TermAt E f (line I (Name i F))) :
    Indexed E i F M D I (applied f) (hi (values i F M D) f) := by
  refine ⟨k,?_⟩
  intro Y L m a r a₀
  rw [hiMove,valueMove]
  exact identity (s.pull r) (use (k.wk r) (s.namesTy.wk r) (f₀.pull r) a₀)

include h
theorem Indexed.conjunction (p : Indexed E i F M D I A G) (q : Indexed E i F M D I B H) :
    Indexed E i F M D I (together i F t A B) (guardPair i G H) := by
  refine ⟨p.size,?_⟩
  intro Y L m a r a₀
  change Represents L i (F ∘ m) (M.to m) (D ∘ m)
    (atIndex (together i (F ∘ m) (t ∘ m) (A ∘ m) (B ∘ m)) a)
    (Place.right (guardPair i (G ∘ m) (H ∘ m)) a)
  rw [togetherAt,splitGuard]
  exact (p.item r a₀).and (s.pull r) (h.pull r) (q.item r a₀)

theorem Indexed.some (p : Indexed E i F M D I A G) (q : Indexed E i F M D I B H) :
    Represents E i F M D (boundedSome i F t I A B) (someAt M I (guardPair i G H)) :=
  ((p.conjunction s h q).range s).existsAt s h

end Mahlo.VTree.Guard

end IIR

end

section
/-! 在任意两族小分枝之间表达有守卫的逐项匹配。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

abbrev Array₂ (X : Type) := X → Term → Term → Term
def rowAt (B : Array₂ X) (a : Obj X) : Panel X := fun q => B q (a q)
def reverse (B : Array₂ X) : Array₂ X := fun q a b => B q b a

def matchAt (i : Nat) (F t J : Obj X) (A B : Panel X) (R : Array₂ X) : Panel X :=
  fun q a => implication i (next F) (next t) (Function.uncurry A)
    (boundedSome i (next F) (next t) (next J) (B ∘ Prod.fst) (Function.uncurry R)) (q,a)

def matching (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X) :=
  universal i F t I (assemble (matchAt i F t J A B R))

def agreeing (i : Nat) (F t I J : Obj X) (A B : Panel X) (R : Array₂ X) :=
  conjoin i F t (matching i F t I J A B R) (matching i F t J I B A (reverse R))

theorem implicationMove (i : Nat) (F t x y : Obj X) (m : Y → X) :
    implication i F t x y ∘ m = implication i (F ∘ m) (t ∘ m) (x ∘ m) (y ∘ m) := rfl

theorem matchHere (i : Nat) (F t J : Obj X) (A B : Panel X) (R : Array₂ X)
    (m : Y → X) (a : Obj Y) :
    atIndex (matchAt i F t J A B R ∘ m) a =
      implication i (F ∘ m) (t ∘ m) (atIndex (A ∘ m) a)
        (boundedSome i (F ∘ m) (t ∘ m) (J ∘ m) (B ∘ m) (rowAt (R ∘ m) a)) :=
  implicationMove i (next F) (next t) (Function.uncurry A)
    (boundedSome i (next F) (next t) (next J) (B ∘ Prod.fst) (Function.uncurry R))
    (fun q => (m q,a q))

theorem requiredHere (i : Nat) (M : Room X) (J : Obj X) (G H : Grid X) (C : Place.Matrix X)
    (m : Y → X) (a : Obj Y) :
    Place.right (requireMatch i M J G H C ∘ m) a =
      arrowTo i (M.to m) (Place.right (G ∘ m) a)
        (someAt (M.to m) (J ∘ m) (guardPair i (H ∘ m) (slice (C ∘ m) a))) := rfl

structure Entries (E : Base X) (i : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I J : Obj X) (R : Array₂ X) (C : Place.Matrix X) : Prop where
  entry : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
    Arrow L E m → TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    Represents L i (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (rowAt (R ∘ m) a) b) (Place.right (slice (C ∘ m) a) b)

namespace Entries
variable {J : Obj X} {A B : Panel X} {R : Array₂ X} {C : Place.Matrix X}
variable {G H : Grid X} (p : Entries E i F M D I J R C)
include p

theorem pull (r : Arrow L E m) :
    Entries L i (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (J ∘ m) (R ∘ m) (C ∘ m) :=
  ⟨fun l => p.entry (r.comp l)⟩

theorem switch : Entries E i F M D J I (reverse R) (turn C) :=
  ⟨fun r b₀ a₀ => p.entry r a₀ b₀⟩

theorem fromRow (k : Form E J i) (a₀ : TermAt E a I) :
    Indexed E i F M D J (rowAt R a) (slice C a) :=
  ⟨k,fun r b₀ => p.entry r (a₀.pull r) b₀⟩

variable (s : Sense E i i F M D) (h : Lit E F M D t)
    (l : Indexed E i F M D I A G) (r : Indexed E i F M D J B H)
include s h l r
theorem pairs : Indexed E i F M D I (matchAt i F t J A B R) (requireMatch i M J G H C) := by
  refine ⟨l.size,?_⟩
  intro Y L m a u a₀
  rw [matchHere,requiredHere]
  let c := (p.pull u).fromRow (r.size.wk u) a₀
  exact (l.item u a₀).implies (s.pull u) (h.pull u) ((r.pull u).some (s.pull u) (h.pull u) c)

theorem covers : Represents E i F M D (matching i F t I J A B R) (coversEach i M I J G H C) :=
  ((p.pairs s h l r).range s).all s h

theorem compared : Represents E i F M D (agreeing i F t I J A B R) (compareAt i M I J G H C) :=
  (p.covers s h l r).and s h (p.switch.covers s h r l)

end Entries
end Mahlo.VTree.Guard

end IIR

end

import IIR.Reflection.Part08

set_option autoImplicit false

section
/-! 读取任意已有守卫，不要求它字面上以构造子开头。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {G H G' H' : Grid X}
def SameGrid (E : Base X) (M : Room X) (I : Obj X) (G H : Grid X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v a : Obj Y⦄,
    Arrow L E m → Here L (M.to m) v → TermAt L a (I ∘ m) →
    (Has L (Place.right (G ∘ m) a) v ↔ Has L (Place.right (H ∘ m) a) v)

theorem Reject.change {J : Obj X} (h : Same E I J i) (g : SameGrid E M J G G')
    (p : SameGrid E M J H H') : Reject E M I G H w ↔ Reject E M J G' H' w := by
  constructor
  · intro q Y L m v a r v₀ j a₀ y z
    exact q r v₀ j (a₀.conv (h.pull r).rev) ((g r v₀ a₀).mpr y) ((p r v₀ a₀).mpr z)
  · intro q Y L m v a r v₀ j a₀ y z
    let b := a₀.conv (h.pull r)
    exact q r v₀ j b ((g r v₀ b).mp y) ((p r v₀ b).mp z)

theorem sameAfter {J : Obj X} {b : Obj X}
    (k : Form E I i) (h : Form E J (i+1)) (u : Site E i M)
    (f₀ : TermAt E f (line J (family i M.pt)))
    (b₀ : TermAt E b (line (Registry.pad i (i+1) I) J)) :
    SameGrid E M I (hi (words M) (restrict i (i+1) I (Grove.moves f b)))
      (hi (hi (words M) f) (restrict i (i+1) I b)) := by
  intro Y L m v a r v₀ a₀
  let z := k.wk r
  let t := u.pull r
  let l := h.wk r
  let c := timesForm z (one L (i+1))
  let h₀ := famTy t.points
  let d := f₀.pull r
  let g := b₀.pull r
  let p := compose c l h₀ d g
  let y := Registry.plus (j := i+1) z a₀
  let a₁ := use z l (restrictAt z l g) a₀
  let eq := arrowEq l h₀ d.same a₁ (restrictBeta z l g a₀)
  let bet := ((restrictBeta z h₀ p a₀).thenEq (composeBeta c l h₀ d g y)).thenEq eq.rev
  exact equalWords t (use z h₀ (restrictAt z h₀ p) a₀) bet v₀

variable (s : Sense E i i F M D)
include s

theorem descend (x₀ : TermAt E x (Name i F)) :
    SameGrid E M (Ix i F x) (hi (words M) (nested i F M D x))
      (hi (values i F M D) (child i F x)) := by
  exact sameAfter (size s.syntaxTy x₀) s.namesTy s.site (interpretAt s) (tailAt s.syntaxTy x₀)

theorem casesOf (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D x) w ↔
      Reject E M (Ix i F x) (lantern i F D x) (hi (values i F M D) (child i F x)) w := by
  let z := size s.syntaxTy x₀
  let t := (localWords s.site).guards z (nestedAt s x₀)
  refine (expand s x₀ w₀).trans ((criterion s.site (s.lights x₀) t w₀).trans ?_)
  exact Reject.change z.same (fun {_ _ _ _ _} _ _ _ => Iff.rfl) (descend s x₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 任意小族给出一条命题。对每个允许到达的位置，原子与对应子式不可同时成立。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

theorem congruent {J : Obj X} (s : Sense E i i F M D) (h : Form E J i)
    (a₀ : TermAt E f (line J F)) (b₀ : TermAt E g (line J F))
    (p : EqAt E f g (line J F)) : SameGrid E M J (hi D f) (hi D g) := by
  intro Y L m v u r v₀ u₀
  let t := s.pull r
  let l := h.wk r
  let A := t.syntaxTy
  let e := t.guardEq (use l A (a₀.pull r) u₀) (use l A (b₀.pull r) u₀)
    (arrowEq l A (p.pull r) u₀ u₀.same) v₀
  exact ⟨fun r => r.byEq e,fun r => r.byEq e.rev⟩

variable (s : Sense E i i F M D)
include s

theorem nodeRule (k : Form E I i) (p : TermAt E f (line I F))
    (u : TermAt E g (line I (Name i F))) (w₀ : Here E M w) :
    Has E (formula i F M D (node i F I f g)) w ↔
      Reject E M I (hi D f) (hi (values i F M D) g) w := by
  let h := s.syntaxTy
  let z₀ := make h k p u
  let e := sizeBeta h k p u
  let u₀ := size h z₀
  let t₀ := (gates h z₀).conv (funEq u₀ e h.same)
  let t₁ := (children h z₀).conv (funEq u₀ e s.namesTy.same)
  exact (casesOf s z₀ w₀).trans (Reject.change e
    (congruent s k t₀ p (gatesBeta h k p u))
    (congruent (decode s) k t₁ u (childBeta h k p u)))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 空名字为真，单枝同时否定一个原子和一个已有命题。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def denyBoth (i : Nat) (F f x : Obj X) :=
  node i F (hold (unit i)) (simple f) (simple x)

theorem ignoreAt {A B b : Obj X} {j l : Nat} (h : Form E A j) (v : Form E B l)
    (p : TermAt E b B) : TermAt E (simple b) (line A B) :=
  funLam h v (p.pull h.drop)

theorem pairAt (h : Form E F (i+1)) (p : TermAt E f F) (u : TermAt E x (Name i F)) :
    TermAt E (denyBoth i F f x) (Name i F) :=
  make h (one E i) (ignoreAt (one E i) h p) (ignoreAt (one E i) (names h) u)

variable (s : Sense E i i F M D)
include s

theorem trueAt (w₀ : Here E M w) : Has E (formula i F M D (empty i F)) w := by
  apply (casesOf s (emptyAt s.syntaxTy) w₀).mpr
  intro Y L m v a r v₀ _ a₀ _ _
  exact impossible (s.site.bottom r v₀) (a₀.conv (s.emptyIndex.pull r))

theorem known {o : Obj X} (p : TermAt E f F) (a₀ : TermAt E a (hold (unit i)))
    (w₀ : Here E M o) :
    Has E (Place.right (hi D (simple f)) a) o ↔ Has E (Place.right D f) o := by
  let k := one E i
  let t := use k s.syntaxTy (ignoreAt k s.syntaxTy p) a₀
  let e := s.guardEq t p (Script.beta k (s.syntaxTy.wk k.drop) (p.pull k.drop) a₀) w₀
  exact ⟨fun r => r.byEq e,fun r => r.byEq e.rev⟩

theorem single (p : TermAt E f F) (u : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D (denyBoth i F f x)) w ↔
      Has E (Place.no M (both i (Place.right D f) (formula i F M D x))) w := by
  let k := one E i
  let d := decode s
  let P := s.light (Arrow.refl _) p
  let Q := fixed s u
  let z := (s.site.meetAt P Q).typed
  refine (nodeRule s k (ignoreAt k s.syntaxTy p) (ignoreAt k s.namesTy u) w₀).trans ?_
  constructor
  · intro r
    refine s.site.dismiss z w₀ ?_
    intro Y L m v e v₀ j c
    have a := (paired (P.pull e) (Q.pull e) v₀).mp c
    let y := Script.sole L i
    exact r e v₀ j y ((known (s.pull e) (p.pull e) y v₀).mpr a.1)
      ((known (d.pull e) (u.pull e) y v₀).mpr a.2)
  · intro r Y L m v a e v₀ j a₀ c₁ c₂
    have y := (known (s.pull e) (p.pull e) a₀ v₀).mp c₁
    have t := (known (d.pull e) (u.pull e) a₀ v₀).mp c₂
    exact (s.site.pull e).refute (z.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (P.pull e) (Q.pull e) v₀).mpr ⟨y,t⟩)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 重新代入后逐点重算，保留所有位置上的语义。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

theorem ruleMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    rule i F M D ∘ m = rule i (F ∘ m) (M.to m) (D ∘ m) := by
  funext q a b t
  unfold rule
  simp only [Function.comp_apply]
  exact coincident i M D (m q) q rfl rfl rfl rfl rfl rfl rfl

theorem moveFold (i : Nat) (A B V : Obj X) (g : Grove.Handler X) (m : Y → X) :
    Grove.iterate i i A B V g ∘ m =
      Grove.iterate i i (A ∘ m) (B ∘ m) (V ∘ m) (g ∘ m) := rfl

theorem interpretMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    interpret i F M D ∘ m = interpret i (F ∘ m) (M.to m) (D ∘ m) := by
  unfold interpret
  rw [moveFold, ruleMove]
  rfl

theorem valueMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (m : Y → X) :
    values i F M D ∘ m = values i (F ∘ m) (M.to m) (D ∘ m) := by
  unfold values
  rw [← interpretMove]
  rfl

theorem move (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (m : Y → X) :
    formula i F M D x ∘ m =
      formula i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) := by
  unfold formula
  rw [← valueMove]
  rfl

theorem emptyMove (i : Nat) (F : Obj X) (m : Y → X) :
    empty i F ∘ m = empty i (F ∘ m) := by cases i <;> rfl

theorem trueEverywhere (s : Sense E i i F M D) :
    Everywhere E M (formula i F M D (empty i F)) := by
  intro Y L m v r v₀
  rw [move,emptyMove]
  exact trueAt (s.pull r) v₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 用恒亮守卫表示否定，用空子式读取一个原子的反面。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

theorem onLeft (s : Site E i M) (p : Fixed E M i P) (u : Fixed E M i Q)
    (k : Everywhere E M P) (w₀ : Here E M w) :
    Has E (Place.no M (both i P Q)) w ↔ Has E (Place.no M Q) w := by
  let b := s.meetAt p u
  constructor
  · intro r
    refine s.dismiss u.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (b.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mpr ⟨k e v₀,x⟩)
  · intro r
    refine s.dismiss b.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (u.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mp x).2

theorem onRight (s : Site E i M) (p : Fixed E M i P) (u : Fixed E M i Q)
    (k : Everywhere E M Q) (w₀ : Here E M w) :
    Has E (Place.no M (both i P Q)) w ↔ Has E (Place.no M P) w := by
  let b := s.meetAt p u
  constructor
  · intro r
    refine s.dismiss p.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (b.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mpr ⟨x,k e v₀⟩)
  · intro r
    refine s.dismiss b.typed w₀ ?_
    intro Y L m v e v₀ j x
    exact (s.pull e).refute (p.typed.pull e) (w₀.pull e) (r.pull e) v₀ j
      ((paired (p.pull e) (u.pull e) v₀).mp x).1

def negate (i : Nat) (F t x : Obj X) := denyBoth i F t x
def counter (i : Nat) (F f : Obj X) := denyBoth i F f (empty i F)
def atomic (i : Nat) (F t f : Obj X) := negate i F t (counter i F f)

variable (s : Sense E i i F M D)
include s

theorem rejectAtom (h : TermAt E f F) (w₀ : Here E M w) :
    Has E (formula i F M D (counter i F f)) w ↔
      Has E (Place.no M (Place.right D f)) w := by
  let x₀ := emptyAt s.syntaxTy
  exact (single s h x₀ w₀).trans (onRight s.site (s.light (Arrow.refl _) h) (fixed s x₀)
    (trueEverywhere s) w₀)

theorem negative (p : Lit E F M D t) (u : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D (negate i F t x)) w ↔
      Has E (Place.no M (formula i F M D x)) w :=
  (single s p.typed u w₀).trans
    (onLeft s.site (s.light (Arrow.refl _) p.typed) (fixed s u) p.on w₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 双重否定读回稳定原子，投影的原子语言含恒真的原子。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

theorem counterMove (i : Nat) (F f : Obj X) (m : Y → X) :
    counter i F f ∘ m = counter i (F ∘ m) (f ∘ m) := by
  unfold counter
  rw [← emptyMove]
  rfl

theorem negateMove (i : Nat) (F t x : Obj X) (m : Y → X) :
    negate i F t x ∘ m = negate i (F ∘ m) (t ∘ m) (x ∘ m) := rfl

theorem negateAt (h : Form E F (i+1)) (p : TermAt E t F) (x₀ : TermAt E x (Name i F)) :
    TermAt E (negate i F t x) (Name i F) := pairAt h p x₀

theorem counterAt (h : Form E F (i+1)) (p : TermAt E f F) :
    TermAt E (counter i F f) (Name i F) := pairAt h p (emptyAt h)

theorem atomAt (h : Form E F (i+1)) (p : TermAt E t F) (u : TermAt E f F) :
    TermAt E (atomic i F t f) (Name i F) := negateAt h p (counterAt h u)

variable (s : Sense E i i F M D)
include s

theorem atom (p : Lit E F M D t) (u : TermAt E f F) (w₀ : Here E M w) :
    Has E (formula i F M D (atomic i F t f)) w ↔ Has E (Place.right D f) w := by
  let k := counterAt s.syntaxTy u
  let c := s.light (Arrow.refl E) u
  refine (negative s p k w₀).trans (Iff.trans ?_ (c.reflectAt s.site w₀))
  refine s.site.exchange (fixed s k).typed (s.site.fitsNo c.typed) w₀ ?_
  intro Y L m v r v₀
  rw [move,counterMove]
  exact rejectAtom (s.pull r) (u.pull r) v₀

omit s in
theorem litAlong (u : View E i i M N π) :
    Lit E (family i M.pt) N (forwards N π (words M)) (bright i) := by
  let b := alwaysOn u.source
  refine ⟨b.typed,?_⟩
  intro Y L m v r v₀
  exact (u.pull r).inject ((localWords u.source).light r (b.typed.pull r)) v₀
    (b.on r ((u.pull r).old v₀))

end Mahlo.VTree.Guard

end IIR

end

section
/-! 按任意小指标族形成全称码。双重否定消去用每个实际子式的稳定性。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

def opposites (i : Nat) (F t g : Obj X) :=
  abs (negate i (next F) (next t) (act (next g) Prod.snd))

def universal (i : Nat) (F t I g : Obj X) :=
  plainFamily i F t I (opposites i F t g)

variable (h : Form E F (i+1)) (u : TermAt E t F) (k : Form E I i)
    (b₀ : TermAt E g (line I (Name i F)))
include h u k b₀
theorem bodyAt : TermAt k.bind (negate i (next F) (next t) (act (next g) Prod.snd))
    (next (Name i F)) :=
  let r := k.drop
  negateAt (h.wk r) (u.pull r) (use (k.wk r) ((names h).wk r) (b₀.pull r) k.var)

theorem oppositesAt : TermAt E (opposites i F t g) (line I (Name i F)) :=
  funLam k (names h) (bodyAt h u k b₀)

theorem opposite (a₀ : TermAt E a I) :
    EqAt E (act (opposites i F t g) a) (negate i F t (act g a)) (Name i F) :=
  Script.beta k ((names h).wk k.drop) (bodyAt h u k b₀) a₀

theorem universalAt : TermAt E (universal i F t I g) (Name i F) :=
  make h k (ignoreAt k h u) (oppositesAt h u k b₀)
omit h u k b₀

variable (s : Sense E i i F M D) (p : Lit E F M D t)
include s p k b₀

theorem flipped (a₀ : TermAt E a I) (w₀ : Here E M w) :
    Has E (formula i F M D (act (opposites i F t g) a)) w ↔
      Has E (Place.no M (formula i F M D (act g a))) w := by
  let z := s.syntaxTy
  let v := use k s.namesTy b₀ a₀
  let f := use k s.namesTy (oppositesAt z p.typed k b₀) a₀
  let e := (decode s).guardEq f (negateAt z p.typed v) (opposite z p.typed k b₀ a₀) w₀
  exact Iff.trans ⟨fun r => r.byEq e,fun r => r.byEq e.rev⟩ (negative s p v w₀)

omit s p k b₀ in
theorem substituted (m : Y → X) :
    opposites i F t g ∘ m = opposites i (F ∘ m) (t ∘ m) (g ∘ m) := rfl

omit s p k b₀ in
theorem noMove (M : Room X) (P : Place.Row X) (m : Y → X) :
    Place.no M P ∘ m = Place.no (M.to m) (P ∘ m) := rfl

omit s p k b₀ in
theorem actMove (f a : Obj X) (m : Y → X) :
    act f a ∘ m = act (f ∘ m) (a ∘ m) := rfl

theorem inverted (a₀ : TermAt E a I) (w₀ : Here E M w) :
    Has E (Place.no M (formula i F M D (act (opposites i F t g) a))) w ↔
      Has E (formula i F M D (act g a)) w := by
  let z := fixed s (use k s.namesTy b₀ a₀)
  let d := fixed s (use k s.namesTy (oppositesAt s.syntaxTy p.typed k b₀) a₀)
  refine Iff.trans (s.site.exchange d.typed (s.site.fitsNo z.typed) w₀ ?_) (z.reflectAt s.site w₀)
  intro Y L m v r v₀
  rw [move, noMove, move, actMove, substituted, actMove]
  exact flipped (k.wk r) (b₀.pull r) (s.pull r) (p.pull r) (a₀.pull r) v₀

end Mahlo.VTree.Guard

end IIR

end

section
/-! 全称码的解释取遍所有实际地址。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable (s : Sense E i i F M D) (p : Lit E F M D t) (k : Form E I i)
    (b₀ : TermAt E g (line I (Name i F)))
include s p k

theorem everywhereLit (a₀ : TermAt E a I) (w₀ : Here E M w) :
    Has E (Place.right (hi D (simple t)) a) w := by
  let h := s.syntaxTy
  let f := use k h (ignoreAt k h p.typed) a₀
  let e := s.guardEq f p.typed (Script.beta k (h.wk k.drop) (p.typed.pull k.drop) a₀) w₀
  exact (p.on (Arrow.refl _) w₀).byEq e.rev

include b₀
theorem stopRule (w₀ : Here E M w) :
    Has E (formula i F M D (plainFamily i F t I g)) w ↔
      Has E (gather I (denied M (hi (values i F M D) g))) w := by
  let d := (decode s).guards k b₀
  let q := d.stops s.site
  refine (nodeRule s k (ignoreAt k s.syntaxTy p.typed) b₀ w₀).trans ?_
  constructor
  · intro z
    refine q.bring w₀ ?_
    intro Y L m a r a₀
    refine (s.pull r).site.dismiss (d.item r a₀).typed (w₀.pull r) ?_
    intro Z K n v u v₀ j h
    let c := r.comp u
    exact z c v₀ j (a₀.pull u) (everywhereLit (s.pull c) (p.pull c)
      (k.wk c) (a₀.pull u) v₀) h
  · intro h Y L m v a r v₀ j a₀ _ z
    let q₀ := (q.pull r).apply (w₀.pull r) (h.pull r) a₀
    exact (s.pull r).site.refute (d.item r a₀).typed (w₀.pull r) q₀ v₀ j z

theorem literalAt (r : Arrow L E m) {a v : Obj Y}
    (a₀ : TermAt L a (I ∘ m)) (v₀ : Here L (M.to m) v) :
    Has L (Place.right (denied M (hi (values i F M D) (opposites i F t g)) ∘ m) a) v ↔
      Has L (Place.right (hi (values i F M D) g ∘ m) a) v := by
  let V := values i F M D
  change Has L (Place.no (M.to m) (Place.right (V ∘ m) (act (opposites i F t g ∘ m) a))) v ↔
    Has L (Place.right (V ∘ m) (act (g ∘ m) a)) v
  unfold V
  rw [valueMove, substituted]
  exact inverted (k.wk r) (b₀.pull r) (s.pull r) (p.pull r) a₀ v₀

theorem every (w₀ : Here E M w) :
    Has E (formula i F M D (universal i F t I g)) w ↔
      Has E (gather I (hi (values i F M D) g)) w := by
  let d := (decode s).guards k b₀
  let u := oppositesAt s.syntaxTy p.typed k b₀
  let q := ((decode s).guards k u).stops s.site
  refine (stopRule s p k u w₀).trans ?_
  constructor
  · intro h
    exact d.bring w₀ fun r a₀ => (literalAt s p k b₀ r a₀ (w₀.pull r)).mp
      ((q.pull r).apply (w₀.pull r) (h.pull r) a₀)
  · intro h
    exact q.bring w₀ fun r a₀ => (literalAt s p k b₀ r a₀ (w₀.pull r)).mpr
      ((d.pull r).apply (w₀.pull r) (h.pull r) a₀)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 两次投影中，登记原始原子的分裂覆盖即可合成读数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {R : Room X} {σ : Place.Row X} {G H U V : Grid X}

theorem pulled (u : View E i i M N π) (p : Fits E M i P)
    (w₀ : Here E N w)
    (c : Fork E M N π P) (h : Has E (closedAt M P) (atW π w)) :
    Has E (reading N π P) w := by
  let z := u.form p
  refine u.target.dismiss (u.target.fitsNo z) w₀ ?_
  intro Y L m v r v₀ j a
  let k := u.pull r
  let p₀ := p.pull r
  have e := k.returnNo p₀ (c.pull r) v₀ a
  let b := u.source.stable p
  have y := b.move r (u.maps r (w₀.pull r)) (u.maps r v₀)
    (u.future r (w₀.pull r) v₀ j) (h.pull r)
  refine k.run (k.source.fitsNo p₀) v₀ e ?_
  intro Z K n s d s₀ l e'
  let v₁ := v₀.pull d
  let m' := k.future d v₁ s₀ l
  exact k.finish d s₀ ((k.source.pull d).against ((k.source.fitsNo p₀).pull d)
    (k.maps d s₀) (b.move (r.comp d) (k.maps d v₁) (k.maps d s₀) m' (y.pull d)) e')

theorem composeReading (u : View E i i M N π) (v : View E i i N R σ)
    (p : Fixed E M i P) (c : Fork E N R σ (Place.raw π P)) :
    Kept E N R σ i i (reading N π P) (reading R (Place.raw σ π) P) := by
  let q := (u.result p.typed).levelAt (Nat.max_self _)
  let z := u.compose v
  let e := (z.result p.typed).levelAt (Nat.max_self _)
  refine ⟨q,e,?_⟩
  intro Y L m w r w₀
  let g := u.pull r
  let f := v.pull r
  let p₀ := p.pull r
  constructor
  · intro h
    refine f.access (q.typed.pull r) w₀ h (e.pull r) ?_
    intro Z K n t l t₀ _ b
    exact pulled (f.pull l) ((g.form p₀.typed).pull l)
      t₀ (c.pull (r.comp l)) b
  · intro h
    refine (z.pull r).access p₀.typed w₀ h (f.result (q.typed.pull r)) ?_
    intro Z K n t l t₀ _ b
    exact (f.pull l).inject (q.pull (r.comp l)) t₀
      ((g.pull l).inject (p₀.pull l) (f.maps l t₀) b)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 每个节点仅需一次整族登记，逐枝只需子项本身的保持。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {G H : Grid X} (p : Moves E M N π i i i I G H) (v : View E i i M N π)
include p v

theorem preserveNo (w₀ : Here E N w) (h : Has E (reading N π (gather I (denied M G))) w) :
    Has E (gather I (denied N H)) w := by
  let z := p.left.stops v.source
  let t := p.second.stops v.target
  refine v.access z.fits w₀ h (t.valid v.target) ?_
  intro Y L m u r u₀ _ c
  refine (t.pull r).bring u₀ ?_
  intro Z K n a l a₀
  let d := r.comp l
  let g := v.pull d
  let s := u₀.pull l
  let b := (z.pull d).apply (v.maps d s) (c.pull l) a₀
  exact g.outNo (p.link d a₀) s (g.inject (z.item d a₀) s b)

theorem recoverNo (c : Survey E M N π I (denied M G)) (w₀ : Here E N w)
    (h : Has E (gather I (denied N H)) w) :
    Has E (reading N π (gather I (denied M G))) w := by
  let z := p.left.stops v.source
  let t := p.second.stops v.target
  refine v.reverseRows z c w₀ ((v.stopRows z).bring w₀ ?_)
  intro Y L m a r a₀
  let u := v.pull r
  let s := w₀.pull r
  let y := (t.pull r).apply s (h.pull r) a₀
  refine u.target.dismiss (u.form ((z.stops v.source).item r a₀).typed) s ?_
  intro Z K n x l x₀ j e
  let d := r.comp l
  let g := v.pull d
  let b := p.link d (a₀.pull l)
  let a₁ := b.before.extract (g.old x₀) e
  exact g.target.refute b.after.typed (s.pull l) (y.pull l) x₀ j (b.liftAt g x₀ a₁)

theorem retain (c : Survey E M N π I (denied M G)) :
    Kept E M N π i i (gather I (denied M G)) (gather I (denied N H)) :=
  ⟨((p.left.stops v.source).valid v.source).levelAt (by omega),
    ((p.second.stops v.target).valid v.target).levelAt (by omega),
    fun r w₀ => ⟨preserveNo (p.pull r) (v.pull r) w₀,
      recoverNo (p.pull r) (v.pull r) (c.pull r) w₀⟩⟩

end Mahlo.VTree.Guard

end IIR

end

section
/-! 把整族检验还原为原码的读数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {G H G' H' : Grid X} {P' Q' : Place.Row X}

def simultaneous (i : Nat) (G H : Grid X) : Grid X :=
  fun y a => both i (Place.right G (hold a)) (Place.right H (hold a)) y

theorem linkedRows (v : View E i i M N π)
    (p : Moves E M N π i i i I G H) (q : Moves E M N π i i i I G' H') :
    Moves E M N π i i i I (simultaneous i G G') (simultaneous i H H') :=
  ⟨p.size,fun r a₀ => (v.pull r).combine (p.link r a₀) (q.link r a₀)⟩

def Equivalent (E : Base X) (M : Room X) (P Q : Place.Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v : Obj Y⦄, Arrow L E m →
    Here L (M.to m) v → (Has L (P ∘ m) v ↔ Has L (Q ∘ m) v)

theorem exchange (v : View E i i M N π) (p : Fixed E M i P) (q : Fixed E N i Q)
    (z : Kept E M N π i i P' Q') (h : Equivalent E M P P') (e : Equivalent E N Q Q') :
    Kept E M N π i i P Q := by
  refine ⟨p,q,?_⟩
  intro Y L m w r w₀
  refine Iff.trans ?_ ((z.agrees r w₀).trans (e r w₀).symm)
  refine (v.target.pull r).exchangeBoth ((v.form p.typed).pull r)
    ((v.form z.before.typed).pull r) w₀ ?_
  exact fun u t => h (r.comp u) (v.maps (r.comp u) t)

def coupled (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  simultaneous i (lantern i F D x) (hi (values i F M D) (child i F x))

def checked (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) :=
  denied M (coupled i F M D x)

variable (s : Sense E i i F M D)
include s

theorem issued (x₀ : TermAt E x (Name i F)) :
    Batch E M i i (Ix i F x) (checked i F M D x) :=
  blanks s.site (s.lights x₀) ((decode s).guards (size s.syntaxTy x₀) (children s.syntaxTy x₀))

theorem unfoldAt (x₀ : TermAt E x (Name i F)) (w₀ : Here E M w) :
    Has E (formula i F M D x) w ↔ Has E (gather (Ix i F x) (checked i F M D x)) w :=
  (casesOf s x₀ w₀).trans (criterion s.site (s.lights x₀)
    ((decode s).guards (size s.syntaxTy x₀) (children s.syntaxTy x₀)) w₀).symm

end Mahlo.VTree.Guard

end IIR

end

section
/-! 原子和子式逐枝可搬运，且保留节点的一次集体登记，就能重新计算节点。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

variable {J : Grid X}

theorem coupledMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (m : Y → X) :
    coupled i F M D x ∘ m = coupled i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) := by
  unfold coupled
  change simultaneous i _ (hi (values i F M D ∘ m) (child i F x ∘ m)) = _
  rw [valueMove]
  rfl

theorem checkedMove (i : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x : Obj X) (m : Y → X) :
    checked i F M D x ∘ m = checked i (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) := by
  unfold checked
  rw [← coupledMove]
  rfl

theorem expandAll (s : Sense E i i F M D) (x₀ : TermAt E x (Name i F)) :
    Equivalent E M (formula i F M D x) (gather (Ix i F x) (checked i F M D x)) := by
  intro Y L m v r v₀
  change _ ↔ Has L (gather (Ix i F x ∘ m) (checked i F M D x ∘ m)) v
  rw [move, checkedMove]
  exact unfoldAt (s.pull r) (x₀.pull r) v₀

theorem connect (s : Sense E i i F M D) (q : Sense E i i F N J)
    (v : View E i i M N π) (x₀ : TermAt E x (Name i F))
    (p : Moves E M N π i i i (Ix i F x) (lantern i F D x) (lantern i F J x))
    (u : Moves E M N π i i i (Ix i F x) (hi (values i F M D) (child i F x))
      (hi (values i F N J) (child i F x)))
    (c : Cover E N (Place.raw π (ballot i i M (Ix i F x) (checked i F M D x)))) :
    Kept E M N π i i (formula i F M D x) (formula i F N J x) :=
  exchange v (fixed s x₀) (fixed q x₀)
    (retain (linkedRows v p u) v ((v.surveyed (issued s x₀)).mp c))
    (expandAll s x₀) (expandAll q x₀)

end Mahlo.VTree.Guard

end IIR

end

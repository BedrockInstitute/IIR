import IIR.Universes.Part06

set_option autoImplicit false

section
/-! 给定带稳定性的谓词族，其抽象项不需要把稳定证写入登记。
    从代码投影取出的双否定逐点与原真值等价。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry
def quoted (G : Grid X) : Obj X := fun q => lam fun a => lam fun w => G q a w

def innerCode (G : Grid X) : Family X := fun x => lam fun w => G x.1 x.2 w
def column (P : Row X) : Family X := fun x => P x.1 x.2
def testAt (f a : Obj X) : Row X := fun q w => f q ⬝ a q ⬝ w

theorem inside (s : Site E i R₀) (p : Fits E R₀ c P) :
    Form s.points.bind (column P) c :=
  p s.points.drop s.points.var

theorem abstracted (s : Site E i R₀) (p : Batch E R₀ i i A G) :
    TermAt p.size.bind (innerCode G) (family i R₀.pt ∘ Prod.fst) := by
  let v₀ := s.pull p.size.drop
  exact chooseType v₀.points (inside v₀ (p.item p.size.drop p.size.var).typed)

theorem quoteAt (s : Site E i R₀) (p : Batch E R₀ i i A G) :
    TermAt E (quoted G) (info i R₀ A) :=
  funLam p.size (famTy s.points) (abstracted s p)

theorem look (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w) :
    Same E (atW (testAt (quoted G) a) w) (atW (right G a) w) i := by
  let b' := Script.beta p.size ((famTy s.points).wk p.size.drop) (abstracted s p) a₀
  exact (arrowEq s.points (univ E i) b' v₀ v₀.same).thenEq
    (letType s.points (inside s (p.part a₀).typed) v₀)

theorem readable (s : Site E i R₀) (p : Batch E R₀ i i A G) (a₀ : TermAt E a A) :
    Fits E R₀ i (testAt (quoted G) a) := by
  intro Y L m w r w₀
  exact mapType (s.points.wk r) ((use p.size (famTy s.points) (quoteAt s p) a₀).pull r) w₀

theorem sameRow (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w) :
    Has E (right (entries R₀ (quoted G)) a) w ↔ Has E (right G a) w := by
  let x₀ := readable s p a₀
  let w' := p.part a₀
  constructor
  · intro h
    refine s.obtainAt w' v₀ x₀ h ?_
    intro Y L m v r e' _ z₀
    exact z₀.byEq (look (s.pull r) (p.pull r) (a₀.pull r) e')
  · intro h
    refine s.dismiss (s.fitsNo x₀) v₀ ?_
    intro Y L m v r e' n₀ z₀
    exact (s.pull r).against (x₀.pull r) e' z₀
      ((w'.move r (v₀.pull r) e' n₀ (h.pull r)).byEq
        (look (s.pull r) (p.pull r) (a₀.pull r) e').rev)

theorem sameNeg (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w)
    (h : Has E (no R₀ (right (entries R₀ (quoted G)) a)) w) :
    Has E (no R₀ (right G a)) w := by
  let y₀ := (regular s p.size (quoteAt s p)).part a₀
  refine s.dismiss (p.part a₀).typed v₀ ?_
  intro Y L m v r e' k₀ t'
  exact (s.pull r).refute (y₀.typed.pull r) (v₀.pull r) (h.pull r) e' k₀
    ((sameRow (s.pull r) (p.pull r) (a₀.pull r) e').mpr t')
end Registry
end Place

end IIR.Mahlo

end

section
/-! 单一索引的覆盖足以用于任意实际登记。
    一项族给否定所需的二分，不要求把对任意谓词的判定写成程序。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem mapAlternatives {A' B' : Obj X}
    (p : Form E A i) (q : Form E B i) (p' : Form E A' j) (q' : Form E B' j)
    (a₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (A ∘ m) → Able L (A' ∘ m))
    (b₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (B ∘ m) → Able L (B' ∘ m))
    (h : Able E (coproduct i A B)) : Able E (coproduct j A' B') := by
  let h' := coprodWell p' q'
  refine eitherBack p q h' (assumeAt p h' ?_) (assumeAt q h' ?_) h
  · exact fun e' g' => eitherOne (p'.wk e') (q'.wk e') true (a₀ e' g')
  · exact fun e' g' => eitherOne (p'.wk e') (q'.wk e') false (b₀ e' g')

namespace Registry
theorem realize (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (v₀ : Here E R₀ w) (h : Has E (recordsAt i R₀ A (quoted G)) w) :
    Has E (ballot i i R₀ A G) w := by
  let p' := regular s p.size (quoteAt s p)
  refine mapAlternatives (p'.fits.use v₀) ((p'.denials s).hasPick.use v₀)
    (p.fits.use v₀) ((p.denials s).hasPick.use v₀) ?_ ?_ h
  · intro Y L m r a₀
    refine (p.pull r).bring (v₀.pull r) ?_
    intro Z K n a g a'
    let l₀ := r.comp g
    exact (sameRow (s.pull l₀) (p.pull l₀) a' (v₀.pull l₀)).mp
      ((p'.pull l₀).apply (v₀.pull l₀) (a₀.pull g) a')
  · intro Y L m r b₀
    obtain ⟨_,a₀,t'⟩ := (((p'.denials s).pull r).getPick (v₀.pull r)).mp b₀
    exact (((p.denials s).pull r).getPick (v₀.pull r)).mpr
      ⟨_,a₀,sameNeg (s.pull r) (p.pull r) a₀ (v₀.pull r) t'⟩

variable (h : Preserves E R₀ R₁ π i) (g : View E i j R₀ R₁ π)
include h g

theorem Preserves.projected (p : Batch E R₀ i i A G) :
    Cover E R₁ (raw π (ballot i i R₀ A G)) := by
  let e' := quoteAt g.source p
  refine Cover.map g.target (g.form (registered g.source p.size e')) (g.form (p.poll g.source))
    (h.stash g p.size e') ?_
  intro Y L m w r v₀ a'
  exact realize (g.source.pull r) (p.pull r) (g.maps r v₀) a'

def oneRow (P : Row X) : Grid X := fun q _ => P q

omit h g in
theorem singleton (p : Fixed E R₀ i P) :
    Batch E R₀ i i (hold (unit i)) (oneRow P) :=
  ⟨one E i,fun r _ => p.pull r⟩

omit h g in
theorem first (s : Site E i R₀) (p : Fixed E R₀ i P)
    (v₀ : Here E R₀ w) (q : Has E (ballot i i R₀ (hold (unit i)) (oneRow P)) w) :
    Has E (signify i R₀ P) w := by
  let a' := singleton p
  let b' := a'.denials s
  have c₀ := s.fitsNo p.typed
  rw [Nat.max_self] at c₀
  refine mapAlternatives (a'.fits.use v₀) (b'.hasPick.use v₀)
    (p.typed.use v₀) (c₀.use v₀) ?_ ?_ q
  · intro Y L m r t'
    exact (a'.pull r).apply (v₀.pull r) t' (Script.sole L i)
  · intro Y L m r t'
    obtain ⟨_,_,t''⟩ := ((b'.pull r).getPick (v₀.pull r)).mp t'
    exact t''

theorem Preserves.fork (p : Fixed E R₀ i P) : Fork E R₀ R₁ π P := by
  let z := singleton p
  refine (g.forked p.typed).mp (Cover.map g.target (g.form (z.poll g.source))
    (g.form (Fits.sign g.source p.typed)) (h.projected g z) ?_)
  intro Y L m w r v₀ a'
  exact first (g.source.pull r) (p.pull r) (g.maps r v₀) a'
end Registry
end Place

end IIR.Mahlo

end

section
/-! 不使用宇宙累积。以与单位型的积提升小指标，再由投影和首投影计算律还原全称及反例。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry

def pad (l i : Nat) (A : Obj X) : Obj X := fun q => (times l i (A q) (unit i)).ty
def forget (l i : Nat) (A b : Obj X) : Obj X :=
  fun q => (times l i (A q) (unit i)).fst (b q)
def expand (l i : Nat) (A : Obj X) (G : Grid X) : Grid X :=
  fun q b => G q ((times l i (A q) (unit i)).fst b)

theorem padded (p : Batch E R₀ l i A G) (d₀ : l ≤ i) :
    Batch E R₀ i i (pad l i A) (expand l i A G) := by
  refine ⟨(timesForm p.size (one E i)).level (Nat.max_eq_right d₀),?_⟩
  intro Y L m b r b₀
  exact p.item r (project (p.size.wk r) (one L i) b₀)

theorem repack (p : Batch E R₀ l i A G) (a₀ : TermAt E a A) :
    ∃ b, TermAt E b (pad l i A) ∧ EqAt E (forget l i A b) a A := by
  let u₀ := one E i
  let h := p.size
  let e₀ := constBeta h a₀ u₀
  exact ⟨_,pairOf h u₀ a₀ (Script.sole E i),
    firstBeta h (constant h u₀) a₀ ((Script.sole E i).conv e₀.rev)⟩

theorem strip (p : Batch E R₀ l i A G) (d₀ : l ≤ i) (v₀ : Here E R₀ w)
    (h : Has E (gather (pad l i A) (expand l i A G)) w) :
    Has E (gather A G) w := by
  refine p.bring v₀ ?_
  intro Y L m a r a₀
  let k₀ := p.pull r
  obtain ⟨_,b₀,e₀⟩ := repack k₀ a₀
  let v' := v₀.pull r
  let c₀ := (Grove.reflChange (Arrow.refl L)).more k₀.size
    (project k₀.size (one L i) b₀) a₀ e₀
  exact ((padded k₀ d₀).apply v' (h.pull r) b₀).byEq
    (c₀.atType (k₀.inside v'))

theorem clear (s : Site E i R₀) (p : Batch E R₀ l i A G) (d₀ : l ≤ i)
    (v₀ : Here E R₀ w)
    (h : Has E (ballot i i R₀ (pad l i A) (expand l i A G)) w) :
    Has E (ballot l i R₀ A G) w := by
  let p' := padded p d₀
  refine mapAlternatives (p'.fits.use v₀) ((p'.denials s).hasPick.use v₀)
    (p.fits.use v₀) ((p.denials s).hasPick.use v₀) ?_ ?_ h
  · intro Y L m r a₀
    exact strip (p.pull r) d₀ (v₀.pull r) a₀
  · intro Y L m r b₀
    obtain ⟨_,a₀,t'⟩ := (((p'.denials s).pull r).getPick (v₀.pull r)).mp b₀
    exact (((p.denials s).pull r).getPick (v₀.pull r)).mpr
      ⟨_,project (p.size.wk r) (one L i) a₀,t'⟩

theorem Preserves.small (h : Preserves E R₀ R₁ π i) (g : View E i j R₀ R₁ π)
    (p : Batch E R₀ l i A G) (d₀ : l ≤ i) : Survey E R₀ R₁ π A G := by
  let e' := padded p d₀
  refine (g.surveyed p).mp (Cover.map g.target (g.form (e'.poll g.source))
    (g.form (p.poll g.source)) (h.projected g e') ?_)
  intro Y L m v r v₀ h'
  exact clear (g.source.pull r) (p.pull r) d₀ (g.maps r v₀) h'

end Registry
end Place

end IIR.Mahlo

end

section
/-! 对已保留登记的投影，普通稳定片段的全部构造均可直接搬运。
    对象层存在量词由否定和全称定义，所需二分已在登记中。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

structure Reserved (E : Base X) (i j : Nat) (M N : Room X) (π : Row X) : Prop
    extends View E i j M N π where
  increase : i ≤ j
  retained : Registry.Preserves E M N π i

def someAt (M : Room X) (A : Obj X) (G : Grid X) : Row X :=
  no M (gather A (denied M G))

def arrowTo (i : Nat) (M : Room X) (P Q : Row X) := no M (both i P (no M Q))

namespace Reserved
variable {H : Grid X} {P' Q' : Row X}
variable (g : Reserved E i j R₀ R₁ π)
include g

theorem pull (r : Arrow L E m) :
    Reserved L i j (R₀.to m) (R₁.to m) (π ∘ m) :=
  ⟨g.toView.pull r,g.increase,g.retained.pull r⟩

theorem atom (p : Fixed E R₀ i P) :
    Kept E R₀ R₁ π i j P (reading R₁ π P) := by
  simpa only [Nat.max_eq_left g.increase] using g.kept p

theorem negate (h : Kept E R₀ R₁ π i j P Q) :
    Kept E R₀ R₁ π i j (no R₀ P) (no R₁ Q) := by
  simpa only [Nat.max_self] using g.opposite h (g.retained.fork g.toView h.before)

theorem imply (h : Kept E R₀ R₁ π i j P Q) (h' : Kept E R₀ R₁ π i j P' Q') :
    Kept E R₀ R₁ π i j (arrowTo i R₀ P P') (arrowTo j R₁ Q Q') :=
  g.negate (g.combine h (g.negate h'))

theorem every (p : Moves E R₀ R₁ π l i j A G H) (d₀ : l ≤ i) :
    Kept E R₀ R₁ π i j (gather A G) (gather A H) := by
  let v₀ := g.retained.small g.toView p.left d₀
  simpa only [Nat.max_eq_right d₀,Nat.max_eq_right (Nat.le_trans d₀ g.increase)]
    using p.preserve g.toView v₀

theorem someRow (p : Moves E R₀ R₁ π l i j A G H) (d₀ : l ≤ i) :
    Kept E R₀ R₁ π i j (someAt R₀ A G) (someAt R₁ A H) :=
  g.negate (g.every ⟨p.size,fun r a₀ => (g.pull r).negate (p.link r a₀)⟩ d₀)

theorem globalTruth (h : Kept E R₀ R₁ π i j P Q) (p : Everywhere E R₀ P) :
    Everywhere E R₁ Q :=
  fun ⦃_ _ _ _⦄ r u₀ => (h.pull r).liftAt (g.toView.pull r) u₀ (p r (g.maps r u₀))

end Reserved
end Place

end IIR.Mahlo

end

section
/-! 给旧位置附一个高层单位分量后，位置、前进和终止均在后一宇宙。
    证明保持只用配对的首投影计算律，不用宇宙累积或函数外延。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem Chart.sameAt (s : Chart E i R₀) (p : Fits E R₀ l P)
    (h : Here E R₀ x) (h' : Here E R₀ y) (e₀ : EqAt E x y R₀.pt) :
    Same E (atW P x) (atW P y) l :=
  ((Grove.reflChange (Arrow.refl E)).more s.points h h' e₀).atType
    (p s.points.drop s.points.var)

theorem Chart.stops (s : Chart E i R₀) : Fits E R₀ i R₀.stop := by
  intro Y L m w r h
  exact s.bottom r h

theorem Chart.paths (s : Chart E i R₀) (h : Here E R₀ w) : Fits E R₀ i (right R₀.rel w) := by
  intro Y L m v r k
  exact s.passage r (h.pull r) k

namespace Registry

def up (l i : Nat) (A v : Obj X) : Obj X := fun q =>
  (times l i (A q) (unit i)).pair (v q) (star i)

def down (l i : Nat) (A : Obj X) : Row X := fun q v =>
  (times l i (A q) (unit i)).fst v

theorem plus (p : Form E A i) (h : TermAt E v A) :
    TermAt E (up i j A v) (pad i j A) :=
  pairOf p (one E j) h (Script.sole E j)

theorem retract (p : Form E A i) (h : TermAt E v A) :
    EqAt E (atW (down i j A) (up i j A v)) v A :=
  firstBeta p (constant p (one E j)) h ((Script.sole E j).conv (constBeta p h (one E j)).rev)

theorem packProof (p : Form E A i) :
    Able E (pad i j A) ↔ Able E A :=
  ⟨fun ⟨_,t₀⟩ => ⟨_,project p (one E j) t₀⟩,fun ⟨_,t₀⟩ => ⟨_,plus p t₀⟩⟩

end Registry
end Place

end IIR.Mahlo

end

section
/-! 空间上的登记册由一个索引型与一族分枝条件组成。
    若新索引的实支逐点回到旧支，旧册覆盖得到保留。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

variable {R₂ : Room X} {ρ : Row X}

theorem View.compose (g : View E i j R₀ R₁ π) (g' : View E j l R₁ R₂ ρ) :
    View E i l R₀ R₂ (raw ρ π) :=
  ⟨g.source,g'.target,fun r v₀ => g.maps r (g'.maps r v₀),
    fun r u₀ v₀ h => g.future r (g'.maps r u₀) (g'.maps r v₀) (g'.future r u₀ v₀ h),
    fun r v₀ h => g'.finish r v₀ (g.finish r (g'.maps r v₀) h)⟩

end Place

end IIR.Mahlo

end

section
/-! 在任意换基后给出带三个参数的开放步，即可组成实际 W 消去项。
    第三项是收齐各子树递归值的完整函数。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace Grove

abbrev Handler (X : Type) := X → Term → Term → Term → Term

def applied (H : Handler X) (a b t : Obj X) : Obj X := fun q => H q (a q) (b q) (t q)
def layer₁ (H : Handler X) (a b : Obj X) : Obj X :=
  fun q => lam fun t => H q (a q) (b q) t
def layer₂ (H : Handler X) (a : Obj X) : Obj X :=
  fun q => lam fun b => lam fun t => H q (a q) b t
def layer₃ (H : Handler X) : Obj X :=
  fun q => lam fun a => lam fun b => lam fun t => H q a b t

def Action (E : Base X) (i : Nat) (A B P : Obj X) (H : Handler X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃a b t : Obj Y⦄,
    Arrow L E m → TermAt L a (A ∘ m) →
    TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
    TermAt L t (expect (B ∘ m) a b (P ∘ m)) →
    TermAt L (applied (H ∘ m) a b t) (goal i (A ∘ m) (B ∘ m) (P ∘ m) a b)

variable {H : Handler X}

theorem Action.pull (p : Action E i A B P H) (r : Arrow L E m) :
    Action L i (A ∘ m) (B ∘ m) (P ∘ m) (H ∘ m) := by
  intro Z K n a b t e
  exact p (r.comp e)

namespace Study
variable (p : Study E i l A B P)
include p
theorem antecedent (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    Form E (expect B a b P) (max i l) :=
  expectedType p.panel (p.field a₀) b₀

theorem consequence (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    Form E (goal i A B P a b) l := mapType p.tree p.motive (p.cons a₀ b₀)

variable (c : Action E i A B P H)
include c
theorem methodOne (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    TermAt E (layer₁ H a b) (instanceAt i A B P a b) := by
  let h := p.antecedent a₀ b₀
  exact funLam h (p.consequence a₀ b₀) (c h.drop (a₀.pull h.drop) (b₀.pull h.drop) h.var)

theorem methodTwo (a₀ : TermAt E a A) :
    TermAt E (layer₂ H a) (onBranch i A B P a) := by
  let h := p.domain a₀
  let t₀ := p.pull h.drop
  exact lambda h (t₀.inst (a₀.pull h.drop) h.var)
    (t₀.methodOne (c.pull h.drop) (a₀.pull h.drop) h.var)

theorem methodThree : TermAt E (layer₃ H) (rule i A B P) := by
  let h := p.base
  exact lambda h ((p.pull h.drop).localType h.var) ((p.pull h.drop).methodTwo (c.pull h.drop) h.var)

theorem betaThree (a₀ : TermAt E a A) :
    EqAt E (act (layer₃ H) a) (layer₂ H a) (onBranch i A B P a) := by
  let q := p.pull p.base.drop
  exact Script.beta p.base (q.localType p.base.var)
    (q.methodTwo (c.pull p.base.drop) p.base.var) a₀

theorem betaTwo (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (app₂ (layer₃ H) a b) (layer₁ H a b) (instanceAt i A B P a b) := by
  let h := p.domain a₀
  let q := p.pull h.drop
  let u₀ := q.inst (a₀.pull h.drop) h.var
  exact (applyEq h u₀ (p.betaThree c a₀) b₀ b₀.same).thenEq
    (Script.beta h u₀ (q.methodOne (c.pull h.drop) (a₀.pull h.drop) h.var) b₀)

theorem betaOne (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
    (t₀ : TermAt E t (expect B a b P)) :
    EqAt E (app₃ (layer₃ H) a b t) (applied H a b t) (goal i A B P a b) := by
  let h := p.antecedent a₀ b₀
  let k := p.consequence a₀ b₀
  exact (arrowEq h k (p.betaTwo c a₀ b₀) t₀ t₀.same).thenEq
    (Script.beta h (k.wk h.drop) (c h.drop (a₀.pull h.drop) (b₀.pull h.drop) h.var) t₀)
end Study

def calculate (i l : Nat) (A B P : Obj X) (H : Handler X) :=
  induct i l A B P (layer₃ H)

namespace Study
variable (p : Study E i l A B P) (c : Action E i A B P H)
include p c
theorem eval (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (act (calculate i l A B P H) x) (act P x) :=
  p.apply (p.methodThree c) x₀

theorem reduce (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (act (calculate i l A B P H) (sup i A B a b))
      (applied H a b (moves (calculate i l A B P H) b)) (goal i A B P a b) :=
  (p.compute (p.methodThree c) a₀ b₀).thenEq (p.betaOne c a₀ b₀
    (readMoves p.panel (p.field a₀) b₀ (p.elim (p.methodThree c))))
end Study
end Grove

end IIR.Mahlo

end

section
/-! 对实际变量而非仅对封闭孩子给出归纳步，再由对象层 W 原则收回。
    取消归纳前提仍可逐构造子作依赖分解。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace Grove

namespace Study
variable (p : Study E i l A B P)
include p

theorem stepOf (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
      Arrow L E m → TermAt L a (A ∘ m) → TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
      Able L (expect (B ∘ m) a b (P ∘ m)) →
      Able L (goal i (A ∘ m) (B ∘ m) (P ∘ m) a b)) :
    Able E (rule i A B P) := by
  let t₀ := p.pull p.base.drop
  let r := p.base.drop.comp p.second.drop
  let q := p.pull r
  let a₀ := p.base.var.pull p.second.drop
  let b₀ := p.second.var
  let t' := q.antecedent a₀ b₀
  refine Able.all p.base (t₀.localType p.base.var)
    (Able.all p.second (q.inst a₀ b₀) (Able.abstract t' (q.consequence a₀ b₀) ?_))
  exact h (r.comp t'.drop) (a₀.pull t'.drop) (b₀.pull t'.drop) ⟨_,t'.var⟩

theorem prove (x₀ : TermAt E x (treeOf i A B))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) → TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
      Able L (expect (B ∘ m) a b (P ∘ m)) →
      Able L (goal i (A ∘ m) (B ∘ m) (P ∘ m) a b)) :
    Able E (act P x) := by
  obtain ⟨_,w⟩ := p.stepOf h
  exact ⟨_,p.apply w x₀⟩

theorem specialize (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a))
    (g₀ : Able E (expect B a b P)) (z₀ : TermAt E z (act B a)) :
    Able E (act P (act b z)) := by
  let r := p.field a₀
  let q := use (r.wk r.drop) (p.tree.wk r.drop) (b₀.pull r.drop) r.var
  exact Able.atPoint r (mapType (p.tree.wk r.drop) (p.motive.pull r.drop) q) g₀ z₀
end Study

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p
variable {D₀ : Family X}

theorem byConstructors (d₀ : Form p.tree.bind D₀ l) (x₀ : TermAt E x (treeOf i A B))
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) → TermAt L b (branch i (A ∘ m) (B ∘ m) a) →
      Able L (fill (relabel D₀ m) (sup i (A ∘ m) (B ∘ m) a b))) :
    Able E (fill D₀ x) := by
  let q : Study E i l A B (abs D₀) := ⟨p,chooseType p.tree d₀⟩
  refine Able.byEq (q.prove x₀ ?_) (letType p.tree d₀ x₀)
  intro Y L m a b r a₀ b₀ _
  exact (h r a₀ b₀).byEq (letType (p.tree.wk r)
    (d₀.wk (r.pair p.tree)) ((p.pull r).cons a₀ b₀)).rev
end FamilyOf

end Grove

end IIR.Mahlo

end

section
/-! 一次 W 消去取全部构造子载荷。原节点处有判断计算式，任意树的重构律用内等式。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
variable {P Q V F O : Obj X}
namespace Grove

def assembly (i : Nat) (A B : Obj X) : Handler X :=
  fun q a b _ => make i A B (hold a) (hold b) q
def separate (i : Nat) (A B x : Obj X) :=
  act (calculate i i A B (simple (cargo i A B)) (assembly i A B)) x
def headAt (i : Nat) (A B x : Obj X) := top i A B (separate i A B x)
def lower (i : Nat) (A B x : Obj X) := down i A B (separate i A B x)
def rebuilt (i : Nat) (A B x : Obj X) :=
  sup i A B (headAt i A B x) (lower i A B x)
def equate (i : Nat) (W t v : Obj X) : Obj X :=
  fun x => ident i (W x) (t x) (v x)

theorem byRefl (h : Form E A i) (a₀ : TermAt E a A) (b₀ : TermAt E b A)
    (e₀ : EqAt E a b A) : Able E (equate i A a b) := by
  let u' := idForm (h.wk h.drop) (a₀.pull h.drop) h.var
  exact ⟨_,(Script.reflexive h a₀).conv (sameFill h u' a₀ b₀ e₀)⟩

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem splitting : Study E i i A B (simple (cargo i A B)) :=
  ⟨p,constant p.tree p.incoming⟩

theorem assemble : Action E i A B (simple (cargo i A B)) (assembly i A B) := by
  intro Y L m a b t r a₀ b₀ _
  let q := p.pull r
  exact (q.packed a₀ b₀).conv (constBeta q.tree (q.cons a₀ b₀) q.incoming).rev

theorem projection (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (separate i A B x) (cargo i A B) :=
  (p.splitting.eval p.assemble x₀).conv (constBeta p.tree x₀ p.incoming)

theorem projectionBeta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (separate i A B (sup i A B a b)) (make i A B a b) (cargo i A B) :=
  (p.splitting.reduce p.assemble a₀ b₀).conv (constBeta p.tree (p.cons a₀ b₀) p.incoming)

theorem heading (x₀ : TermAt E x (treeOf i A B)) : TermAt E (headAt i A B x) A :=
  p.root (p.projection x₀)
theorem familyBelow (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (lower i A B x) (branch i A B (headAt i A B x)) :=
  p.below (p.projection x₀)
theorem reconstruction (x₀ : TermAt E x (treeOf i A B)) :
    TermAt E (rebuilt i A B x) (treeOf i A B) :=
  p.cons (p.heading x₀) (p.familyBelow x₀)

theorem restoreBeta (a₀ : TermAt E a A) (b₀ : TermAt E b (branch i A B a)) :
    EqAt E (rebuilt i A B (sup i A B a b)) (sup i A B a b) (treeOf i A B) := by
  let c := p.incoming
  let v₀ := p.projection (p.cons a₀ b₀)
  let z₀ := p.packed (p.root v₀) (p.below v₀)
  exact sameBody c (p.tree.wk c.drop) ((p.pull c.drop).raw c.var)
    z₀ (p.packed a₀ b₀) ((p.back v₀).thenEq (p.projectionBeta a₀ b₀))

theorem restore (x₀ : TermAt E x (treeOf i A B)) :
    Able E (equate i (treeOf i A B) (rebuilt i A B x) x) := by
  let n := p.tree
  let d := idForm (n.wk n.drop) ((p.pull n.drop).reconstruction n.var) n.var
  refine p.byConstructors d x₀ ?_
  intro Y L m a b r a₀ b₀
  let q := p.pull r
  let h := q.cons a₀ b₀
  exact byRefl q.tree (q.reconstruction h) h (q.restoreBeta a₀ b₀)
end FamilyOf

end Grove

end IIR.Mahlo

end

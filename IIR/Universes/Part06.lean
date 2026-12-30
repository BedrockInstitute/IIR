import IIR.Universes.Part05

set_option autoImplicit false

section
/-! 谓词的搬运以双向读数为准。无需目标表达式字面等于双重否定。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

structure Kept (E : Base X) (M N : Room X) (π : Row X) (l d : Nat)
    (P Q : Row X) : Prop where
  before : Fixed E M l P
  after : Fixed E N d Q
  agrees : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (N.to m) w → (Has L (reading N π P ∘ m) w ↔ Has L (Q ∘ m) w)

theorem Kept.pull (h : Kept E R₀ R₁ π l d P Q) (r : Arrow L E m) :
    Kept L (R₀.to m) (R₁.to m) (π ∘ m) l d (P ∘ m) (Q ∘ m) :=
  ⟨h.before.pull r,h.after.pull r,fun r' => h.agrees (r.comp r')⟩

theorem Kept.here (h : Kept E R₀ R₁ π l d P Q) (p : Here E R₁ w) :
    Has E (reading R₁ π P) w ↔ Has E Q w :=
  h.agrees (Arrow.refl _) p

theorem Kept.liftAt (h : Kept E R₀ R₁ π l d P Q) (g : View E i j R₀ R₁ π)
    (p : Here E R₁ w) (v₀ : Has E P (atW π w)) : Has E Q w :=
  (h.here p).mp (g.inject h.before p v₀)

theorem View.kept (g : View E i j R₀ R₁ π) (p : Fixed E R₀ l P) :
    Kept E R₀ R₁ π l (max j l) P (reading R₁ π P) :=
  ⟨p,g.result p.typed,fun _ _ => Iff.rfl⟩

namespace View
variable (g : View E i j R₀ R₁ π) (h : Kept E R₀ R₁ π l d P Q)
include g h

theorem outNo (w₀ : Here E R₁ w) (b₀ : Has E (reading R₁ π (no R₀ P)) w) :
    Has E (no R₁ Q) w := by
  let p := h.before
  let t' := g.pushNo p w₀ b₀
  refine g.target.dismiss h.after.typed w₀ ?_
  intro Y L m v r v₀ z q₀
  exact (g.target.pull r).against ((g.target.fitsNo (g.form p.typed)).pull r) v₀
    ((h.agrees r v₀).mpr q₀) (g.target.goNo (g.form p.typed) r (w₀.pull r) v₀ z (t'.pull r))

theorem inNo (c₀ : Fork E R₀ R₁ π P) (w₀ : Here E R₁ w)
    (b₀ : Has E (no R₁ Q) w) : Has E (reading R₁ π (no R₀ P)) w :=
  g.returnNo h.before.typed c₀ w₀ (g.target.dismiss (g.form h.before.typed) w₀
    fun r v₀ z q₀ => (g.target.pull r).refute (h.after.typed.pull r) (w₀.pull r)
      (b₀.pull r) v₀ z ((h.pull r).liftAt (g.pull r) v₀ q₀))

theorem opposite (c₀ : Fork E R₀ R₁ π P) :
    Kept E R₀ R₁ π (max i l) (max j d) (no R₀ P) (no R₁ Q) :=
  ⟨g.source.negative h.before.typed h.before.move,g.target.negative h.after.typed h.after.move,
    fun r v₀ => ⟨(g.pull r).outNo (h.pull r) v₀,(g.pull r).inNo (h.pull r) (c₀.pull r) v₀⟩⟩

end View
end Place

end IIR.Mahlo

end

section
/-! 整族的登记以全表成立或有一个旧地址被拒为覆盖。拒绝的地址仍是原 Π 的真实参数。
    不要求每个地址上的断言可判定。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def denied (M : Room X) (G : Grid X) : Grid X :=
  fun q t => no M (fun x => G x t) q
def excludes (M N : Room X) (π : Row X) (G : Grid X) : Grid X :=
  fun q t => oppose N π (fun x => denied M G x t) q
def splitRows (M N : Room X) (π : Row X) (A : Obj X) (G : Grid X) : Row X :=
  fun q w => oppose N π (gather A G) q w ⟶ gather A (excludes M N π G) q w ⟶ N.stop q w

def Survey (E : Base X) (M N : Room X) (π : Row X) (A : Obj X) (G : Grid X) : Prop :=
  Everywhere E N (splitRows M N π A G)

theorem Survey.pull (u₀ : Survey E R₀ R₁ π A G) (r : Arrow L E m) :
    Survey L (R₀.to m) (R₁.to m) (π ∘ m) (A ∘ m) (G ∘ m) :=
  Everywhere.pull u₀ r

theorem Batch.stops (p : Batch E R₀ l d A G) (s : Site E i R₀) :
    Batch E R₀ l (max i d) A (denied R₀ G) :=
  ⟨p.size, fun r a₀ =>
    (s.pull r).negative (p.item r a₀).typed (p.item r a₀).move⟩

namespace View
variable (g : View E i j R₀ R₁ π)
include g

theorem stopRows (p : Batch E R₀ l d A G) :
    Batch E R₁ l (max j (max i d)) A (excludes R₀ R₁ π G) :=
  ⟨p.size,fun r a₀ =>
    let q := (p.stops g.source).item r a₀
    let z := g.pull r
    z.target.negative (z.form q.typed) (z.positive q)⟩

/-- 读回一整列时实际消费第二类覆盖。 -/
theorem reverseRows (p : Batch E R₀ l d A G) (h : Survey E R₀ R₁ π A G)
    (w₀ : Here E R₁ w) (b₀ : Has E (gather A (excludes R₀ R₁ π G)) w) :
    Has E (reading R₁ π (gather A G)) w := by
  let c₀ := (g.stopRows p).valid g.target
  refine g.target.dismiss (g.target.fitsNo (g.form p.fits)) w₀ ?_
  intro Y L m v r v₀ l₀ a₀
  let q := g.target.fitsNo (g.form p.fits) r v₀
  let h₀ := c₀.typed r v₀
  let t' := g.target.bottom r v₀
  exact (Able.arg (h r v₀) q (funSpace h₀ t') a₀).arg h₀ t'
    (c₀.move r (w₀.pull r) v₀ l₀ (b₀.pull r))

end View

theorem Site.rows (s : Site E i R₀) (p : Batch E R₀ l d A G) :
    Survey E R₀ R₀ (direct X) A G := by
  intro Y L m w r v₀
  let h := View.idAt s
  let t' := h.stopRows p
  let z := s.bottom r v₀
  let q := s.fitsNo p.fits r v₀
  let e' := t'.fits r v₀
  refine assumeAt q (funSpace e' z) ?_
  intro Z K n e₀ f₀
  refine assumeAt (e'.wk e₀) (z.wk e₀) ?_
  intro _ _ _ u' e
  let v' := e₀.comp u'
  let a' := r.comp v'
  let m' := v₀.pull v'
  refine (s.pull a').against (p.fits.pull a') m' (f₀.pull u')
    ((p.pull a').bring m' ?_)
  intro _ _ _ _ e'' b'
  let j' := a'.comp e''
  exact (p.item j' b').extract (m'.pull e'')
    ((t'.pull j').apply (m'.pull e'') (e.pull e'') b')

end Place

end IIR.Mahlo

end

section
/-! 登记一次全族后，对原全称本身的双向搬运。
    依次向外开的内层全称可用不同登记，不交换两层存在。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

variable {G' : Grid X}

structure Moves (E : Base X) (M N : Room X) (π : Row X) (l c d : Nat)
    (A : Obj X) (G H : Grid X) : Prop where
  size : Form E A l
  link : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    TermAt L u (A ∘ m) →
    Kept L (M.to m) (N.to m) (π ∘ m) c d (right (G ∘ m) u) (right (H ∘ m) u)

namespace Moves
variable (p : Moves E R₀ R₁ π l c d A G G')
include p

theorem pull (r : Arrow L E m) :
    Moves L (R₀.to m) (R₁.to m) (π ∘ m) l c d (A ∘ m) (G ∘ m) (G' ∘ m) :=
  ⟨p.size.wk r, fun e' => p.link (r.comp e')⟩

theorem left : Batch E R₀ l c A G :=
  ⟨p.size,fun r u₀ => (p.link r u₀).before⟩

theorem second : Batch E R₁ l d A G' :=
  ⟨p.size,fun r u₀ => (p.link r u₀).after⟩

variable (g : View E i j R₀ R₁ π)
include g

theorem deliver (w₀ : Here E R₁ w) (h : Has E (reading R₁ π (gather A G)) w) :
    Has E (gather A G') w := by
  refine g.access p.left.fits w₀ h (p.second.valid g.target) ?_
  intro Y L m v r v₀ _ a₀
  refine (p.second.pull r).bring v₀ ?_
  intro Z K n t' f₀ t₀
  let e₀ := r.comp f₀
  exact (p.link e₀ t₀).liftAt (g.pull e₀) (v₀.pull f₀)
    ((p.left.pull e₀).apply (g.maps e₀ (v₀.pull f₀)) (a₀.pull f₀) t₀)

theorem collect (a₀ : Survey E R₀ R₁ π A G) (w₀ : Here E R₁ w)
    (h : Has E (gather A G') w) : Has E (reading R₁ π (gather A G)) w := by
  refine g.reverseRows p.left a₀ w₀ ((g.stopRows p.left).bring w₀ ?_)
  intro Y L m t' r t₀
  let h' := p.link r t₀
  let s := g.pull r
  let b' := w₀.pull r
  let u' := (p.second.pull r).apply b' (h.pull r) t₀
  let k' := (p.left.stops g.source).item r t₀
  refine s.target.dismiss (s.form k'.typed) b' ?_
  intro Z K n v f₀ v₀ z h₀
  let t₁ := g.pull (r.comp f₀)
  let h₁ := h'.pull f₀
  let n' := t₁.outNo h₁ v₀ (t₁.inject (k'.pull f₀) v₀ h₀)
  exact t₁.target.against h₁.after.typed v₀ n' (h'.after.move f₀ (b'.pull f₀) v₀ z (u'.pull f₀))

theorem preserve (a₀ : Survey E R₀ R₁ π A G) :
    Kept E R₀ R₁ π (max l c) (max l d) (gather A G) (gather A G') :=
  ⟨p.left.valid g.source,p.second.valid g.target,
    fun r v₀ => ⟨(p.pull r).deliver (g.pull r) v₀,(p.pull r).collect (g.pull r) (a₀.pull r) v₀⟩⟩
end Moves

end Place

end IIR.Mahlo

end

section
/-! 由实际同时使用两个旧证的时刻合并读数。合取无需另加覆盖。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

variable {P' Q' : Row X}
namespace View
variable (g : View E i j R₀ R₁ π) (h : Kept E R₀ R₁ π l d P Q)
  (h' : Kept E R₀ R₁ π l d P' Q')
include g h h'

theorem splitBoth (w₀ : Here E R₁ w) (p : Has E (reading R₁ π (both l P P')) w) :
    Has E (both d Q Q') w := by
  refine g.access (g.source.meetAt h.before h'.before).typed w₀ p
    (g.target.meetAt h.after h'.after) ?_
  intro Y L m t' r u₀ _ q
  let a := h.pull r
  let b := h'.pull r
  let v₀ := (paired a.before b.before (g.maps r u₀)).mp q
  exact (paired a.after b.after u₀).mpr
    ⟨a.liftAt (g.pull r) u₀ v₀.1,b.liftAt (g.pull r) u₀ v₀.2⟩

theorem putBoth (w₀ : Here E R₁ w) (p : Has E (both d Q Q') w) :
    Has E (reading R₁ π (both l P P')) w := by
  let o := g.source.meetAt h.before h'.before
  let a := g.result o.typed
  let q := (paired h.after h'.after w₀).mp p
  refine g.access h.before.typed w₀ ((h.here w₀).mpr q.1) a ?_
  intro Y L m v r v₀ z e₀
  let l₀ := h'.after.move r (w₀.pull r) v₀ z (q.2.pull r)
  refine (g.pull r).access (h'.before.typed.pull r) v₀
    ((h'.agrees r v₀).mpr l₀) (a.pull r) ?_
  intro Z K n t' k₀ t₀ l₁ e₁
  let y₀ := r.comp k₀
  let u₀ := g.maps y₀ t₀
  exact (g.pull y₀).inject (o.pull y₀) t₀
    ((paired (h.before.pull y₀) (h'.before.pull y₀) u₀).mpr
      ⟨h.before.move y₀ ((g.maps r v₀).pull k₀) u₀ (g.future y₀ (v₀.pull k₀) t₀ l₁)
        (e₀.pull k₀),e₁⟩)

theorem combine : Kept E R₀ R₁ π l d (both l P P') (both d Q Q') :=
  ⟨g.source.meetAt h.before h'.before,g.target.meetAt h.after h'.after,fun r w₀ =>
    ⟨(g.pull r).splitBoth (h.pull r) (h'.pull r) w₀,(g.pull r).putBoth (h.pull r) (h'.pull r) w₀⟩⟩
end View

end Place

end IIR.Mahlo

end

section
/-! 覆盖携带实际分支标记。在任意目标层对这一标记作消去。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def side (b : Bool) : Obj X := hold (if b then Write.yes else Write.no)

theorem sideAt (E : Base X) (b : Bool) : TermAt E (side b) (hold Write.bool) := by
  cases b
  · exact falseBit _
  · exact trueBit _

theorem chooseSide (h : Form E A i) (p : Form E B i) (b : Bool) :
    Same E (act (either i A B) (side b)) (if b then A else B) i := by
  let d := bit E
  let q := constant d (univ E i)
  let y' := h.conv (constBeta d (trueBit _) (univ _ i)).rev
  let n' := p.conv (constBeta d (falseBit _) (univ _ i)).rev
  let t' := d.var
  let z := (byBit (q.pull d.drop) (y'.pull d.drop) (n'.pull d.drop) t').conv
    (constBeta (bit _) t' (univ _ i))
  let e' := beta d (univ _ i) z (sideAt E b)
  apply e'.thenEq
  cases b
  · exact ((((bitLaw E (i+1) false).arg q).arg y').arg n').eq.conv
      (constBeta d (falseBit _) (univ E i))
  · exact ((((bitLaw E (i+1) true).arg q).arg y').arg n').eq.conv
      (constBeta d (trueBit _) (univ E i))

theorem eitherOne (h : Form E A i) (p : Form E B i) (b : Bool)
    (r : Able E (if b then A else B)) : Able E (coproduct i A B) := by
  obtain ⟨_,c'⟩ := r.byEq (chooseSide h p b).rev
  exact ⟨_,pack (bit E) (branchType h p) (sideAt E b) c'⟩

theorem bySides {V : Family X} (h : Form (bit E).bind V i)
    (p : ∀ b, Able E (fill V (side b))) (e' : TermAt E x (hold Write.bool)) :
    Able E (fill V x) := by
  let q := chooseType (bit E) h
  obtain ⟨_,l'⟩ := (p true).byEq (letType (bit E) h (trueBit E)).rev
  obtain ⟨_,r'⟩ := (p false).byEq (letType (bit E) h (falseBit E)).rev
  exact ⟨_,(byBit q l' r' e').conv (letType (bit E) h e')⟩

theorem eitherBack {C : Obj X} (h : Form E A i) (p : Form E B i) (q : Form E C j)
    (f₀ : Able E (line A C)) (g₀ : Able E (line B C)) (r : Able E (coproduct i A B)) :
    Able E C := by
  obtain ⟨_,a₀⟩ := r
  let n' := bit E
  let p' := branchType h p
  let t' := proj₁ n' p' a₀
  let v' := proj₂ n' p' a₀
  let j' := funSpace (mapType (bit _) (p'.pull n'.drop) n'.var) (q.wk n'.drop)
  refine Able.arg (bySides j' ?_ t') (mapType n' p' t') q ⟨_,v'⟩
  intro b'
  let w' := funEq (mapType n' p' (sideAt E b')) (chooseSide h p b') q.same
  refine Able.byEq ?_ w'.rev
  cases b'
  · exact g₀
  · exact f₀

end Place

end IIR.Mahlo

end

section
/-! 把拒绝两个标签的续证与拒绝带标签的实际位置互相转换。
    这一步可在任何已给出的投影之后做。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def mix (j : Nat) (P Q : Row X) : Row X :=
  fun q w => (SumTy.mk 0 j Write.bool
    (lam fun k => choose (j+1) (lam fun _ => U j) (P q w) (Q q w) k)).ty

def Cover (E : Base X) (N : Room X) (C : Row X) : Prop :=
  Everywhere E N (closedAt N C)

def BinaryTest (E : Base X) (N : Room X) (P Q : Row X) : Prop :=
  Everywhere E N (fun q w => no N P q w ⟶ no N Q q w ⟶ N.stop q w)

theorem mixWell (p : Fits E R₁ l P) (q : Fits E R₁ l Q) :
    Fits E R₁ l (mix l P Q) := by
  intro Y L m w r u₀
  exact coprodWell (p r u₀) (q r u₀)

theorem parse (s : Site E j R₁) (p : Fits E R₁ l P) (q : Fits E R₁ l Q)
    (w₀ : Here E R₁ w) :
    Has E (no R₁ (mix l P Q)) w ↔ Has E (no R₁ P) w ∧ Has E (no R₁ Q) w := by
  constructor
  · intro h
    refine ⟨s.dismiss p w₀ ?_,s.dismiss q w₀ ?_⟩
    · intro Y L m v r v₀ z u₀
      exact (s.pull r).refute ((mixWell p q).pull r) (w₀.pull r) (h.pull r) v₀ z
        (eitherOne (p r v₀) (q r v₀) true u₀)
    · intro Y L m v r v₀ z u₀
      exact (s.pull r).refute ((mixWell p q).pull r) (w₀.pull r) (h.pull r) v₀ z
        (eitherOne (p r v₀) (q r v₀) false u₀)

  · rintro ⟨a,b⟩
    refine s.dismiss (mixWell p q) w₀ ?_
    intro Y L m v r v₀ z u₀
    let c' := s.bottom r v₀
    refine eitherBack (p r v₀) (q r v₀) c' (assumeAt (p r v₀) c' ?_)
      (assumeAt (q r v₀) c' ?_) u₀
    · intro Z K n e' a'
      let j' := r.comp e'
      exact (s.pull j').refute (p.pull j') (w₀.pull j') (a.pull j')
        (v₀.pull e') (z.pull e') a'
    · intro Z K n e' b'
      let j' := r.comp e'
      exact (s.pull j').refute (q.pull j') (w₀.pull j') (b.pull j')
        (v₀.pull e') (z.pull e') b'

theorem twoCases (s : Site E j R₁) (p : Fits E R₁ l P) (q : Fits E R₁ l Q) :
    Cover E R₁ (mix l P Q) ↔ BinaryTest E R₁ P Q := by
  constructor
  · intro h Y L m w r u₀
    let a := s.fitsNo p r u₀
    let b := s.fitsNo q r u₀
    let c := s.bottom r u₀
    refine assumeAt a (funSpace b c) ?_
    intro Z K n e₀ a'
    refine assumeAt (b.wk e₀) (c.wk e₀) ?_
    intro _ _ _ r' b'
    let v₀ := e₀.comp r'
    let j' := r.comp v₀
    let g := s.pull j'
    let w' := u₀.pull v₀
    exact g.against (g.fitsNo ((mixWell p q).pull j')) w' (h j' w')
      ((parse g (p.pull j') (q.pull j') w').mpr ⟨a'.pull r',b'⟩)

  · intro h Y L m w r u₀
    refine (s.pull r).dismiss ((s.fitsNo (mixWell p q)).pull r) u₀ ?_
    intro Z K n v e' v₀ _ z
    let c := r.comp e'
    let d₀ := (parse (s.pull c) (p.pull c) (q.pull c) v₀).mp z
    let a := s.fitsNo p c v₀
    let b := s.fitsNo q c v₀
    let b₀ := s.bottom c v₀
    exact (Able.arg (h c v₀) a (funSpace b b₀) d₀.1).arg b b₀ d₀.2

def signify (i : Nat) (M : Room X) (P : Row X) := mix i P (no M P)

theorem Fits.sign (s : Site E i R₀) (p : Fits E R₀ i P) :
    Fits E R₀ i (signify i R₀ P) :=
  mixWell p (by simpa only [Nat.max_self] using s.fitsNo p)

theorem View.forked (g : View E i j R₀ R₁ π) (p : Fits E R₀ i P) :
    Cover E R₁ (raw π (signify i R₀ P)) ↔ Fork E R₀ R₁ π P :=
  twoCases g.target (g.form p)
    (g.form (show Fits E R₀ i (no R₀ P) from by simpa only [Nat.max_self] using g.source.fitsNo p))

theorem Site.coverSingle (s : Site E i R₀) (p : Fits E R₀ i P) :
    Cover E R₀ (signify i R₀ P) :=
  ((View.idAt s).forked p).mpr (s.single p)

end Place

end IIR.Mahlo

end

section
/-! 用依赖和实际装入出现反例的原地址与该处的旧否定证。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def pickAt (l i : Nat) (A : Obj X) (G : Grid X) : Row X :=
  fun q w => (SumTy.mk l i (A q) (lam fun v => G q v w)).ty

theorem Batch.hasPick (p : Batch E R₀ l i A G) :
    Fits E R₀ (max l i) (pickAt l i A G) := by
  intro Y L m w r v₀
  let f' := p.pull r
  exact sumForm f'.size (chooseType f'.size (f'.inside v₀))

theorem Batch.getPick (p : Batch E R₀ l i A G) (v₀ : Here E R₀ w) :
    Has E (pickAt l i A G) w ↔ ∃ x, TermAt E x A ∧ Has E (right G x) w := by
  let q₀ := chooseType p.size (p.inside v₀)
  constructor
  · rintro ⟨_,u₀⟩
    let x₀ := proj₁ p.size q₀ u₀
    exact ⟨_,x₀,⟨_,(proj₂ p.size q₀ u₀).conv (letType p.size (p.inside v₀) x₀)⟩⟩
  · rintro ⟨_,b₀,_,v'⟩
    exact ⟨_,pack p.size q₀ b₀ (v'.conv (letType p.size (p.inside v₀) b₀).rev)⟩

theorem Batch.denials (p : Batch E R₀ l i A G) (s : Site E i R₀) :
    Batch E R₀ l i A (denied R₀ G) := by
  simpa only [Nat.max_self] using p.stops s

def sample (l i : Nat) (M : Room X) (A : Obj X) (G : Grid X) :=
  pickAt l i A (denied M G)

def ballot (l i : Nat) (M : Room X) (A : Obj X) (G : Grid X) :=
  mix (max l i) (gather A G) (sample l i M A G)

theorem Batch.poll (p : Batch E R₀ l i A G) (s : Site E i R₀) :
    Fits E R₀ (max l i) (ballot l i R₀ A G) :=
  mixWell p.fits (p.denials s).hasPick

namespace View
variable (g : View E i j R₀ R₁ π) (p : Batch E R₀ l i A G)
include g p

theorem counter (v₀ : Here E R₁ w) :
    Has E (oppose R₁ π (sample l i R₀ A G)) w ↔
      Has E (gather A (excludes R₀ R₁ π G)) w := by
  let h' := p.denials g.source
  let f' := g.form h'.hasPick
  constructor
  · intro n₀
    refine (g.stopRows p).bring v₀ ?_
    intro Y L m a₀ r q'
    let v' := v₀.pull r
    refine (g.target.pull r).dismiss
      ((g.pull r).form (h'.item r q').typed) v' ?_
    intro Z K n w' u₀ e' t' k'
    let j' := r.comp u₀
    exact (g.target.pull j').refute (f'.pull j') (v₀.pull j') (n₀.pull j') e' t'
      (((h'.pull j').getPick (g.maps j' e')).mpr ⟨_,q'.pull u₀,k'⟩)
  · intro n₀
    refine g.target.dismiss f' v₀ ?_
    intro Y L m w' r e' t' k'
    obtain ⟨_,q',q₀⟩ := ((h'.pull r).getPick (g.maps r e')).mp k'
    let z := g.stopRows p
    let v' := (z.valid g.target).move r (v₀.pull r) e' t' (n₀.pull r)
    exact (g.target.pull r).against ((g.pull r).form (h'.item r q').typed)
      e' ((z.pull r).apply e' v' q') q₀
end View

end Place

end IIR.Mahlo

end

section
/-! 原先的两个检验恰好都能表成只含一个分支族的通常覆盖。
    子族有空指标时，反例支仍需给出真实指标。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def Rule (S : Room X) (P Q : Row X) : Row X :=
  fun q w => P q w ⟶ Q q w ⟶ S.stop q w

theorem takes (s : Site E i R₀) (p : Fits E R₀ l P) (q : Fits E R₀ d Q) :
    Everywhere E R₀ (Rule R₀ P Q) ↔
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
        Here L (R₀.to m) u → Has L (P ∘ m) u → Has L (Q ∘ m) u → Halt L (R₀.to m) u := by
  constructor
  · intro h Y L m u r a₀ b₀ c'
    let t' := s.bottom r a₀
    exact (Able.arg (h r a₀) (p r a₀) (funSpace (q r a₀) t') b₀).arg (q r a₀) t' c'
  · intro h Y L m u r a₀
    let t' := s.bottom r a₀
    refine assumeAt (p r a₀) (funSpace (q r a₀) t') ?_
    intro Z K n e' b₀
    refine assumeAt ((q r a₀).wk e') (t'.wk e') ?_
    intro _ _ _ t₀ z
    let u' := e'.comp t₀
    exact h (r.comp u') (a₀.pull u') (b₀.pull t₀) z

theorem View.surveyed (g : View E i j R₀ R₁ π) (p : Batch E R₀ l i A G) :
    Cover E R₁ (raw π (ballot l i R₀ A G)) ↔ Survey E R₀ R₁ π A G := by
  let a' := g.form p.fits
  let b' := g.form (p.denials g.source).hasPick
  have step := twoCases g.target a' b'
  let a'₀ := g.target.fitsNo a'
  let b'₀ := g.target.fitsNo b'
  let h₁ := takes g.target a'₀ b'₀
  let h₂ := takes g.target a'₀ (g.stopRows p).fits
  refine step.trans (h₁.trans (Iff.trans ?_ h₂.symm))
  exact ⟨fun r {_ _ _ _} e' p₀ q₀ t' => r e' p₀ q₀ (((g.pull e').counter (p.pull e') p₀).mpr t'),
         fun r {_ _ _ _} e' p₀ q₀ t' => r e' p₀ q₀ (((g.pull e').counter (p.pull e') p₀).mp t')⟩

theorem Site.coverList (s : Site E i R₀) (p : Batch E R₀ l i A G) :
    Cover E R₀ (ballot l i R₀ A G) :=
  ((View.idAt s).surveyed p).mpr (s.rows p)

end Place

end IIR.Mahlo

end

section
/-! 对同一小位置，所有原始小型行的全称覆盖只需一个高一层的索引类型。
    对入表的任意函数先取双重否定，登记不带持久性证明的行也有合法覆盖。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry
def info (i : Nat) (M : Room X) (A : Obj X) := line A (family i M.pt)
def format (i : Nat) (M : Room X) : Family X := info i (M.to Prod.fst) Prod.snd
def index (i : Nat) (M : Room X) : Obj X :=
  sumOf (i+1) (hold (U i)) (abs (format i M))
def addr (i : Nat) (M : Room X) (A f : Obj X) :=
  Grove.link (i+1) (hold (U i)) (format i M) A f
def ref (i : Nat) (M : Room X) (h : Obj X) :=
  Grove.fst (i+1) (hold (U i)) (format i M) h
def value (i : Nat) (M : Room X) (h : Obj X) :=
  Grove.snd (i+1) (hold (U i)) (format i M) h

theorem formatAt (s : Site E i R₀) (p : Form E A i) :
    Form E (info i R₀ A) (i+1) :=
  (funSpace p (famTy s.points)).level (by omega)

theorem pairs (s : Site E i R₀) :
    Grove.Pairing E (i+1) (index i R₀) (hold (U i)) (format i R₀) := by
  let h := univ E i
  let q := formatAt (s.pull h.drop) h.var
  let v₀ := (sumForm h (chooseType h q)).level (Nat.max_self _)
  exact ⟨v₀,h,q,v₀.same⟩

def entries (M : Room X) (f : Obj X) : Grid X :=
  fun q x₀ => closedAt M (fun y₀ w => f y₀ ⬝ x₀ ⬝ w) q

def recordsAt (i : Nat) (M : Room X) (A f : Obj X) :=
  ballot i i M A (entries M f)

def observe (i : Nat) (M : Room X) (k : Obj X) :=
  recordsAt i M (ref i M k) (value i M k)

theorem regular (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A)) :
    Batch E R₀ i i A (entries R₀ f) := by
  refine ⟨p,?_⟩
  intro Y L m a r a₀
  let k := use (p.wk r) (famTy (s.points.wk r)) (b₀.pull r) a₀
  have q : Fits L (R₀.to m) i (fun z w => f (m z) ⬝ a z ⬝ w) := by
    intro Z K n v t v₀
    exact mapType (s.points.wk (r.comp t)) (k.pull t) v₀
  have t' := (s.pull r).stable q
  rw [Nat.max_self] at t'
  exact t'

theorem registered (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A)) :
    Fits E R₀ i (recordsAt i R₀ A f) := by
  have z := (regular s p b₀).poll s
  rw [Nat.max_self] at z
  exact z

theorem typed (s : Site E i R₀) (h : TermAt E k (index i R₀)) :
    Fits E R₀ i (observe i R₀ k) :=
  registered s ((pairs s).left h) ((pairs s).right h)

theorem usable (s : Site E i R₀) (h : TermAt E k (index i R₀)) :
    Cover E R₀ (observe i R₀ k) :=
  s.coverList (regular s ((pairs s).left h) ((pairs s).right h))
end Registry
end Place

end IIR.Mahlo

end

section
/-! 对登记给出的实际二元地址作 β 解包。后续投影保留的检验只需按那个地址读取。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry
theorem assess (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A))
    {A' f' : Obj X} (p' : Form E A' i) (b' : TermAt E f' (info i R₀ A'))
    (c₀ : Same E A A' i) (c' : EqAt E f f' (info i R₀ A)) (w₀ : Here E R₀ w) :
    Same E (atW (recordsAt i R₀ A f) w) (atW (recordsAt i R₀ A' f') w) i := by
  let o := univ E i
  let u₀ := formatAt (s.pull o.drop) o.var
  let k₀ := (Grove.reflChange (Arrow.refl E)).more o p p' c₀
  let z := k₀.more u₀ b₀ b' c'
  let e := o.drop.comp u₀.drop
  let a₀ := registered (s.pull e) (o.var.pull u₀.drop) u₀.var
  exact z.atType (a₀.use (w₀.pull e))

theorem evaluate (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A))
    (w₀ : Here E R₀ w) :
    Same E (atW (recordsAt i R₀ A f) w) (atW (observe i R₀ (addr i R₀ A f)) w) i := by
  let r := pairs s
  let a' := r.join p b₀
  let u₀ := r.left a'
  let t' := r.right a'
  exact assess s p b₀ u₀ t' (r.beta₁ p b₀).rev (r.beta₂ p b₀).rev w₀

def Preserves (E : Base X) (M N : Room X) (π : Row X) (i : Nat) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃k : Obj Y⦄, Arrow L E m →
    TermAt L k (index i M ∘ m) → Cover L (N.to m) (raw (π ∘ m) (observe i (M.to m) k))

theorem Preserves.pull (h : Preserves E R₀ R₁ π i) (r : Arrow L E m) :
    Preserves L (R₀.to m) (R₁.to m) (π ∘ m) i := by
  intro Z K n k v₀
  exact h (r.comp v₀)

theorem unchanged (s : Site E i R₀) : Preserves E R₀ R₀ (direct X) i := by
  intro Y L m k r p
  exact usable (s.pull r) p
end Registry

theorem Cover.map (s : Site E j R₁) (a₁ : Fits E R₁ c P) (b₁ : Fits E R₁ d Q)
    (h : Cover E R₁ P)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y},
      Arrow L E m → Here L (R₁.to m) w → Has L (P ∘ m) w → Has L (Q ∘ m) w) :
    Cover E R₁ Q := by
  intro Y L m w r v₀
  refine (s.pull r).dismiss ((s.fitsNo b₁).pull r) v₀ ?_
  intro Z K n v g v' _ nQ
  let r' := r.comp g
  refine (s.pull r').against ((s.fitsNo a₁).pull r') v' (h r' v')
    ((s.pull r').dismiss (a₁.pull r') v' ?_)
  intro B C j u e₁ u₁ w₁ h₁
  exact (s.pull (r'.comp e₁)).refute (b₁.pull (r'.comp e₁))
    (v'.pull e₁) (nQ.pull e₁) u₁ w₁ (f₀ (r'.comp e₁) u₁ h₁)

namespace Registry
theorem Preserves.stash (h : Preserves E R₀ R₁ π i) (g : View E i j R₀ R₁ π)
    (p : Form E A i) (b₀ : TermAt E f (info i R₀ A)) :
    Cover E R₁ (raw π (recordsAt i R₀ A f)) := by
  let k := (pairs g.source).join p b₀
  refine Cover.map g.target (g.form (typed g.source k)) (g.form (registered g.source p b₀))
    (h (Arrow.refl E) k) ?_
  intro Y L m w r v₀ a'
  exact a'.byEq (evaluate (g.source.pull r) (p.wk r) (b₀.pull r) (g.maps r v₀)).rev
end Registry
end Place

end IIR.Mahlo

end

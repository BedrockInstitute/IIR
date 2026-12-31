module

public import IIR.Sites.Worlds

@[expose] public section

set_option autoImplicit false

section
/-! A cover carries a branch tag. Eliminate that tag at any given target level. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

theorem chooseSide [Deep i] (h : Form E A i) (p : Form E B i) (b : Bool) :
    Same E (see i (hold Write.bool) (either i A B) (side b)) (if b then A else B) i := by
  let d := bit E
  let q := constant d (univ E i)
  let y' := h.conv (constBeta d (trueBit _) (univ _ i)).rev
  let n' := p.conv (constBeta d (falseBit _) (univ _ i)).rev
  let t' := d.var
  let z := (byBit (q.pull d.drop) (y'.pull d.drop) (n'.pull d.drop) t').conv
    (constBeta (bit _) t' (univ _ i))
  let e' := beta d (univ _ i) z (sideAt E b)
  apply e'.thenEq
  exact (bitBeta q y' n' b).conv (constBeta d (sideAt E b) (univ E i))

theorem eitherOne [Deep i] (h : Form E A i) (p : Form E B i) (b : Bool)
    (r : Able E (if b then A else B)) : Able E (coproduct i A B) := by
  obtain ⟨_,c'⟩ := r.byEq (chooseSide h p b).rev
  exact ⟨_,pack (bit E) (branchType h p) (sideAt E b) c'⟩

theorem bySides [Layered.Fits i] {V : Family X} (h : Form (bit E).bind V i)
    (p : ∀ b, Able E (fill V (side b))) (e' : TermAt E x (hold Write.bool)) :
    Able E (fill V x) := by
  let q := chooseType (bit E) h
  obtain ⟨_,l'⟩ := (p true).byEq (letType (bit E) h (trueBit E)).rev
  obtain ⟨_,r'⟩ := (p false).byEq (letType (bit E) h (falseBit E)).rev
  exact ⟨_,(byBit q l' r' e').conv (letType (bit E) h e')⟩

theorem eitherBack [Layered.Fits j] [Deep i] {C : Obj X} (h : Form E A i) (p : Form E B i) (q : Form E C j)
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

end Annotated.Layered.Mahlo

/-! After any projection, convert in either direction between a continuation refusing
both tags and a refusal of the tagged position. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def mix (j : Nat) (P Q : Row X) : Row X :=
  fun q w => (SumTy.mk 0 j Write.bool
    (fn Write.bool (U j) fun k => choose (j+1) (fn Write.bool (U (j+1)) fun _ => U j) (P q w) (Q q w) k)).ty

def Cover (E : Base X) (N : Room X) (C : Row X) : Prop :=
  Everywhere E N (closedAt N C)

def BinaryTest (E : Base X) (N : Room X) (P Q : Row X) : Prop :=
  Everywhere E N (fun q w => no N P q w ⟶ no N Q q w ⟶ N.stop q w)

theorem mixWell [Deep l] (p : Fits E R₁ l P) (q : Fits E R₁ l Q) :
    Fits E R₁ l (mix l P Q) := by
  intro Y L m w r u₀
  exact coprodWell (p r u₀) (q r u₀)

theorem parse [Layered.Fits j] [Deep l] (s : Site E j R₁) (p : Fits E R₁ l P) (q : Fits E R₁ l Q)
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

theorem twoCases [Layered.Fits j] [Deep l] (s : Site E j R₁) (p : Fits E R₁ l P) (q : Fits E R₁ l Q) :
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

theorem Fits.sign [Deep i] (s : Site E i R₀) (p : Fits E R₀ i P) :
    Fits E R₀ i (signify i R₀ P) :=
  mixWell p (by simpa only [Nat.max_self] using s.fitsNo p)

theorem View.forked [Layered.Fits j] [Deep i] (g : View E i j R₀ R₁ π) (p : Fits E R₀ i P) :
    Cover E R₁ (raw π (signify i R₀ P)) ↔ Fork E R₀ R₁ π P :=
  twoCases g.target (g.form p)
    (g.form (show Fits E R₀ i (no R₀ P) from by simpa only [Nat.max_self] using g.source.fitsNo p))

theorem Site.coverSingle [Deep i] (s : Site E i R₀) (p : Fits E R₀ i P) :
    Cover E R₀ (signify i R₀ P) :=
  ((View.idAt s).forked p).mpr (s.single p)

end Place

end Annotated.Layered.Mahlo

/-! A dependent sum packages the original index of a counterexample with the old
denial at that index. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def pickAt (l i : Nat) (A : Obj X) (G : Grid X) : Row X :=
  fun q w => (SumTy.mk l i (A q) (fn (A q) (U i) fun v => G q v w)).ty

theorem Batch.hasPick [Layered.Fits i] [Layered.Fits l] (p : Batch E R₀ l i A G) :
    Fits E R₀ (max l i) (pickAt l i A G) := by
  intro Y L m w r v₀
  let f' := p.pull r
  exact sumForm f'.size (chooseType f'.size (f'.inside v₀))

theorem Batch.getPick [Layered.Fits i] [Layered.Fits l] (p : Batch E R₀ l i A G) (v₀ : Here E R₀ w) :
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

theorem Batch.poll [Deep i] [Deep l] (p : Batch E R₀ l i A G) (s : Site E i R₀) :
    Fits E R₀ (max l i) (ballot l i R₀ A G) :=
  mixWell p.fits (p.denials s).hasPick

namespace View
variable (g : View E i j R₀ R₁ π) (p : Batch E R₀ l i A G)
include g p

theorem counter [Layered.Fits l] [Layered.Fits i] (v₀ : Here E R₁ w) :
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

end Annotated.Layered.Mahlo

/-! Express each of the two tests as an ordinary cover with one family of branches.
Even when the subfamily has empty index type, the counterexample branch must supply an
index. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

theorem View.surveyed [Layered.Fits j] [Deep i] [Deep l] (g : View E i j R₀ R₁ π) (p : Batch E R₀ l i A G) :
    Cover E R₁ (raw π (ballot l i R₀ A G)) ↔ AddressClosure E R₀ R₁ π A G := by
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

theorem Site.coverList [Deep l] [Deep i] (s : Site E i R₀) (p : Batch E R₀ l i A G) :
    Cover E R₀ (ballot l i R₀ A G) :=
  ((View.idAt s).surveyed p).mpr (s.rows p)

end Place

end Annotated.Layered.Mahlo

end

/-! A single index type one level higher gives universal covers for all small rows
over the same small space. Applying double denial to each registered function gives a
valid cover even for rows supplied without a persistence proof. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry
def info (i : Nat) (M : Room X) (A : Obj X) := line A (family i M.pt)
def format (i : Nat) (M : Room X) : Family X := info i (M.to Prod.fst) Prod.snd
def index (i : Nat) (M : Room X) : Obj X :=
  sumOf (i+1) (hold (U i)) (funOf (hold (U i)) (hold (U (i+1))) (format i M))
def addr (i : Nat) (M : Room X) (A f : Obj X) :=
  ObjectTrees.link (i+1) (hold (U i)) (format i M) A f
def ref (i : Nat) (M : Room X) (h : Obj X) :=
  ObjectTrees.fst (i+1) (hold (U i)) (format i M) h
def value (i : Nat) (M : Room X) (h : Obj X) :=
  ObjectTrees.snd (i+1) (hold (U i)) (format i M) h

theorem formatAt [Layered.Fits i] (s : Site E i R₀) (p : Form E A i) :
    Form E (info i R₀ A) (i+1) :=
  (funSpace p (famTy s.points)).level (by omega)

theorem pairs [Deep i] (s : Site E i R₀) :
    ObjectTrees.Pairing E (i+1) (index i R₀) (hold (U i)) (format i R₀) := by
  let h := univ E i
  let q := formatAt (s.pull h.drop) h.var
  let v₀ := (sumForm h (chooseType h q)).level (Nat.max_self _)
  exact ⟨v₀,h,q,v₀.same⟩

def entries (i : Nat) (M : Room X) (A f : Obj X) : Grid X :=
  fun q x₀ => closedAt M (fun y₀ w => fibre (M.pt y₀) i (val (A y₀) (family i M.pt y₀) (f y₀) x₀) w) q

def recordsAt (i : Nat) (M : Room X) (A f : Obj X) :=
  ballot i i M A (entries i M A f)

def observe (i : Nat) (M : Room X) (k : Obj X) :=
  recordsAt i M (ref i M k) (value i M k)

theorem regular [Layered.Fits i] (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A)) :
    Batch E R₀ i i A (entries i R₀ A f) := by
  refine ⟨p,?_⟩
  intro Y L m a r a₀
  let k := use (p.wk r) (famTy (s.points.wk r)) (b₀.pull r) a₀
  have q : Fits L (R₀.to m) i (fun z w => fibre (R₀.pt (m z)) i (val (A (m z)) (family i R₀.pt (m z)) (f (m z)) (a z)) w) := by
    intro Z K n v t v₀
    exact mapType (s.points.wk (r.comp t)) (k.pull t) v₀
  have t' := (s.pull r).stable q
  rw [Nat.max_self] at t'
  exact t'

theorem registered [Deep i] (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A)) :
    Fits E R₀ i (recordsAt i R₀ A f) := by
  have z := (regular s p b₀).poll s
  rw [Nat.max_self] at z
  exact z

theorem typed [Deep i] (s : Site E i R₀) (h : TermAt E k (index i R₀)) :
    Fits E R₀ i (observe i R₀ k) :=
  registered s ((pairs s).left h) ((pairs s).right h)

theorem usable [Deep i] (s : Site E i R₀) (h : TermAt E k (index i R₀)) :
    Cover E R₀ (observe i R₀ k) :=
  s.coverList (regular s ((pairs s).left h) ((pairs s).right h))
end Registry
end Place

end Annotated.Layered.Mahlo

/-! Use β to unpack a registered pair of indices. Each subsequent projection needs the
preserved test only at that address. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry
theorem assess [Deep i] (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A))
    {A' f' : Obj X} (p' : Form E A' i) (b' : TermAt E f' (info i R₀ A'))
    (c₀ : Same E A A' i) (c' : EqAt E f f' (info i R₀ A)) (w₀ : Here E R₀ w) :
    Same E (atW (recordsAt i R₀ A f) w) (atW (recordsAt i R₀ A' f') w) i := by
  let o := univ E i
  let u₀ := formatAt (s.pull o.drop) o.var
  let k₀ := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more o p p' c₀
  let z := k₀.more u₀ b₀ b' c'
  let e := o.drop.comp u₀.drop
  let a₀ := registered (s.pull e) (o.var.pull u₀.drop) u₀.var
  exact z.atType (a₀.use (w₀.pull e))

theorem evaluate [Deep i] (s : Site E i R₀) (p : Form E A i) (b₀ : TermAt E f (info i R₀ A))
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

theorem unchanged [Deep i] (s : Site E i R₀) : Preserves E R₀ R₀ (direct X) i := by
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
theorem Preserves.stash [Deep i] (h : Preserves E R₀ R₁ π i) (g : View E i j R₀ R₁ π)
    (p : Form E A i) (b₀ : TermAt E f (info i R₀ A)) :
    Cover E R₁ (raw π (recordsAt i R₀ A f)) := by
  let k := (pairs g.source).join p b₀
  refine Cover.map g.target (g.form (typed g.source k)) (g.form (registered g.source p b₀))
    (h (GeneralIIR.Tight.Section.Arrow.refl E) k) ?_
  intro Y L m w r v₀ a'
  exact a'.byEq (evaluate (g.source.pull r) (p.wk r) (b₀.pull r) (g.maps r v₀)).rev
end Registry
end Place

end Annotated.Layered.Mahlo

/-! Abstract a stable family of predicates without storing stability proofs in the
table. The double denial obtained by projecting the code agrees pointwise with the
original truth value. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

namespace Registry
def quoted (i : Nat) (M : Room X) (A : Obj X) (G : Grid X) : Obj X :=
  fun q => fn (A q) (family i M.pt q) fun a => fn (M.pt q) (U i) fun w => G q a w

def innerCode (i : Nat) (M : Room X) (G : Grid X) : Family X := fun x => fn (M.pt x.1) (U i) fun w => G x.1 x.2 w
def column (P : Row X) : Family X := fun x => P x.1 x.2
def testAt (i : Nat) (M : Room X) (A f a : Obj X) : Row X := fun q w => fibre (M.pt q) i (val (A q) (family i M.pt q) (f q) (a q)) w

theorem inside (s : Site E i R₀) (p : Fits E R₀ c P) :
    Form s.points.bind (column P) c :=
  p s.points.drop s.points.var

theorem abstracted [Layered.Fits i] (s : Site E i R₀) (p : Batch E R₀ i i A G) :
    TermAt p.size.bind (innerCode i R₀ G) (family i R₀.pt ∘ Prod.fst) := by
  let v₀ := s.pull p.size.drop
  exact chooseType v₀.points (inside v₀ (p.item p.size.drop p.size.var).typed)

theorem quoteAt [Layered.Fits i] (s : Site E i R₀) (p : Batch E R₀ i i A G) :
    TermAt E (quoted i R₀ A G) (info i R₀ A) :=
  funLam p.size (famTy s.points) (abstracted s p)

theorem look [Layered.Fits i] (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w) :
    Same E (atW (testAt i R₀ A (quoted i R₀ A G) a) w) (atW (right G a) w) i := by
  let b' := Script.beta p.size ((famTy s.points).wk p.size.drop) (abstracted s p) a₀
  exact (arrowEq s.points (univ E i) b' v₀ v₀.same).thenEq
    (letType s.points (inside s (p.part a₀).typed) v₀)

theorem readable [Layered.Fits i] (s : Site E i R₀) (p : Batch E R₀ i i A G) (a₀ : TermAt E a A) :
    Fits E R₀ i (testAt i R₀ A (quoted i R₀ A G) a) := by
  intro Y L m w r w₀
  exact mapType (s.points.wk r) ((use p.size (famTy s.points) (quoteAt s p) a₀).pull r) w₀

theorem sameRow [Layered.Fits i] (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w) :
    Has E (right (entries i R₀ A (quoted i R₀ A G)) a) w ↔ Has E (right G a) w := by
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

theorem sameNeg [Layered.Fits i] (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (a₀ : TermAt E a A) (v₀ : Here E R₀ w)
    (h : Has E (no R₀ (right (entries i R₀ A (quoted i R₀ A G)) a)) w) :
    Has E (no R₀ (right G a)) w := by
  let y₀ := (regular s p.size (quoteAt s p)).part a₀
  refine s.dismiss (p.part a₀).typed v₀ ?_
  intro Y L m v r e' k₀ t'
  exact (s.pull r).refute (y₀.typed.pull r) (v₀.pull r) (h.pull r) e' k₀
    ((sameRow (s.pull r) (p.pull r) (a₀.pull r) e').mpr t')
end Registry
end Place

end Annotated.Layered.Mahlo

/-! A cover with a singleton index suffices for any given registration. A one-entry
family gives the alternatives needed for negation, without a program deciding
arbitrary predicates. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem mapAlternatives [Deep i] [Deep j] {A' B' : Obj X}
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
theorem realize [Deep i] (s : Site E i R₀) (p : Batch E R₀ i i A G)
    (v₀ : Here E R₀ w) (h : Has E (recordsAt i R₀ A (quoted i R₀ A G)) w) :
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

theorem mapBallot (L : Base Y) (m : Y → X) (v : Obj Y) (π : Row X)
    (l i : Nat) (M : Room X) (A : Obj X) (G : Grid X) :
    Has L ((raw π (ballot l i M A G)) ∘ m) v ↔
    Has L (ballot l i (M.to m) (A ∘ m) (G ∘ m)) (atW (π ∘ m) v) := Iff.rfl

variable (h : Preserves E R₀ R₁ π i) (g : View E i j R₀ R₁ π)
include h g

theorem Preserves.projected [Deep i] (p : Batch E R₀ i i A G) :
    Cover E R₁ (raw π (ballot i i R₀ A G)) := by
  let e' := quoteAt g.source p
  refine Cover.map g.target (g.form (registered g.source p.size e')) (g.form (p.poll g.source))
    (h.stash g p.size e') ?_
  intro Y L m w r v₀ a'
  apply (mapBallot L m w π i i R₀ A G).mpr
  exact realize (g.source.pull r) (p.pull r) (g.maps r v₀)
    ((mapBallot L m w π i i R₀ A (entries i R₀ A (quoted i R₀ A G))).mp a')

def oneRow (P : Row X) : Grid X := fun q _ => P q

omit h g in
theorem singleton [Layered.Fits i] (p : Fixed E R₀ i P) :
    Batch E R₀ i i (hold (unit i)) (oneRow P) :=
  ⟨one E i,fun r _ => p.pull r⟩

omit h g in
theorem first [Deep i] (s : Site E i R₀) (p : Fixed E R₀ i P)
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

theorem Preserves.fork [Deep i] [Layered.Fits j] (p : Fixed E R₀ i P) : Fork E R₀ R₁ π P := by
  let z := singleton p
  refine (g.forked p.typed).mp (Cover.map g.target (g.form (z.poll g.source))
    (g.form (Fits.sign g.source p.typed)) (h.projected g z) ?_)
  intro Y L m w r v₀ a'
  exact first (g.source.pull r) (p.pull r) (g.maps r v₀) a'
end Registry
end Place

end Annotated.Layered.Mahlo

/-! Lift a small index by taking its product with a unit type. Projection and its
first computation law recover the universal assertion and the counterexample without
universe cumulativity. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

theorem padded [Layered.Fits l] [Layered.Fits i] (p : Batch E R₀ l i A G) (d₀ : l ≤ i) :
    Batch E R₀ i i (pad l i A) (expand l i A G) := by
  refine ⟨(timesForm p.size (one E i)).level (Nat.max_eq_right d₀),?_⟩
  intro Y L m b r b₀
  exact p.item r (project (p.size.wk r) (one L i) b₀)

theorem repack [Layered.Fits i] [Layered.Fits l] (p : Batch E R₀ l i A G) (a₀ : TermAt E a A) :
    ∃ b, TermAt E b (pad l i A) ∧ EqAt E (forget l i A b) a A := by
  let u₀ := one E i
  let h := p.size
  let e₀ := constBeta h a₀ u₀
  exact ⟨_,pairOf h u₀ a₀ (Script.sole E i),
    firstBeta h (constant h u₀) a₀ ((Script.sole E i).conv e₀.rev)⟩

theorem strip [Layered.Fits l] [Layered.Fits i] (p : Batch E R₀ l i A G) (d₀ : l ≤ i) (v₀ : Here E R₀ w)
    (h : Has E (gather (pad l i A) (expand l i A G)) w) :
    Has E (gather A G) w := by
  refine p.bring v₀ ?_
  intro Y L m a r a₀
  let k₀ := p.pull r
  obtain ⟨_,b₀,e₀⟩ := repack k₀ a₀
  let v' := v₀.pull r
  let c₀ := (ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl L)).more k₀.size
    (project k₀.size (one L i) b₀) a₀ e₀
  exact ((padded k₀ d₀).apply v' (h.pull r) b₀).byEq
    (c₀.atType (k₀.inside v'))

theorem clear [Deep i] [Deep l] (s : Site E i R₀) (p : Batch E R₀ l i A G) (d₀ : l ≤ i)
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

theorem Preserves.small [Deep l] [Deep i] [Layered.Fits j] (h : Preserves E R₀ R₁ π i) (g : View E i j R₀ R₁ π)
    (p : Batch E R₀ l i A G) (d₀ : l ≤ i) : AddressClosure E R₀ R₁ π A G := by
  let e' := padded p d₀
  refine (g.surveyed p).mp (Cover.map g.target (g.form (e'.poll g.source))
    (g.form (p.poll g.source)) (h.projected g e') ?_)
  intro Y L m v r v₀ h'
  apply (mapBallot L m v π l i R₀ A G).mpr
  exact clear (g.source.pull r) (p.pull r) d₀ (g.maps r v₀)
    ((mapBallot L m v π i i R₀ (pad l i A) (expand l i A G)).mp h')

end Registry
end Place

end Annotated.Layered.Mahlo

/-! Once a projection preserves registration, transport every constructor of the
stable fragment directly. Object-level existence is defined by negation and universal
quantification. The required alternatives are already registered. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

theorem negate [Layered.Fits j] [Deep i] (h : Kept E R₀ R₁ π i j P Q) :
    Kept E R₀ R₁ π i j (no R₀ P) (no R₁ Q) := by
  simpa only [Nat.max_self] using g.opposite h (g.retained.fork g.toView h.before)

theorem imply [Deep i] [Layered.Fits j] (h : Kept E R₀ R₁ π i j P Q) (h' : Kept E R₀ R₁ π i j P' Q') :
    Kept E R₀ R₁ π i j (arrowTo i R₀ P P') (arrowTo j R₁ Q Q') :=
  g.negate (g.combine h (g.negate h'))

theorem every [Deep l] [Deep i] [Layered.Fits j] (p : Moves E R₀ R₁ π l i j A G H) (d₀ : l ≤ i) :
    Kept E R₀ R₁ π i j (gather A G) (gather A H) := by
  let v₀ := g.retained.small g.toView p.left d₀
  simpa only [Nat.max_eq_right d₀,Nat.max_eq_right (Nat.le_trans d₀ g.increase)]
    using p.preserve g.toView v₀

theorem someRow [Deep l] [Deep i] [Layered.Fits j] (p : Moves E R₀ R₁ π l i j A G H) (d₀ : l ≤ i) :
    Kept E R₀ R₁ π i j (someAt R₀ A G) (someAt R₁ A H) :=
  g.negate (g.every ⟨p.size,fun r a₀ => (g.pull r).negate (p.link r a₀)⟩ d₀)

theorem globalTruth (h : Kept E R₀ R₁ π i j P Q) (p : Everywhere E R₀ P) :
    Everywhere E R₁ Q :=
  fun ⦃_ _ _ _⦄ r u₀ => (h.pull r).liftAt (g.toView.pull r) u₀ (p r (g.maps r u₀))

end Reserved
end Place

end Annotated.Layered.Mahlo

/-! Adjoin a higher unit component to each old point to place the points, advance and
stopping in the next universe. Preservation uses the first projection equation for
pairs, without cumulativity or function extensionality. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

theorem Chart.sameAt (s : Chart E i R₀) (p : Fits E R₀ l P)
    (h : Here E R₀ x) (h' : Here E R₀ y) (e₀ : EqAt E x y R₀.pt) :
    Same E (atW P x) (atW P y) l :=
  ((ObjectTrees.reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more s.points h h' e₀).atType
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

theorem plus [Layered.Fits i] [Layered.Fits j] (p : Form E A i) (h : TermAt E v A) :
    TermAt E (up i j A v) (pad i j A) :=
  pairOf p (one E j) h (Script.sole E j)

theorem retract [Layered.Fits i] [Layered.Fits j] (p : Form E A i) (h : TermAt E v A) :
    EqAt E (atW (down i j A) (up i j A v)) v A :=
  firstBeta p (constant p (one E j)) h ((Script.sole E j).conv (constBeta p h (one E j)).rev)

theorem packProof [Layered.Fits i] [Layered.Fits j] (p : Form E A i) :
    Able E (pad i j A) ↔ Able E A :=
  ⟨fun ⟨_,t₀⟩ => ⟨_,project p (one E j) t₀⟩,fun ⟨_,t₀⟩ => ⟨_,plus p t₀⟩⟩

end Registry
end Place

end Annotated.Layered.Mahlo

/-! A registry consists of an index type and a family of branch conditions. Mapping
the new branches pointwise back to the old ones preserves the old covers. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

end Annotated.Layered.Mahlo

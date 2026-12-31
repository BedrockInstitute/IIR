module

public import IIR.Widths.Induction

@[expose] public section

set_option autoImplicit false

/-! Interpret pointwise implication and relative denial on any small preorder with
stopping, using derivations in the object calculus. The fixed object expression works
after arbitrary explicit substitutions. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

abbrev Row (X : Type) := X → Term → Term
abbrev Grid (X : Type) := X → Term → Term → Term

def atW (P : Row X) (w : Obj X) : Obj X := fun q => P q (w q)
def right (G : Grid X) (w : Obj X) : Row X := fun q => G q (w q)
def cell (G : Grid X) (u v : Obj X) : Obj X := atW (right G u) v
structure Room (X : Type) where
  pt : Obj X
  rel : Grid X
  stop : Row X

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

def Room.to (S : Room X) (m : Y → X) : Room Y :=
  ⟨S.pt ∘ m,S.rel ∘ m,S.stop ∘ m⟩

abbrev Here (E : Base X) (S : Room X) (w : Obj X) := TermAt E w S.pt
abbrev Has (E : Base X) (P : Row X) (w : Obj X) := Able E (atW P w)
abbrev Way (E : Base X) (S : Room X) (x y : Obj X) := Has E (right S.rel x) y
abbrev Halt (E : Base X) (S : Room X) (x : Obj X) := Has E S.stop x
structure Chart (E : Base X) (i : Nat) (S : Room X) : Prop where
  points : Form E S.pt i
  passage : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Here L (S.to m) v → Form L (cell (S.rel ∘ m) u v) i
  bottom : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Form L (atW (S.stop ∘ m) u) i

structure Site (E : Base X) (i : Nat) (S : Room X) : Prop extends Chart E i S where
  stay : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Way L (S.to m) u u
  chain : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v w : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Here L (S.to m) v → Here L (S.to m) w →
    Way L (S.to m) u v → Way L (S.to m) v w → Way L (S.to m) u w
  pass : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    Here L (S.to m) u → Here L (S.to m) v →
    Way L (S.to m) u v → Halt L (S.to m) u → Halt L (S.to m) v

theorem Chart.pull (s : Chart E i R₀) (r : Arrow L E m) : Chart L i (R₀.to m) :=
  ⟨s.points.wk r,fun a₀ => s.passage (r.comp a₀),fun a₀ => s.bottom (r.comp a₀)⟩
theorem Site.pull (s : Site E i R₀) (r : Arrow L E m) : Site L i (R₀.to m) :=
  ⟨s.toChart.pull r,fun a₀ => s.stay (r.comp a₀),fun a₀ => s.chain (r.comp a₀),
    fun a₀ => s.pass (r.comp a₀)⟩

def Fits (E : Base X) (S : Room X) (j : Nat) (P : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w : Obj Y⦄, Arrow L E m →
  Here L (S.to m) w → Form L (atW (P ∘ m) w) j

theorem Fits.pull (f₀ : Fits E R₀ j P) (r : Arrow L E m) :
    Fits L (R₀.to m) j (P ∘ m) :=
  fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ a₀ => f₀ (r.comp a₀)

theorem Fits.use (f₀ : Fits E R₀ j P) (p : Here E R₀ w) : Form E (atW P w) j :=
  f₀ (GeneralIIR.Tight.Section.Arrow.refl E) p

def no (S : Room X) (P : Row X) : Row X :=
  fun q w => pi (S.pt q) fun v => S.rel q w v ⟶ P q v ⟶ S.stop q v

def localAt (S : Room X) (P : Row X) (w : Obj X) : Family X :=
  line (cell (S.rel ∘ Prod.fst) (next w) Prod.snd)
    (line (atW (P ∘ Prod.fst) Prod.snd) (atW (S.stop ∘ Prod.fst) Prod.snd))

theorem Chart.inner (s : Chart E i R₀) (h : Fits E R₀ j P)
    (p : Here E R₀ w) (v₀ : Here E R₀ v) :
    Form E (line (cell R₀.rel w v) (line (atW P v) (atW R₀.stop v))) (max i j) :=
  (funSpace (s.passage (GeneralIIR.Tight.Section.Arrow.refl E) p v₀)
    (funSpace (h.use v₀) (s.bottom (GeneralIIR.Tight.Section.Arrow.refl E) v₀))).level (by omega)

theorem Chart.atNext (s : Chart E i R₀) (h : Fits E R₀ j P)
    (p : Here E R₀ w) :
    Form s.points.bind (localAt R₀ P w) (max i j) :=
  (s.pull s.points.drop).inner (h.pull s.points.drop) (p.pull s.points.drop) s.points.var

theorem Chart.fitsNo (s : Chart E i R₀) (h : Fits E R₀ j P) :
    Fits E R₀ (max i j) (no R₀ P) := by
  intro Y L m v r p
  let g := s.pull r
  exact (makePi g.points (g.atNext (h.pull r) p)).level (by omega)

theorem Chart.refute (s : Chart E i R₀) (h : Fits E R₀ j P)
    (p : Here E R₀ w) (a₀ : Has E (no R₀ P) w)
    (v₀ : Here E R₀ v) (u₀ : Way E R₀ w v) (b₀ : Has E P v) : Halt E R₀ v := by
  let b₁ := s.bottom (GeneralIIR.Tight.Section.Arrow.refl E) v₀
  let l₀ := h.use v₀
  let t₀ := Able.atPoint s.points (s.atNext h p) a₀ v₀
  exact (Able.arg t₀ (s.passage (GeneralIIR.Tight.Section.Arrow.refl E) p v₀) (funSpace l₀ b₁) u₀).arg l₀ b₁ b₀
end Place

end Annotated.Layered.Mahlo

/-! Abstract evidence of stopping in arbitrary later contexts and at arbitrary future
positions into an object term for relative denial. Double denial at the same
observation point can likewise be used when it becomes available. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

theorem assumeAt (h : Form E A i) (q : Form E B j)
    (v₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Able L (A ∘ m) → Able L (B ∘ m)) : Able E (line A B) :=
  Able.abstract h q (v₀ h.drop ⟨_,h.var⟩)

theorem Chart.dismiss (s : Chart E i R₀) (h : Fits E R₀ j P) (p : Here E R₀ w)
    (a₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v →
      Has L (P ∘ m) v → Halt L (R₀.to m) v) :
    Has E (no R₀ P) w := by
  let q := s.points
  let e := s.passage q.drop (p.pull q.drop) q.var
  let a := h q.drop q.var
  let b := s.bottom q.drop q.var
  refine Able.all q (s.atNext h p) (assumeAt e (funSpace a b) ?_)
  intro Y L m r n
  refine assumeAt (a.wk r) (b.wk r) ?_
  intro Z K e' u v
  exact a₀ (q.drop.comp (r.comp u)) (q.var.pull (r.comp u)) (n.pull u) v

theorem Site.against (s : Site E i R₀) (h : Fits E R₀ j P) (p : Here E R₀ w)
    (a₀ : Has E (no R₀ P) w) (q : Has E P w) : Halt E R₀ w :=
  s.refute h p a₀ p (s.stay (GeneralIIR.Tight.Section.Arrow.refl E) p) q

def Travels (E : Base X) (S : Room X) (P : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v w : Obj Y⦄,
    Arrow L E m → Here L (S.to m) v → Here L (S.to m) w →
    Way L (S.to m) v w → Has L (P ∘ m) v → Has L (P ∘ m) w

theorem Travels.pull (h : Travels E R₀ P) (r : Arrow L E m) :
    Travels L (R₀.to m) (P ∘ m) := fun ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ ⦃_⦄ a₀ => h (r.comp a₀)

theorem Site.goNo (s : Site E i R₀) (h : Fits E R₀ j P) :
    Travels E R₀ (no R₀ P) := by
  intro Y L m v w r p q l a
  refine (s.pull r).dismiss (h.pull r) q ?_
  intro Z K n u b₀ q₀ e₀ z₀
  exact (s.pull (r.comp b₀)).refute (h.pull (r.comp b₀)) (p.pull b₀)
    (a.pull b₀) q₀ (s.chain (r.comp b₀) (p.pull b₀) (q.pull b₀) q₀ (l.pull b₀) e₀) z₀

def closedAt (S : Room X) (P : Row X) := no S (no S P)

theorem Site.positive (s : Site E i R₀) (h : Fits E R₀ j P)
    (l₀ : Travels E R₀ P) (p : Here E R₀ w) (q : Has E P w) :
    Has E (closedAt R₀ P) w :=
  s.dismiss (s.fitsNo h) p fun r g t a₀ =>
    (s.pull r).against (h.pull r) g a₀ (l₀ r (p.pull r) g t (q.pull r))

structure Fixed (E : Base X) (S : Room X) (i : Nat) (P : Row X) : Prop where
  typed : Fits E S i P
  move : Travels E S P
  back : ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (S.to m) w → Has L (closedAt S P ∘ m) w → Has L (P ∘ m) w

theorem Fixed.pull (h : Fixed E R₀ j P) (r : Arrow L E m) :
    Fixed L (R₀.to m) j (P ∘ m) :=
  ⟨h.typed.pull r,h.move.pull r,fun a₀ => h.back (r.comp a₀)⟩

theorem Site.negative (s : Site E i R₀) (h : Fits E R₀ j P) (z₀ : Travels E R₀ P) :
    Fixed E R₀ (max i j) (no R₀ P) := by
  refine ⟨s.fitsNo h,s.goNo h,?_⟩
  intro Y L m w r p a
  refine (s.pull r).dismiss (h.pull r) p ?_
  intro Z K n v e v₀ z c
  let u₀ := r.comp e
  let g := s.pull u₀
  exact g.refute ((s.fitsNo (s.fitsNo h)).pull u₀) (p.pull e) (a.pull e) v₀ z
    (g.positive (h.pull u₀) (z₀.pull u₀) v₀ c)

theorem Site.stable (s : Site E i R₀) (h : Fits E R₀ j P) :
    Fixed E R₀ (max i j) (closedAt R₀ P) := by
  have t := s.negative (s.fitsNo h) (s.goNo h)
  rw [← Nat.max_assoc, Nat.max_self] at t
  exact t

end Place

end Annotated.Layered.Mahlo

/-! Stable assertions are closed under conjunction at the same level and under bounded
or unrestricted universal quantification. Evidence for the body remains available at
any new index supplied after substitution. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

theorem Fixed.extract (p : Fixed E R₀ j P) (w₀ : Here E R₀ w)
    (k₀ : Has E (closedAt R₀ P) w) : Has E P w := p.back (GeneralIIR.Tight.Section.Arrow.refl E) w₀ k₀

theorem Site.obtainAt (s : Site E i R₀) (p : Fixed E R₀ j P) (w₀ : Here E R₀ w)
    (q : Fits E R₀ l Q) (k₀ : Has E (closedAt R₀ Q) w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₀.to m) v → Way L (R₀.to m) (w ∘ m) v →
      Has L (Q ∘ m) v → Has L (P ∘ m) v) : Has E P w := by
  refine p.extract w₀ (s.dismiss (s.fitsNo p.typed) w₀ ?_)
  intro Y L m v r v₀ a n₀
  refine (s.pull r).against (s.fitsNo q |>.pull r) v₀
    (s.goNo (s.fitsNo q) r (w₀.pull r) v₀ a (k₀.pull r)) ?_
  refine (s.pull r).dismiss (q.pull r) v₀ ?_
  intro Z K n t' e t₀ b₀ f'
  let l₀ := r.comp e
  exact (s.pull l₀).refute (p.typed.pull l₀) (v₀.pull e) (n₀.pull e) t₀ b₀
    (h l₀ t₀ (s.chain l₀ (w₀.pull l₀) (v₀.pull e) t₀ (a.pull e) b₀) f')

def both (j : Nat) (P Q : Row X) : Row X :=
  fun r w => (times j j (P r w) (Q r w)).ty

theorem paired [Layered.Fits j] (p : Fixed E R₀ j P) (q : Fixed E R₀ j Q) (e : Here E R₀ w) :
    Has E (both j P Q) w ↔ Has E P w ∧ Has E Q w :=
  ⟨Able.split (p.typed.use e) (q.typed.use e),
    fun h => Able.paired (p.typed.use e) (q.typed.use e) h.1 h.2⟩

theorem Site.meetAt [Layered.Fits j] (s : Site E i R₀) (p : Fixed E R₀ j P) (q : Fixed E R₀ j Q) :
    Fixed E R₀ j (both j P Q) := by
  have f : Fits E R₀ j (both j P Q) := by
    intro Y L m w r p₀
    exact (timesForm (p.typed r p₀) (q.typed r p₀)).level (Nat.max_self _)
  refine ⟨f,?_,?_⟩
  · intro Y L m u v r a₀ b₀ n₀ h
    let k₀ := (paired (p.pull r) (q.pull r) a₀).mp h
    exact (paired (p.pull r) (q.pull r) b₀).mpr ⟨p.move r a₀ b₀ n₀ k₀.1,q.move r a₀ b₀ n₀ k₀.2⟩
  · intro Y L m w r e k₀
    refine (paired (p.pull r) (q.pull r) e).mpr ⟨?_,?_⟩
    · exact (s.pull r).obtainAt (p.pull r) e (f.pull r) k₀ fun u₀ z _ h =>
        ((paired (p.pull (r.comp u₀)) (q.pull (r.comp u₀)) z).mp h).1
    · exact (s.pull r).obtainAt (q.pull r) e (f.pull r) k₀ fun u₀ z _ h =>
        ((paired (p.pull (r.comp u₀)) (q.pull (r.comp u₀)) z).mp h).2
end Place

end Annotated.Layered.Mahlo

/-! A family of predicates holds at every object index exactly when the corresponding
Π-type has a term. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}

structure Batch (E : Base X) (S : Room X) (l j : Nat) (A : Obj X) (G : Grid X) : Prop where
  size : Form E A l
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    TermAt L u (A ∘ m) → Fixed L (S.to m) j (right (G ∘ m) u)

theorem Batch.pull (p : Batch E R₀ l j A G) (r : Arrow L E m) :
    Batch L (R₀.to m) l j (A ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,fun e => p.item (r.comp e)⟩

def gather (A : Obj X) (G : Grid X) : Row X :=
  fun r w => pi (A r) fun t => G r t w
def bodyAt (G : Grid X) (w : Obj X) : Family X :=
  cell (G ∘ Prod.fst) Prod.snd (next w)

namespace Batch
variable (p : Batch E R₀ l j A G)
include p

theorem part (a₀ : TermAt E a A) : Fixed E R₀ j (right G a) :=
  p.item (GeneralIIR.Tight.Section.Arrow.refl E) a₀

theorem inside (v₀ : Here E R₀ w) : Form p.size.bind (bodyAt G w) j :=
  (p.item p.size.drop p.size.var).typed.use (v₀.pull p.size.drop)

theorem fits : Fits E R₀ (max l j) (gather A G) := by
  intro Y L m w e q
  let r := p.pull e
  exact makePi r.size (r.inside q)

theorem apply (v₀ : Here E R₀ w) (h : Has E (gather A G) w) (u₀ : TermAt E u A) :
    Has E (right G u) w :=
  Able.atPoint p.size (p.inside v₀) h u₀

theorem bring (v₀ : Here E R₀ w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
      TermAt L a (A ∘ m) → Has L (right (G ∘ m) a) (w ∘ m)) :
    Has E (gather A G) w :=
  Able.all p.size (p.inside v₀) (h p.size.drop p.size.var)

theorem valid (s : Site E i R₀) : Fixed E R₀ (max l j) (gather A G) := by
  refine ⟨p.fits,?_,?_⟩
  · intro Y L m u v e u₀ v₀ z h
    refine (p.pull e).bring v₀ ?_
    intro Z K n a f₀ a₀
    let c := e.comp f₀
    exact (p.item c a₀).move (GeneralIIR.Tight.Section.Arrow.refl _) (u₀.pull f₀) (v₀.pull f₀) (z.pull f₀)
      ((p.pull c).apply (u₀.pull f₀) (h.pull f₀) a₀)
  · intro Y L m w e v₀ h
    refine (p.pull e).bring v₀ ?_
    intro Z K n a f₀ a₀
    let c := e.comp f₀
    exact (s.pull c).obtainAt (p.item c a₀) (v₀.pull f₀) (p.fits.pull c)
      (h.pull f₀) fun r t' _ b₀ => (p.pull (c.comp r)).apply t' b₀ (a₀.pull r)

end Batch
end Place

end Annotated.Layered.Mahlo

/-! A projection preserves advance and lifts stopping from the projected point.
Interpret the old predicate at the new position by double denial. Without any cover
one may lift an old assertion or use its evidence locally when the new assertion
holds. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

structure View (E : Base X) (i j : Nat) (M N : Room X) (π : Row X) : Prop where
  source : Site E i M
  target : Site E j N
  maps : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (N.to m) u → Here L (M.to m) (atW (π ∘ m) u)
  future : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y}, Arrow L E m →
    Here L (N.to m) u → Here L (N.to m) v → Way L (N.to m) u v →
    Way L (M.to m) (atW (π ∘ m) u) (atW (π ∘ m) v)
  finish : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (N.to m) u → Halt L (M.to m) (atW (π ∘ m) u) → Halt L (N.to m) u

def raw (π P : Row X) : Row X := fun q v => P q (π q v)
def reading (N : Room X) (π P : Row X) := closedAt N (raw π P)

namespace View
variable (g : View E i j R₀ R₁ π)
include g

theorem pull (r : Arrow L E m) :
    View L i j (R₀.to m) (R₁.to m) (π ∘ m) :=
  ⟨g.source.pull r,g.target.pull r,fun e' => g.maps (r.comp e'),
      fun e' => g.future (r.comp e'),fun e' => g.finish (r.comp e')⟩

theorem old (p : Here E R₁ w) : Here E R₀ (atW π w) := g.maps (GeneralIIR.Tight.Section.Arrow.refl _) p

theorem form (p : Fits E R₀ l P) : Fits E R₁ l (raw π P) := by
  intro Y L m w r t'
  exact p r (g.maps r t')

theorem positive (p : Fixed E R₀ l P) : Travels E R₁ (raw π P) := by
  intro Y L m u v r a b z
  exact p.move r (g.maps r a) (g.maps r b) (g.future r a b z)

theorem result (p : Fits E R₀ l P) :
    Fixed E R₁ (max j l) (reading R₁ π P) :=
  g.target.stable (g.form p)

theorem inject (p : Fixed E R₀ l P) (w₀ : Here E R₁ w) (h : Has E P (atW π w)) :
    Has E (reading R₁ π P) w :=
  g.target.positive (g.form p.typed) (g.positive p) w₀ h

theorem run (p : Fits E R₀ l P) (w₀ : Here E R₁ w) (h : Has E (reading R₁ π P) w)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → Way L (R₁.to m) (w ∘ m) v →
      Has L (P ∘ m) (atW (π ∘ m) v) → Halt L (R₁.to m) v) : Halt E R₁ w :=
  g.target.against (g.target.fitsNo (g.form p)) w₀ h
    (g.target.dismiss (g.form p) w₀ fun r q n' z => f₀ r q n' z)

theorem access (p : Fits E R₀ l P) (w₀ : Here E R₁ w)
    (h : Has E (reading R₁ π P) w) (q : Fixed E R₁ d Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
      Here L (R₁.to m) v → Way L (R₁.to m) (w ∘ m) v →
      Has L (P ∘ m) (atW (π ∘ m) v) → Has L (Q ∘ m) v) : Has E Q w :=
  g.target.obtainAt q w₀ (g.form p) h fun r z n' v₀ => f₀ r z n' v₀

end View
end Place

end Annotated.Layered.Mahlo

/-! The two branches of a cover for one formula are old positive evidence and old
relative denial. The continuation type is itself a Π-type of the object syntax. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f z t k : Obj X}

variable {Z : Type} {K : Base Z} {m : Y → X} {n : Z → Y} {l d : Nat}
namespace Place

variable {R₀ : Room X} {P Q : Row X} {G : Grid X} {w : Obj X}
variable {R₁ : Room X} {π : Row X} {T : Row X} {c e : Nat}

def oppose (N : Room X) (π P : Row X) : Row X := no N (raw π P)

def splitType (M N : Room X) (π P : Row X) : Row X :=
  fun q w => oppose N π P q w ⟶ oppose N π (no M P) q w ⟶ N.stop q w

def Everywhere (E : Base X) (N : Room X) (P : Row X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃w : Obj Y⦄,
    Arrow L E m → Here L (N.to m) w → Has L (P ∘ m) w

theorem Everywhere.pull (h : Everywhere E R₁ Q) (r : Arrow L E m) :
    Everywhere L (R₁.to m) (Q ∘ m) := by
  intro Z K n w u₀
  exact h (r.comp u₀)

def Fork (E : Base X) (M N : Room X) (π P : Row X) :=
  Everywhere E N (splitType M N π P)

theorem Fork.pull (h : Fork E R₀ R₁ π P) (r : Arrow L E m) :
    Fork L (R₀.to m) (R₁.to m) (π ∘ m) (P ∘ m) :=
  Everywhere.pull h r

def direct (X : Type) : Row X := fun _ w => w
theorem View.idAt (s : Site E i R₀) : View E i i R₀ R₀ (direct X) :=
  ⟨s,s,fun _ h => h,fun _ _ _ h => h,fun _ _ h => h⟩

theorem Site.single (s : Site E i R₀) (p : Fits E R₀ l P) :
    Fork E R₀ R₀ (direct X) P := by
  intro Y L m w r v₀
  let g := s.pull r
  let q := p.pull r
  let l₀ := (g.fitsNo q).use v₀
  let h := (g.fitsNo (g.fitsNo q)).use v₀
  let z := g.bottom (GeneralIIR.Tight.Section.Arrow.refl _) v₀
  refine assumeAt l₀ (funSpace h z) ?_
  intro Z K n e' d₀
  refine assumeAt (h.wk e') (z.wk e') ?_
  intro _ _ _ d' v'
  let a' := e'.comp d'
  exact (g.pull a').against ((g.fitsNo q).pull a') (v₀.pull a') v' (d₀.pull d')

namespace View
variable (g : View E i j R₀ R₁ π)
include g

/-- Recover the interpretation of old denial from denial in the new field. -/
theorem returnNo (p : Fits E R₀ l P) (h : Fork E R₀ R₁ π P)
    (w₀ : Here E R₁ w) (b₀ : Has E (oppose R₁ π P) w) :
    Has E (reading R₁ π (no R₀ P)) w := by
  let e₀ := g.form p
  let e₁ := g.form (g.source.fitsNo p)
  refine g.target.dismiss (g.target.fitsNo e₁) w₀ ?_
  intro Y L m v r u₀ l₀ c₀
  let a' := g.target.fitsNo e₀ r u₀
  let b' := g.target.fitsNo e₁ r u₀
  let z := g.target.bottom r u₀
  have t' := g.target.goNo e₀ r (w₀.pull r) u₀ l₀ (b₀.pull r)
  exact (Able.arg (h r u₀) a' (funSpace b' z) t').arg b' z c₀

theorem pushNo (p : Fixed E R₀ l P)
    (w₀ : Here E R₁ w) (b₀ : Has E (reading R₁ π (no R₀ P)) w) :
    Has E (oppose R₁ π P) w := by
  refine g.access (g.source.fitsNo p.typed) w₀ b₀
    (g.target.negative (g.form p.typed) (g.positive p)) ?_
  · intro Y L m u r u₀ _ n₀
    refine (g.target.pull r).dismiss ((g.form p.typed).pull r) u₀ ?_
    intro Z K n v f₀ v₀ t' h
    let j' := r.comp f₀
    exact g.finish j' v₀
      ((g.source.pull j').refute (p.typed.pull j') (g.maps j' (u₀.pull f₀)) (n₀.pull f₀)
        (g.maps j' v₀) (g.future j' (u₀.pull f₀) v₀ t') h)

end View
end Place

end Annotated.Layered.Mahlo

/-! Specify transport of a predicate by agreement of the two readings. The target
expression need not be syntactically identical to a double denial. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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
  h.agrees (GeneralIIR.Tight.Section.Arrow.refl _) p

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

end Annotated.Layered.Mahlo

/-! Cover a whole family by the alternatives that every entry holds or a specific old
index is denied. The latter index is an argument of the original Π. This assumes no
decision procedure for the individual assertions. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

def AddressClosure (E : Base X) (M N : Room X) (π : Row X) (A : Obj X) (G : Grid X) : Prop :=
  Everywhere E N (splitRows M N π A G)

theorem AddressClosure.pull (u₀ : AddressClosure E R₀ R₁ π A G) (r : Arrow L E m) :
    AddressClosure L (R₀.to m) (R₁.to m) (π ∘ m) (A ∘ m) (G ∘ m) :=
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

/-- Use the second kind of cover to recover the interpretation of an entire row. -/
theorem reverseRows (p : Batch E R₀ l d A G) (h : AddressClosure E R₀ R₁ π A G)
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
    AddressClosure E R₀ R₀ (direct X) A G := by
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

end Annotated.Layered.Mahlo

/-! Register a family once to transport its universal in both directions. Nested
universals may use distinct registrations as their arguments become available, without
commuting the two existential choices. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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

theorem collect (a₀ : AddressClosure E R₀ R₁ π A G) (w₀ : Here E R₁ w)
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

theorem preserve (a₀ : AddressClosure E R₀ R₁ π A G) :
    Kept E R₀ R₁ π (max l c) (max l d) (gather A G) (gather A G') :=
  ⟨p.left.valid g.source,p.second.valid g.target,
    fun r v₀ => ⟨(p.pull r).deliver (g.pull r) v₀,(p.pull r).collect (g.pull r) (a₀.pull r) v₀⟩⟩
end Moves

end Place

end Annotated.Layered.Mahlo

/-! Combine the readings when both old proofs are available together. Conjunction
needs no additional cover. -/
namespace Annotated.Layered.Mahlo
open Annotated.Write hiding U
open Annotated.Layered.Script

variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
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
variable [Layered.Fits l] [Layered.Fits d]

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

end Annotated.Layered.Mahlo

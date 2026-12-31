module

public import IIR.Interpretation.OrdinalTails

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.StableTest.Rise
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (F Matrix ren cons ball bex)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
variable {x y z r : M.D w} {k n : Nat} {ρ : M.Env k w}

section
/-! Distinguish extensional substitution of names from membership at successors.
Bounded quantifiers include all arguments that may appear later. -/
def Part (d : Diagram M) {w : M.World} (x y : M.D w) : Prop :=
  ∀ ⦃v⦄ (f : M.Map w v) (z : M.D v), d.Has z (M.send f x) → d.Has z (M.send f y)

def Equal (d : Diagram M) {w : M.World} (x y : M.D w) := Part d x y ∧ Part d y x
def ClosedUnder (d : Diagram M) {w : M.World} (x : M.D w) : Prop :=
  ∀ ⦃v⦄ (f : M.Map w v) (y : M.D v), d.Has y (M.send f x) → Part d y (M.send f x)

theorem Part.here (p : Part d x y) (h : d.Has z x) : d.Has z y := by
  have t := p M.stay z (by rw [M.here]; exact h)
  rw [M.here] at t
  exact t

theorem Part.next (p : Part d x y) (f : M.Map w v) :
    Part d (M.send f x) (M.send f y) := by
  intro u g z h
  rw [← M.path] at h ⊢
  exact p _ _ h

theorem Equal.next (p : Equal d x y) (f : M.Map w v) :
    Equal d (M.send f x) (M.send f y) :=
  ⟨p.1.next f,p.2.next f⟩

theorem boundedPart (d : Diagram M) (ρ : M.Env k w) (i j : Fin k) :
    d.Holds ρ (SetLogic.subeq i j) ↔ Part d (ρ i) (ρ j) := by
  constructor
  · intro q v f x h
    have t := Diagram.read (d:=d) (ρ:=M.move f ρ) (x:=i)
      (B:=.mem 0 j.succ) (stronger (A:=SetLogic.subeq i j) f q) x h
    exact (lookup _ _ _).mp t
  · intro q
    apply Diagram.bounded
    intro v f x h
    exact (lookup _ _ _).mpr (q f x h)

theorem boundedSet (d : Diagram M) (ρ : M.Env k w) (i : Fin k) :
    d.Holds ρ (SetLogic.tran i) ↔ ClosedUnder d (ρ i) := by
  constructor
  · intro q v f x h
    have t : d.Holds (cons x (M.move f ρ)) (SetLogic.subeq 0 i.succ) :=
      Diagram.read (d:=d) (ρ:=M.move f ρ) (x:=i) (B:=SetLogic.subeq 0 i.succ) (stronger (A:=SetLogic.tran i) f q) x h
    exact (boundedPart d (cons x (M.move f ρ)) 0 i.succ).mp t
  · intro q
    apply Diagram.bounded
    intro v f x h
    exact (boundedPart d (cons x (M.move f ρ)) 0 i.succ).mpr (q f x h)

theorem boundedEqual (d : Diagram M) (ρ : M.Env k w) (i j : Fin k) :
    d.Holds ρ (SetLogic.eqv i j) ↔ Equal d (ρ i) (ρ j) :=
  and_congr (boundedPart d ρ i j) (boundedPart d ρ j i)

end

section
/-! At each successor it suffices for the old image to exhaust the members of the
represented domain. Only children with true guards contribute. Extensionality and an
old representative for each such child yield transitivity. -/
def Extends (d : Diagram M) (w : M.World) : Prop :=
  ∀ ⦃v⦄ (_f : M.Map w v) (x y z : M.D v), Equal d x y → d.Has x z → d.Has y z

theorem replaceLeft (e : Present d w SetLogic.ext) (u : Equal d x y) (g : d.Has x z) : d.Has y z := by
  let σ : M.Env 3 w := cons z (cons y (cons x Fin.elim0))
  let V : F 3 := SetLogic.imp (.mem 2 0) (.mem 1 0)
  let C : F 3 := SetLogic.imp (SetLogic.eqv 2 1) V
  have a : d.Holds (cons x Fin.elim0) (.all (.all C)) :=
    allAt (d:=d) (w:=w) (ρ:=Fin.elim0) (B:=.all (.all C)) e x
  have b : d.Holds (cons y (cons x Fin.elim0)) (.all C) :=
    allAt (d:=d) (w:=w) (ρ:=cons x Fin.elim0) (B:=.all C) a y
  have c : d.Holds σ C := allAt (d:=d) (w:=w) (ρ:=cons y (cons x Fin.elim0)) (B:=C) b z
  have h : d.Holds σ V :=
    applyAt (d:=d) (w:=w) (ρ:=σ) (A:=SetLogic.eqv 2 1) (B:=V) c ((boundedEqual d σ 2 1).mpr u)
  exact (lookup σ 1 0).mp (applyAt (d:=d) (w:=w) (ρ:=σ)
    (A:=.mem 2 0) (B:=.mem 1 0) h ((lookup σ 2 0).mpr g))

theorem extended (e : Present d w SetLogic.ext) : Extends d w :=
  fun _ f _ _ _ => replaceLeft (e.next f)

structure Packed (d : Diagram M) {w : M.World} (z : M.D w) where
  old : ∀ ⦃v⦄, M.Map w v → M.D v → Prop
  lands : ∀ ⦃v⦄ (f : M.Map w v) (x : M.D v), old f x → d.Has x (M.send f z)
  exhaust : ∀ ⦃v⦄ (f : M.Map w v) (x : M.D v), d.Has x (M.send f z) →
    (∀ ⦃u⦄ (g : M.Map v u) (x' : M.D u), old (M.comp f g) x' →
      Part d (M.send g x) x' → M.stop u) → M.stop v
  children : ∀ ⦃v⦄ (f : M.Map w v) (x y : M.D v), old f x → d.Has y x →
    (∀ ⦃u⦄ (g : M.Map v u) (y' : M.D u), old (M.comp f g) y' →
      Equal d y' (M.send g y) → M.stop u) → M.stop v

theorem Has.continue (f : M.Map w v) (a : d.Has x y) : d.Has (M.send f x) (M.send f y) :=
  ship f a

theorem Packed.under (p : Packed d z) (e : Extends d w) : ClosedUnder d z := by
  intro v f x a u g y b
  apply d.mem.stable (w:=u) (ρ:=Pair y (M.send g (M.send f z)))
  intro m k no
  let j := M.comp f (M.comp g k)
  have i : d.Has (M.send k (M.send g x)) (M.send j z) := by
    simp only [j,M.path]
    exact ship k (ship g a)
  refine p.exhaust j _ i ?_
  intro n r x' old part
  have c := part.here (ship r (ship k b))
  refine p.children _ _ _ old c ?_
  intro l q y' h t
  have a' := e (M.comp (M.comp j r) q) _ _ _ t (p.lands _ _ h)
  exact no (M.comp r q) (by
    simp only [j,M.path] at a'
    rw [Pair,insert,insert]
    unfold Frame.move
    simpa only [Pair,Has,M.path] using a')

end

section
/-! Express totality in the relative semantics, both with and without a bound on the
replies. Quantifiers include all arguments appearing at future positions. -/
variable {C : F (k+2)}

def Reply (d : Diagram M) {w} (C : F (k+2)) (ρ : M.Env k w)
    (x y : M.D w) := d.Holds (cons y (cons x ρ)) C

def Ready (d : Diagram M) {w} (C : F (k+2)) (ρ : M.Env k w) (x : M.D w) :=
  ∀ ⦃v⦄ (a : M.Map w v) (i : M.D v), d.Has i (M.send a x) →
    d.Holds (cons i (M.move a ρ)) (.ex C)

def Bound (d : Diagram M) {w} (C : F (k+2)) (ρ : M.Env k w) (x y : M.D w) :=
  ∀ ⦃v⦄ (a : M.Map w v) (i : M.D v), d.Has i (M.send a x) →
    (∀ ⦃u⦄ (b : M.Map v u) (z : M.D u), d.Has z (M.send b (M.send a y)) →
      Reply d C (M.move b (M.move a ρ)) (M.send b i) z → M.stop u) → M.stop v

abbrev query (C : F (k+2)) : F (k+1) :=
  ball 0 (.ex (ren (SetLogic.up (SetLogic.up Fin.succ)) C))

abbrev result (C : F (k+2)) : F (k+2) :=
  ball 1 (bex 1 (ren (SetLogic.up (SetLogic.up SetLogic.shift₂)) C))

theorem ask (h : d.Holds (cons x ρ) (query C)) : Ready d C ρ x := by
  intro v a i l
  have p : d.Holds (cons (M.send a x) (M.move a ρ)) (query C) := by
    rw [← insert]
    exact stronger (d:=d) (ρ:=cons x ρ) (A:=query C) a h
  have t : d.Holds (cons i (cons (M.send a x) (M.move a ρ)))
      (ren (SetLogic.up Fin.succ) (.ex C)) :=
    read (d:=d) (B:=ren (SetLogic.up Fin.succ) (.ex C)) (x:=0) p i l
  unfold Diagram.Holds at t
  rw [renamed] at t
  have e : cons i (cons (M.send a x) (M.move a ρ)) ∘ SetLogic.up Fin.succ = cons i (M.move a ρ) := by
    funext j
    cases j using Fin.cases <;> rfl
  change d.Holds (cons i (cons (M.send a x) (M.move a ρ)) ∘ SetLogic.up Fin.succ) (.ex C) at t
  rw [e] at t
  exact @t

theorem Bound.answer (h : Bound d C ρ x y) : d.Holds (cons y (cons x ρ)) (result C) := by
  apply Diagram.bounded
  intro v a i p u b n
  rw [insert,insert,insert,insert,insert] at n
  refine h (M.comp a b) (M.send b i) (by rw [M.path]; exact ship b p) ?_
  intro j f z l r
  rw [past] at r
  rw [M.path a b] at l
  apply IIR.Beth.Frame.Truth.clash (P:=d.val (.and (.mem 0 (Fin.succ 1)) (ren (SetLogic.up (SetLogic.up SetLogic.shift₂)) C))) (n f z)
  refine ⟨(lookup _ 0 (Fin.succ 1)).mpr l,?_⟩
  rw [insert,insert,insert]
  unfold Reply Diagram.Holds at r
  rw [renamed]
  have e : cons z (cons (M.send f (M.send b i))
      (cons (M.send f (M.send b (M.send a y))) (cons (M.send f (M.send b (M.send a x)))
       (M.move f (M.move b (M.move a ρ)))))) ∘ (SetLogic.up (SetLogic.up SetLogic.shift₂)) =
      cons z (cons (M.send f (M.send b i)) (M.move f (M.move b (M.move a ρ)))) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  exact (show (d.val C).atW _ from e.symm ▸ r)

end

section
/-! Pure formulas respect substitution of extensionally equal names. At an unbounded
quantifier the new argument is arbitrary. -/
variable {σ : M.Env k w} {C : F k}

theorem Extends.next (a : Extends d w) (f : M.Map w v) : Extends d v :=
  fun _ g => a (M.comp f g)

def Same (d : Diagram M) {w} (ρ σ : M.Env k w) := ∀ i, Equal d (ρ i) (σ i)

theorem Equal.refl (d : Diagram M) (x : M.D w) : Equal d x x :=
  ⟨fun _ _ _ a => a,fun _ _ _ a => a⟩

theorem Equal.flip (a : Equal d x y) : Equal d y x := ⟨a.2,a.1⟩

theorem Same.next (a : Same d ρ σ) (f : M.Map w v) : Same d (M.move f ρ) (M.move f σ) :=
  fun i => (a i).next f

theorem Same.more (a : Same d ρ σ) (x : M.D w) : Same d (cons x ρ) (cons x σ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Equal.refl _ _
  | succ i => exact a i

theorem Same.rev (a : Same d ρ σ) : Same d σ ρ := fun i => (a i).flip

theorem Same.atom (u : Extends d w) (a : Same d ρ σ) (i j : Fin k)
    (h : d.Holds ρ (.mem i j)) : d.Holds σ (.mem i j) :=
  (lookup σ i j).mpr
    (u M.stay _ _ _ (a i) ((a j).1.here ((lookup ρ i j).mp h)))

theorem Same.invariant (u : Extends d w) (a : Same d ρ σ) (c : SetLogic.Pure C) :
    d.Holds ρ C ↔ d.Holds σ C := by
  induction c generalizing w with
  | pos => exact ⟨a.atom u _ _,a.rev.atom u _ _⟩
  | @negative l i j =>
    constructor
    · intro t v f h
      exact t f ((a.next f).rev.atom (u.next f) i j h)
    · intro t v f h
      exact t f ((a.next f).atom (u.next f) i j h)
  | both _ _ r s => exact and_congr (r u a) (s u a)
  | join _ _ r s =>
    constructor
    · intro t v f y
      exact t f ⟨fun {_} g h => y.1 g ((r ((u.next f).next g) ((a.next f).next g)).mp h),
        fun {_} g h => y.2 g ((s ((u.next f).next g) ((a.next f).next g)).mp h)⟩
    · intro t v f y
      exact t f ⟨fun {_} g h => y.1 g ((r ((u.next f).next g) ((a.next f).next g)).mpr h),
        fun {_} g h => y.2 g ((s ((u.next f).next g) ((a.next f).next g)).mpr h)⟩
  | each _ r =>
    constructor
    · intro t v f x
      exact (r (u.next f) ((a.next f).more x)).mp (t f x)
    · intro t v f x
      exact (r (u.next f) ((a.next f).more x)).mpr (t f x)
  | some _ r =>
    constructor
    · intro t v f y
      refine t f ?_
      intro l g x j b h
      exact y g x b ((r (((u.next f).next g).next b) ((((a.next f).next g).more x).next b)).mp h)
    · intro t v f y
      refine t f ?_
      intro l g x j b h
      exact y g x b ((r (((u.next f).next g).next b) ((((a.next f).next g).more x).next b)).mpr h)

end

section
variable {C : F (k+2)}

section
/-! An open index with a cover. An extension may be needed to match a member with the
indexed name. The two extension maps need agree only on the original arguments. -/
structure Slot (d : Diagram M) {w : M.World} (x : M.D w) where
  fresh : M.World
  line : M.Map w fresh
  item : M.D fresh
  active : ∀ ⦃v⦄, M.Map fresh v → Prop
  hits : ∀ ⦃v⦄ (f : M.Map fresh v), active f →
    d.Has (M.send f item) (M.send f (M.send line x))
  cover : ∀ ⦃v⦄ (f : M.Map w v) (z : M.D v), d.Has z (M.send f x) →
    (∀ ⦃u⦄ (a : M.Map v u) (b : M.Map fresh u),
      (∀ r, M.send a (M.send f r) = M.send b (M.send line r)) →
      Equal d (M.send b item) (M.send a z) → active b → M.stop u) → M.stop v

namespace Slot
variable (s : Slot d x)

def Wins (C : F (k+2)) (ρ : M.Env k w) (y : M.D w) : Prop :=
  ∀ ⦃v⦄ (f : M.Map s.fresh v), s.active f →
   (∀ ⦃u⦄ (g : M.Map v u) (z : M.D u), d.Has z (M.send g (M.send f (M.send s.line y))) →
     Reply d C (M.move g (M.move f (M.move s.line ρ))) (M.send g (M.send f s.item)) z → M.stop u) →
   M.stop v

theorem enough (h : Extends d w) (b : Matrix C) (t : s.Wins C ρ y) :
    Bound d C ρ x y := by
  intro v f z r p
  refine s.cover f z r ?_
  intro a u l e q i
  refine t l i ?_
  intro j g b₀ g₀ t₀
  apply p (M.comp u g) b₀
  · rw [M.path,e]
    exact g₀
  · rw [M.path,past]
    have ne : Same d (cons (M.send l s.item) (M.move l (M.move s.line ρ)))
        (cons (M.send u z) (M.move u (M.move f ρ))) := by
      intro c
      cases c using Fin.cases with
      | zero => exact q
      | succ c =>
        change Equal d (M.send l (M.send s.line (ρ c))) (M.send u (M.send f (ρ c)))
        rw [e]
        exact Equal.refl _ _
    have me := (ne.next g).more b₀
    rw [insert,insert] at me
    exact (me.invariant (h.next (M.comp (M.comp f u) g)) b.pure).mp t₀

theorem asked (t : Ready d C ρ x) (f : M.Map s.fresh v) (i : s.active f) :
    d.Holds (cons (M.send f s.item) (M.move f (M.move s.line ρ))) (.ex C) := by
  rw [← past]
  apply t
  rw [M.path]
  exact s.hits f i

end Slot

end

section
/-! Challenge a single open index. Once stopping is proved, obtain a list and package
it at the original position. Individual denials do not choose witnesses. -/
structure Ask (s : Slot d x) (C : F (k+2)) (ρ : M.Env k w) where
  challenged : M.World
  step : M.Map s.fresh challenged
  guard : s.active step
  rejects : ∀ ⦃v⦄ (f : M.Map challenged v) (z : M.D v),
    Reply d C (M.move f (M.move step (M.move s.line ρ))) (M.send f (M.send step s.item)) z →
    M.stop v

structure Menu (s : Slot d x) (C : F (k+2)) (ρ : M.Env k w) where
  covers : ∀ ⦃v⦄, M.Map s.fresh v → M.D v → Prop
  test : ∀ ⦃v⦄ (f : M.Map s.fresh v), s.active f →
    (∀ ⦃u⦄ (g : M.Map v u) (z : M.D u), covers (M.comp f g) z →
      Reply d C (M.move g (M.move f (M.move s.line ρ))) (M.send g (M.send f s.item)) z → M.stop u) →
    M.stop v
  bound : M.D w
  contains : ∀ ⦃v⦄ (f : M.Map s.fresh v) (z : M.D v), covers f z →
    d.Has z (M.send f (M.send s.line bound))

variable {s : Slot d x}

theorem Ask.invoke (a : Ask s C ρ) (h : Ready d C ρ x) : M.stop a.challenged := by
  refine unpack (d:=d) (C:=C) (ρ:=cons (M.send a.step s.item) (M.move a.step (M.move s.line ρ)))
    (w:=a.challenged) (s.asked h _ a.guard) ?_
  intro v f z t
  rw [insert] at t
  exact a.rejects f z t

theorem Menu.answer (m : Menu s C ρ) : s.Wins C ρ m.bound := by
  intro v f t r
  refine m.test f t ?_
  intro u g z e q
  exact r g z (by rw [← M.path]; exact m.contains _ _ e) q

theorem solve (b : Matrix C) (e : Extends d w) (a : Ask s C ρ)
    (take : M.stop a.challenged → Nonempty (Menu s C ρ))
    (h : Ready d C ρ x) : ∃ y : M.D w, Bound d C ρ x y := by
  obtain ⟨m⟩ := take (a.invoke h)
  exact ⟨m.bound, s.enough e b m.answer⟩

end

section
/-! Recover the original SetLogic.KP.col sentence from open questions and a bound for
a single list. Bind the parameters only when collection is requested. -/
def Payments (d : Diagram M) (w : M.World) (C : F (k+2)) : Prop :=
  ∀ ⦃v⦄ (_f : M.Map w v) (x : M.D v) (e : M.Env k v),
    ∃ (s : Slot d x) (a : Ask s C e), M.stop a.challenged → Nonempty (Menu s C e)

theorem withParams {A : F k}
    (h : ∀ ⦃v⦄ (_f : M.Map w v) (e : M.Env k v), d.Holds e A) :
    Present d w (SetLogic.close A) := by
  induction k with
  | zero => exact h M.stay Fin.elim0
  | succ k g =>
    apply g (A:=.all A)
    intro v f e u a x
    exact h (M.comp f a) (cons x (M.move a e))

theorem collected (b : Matrix C) (e : Extends d w) (r : Payments d w C) :
    Present d w (SetLogic.close (SetLogic.collect C)) := by
  apply withParams
  intro v f ρ u a x
  apply Diagram.imply (A:=query C) (B:=.ex (result C))
  intro t m h
  rw [insert] at h ⊢
  let p := M.comp f (M.comp a m)
  let σ := M.move m (M.move a ρ)
  obtain ⟨s,q,g⟩ := r p (M.send m x) σ
  obtain ⟨y,n⟩ := solve b (e.next p) q g (ask (C:=C) h)
  apply IIR.Beth.Frame.Truth.pack _ y
  exact Bound.answer n

end

end

section
/-! Interpret relativised quantifiers at open positions. Relative existence requires
no choice of witness. -/
theorem ClosedUnder.next (h : ClosedUnder d z) (f : M.Map w v) :
    ClosedUnder d (M.send f z) := by
  intro t g y e
  rw [← M.path] at e ⊢
  exact h _ _ e

theorem ClosedUnder.here (h : ClosedUnder d z) (a : d.Has y z) : Part d y z := by
  have p := h M.stay y (by rw [M.here]; exact a)
  rwa [M.here] at p

theorem allIn (d : Diagram M) (ρ : M.Env k w) (j : Fin k) (C : F (k+1)) :
    d.Holds ρ (ball j C) ↔ ∀ ⦃v⦄ (f : M.Map w v) (x : M.D v),
      d.Has x (M.send f (ρ j)) → d.Holds (cons x (M.move f ρ)) C := by
  constructor
  · intro t v f x e
    exact read (d:=d) (x:=j) (B:=C) (ρ:=M.move f ρ)
      (stronger (A:=ball j C) f t) x e
  · exact fun h => Diagram.bounded (x:=j) (B:=C) (ρ:=ρ) (fun f x e => h f x e)

theorem someIn (d : Diagram M) (ρ : M.Env k w) (j : Fin k) (C : F (k+1)) :
    d.Holds ρ (bex j C) ↔ ∀ ⦃v⦄ (f : M.Map w v),
      (∀ ⦃u⦄ (g : M.Map v u) (x : M.D u),
        d.Has x (M.send g (M.send f (ρ j))) →
        d.Holds (cons x (M.move g (M.move f ρ))) C → M.stop u) → M.stop v := by
  constructor
  · intro t v f p
    refine t f ?_
    intro u g x l e s
    rw [insert,← past] at s
    have a := (lookup _ 0 j.succ).mp s.1
    change d.Has _ (M.send (M.comp g e) (M.send f (ρ j))) at a
    rw [M.path] at a
    exact p (M.comp g e) _ (by rw [M.path]; exact a) s.2
  · intro t v f p
    refine t f ?_
    intro u g x a s
    exact IIR.Beth.Frame.Truth.clash (P:=d.val (.and (.mem 0 j.succ) C))
      (p g x) ⟨(lookup _ 0 j.succ).mpr a,s⟩

end

section
open SetLogic (restrict up)

section
/-! Absoluteness cannot assume that the domain d belongs to itself. Require membership
only for entries used by the original formula. -/
structure Columns (d : Diagram M) {w} (σ : M.Env n w) (j : Fin n) (f : Fin k → Fin n) : Prop where
  deep : ClosedUnder d (σ j)
  entry : ∀ i, d.Has (σ (f i)) (σ j)

variable {σ : M.Env n w} {j : Fin n} {f : Fin k → Fin n}

theorem Columns.next (c : Columns d σ j f) (e : M.Map w v) :
    Columns d (M.move e σ) j f := ⟨c.deep.next e,fun i => ship e (c.entry i)⟩

theorem Columns.add (c : Columns d σ j f) (a : d.Has x (σ j)) :
    Columns d (cons x σ) j.succ (up f) := by
  refine ⟨c.deep,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact a
  | succ i => exact c.entry i

theorem apart (d : Diagram M) (σ : M.Env n w) (x : M.D w) (f : Fin k → Fin n)
    (C : F (k+1)) :
    d.Holds (cons x σ ∘ up f) C ↔ d.Holds (cons x (σ ∘ f)) C := by
  have e : cons x σ ∘ up f = cons x (σ ∘ f) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e]

theorem Columns.push (c : Columns d σ j f) (i : Fin k)
    (a : d.Has x (σ (f i))) : d.Has x (σ j) :=
  (c.deep.here (c.entry i)).here a

theorem Columns.every (c : Columns d σ j f) (i : Fin k) (C : F (k+1))
    (h : ∀ ⦃v⦄ (e : M.Map w v) (x : M.D v), d.Has x (M.send e (σ (f i))) →
       (d.Holds (cons x (M.move e σ)) (restrict j.succ (ren (up f) C)) ↔
       d.Holds (cons x (M.move e σ ∘ f)) C)) :
    d.Holds σ (restrict j (ren f (ball i C))) ↔ d.Holds (σ ∘ f) (ball i C) := by
  let B := restrict j.succ (ren (up f) C)
  change d.Holds σ (ball j (SetLogic.imp (.mem 0 (f i).succ) B)) ↔ _
  rw [allIn,allIn]
  constructor
  · intro t v e x a
    exact (h e x a).mp (applyAt (A:=.mem 0 (f i).succ) (B:=B) (ρ:=cons x (M.move e σ))
      (t e x ((c.next e).push i a)) ((lookup _ _ _).mpr a))
  · intro t v e x _
    apply Diagram.imply
    intro l b a
    rw [insert,← past] at a ⊢
    have m := (lookup _ _ _).mp a
    exact (h (M.comp e b) _ m).mpr (t _ _ m)

theorem Columns.some (c : Columns d σ j f) (i : Fin k) (C : F (k+1))
    (h : ∀ ⦃v⦄ (e : M.Map w v) (x : M.D v), d.Has x (M.send e (σ (f i))) →
       (d.Holds (cons x (M.move e σ)) (restrict j.succ (ren (up f) C)) ↔
       d.Holds (cons x (M.move e σ ∘ f)) C)) :
    d.Holds σ (restrict j (ren f (bex i C))) ↔ d.Holds (σ ∘ f) (bex i C) := by
  let B := restrict j.succ (ren (up f) C)
  change d.Holds σ (bex j (.and (.mem 0 (f i).succ) B)) ↔ _
  rw [someIn,someIn]
  constructor
  · intro t v e p
    refine t e ?_
    intro u b x _ q
    rw [← past] at q
    have m := (lookup _ _ _).mp q.1
    refine p b x (by rw [← M.path]; exact m) ?_
    rw [← past]
    exact (h (M.comp e b) x m).mp q.2
  · intro t v e p
    refine t e ?_
    intro u b x a q
    rw [← M.path] at a
    rw [← past] at q
    apply p b x
    · rw [← M.path]
      exact (c.next _).push i a
    · rw [← past]
      exact ⟨(lookup _ _ _).mpr a,(h (M.comp e b) x a).mpr q⟩

end

section
/-! Compare a bounded formula with its relativisation to the new domain. The domain
variable is separate from the old parameters subject to the membership condition. -/
variable {σ : M.Env n w} {j : Fin n} {f : Fin k → Fin n} {C : F k}

theorem absolute (h : Matrix C) (c : Columns d σ j f) :
    d.Holds σ (restrict j (ren f C)) ↔ d.Holds (σ ∘ f) C := by
  induction h generalizing n w with
  | @pos k i a =>
    change (d.val (ren f (.mem i a))).atW σ ↔ _
    rw [renamed]
    rfl
  | @negated k i a =>
    change (d.val (ren f (.nmem i a))).atW σ ↔ _
    rw [renamed]
    rfl
  | both _ _ h g => exact and_congr (h c) (g c)
  | either _ _ h g =>
    constructor
    · intro t v e r
      exact t e ⟨fun {_} b p => r.1 b ((h ((c.next e).next b)).mp p),
        fun {_} b p => r.2 b ((g ((c.next e).next b)).mp p)⟩
    · intro t v e r
      exact t e ⟨fun {_} b p => r.1 b ((h ((c.next e).next b)).mpr p),
        fun {_} b p => r.2 b ((g ((c.next e).next b)).mpr p)⟩
  | @every k i A _ g =>
    apply c.every i A
    intro v e x a
    exact (g ((c.next e).add ((c.next e).push i a))).trans (apart _ _ _ _ _)
  | @some k i A _ g =>
    apply c.some i A
    intro v e x a
    exact (g ((c.next e).add ((c.next e).push i a))).trans (apart _ _ _ _ _)

def Local (d : Diagram M) {w} (z : M.D w) (ρ : M.Env k w) (C : F k) :=
  d.Holds (cons z ρ) (restrict 0 (ren Fin.succ C))

theorem readBack (h : Matrix C) (p : ClosedUnder d z) (f : ∀ i, d.Has (ρ i) z) :
    Local d z ρ C ↔ d.Holds ρ C :=
  absolute h (show Columns d (cons z ρ) 0 Fin.succ from ⟨p,f⟩)

end

end

end Annotated.Layered.StableTest.Rise

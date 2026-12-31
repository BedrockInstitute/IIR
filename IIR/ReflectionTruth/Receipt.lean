module

public import IIR.ReflectionTruth.BoundedTests
public import IIR.ReflectionTruth.Relativization

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer

section
/-! Retain the coordinate of the transitive domain and the membership requirement for
each parameter. -/
open Menu AddressClosure AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Tax
open LocalTruth Relativized
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}
variable {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l} {u₁ v₁ : Code k}
variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

def root (k : Nat) : SetLogic.Ren 1 (k+1) := fun _ => 0

omit [Recipes] [Book] [WithTrees] in
theorem rootAt (z : Obj X) (ρ : Fin k → Obj X) :
    SetLogic.cons z ρ ∘ root k = unitEnv z := by
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ v => exact Fin.elim0 v

omit [Recipes] [Book] [WithTrees] in
theorem insideRoot (k : Nat) (L : SetLogic.Fragment) :
    SetLogic.ren (root k) (SetLogic.inside 0 L) = SetLogic.inside 0 L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [SetLogic.inside,SetLogic.inside,SetLogic.ren,renRestrict,SetLogic.ren_embed,ih]
    rfl

def retain : {k : Nat} → SetLogic.Ren k l → Fin l → Code l → Code l
  | 0, _, _, q => q
  | _+1, r, d, q => .meet (.mem (r 0) d) (retain (r ∘ Fin.succ) d q)

omit [Recipes] [Book] [WithTrees] in
theorem retainOf (r : SetLogic.Ren k l) (d : Fin l) (q : Code l) :
    Bounded.formula (retain r d q) = SetLogic.parameters r d (Bounded.formula q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [retain,Bounded.formula,ih,SetLogic.parameters]
    rfl

theorem sticks [Deep j] [Deep i] (s : Sense E i j F N D) (e : Env E i F η)
    (w₀ : Here E N w) (r : SetLogic.Ren k l) (d : Fin l)
    (q : Code l) (t : TogetherIn E i j F N D (η d) (η ∘ r) w)
    (p : Meant E i j F N D q η w) :
    Meant E i j F N D (retain r d q) η w := by
  induction k with
  | zero => exact p
  | succ k ih =>
    refine (Relativized.joined s e w₀ _ _).mpr ⟨t 0,?_⟩
    exact ih (r ∘ Fin.succ) (fun b => t b.succ)

end Tax

end

section
/-! Recover the tower interpretation of a pure sentence from the bounded reading. The
target position may be the original one in the large field. -/
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Speech
open AddressClosure.LocalFields.LocalTruth
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X}
open Bounded (image)
open Relativized

def point [Deep j] [BottomRoom] (u : Site E j N) (w₀ : Here E N w) : Tower.World := ⟨X,E,j,inferInstance,N,u,w,w₀,⟨_,vacantAt (localWords u).syntaxTy⟩⟩

theorem belong [Deep j] [BottomRoom] (u : Site E j N) (w₀ : Here E N w) (z : (point u w₀).D)
    {p : Code 1} {B : SetLogic.F 0} (q : Bounded.formula p = Tower.limit B)
    (h : Meant E j j (family j N.pt) N (words j N) p (unitEnv z.val) w) :
    Tower.Real (point u w₀) z Fin.elim0 B := by
  unfold Tower.Real
  rw [← q]
  apply (Tower.matrixAt (Tower.blank Tower.flat) _ _ p).mpr
  have e : Tower.values (point u w₀) (SetLogic.cons z (Fin.elim0 : Fin 0 → (point u w₀).D)) =
      unitEnv z.val := by
    funext t
    cases t using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  unfold Tower.reads Tower.test
  rw [e]
  exact h

omit [Recipes] [WithTrees] in
theorem seated [Deep j] (u : Site E j N) : Reserved E j j N N (Place.direct X) :=
  ⟨⟨u,u,fun _ x => x,fun _ _ _ h => h,fun _ _ h => h⟩,Nat.le_refl _,Place.Registry.unchanged u⟩

end Speech

end

end VTree.Guard.Outer

end

section
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)

namespace Intake
open AddressClosure.LocalFields.LocalTruth
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}
open Bounded (image)
open Relativized Speech

section
/-! Encode the stable predicate of the preceding level row by row. Object-level
abstraction and an atomic guard then give a typed term for the next table. -/
open Place.Registry (quoted)

def atomCode (i : Nat) (M : Room X) (F : Obj X) (G : Grid X) (x : Obj X) :=
  atomic i (family i M.pt) (bright i M) (call F (family i M.pt) (quoted i M F G) x)

def lead (i : Nat) (M : Room X) (F : Obj X) (G : Grid X) : Obj X :=
  funOf F (localNames i M) (atomCode i (M.to Prod.fst) (next F) (G ∘ Prod.fst) Prod.snd)

theorem atomTyped [Deep i] [BottomRoom] (s : Site E i M) (b : Batch E M i i F G) (x₀ : TermAt E x F) :
    TermAt E (atomCode i M F G x) (localNames i M) :=
  atomAt (localWords s).syntaxTy (alwaysOn s).typed
    (use b.size (famTy s.points) (Place.Registry.quoteAt s b) x₀)

theorem leadTyped [BottomRoom] [Deep i] (s : Site E i M) (b : Batch E M i i F G) :
    TermAt E (lead i M F G) (line F (localNames i M)) :=
  funLam b.size (localWords s).namesTy
    (atomTyped (s.pull b.size.drop) (b.pull b.size.drop) b.size.var)

omit [WithTrees] in
theorem atomCodeMove (i : Nat) (M : Room X) (F : Obj X) (G : Grid X) (x : Obj X) (m : Y → X) :
    atomCode i M F G x ∘ m = atomCode i (M.to m) (F ∘ m) (G ∘ m) (x ∘ m) := by
  unfold atomCode atomic
  rw [negateMove, counterMove]
  rfl

omit [WithTrees] in
theorem leadMove (i : Nat) (M : Room X) (F : Obj X) (G : Grid X) (m : Y → X) :
    lead i M F G ∘ m = lead i (M.to m) (F ∘ m) (G ∘ m) :=
  congrArg (funOf (F ∘ m) (localNames i M ∘ m)) (atomCodeMove i (M.to Prod.fst) (next F) (G ∘ Prod.fst) Prod.snd
    (fun q : Y × Word => (m q.1,q.2)))

theorem leadBeta [BottomRoom] [Deep i] (s : Site E i M) (b : Batch E M i i F G) (x₀ : TermAt E x F) :
    EqAt E (call F (localNames i M) (lead i M F G) x) (atomCode i M F G x) (localNames i M) := by
  have e : fill (atomCode i (M.to Prod.fst) (next F) (G ∘ Prod.fst) Prod.snd) x = atomCode i M F G x :=
    atomCodeMove i (M.to Prod.fst) (next F) (G ∘ Prod.fst) Prod.snd (fun q => (q,x q))
  rw [← e]
  exact Script.beta b.size ((localWords s).namesTy.wk b.size.drop)
    (atomTyped (s.pull b.size.drop) (b.pull b.size.drop) b.size.var) x₀

end

section
/-! Along every projection, the abstracted guard agrees with the stable assertion
coded in the source field. -/
theorem leadRead [BottomRoom] [Deep i] (u : View E i i M N π) (h : Batch E M i i F G)
    (x₀ : TermAt E x F) (w₀ : Here E N w) :
    Has E (meaning i M N π (call F (localNames i M) (lead i M F G) x)) w ↔
      Has E (Place.reading N π (Place.right (words i M) (call F (family i M.pt) (Place.Registry.quoted i M F G) x))) w := by
  let d := Guard.read u
  let e := d.guardEq (use h.size d.syntaxTy (leadTyped u.source h) x₀)
    (atomTyped u.source h x₀) (leadBeta u.source h x₀) w₀
  refine Iff.trans ⟨fun p => p.byEq e, fun p => p.byEq e.rev⟩ ?_
  exact Guard.atom (Guard.along u) (litAlong u)
    (use h.size (famTy u.source.points) (Place.Registry.quoteAt u.source h) x₀) w₀

end

section
/-! Transport the coded family of predicates to another field with a proof that the
original interpretation is preserved. -/
def across (i : Nat) (M N : Room X) (π : Place.Row X) :=
  values i (family i M.pt) N (forwards N π (words i M))

theorem keptLead [BottomRoom] [Deep i] (u : View E i i M N π) (h : Batch E M i i F G) (x₀ : TermAt E x F) :
    Kept E M N π i i (Place.right G x)
      (Place.right (across i M N π) (call F (localNames i M) (lead i M F G) x)) := by
  let t := use h.size (famTy u.source.points) (Place.Registry.quoteAt u.source h) x₀
  let l := (localWords u.source).light (GeneralIIR.Tight.Section.Arrow.refl _) t
  let q := (Guard.read u).light (GeneralIIR.Tight.Section.Arrow.refl _)
    (use h.size (Guard.read u).syntaxTy (leadTyped u.source h) x₀)
  refine u.revise (u.kept l) (h.part x₀) q ?_ ?_
  · intro Y L m w r w₀
    exact Place.Registry.sameRow (u.source.pull r) (h.pull r) (x₀.pull r) w₀
  · intro Y L m w r w₀
    change _ ↔ Has L (meaning i M N π (call F (localNames i M) (lead i M F G) x) ∘ m) w
    rw [meaningMove]
    change _ ↔ Has L _ w
    have e : call F (localNames i M) (lead i M F G) x ∘ m = call (F ∘ m) (localNames i M ∘ m) (lead i (M.to m) (F ∘ m) (G ∘ m)) (x ∘ m) :=
      congrArg (fun z => call (F ∘ m) (localNames i M ∘ m) z (x ∘ m)) (leadMove i M F G m)
    rw [e]
    exact (leadRead (u.pull r) (h.pull r) (x₀.pull r) w₀).symm

end

section
/-! Lift names to the next level by an object program and verify the equations for the
original reading under parameter changes. -/
omit [Book] [WithTrees] in
theorem acrossMove (i : Nat) (M N : Room X) (π : Place.Row X) (m : Y → X) :
    across i M N π ∘ m = across i (M.to m) (N.to m) (π ∘ m) :=
  valueMove i (family i M.pt) N (forwards N π (words i M)) m

def slide (i : Nat) (F : Obj X) (M : Room X) (G : Grid X) :=
  embed i F (localNames (i+1) M) (lead (i+1) M F G)

end

end Intake

namespace Launch
open AddressClosure.LocalFields.LocalTruth
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}
open Bounded (image)
open Relativized Speech Intake

section
/-! Require that every reply to the original request along any projection forces
stopping. The constantly false request satisfies this condition. -/
structure Quiet (E : Base X) (i : Nat) (M : Room X) (f : Obj X) : Prop where
  call : TermAt E f (queries i M)
  denied : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y}
      {x w : Obj Y}, Arrow L E m → View L i i (M.to m) N π →
      TermAt L x (candidates i (M.to m)) → Here L N w →
      Has L (meaning i (M.to m) N π (Script.call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) x)) w → Halt L N w

theorem silence [BottomRoom] [Deep i] (s : Site E i M) :
    Quiet E i M (funOf (candidates i M) (localNames i M) (next (blank i M))) := by
  let q := (seated s).toView
  let u := (Guard.read q).namesTy
  let j := (localWords s).namesTy
  let a₀ := blankAt q
  refine ⟨funLam u j (a₀.pull u.drop),?_⟩
  intro Y L m N π x w r p x₀ w₀ h
  let a := (Guard.read p).namesTy
  let b := (localWords p.source).namesTy
  let v := blankAt p
  let q₀ := Script.beta a (b.wk a.drop) (v.pull a.drop) x₀
  let k := (Guard.read p).guardEq (use a b (funLam a b (v.pull a.drop)) x₀) v q₀ w₀
  have e : blank i M ∘ m = blank i (M.to m) := by
    unfold blank
    rw [negateMove,emptyMove]
    rfl
  change Has L (meaning i (M.to m) N π (call (candidates i M ∘ m) (localNames i M ∘ m) (funOf (candidates i M ∘ m) (localNames i M ∘ m) (next (blank i M ∘ m))) x)) w at h
  rw [e] at h
  exact blankNo p w₀ (h.byEq k)

end

section
/-! The list may have any small width. Refuse the reply to each component in the
context where it occurs. -/
theorem Quiet.rejects [Deep i] (q : Quiet E i M f) (u : View E i i M N π)
    (h : Ready E i (candidates i M) x) (w₀ : Here E N w) :
    Has E (reject i M N π (candidates i M) f x) w := by
  let t := (Guard.read u).namesTy
  apply Registering.introduce u t q.call h w₀
  intro Y L m v r v₀
  let p := u.pull r
  let y₀ := itemAt (t.wk r) (h.pull r) v₀
  let d := (Guard.read p).light (GeneralIIR.Tight.Section.Arrow.refl _)
    (use (t.wk r) (Guard.read p).syntaxTy (q.call.pull r) y₀)
  refine p.target.dismiss d.typed (w₀.pull r) ?_
  intro Z K n z l z₀ _ a
  exact q.denied (r.comp l) (p.pull l) (y₀.pull l) z₀
    (by rw [meaningMove] at a; exact a)

end

section
/-! Use the given proof of stopping to obtain an extension and a small list. Ask again
at the corresponding old point of that extension. -/
theorem Quiet.finish [Deep i] (q : Quiet E i M p.prior) (s : Valid E i M a π p)
    (z : Stop E i M a π p) (x₀ : Here E p.field.room x) (j : Has E p.test x) :
    Halt E p.field.room x := by
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let t := s.localSite
  let a₀ := Link.unit t.toInOrder
  obtain ⟨d,b,f,g,e,y,y₀,k⟩ := z r t a₀
  let v := e.back.start.maps r x₀
  let l := Link.unit b.toInOrder
  let u := l.obeys.view.maps r v
  let n := a₀.obeys.view.maps r (e.link.obeys.view.maps r u)
  let h := s.rising r x₀ n (begins e x₀) j
  let π₀ := ((s.view.compose a₀.obeys.view).compose e.link.obeys.view).compose l.obeys.view
  exact e.back.start.finish r x₀ (k r b l r v h (q.rejects π₀ y₀ v))

end

end Launch

end VTree.Guard.Outer

end

end Annotated.Layered.Mahlo

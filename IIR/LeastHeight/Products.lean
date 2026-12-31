module

public import IIR.LeastHeight.Paths

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Script.Arithmetic.SmallPath
open Write Counting
open SetLogic (PR)

section
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}

def truth (a : Obj X) : Obj X := fun z => ident 0 bool (a z) yes

theorem truthAt (h : Bit E a) : Form E (truth a) 0 :=
  idForm (bit E) h (trueBit _)

theorem replaceFlag (e : EqAt E a b (K bool)) : Same E (truth a) (truth b) 0 := by
  let f := bit E
  exact sameFill f (truthAt f.var) e.first e.second e

theorem flagFalse (d : Form E a 0) (h : Have E (truth (K no))) : Have E a := by
  obtain ⟨_,p⟩ := h
  let unit := one E 0
  let u := (sole E 0).conv (Mahlo.Place.chooseSide d unit false).rev
  exact given ((move (bit E) (Mahlo.branchType d unit) (falseBit _) (trueBit _) p u).conv
    (Mahlo.Place.chooseSide d unit true))

variable [WithComputation]

theorem fromZero (i : Num E n) (h : IsEqual E n (K Counting.zero)) :
    Have E (truth (checkZero n)) := by
  let p := truthAt (testAt (nat E).var)
  have y : Have E (truth (K yes)) := given (reflexive (bit E) (trueBit _))
  exact along (D := truth (checkZero Prod.snd)) p (start E) i
    (Multiple.reversePath i (start E) h) (y.convert (replaceFlag (testZero E)).rev)

def zeroClaim (n : Obj X) : Obj X :=
  fun z => truth (checkZero n) z ⟶ equalN n (K Counting.zero) z

theorem toZero (i : Num E n) (h : Have E (truth (checkZero n))) :
    IsEqual E n (K Counting.zero) := by
  let d := nat E
  let r := truthAt (testAt d.var)
  have b : Over E (zeroClaim Prod.snd) 0 :=
    funSpace r (idForm (nat _) d.var (start _))
  let zeroN := start E
  let t := truthAt (testAt zeroN)
  let k := increment d.var
  let q := truthAt (testAt k)
  let f := idForm (nat _) k (start _)
  let l := idForm d zeroN zeroN
  let u := imply t l ((reflAt zeroN).pull t.drop)
  let v := imply q f (flagFalse (f.wk q.drop) ((given q.var).convert
    ((replaceFlag (testNext d.var)).pull q.drop)))
  exact Have.use (splitNumber b u v i) (truthAt (testAt i)) (idForm d i zeroN) h

theorem accepted (i : Num E n) : Have E (truth (checkZero n)) ↔ IsEqual E n (K Counting.zero) :=
  ⟨toZero i, fromZero i⟩

end

section
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
variable {a b c d f g h x y z t u v n m k : Obj X} {D : Family X} {q : PR 2}
open _root_.Annotated.Layered.StableTest.Width (Bin bin Split plug)
open _root_.Annotated.Layered.Ground.Width (Marks Slots point root key slotsAt pointAt rootAt keyAt field fieldTest)
variable {C I : Obj X} {P S : Family X}

section
def value (q : PR 2) (y x : Obj X) := fun v => interpret q (PR.args (y v) (x v))
def maskWord (q : PR 2) (c x : Term) (p : Term → Term) : Term :=
  fn (Bin (K c) ()) bool (fun a => checkZero (value q (K (p a)) (K x)) ())
def mask (q : PR 2) (C x : Obj X) (P : Family X) : Obj X :=
  fun r => maskWord q (C r) (x r) (fun a => P (r,a))

theorem valueAt (q : PR 2) (j : Num E y) (i : Num E x) : Num E (value q y x) :=
  program q _ (prepend j (prepend i (Arithmetic.void E)))

variable (c₀ : Form E C 0)

theorem maskAt (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S) :
    TermAt E (mask q C x P) (Marks 0 C) :=
  funLam (bin c₀) (bit E) (testAt (valueAt q s.value (i.pull (bin c₀).drop)))

theorem markedAt (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S)
    (p : TermAt E t (Bin C)) :
    Same E (field 0 C (mask q C x P) t) (truth (checkZero (value q (fill P t) x))) 0 := by
  let d := bin c₀
  let b := beta d (bit d.bind) (testAt (valueAt q s.value (i.pull d.drop))) p
  exact (fieldTest c₀ (maskAt c₀ q i s) p).thenEq (replaceFlag b)

theorem marked (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S)
    (p : TermAt E t (Bin C)) :
    Have E (field 0 C (mask q C x P) t) ↔ Have E (holds q (fill P t) x) := by
  let v := valueAt q (specialize (bin c₀) s.value p) i
  let a := markedAt c₀ q i s p
  exact ⟨fun h => toZero v (h.convert a),fun h => (fromZero v h).convert a.rev⟩

def readMaskWord (c t : Term) (p : Term → Term) : Term :=
  fn (Slots 0 (K c) (K t) ()) ℕᵢ (fun a => p (Ground.Width.root 0 (K c) (K t) (K a) ()))
def readMask (C I : Obj X) (P : Family X) : Obj X :=
  fun r => readMaskWord (C r) (I r) (fun a => P (r,a))

theorem readMaskAt (s : Split (bin c₀) (nat E) P S) (i₀ : TermAt E I (Marks 0 C)) :
    TermAt E (readMask C I P) (fun z => Slots 0 C I z ⟶ ℕᵢ) := by
  let d := slotsAt c₀ i₀
  exact funLam d (nat E) (s.take d.drop (rootAt (c₀.wk d.drop) (i₀.pull d.drop) d.var))

theorem readMaskEq (s : Split (bin c₀) (nat E) P S) (i₀ : TermAt E I (Marks 0 C))
    (p : TermAt E t (Slots 0 C I)) :
    EqAt E (call (Slots 0 C I) (K ℕᵢ) (readMask C I P) t) (fill P (Ground.Width.root 0 C I t)) (K ℕᵢ) := by
  let d := slotsAt c₀ i₀
  exact beta d (nat d.bind) (s.take d.drop (rootAt (c₀.wk d.drop) (i₀.pull d.drop) d.var)) p

end

section
variable (c₀ : Form E C 0)

theorem sound (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S)
    (p : TermAt E t (Slots 0 C (mask q C x P))) :
    Have E (holds q (call (Slots 0 C (mask q C x P)) (K ℕᵢ)
      (readMask C (mask q C x P) P) t) x) := by
  let a := maskAt c₀ q i s
  let r := rootAt c₀ a p
  let j := specialize (bin c₀) s.value r
  let k := use (slotsAt c₀ a) (nat E) (readMaskAt c₀ s a) p
  let h := (marked c₀ q i s r).mp (given (keyAt c₀ a p))
  exact transport j i k i (fromJudgment j k (readMaskEq c₀ s a p).rev) (reflAt i) h

theorem complete (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S)
    (l : Num E z) (e : Have E (holds q z x)) :
    ∃ t, TermAt E t (Slots 0 C (mask q C x P)) ∧
    EqAt E (call (Slots 0 C (mask q C x P)) (K ℕᵢ)
      (readMask C (mask q C x P) P) t) z (K ℕᵢ) := by
  let a := maskAt c₀ q i s
  let r := s.give (GeneralIIR.Tight.Section.Arrow.refl E) l
  let j := specialize (bin c₀) s.value r
  let k := s.recover (GeneralIIR.Tight.Section.Arrow.refl E) l
  let w := transport l i j i (fromJudgment l j k.rev) (reflAt i) e
  obtain ⟨_,b⟩ := (marked c₀ q i s r).mpr w
  let p := pointAt c₀ a r b
  let m := firstBeta (bin c₀) (Ground.Width.checksAt c₀ a) r b
  let u := s.same (GeneralIIR.Tight.Section.Arrow.refl E) m
  exact ⟨_,p,(readMaskEq c₀ s a p).thenEq (u.thenEq k)⟩

omit [Book] [WithComputation] in
theorem pullSlot (m : Y → X) :
    Slots 0 C I ∘ m = Slots 0 (C ∘ m) (I ∘ m) := rfl

omit [Book] [WithComputation] in
theorem pullRead (m : Y → X) :
    readMask C I P ∘ m = readMask (C ∘ m) (I ∘ m) (rebase P m) := rfl

omit [Book] [WithComputation] in
theorem pullMask (m : Y → X) :
    mask q C x P ∘ m = mask q (C ∘ m) (x ∘ m) (rebase P m) := rfl

theorem masked (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S) :
    Predecessors E q x (Slots 0 C (mask q C x P)) (readMask C (mask q C x P) P) := by
  let a := maskAt c₀ q i s
  refine ⟨slotsAt c₀ a,readMaskAt c₀ s a,?_,?_⟩
  · intro Y F m t r p
    rw [pullSlot, pullMask] at p
    rw [pullSlot, pullRead, pullMask]
    exact sound (c₀.wk r) q (i.pull r) (s.pull r) p
  · intro Y F m z r l h
    rw [pullSlot, pullRead, pullMask]
    obtain ⟨_,p,e⟩ := complete (c₀.wk r) q (i.pull r) (s.pull r) l h
    exact ⟨_,p,fromJudgment e.first e.second e⟩

theorem fitted (q : PR 2) (i : Num E x) (s : Split (bin c₀) (nat E) P S) :
    ∃ I f, TermAt E I (Marks 0 C) ∧ Predecessors E q x (Slots 0 C I) f :=
  ⟨_,_,maskAt c₀ q i s,masked c₀ q i s⟩

end

end

end Annotated.Layered.Script.Arithmetic.SmallPath

set_option maxHeartbeats 750000
set_option maxRecDepth 3600
namespace Annotated.Layered.Ground.Primer
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo.Place
open Annotated.Layered.Mahlo (Able line)
open Annotated.Layered.Mahlo.VTree (hi)
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width
open Annotated.Layered.Ground.Width.SameLevel
open Annotated.Layered.Ground.Width.SameLevel.Citation
open GeneralIIR.Tight.Section (Arrow)
open SetLogic (PR)

section
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {J : Base Z}
  {m : Y → X} {n : Z → Y} {q : PR 2} {A B C I T f g a b x y z w v : Obj X}
  {G H D : Grid X} {M N : Room X} {P S F : Family X} {s : Ops X}

/- A transfer tests an actual displayed family. All its arguments are
   small. Each mask is chosen after substitution at the current number. -/
def Relay (E : Base X) (C A : Obj X) (M N : Room X) (G H : Grid X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a I f : Obj Y},
    Arrow L E m → TermAt L a (A ∘ m) → TermAt L I (Marks 0 (C ∘ m)) →
    TermAt L f (line (Slots 0 (C ∘ m) I) (A ∘ m)) →
    Coincide L (M.to m) (Atom (G ∘ m) a)
      (gather (Slots 0 (C ∘ m) I) (hi (G ∘ m) (Slots 0 (C ∘ m) I) (A ∘ m) f)) →
    Coincide L (N.to m) (Atom (H ∘ m) a)
      (gather (Slots 0 (C ∘ m) I) (hi (H ∘ m) (Slots 0 (C ∘ m) I) (A ∘ m) f))

theorem relay (c : Form E C 0) (p : Equations E 0 C M N A G H) :
    Relay E C A M N G H := by
  intro Y L m u I f r a₀ d b
  let l := slotsAt (c.wk r) d
  exact p.every r a₀ l b ⟨_,Prod.snd,Prod.snd,c.wk r,l,d,⟨l.var,l.var,l.var.same⟩⟩
    (Nat.le_refl _)

def read (G : Grid X) (F : Family X) : Grid X := fun v x => G v (F (v,x))

theorem substitute (p : TermAt (nat E).bind F (A ∘ Prod.fst))
    {x : Obj Y} (r : Arrow L E m) (j : Num L x) :
    TermAt L (plug F m x) (A ∘ m) := p.pull (insertOver r (nat E) j)

theorem numbers (p : Batch E M 0 0 A G) (d : TermAt (nat E).bind F (A ∘ Prod.fst)) :
    Batch E M 0 0 (K Counting.ℕᵢ) (read G F) :=
  ⟨nat E,fun r j => p.item r (substitute d r j)⟩

def Repeats (E : Base X) (q : PR 2) (C : Obj X) (M : Room X) (G : Grid X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → Num L x →
  ∃ I f, TermAt L I (Marks 0 (C ∘ m)) ∧
    SmallPath.Predecessors L q x (Slots 0 (C ∘ m) I) f ∧
    Coincide L (M.to m) (Atom (G ∘ m) x)
      (gather (Slots 0 (C ∘ m) I) (hi (G ∘ m) (Slots 0 (C ∘ m) I) (K Counting.ℕᵢ) f))

theorem push (b : Batch E M 0 0 A G) (t : Batch E N 0 0 A H)
    (r : Relay E C A M N G H) (d : TermAt (nat E).bind F (A ∘ Prod.fst))
    (p : Repeats E q C M (read G F)) : Repeats E q C N (read H F) := by
  intro Y L m x u l
  obtain ⟨I,f,j,v,e⟩ := p u l
  let k := v.shape
  let z := use (k.wk k.drop) (nat _) (v.value.pull k.drop) k.var
  let a₀ := substitute d (u.comp k.drop) z
  let f₀ := funLam k (t.size.wk u) a₀
  let a := onArguments ((numbers b d).pull u) k v.value
  let a' := onArguments ((numbers t d).pull u) k v.value
  refine ⟨I,f,j,v,?_⟩
  intro Z J n w k₁ v₀
  apply Iff.trans _ (prepared (t.pull u) a' a₀ (fun _ _ => Iff.rfl) k₁ v₀)
  refine r u (substitute d u l) j f₀ ?_ k₁ v₀
  intro Z J n w g h
  exact (e g h).trans (prepared (b.pull u) a a₀ (fun _ _ => Iff.rfl) g h).symm

end

section
open Annotated.Counting (ℕᵢ)
variable [Book] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {J : Base Z}
  {m : Y → X} {n : Z → Y} {q : PR 2} {A B C I T f g a b x y z w v : Obj X}
  {G H D : Grid X} {M N : Room X} {P S F : Family X} {s : Ops X}
open SmallPath

def baseSheet (E : Base X) (q : PR 2) : Sheet E (room q) 0 :=
  ⟨_,_,listed q E,⟨_,start E⟩⟩

theorem oldPage (q : PR 2) (E : Base X) :
    ∃ p : Sheet E (room q) 0, Letters E (room q) 0 p.A p.G ∧
      (p.Contains (baseSheet E q)) ∧
      p.Contains (Sheet.negative (site q E) (baseSheet E q)) := by
  let s := site q E
  let g := baseSheet E q
  let z := Sheet.negative s g
  let h := Sheet.union s g z
  let k : (Sheet.ready s h).Contains h := Sheet.readyIncludes s h
  exact ⟨Sheet.ready s h,Sheet.letters s h,k.through (Sheet.unionLeft s g z),
    k.through (Sheet.unionRight s g z)⟩

theorem oldCodes {p : Sheet E (room q) 0} (h : p.Contains (baseSheet E q)) :
    ∃ F, TermAt (nat E).bind F (p.A ∘ Prod.fst) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → Num L x →
      Coincide L (room q) (Atom (read p.G F ∘ m) x) (Atom (rows q) x) := by
  obtain ⟨F,d,e⟩ := h (nat E).drop (nat E).var
  refine ⟨F,d,?_⟩
  intro Y L m x r l Z J n v s t
  exact e ((insertOver r (nat E) l).comp s) t

theorem oldRows (c : Form E C 0) (u : Split (bin c) (nat E) P S) (q : PR 2) :
    Repeats E q C (room q) (rows q) := by
  intro Y L m x r l
  let k := masked (c.wk r) q l (u.pull r)
  refine ⟨_,_,maskAt (c.wk r) q l (u.pull r),k,?_⟩
  intro Z J n v d t
  exact (masked (c.wk (r.comp d)) q (l.pull d) (u.pull (r.comp d))).valid (l.pull d) t

theorem recode (h : Batch E M 0 0 (K ℕᵢ) G) (g : Batch E M 0 0 (K ℕᵢ) H)
    (k : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → Num L x →
      Coincide L (M.to m) (Atom (H ∘ m) x) (Atom (G ∘ m) x)) (e : Repeats E q C M G) :
    Repeats E q C M H := by
  intro Y L m x r l
  obtain ⟨I,f,p,b,z⟩ := e r l
  refine ⟨I,f,p,b,?_⟩
  intro Z J n w u v
  refine ((k r l u v).trans (z u v)).trans (Iff.symm ?_)
  refine gatherEq (onArguments (g.pull r) b.shape b.value)
    (onArguments (h.pull r) b.shape b.value) ?_ u v
  intro Z J n x s t
  exact k (r.comp s) (use (b.shape.wk s) (nat _) (b.value.pull s) t)

end

end Annotated.Layered.Ground.Primer

module

public import IIR.Graded.Recursion

@[expose] public section

set_option autoImplicit false

/-! Formation of the entire indexed accessibility formula at every object context. -/
namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem relates (q : SetLogic.PR 2) (p : Num E m) (r : Num E n) :
    Form E (holds q m n) 0 := by
  have k : Defined E (fun _ => (Fin.elim0 : Fin 0 → Term)) := fun i => Fin.elim0 i
  exact idForm (nat E) (program q _ (prepend p (prepend r k))) (start E)

variable (q : SetLogic.PR 2)

theorem access (E : Base X) : Scheme E acc.r (K acc.I) (K acc.O) :=
  Scheme.full 0 (nat E) (constant (nat E) (one E 0))

theorem link (t : Num E n) : TermAt E (Link q n) (K (ℕᵢ ⟶ U 0)) :=
  chooseType (nat E) (relates q (nat E).var (t.pull (nat E).drop))

theorem below (t : Num E n) : Form E (Below q n) 0 := sumForm (nat E) (link q t)

theorem index (t : Num E n) : TermAt E (predIndex q n) (fun x => Below q n x ⟶ ℕᵢ) := by
  let b := below q t
  exact funLam b (nat E) (proj₁ (nat _) ((link q t).pull b.drop) b.var)

theorem closing (t : Num E n) : Signature E (fun x => acc.stop (n x) (star 0)) :=
  (access E).stop t ((sole E 0).conv (constBeta (nat E) t (one _ 0)).rev)

theorem argsType (t : Num E n) :
    Form E (fun x => acc.results (Below q n x) (predIndex q n x)) 0 :=
  (access E).results (below q t) (index q t)

theorem endBranch (t : Num E n) :
    TermAt E (fun x => fn (acc.results (Below q n x) (predIndex q n x)) acc.sig fun _ => acc.stop (n x) (star 0))
      (fun x => acc.results (Below q n x) (predIndex q n x) ⟶ acc.sig) :=
  keep (argsType q t) (access E).sig (closing t)

theorem segment (t : Num E n) : Signature E (fun x => Counting.node q (n x)) :=
  (access E).recField (below q t) (index q t) (endBranch q t)

theorem nodes (E : Base X) :
    TermAt E (K (fn ℕᵢ acc.sig (Counting.node q))) (K (ℕᵢ ⟶ acc.sig)) :=
  funLam (nat E) (access E).sig (segment q (nat E).var)

theorem accessible (E : Base X) : Signature E (K (tree q)) :=
  (access E).arg (nat E) (nodes q E)

theorem member (t : Num E n) : Form E (Reached q n) 0 :=
  (access E).famAt (accessible q E) t

theorem total (E : Base X) : Form E (K (allPoints q)) 0 :=
  makePi (nat E) (member q (nat E).var)

theorem wellFormed :
    GeneralIIR.Tight.Section.Check table (.ty [] (AccAll q) 0) :=
  (total q (GeneralIIR.Tight.Section.point table)).has (x := ()) ⟨.empty⟩

end Annotated.Layered.Script.Arithmetic

/-! One type derivation, its inhabitant, and one list of charged levels. -/
namespace Stratification.FiniteBounds
open GeneralIIR IIR SetLogic
variable {h k b c : Nat} {q : PR 2}

/-- The type and term derivations share one bound on height and a single
list of effective levels. The two bounds hold for this pair of derivations. -/
def joint (h b : Nat) (q : PR 2) : Prop :=
  ∃ A : Ty (Con.nil Builder.finished.display) 0, A.code = Annotated.AccAll q ∧
    ∃ t : Tm A, height A.formed ≤ h ∧ height t.formed ≤ h ∧
    ∃ L : List Nat, L.length ≤ b ∧
      Covers (fun i => i ∈ L) (heads A.formed ++ heads t.formed)

/-- Restrict the available levels to the initial segment below b.
This is the form delivered by the lower-bound construction. -/
def front (h b : Nat) (q : PR 2) : Prop :=
  ∃ A : Ty (Con.nil Builder.finished.display) 0, A.code = Annotated.AccAll q ∧
    ∃ t : Tm A, basis h A.formed ∧ basis h t.formed ∧
      Covers (fun i => i < b) (heads A.formed ++ heads t.formed)

theorem joint.relax (p : joint h b q) (n : h ≤ k) (j : b ≤ c) : joint k c q := by
  obtain ⟨A,e,t,x,y,L,z,w⟩ := p
  exact ⟨A,e,t,Nat.le_trans x n,Nat.le_trans y n,L,Nat.le_trans z j,w⟩

theorem joint.project (p : joint h b q) : limited h q ∧ budget b q := by
  obtain ⟨A,e,t,x,y,L,z,w⟩ := p
  have s : Small Builder.finished.display A.code b :=
    ⟨t.code,t.formed,L,z,w.right⟩
  rw [e] at s
  exact ⟨⟨A,e,t,x,y⟩,s⟩

theorem front.joint (p : front h b q) : joint h b q := by
  obtain ⟨A,e,t,x,y,w⟩ := p
  refine ⟨A,e,t,(boundBasis _ _ x).1,(boundBasis _ _ y).1,
    List.range b,by simp,?_⟩
  exact fun u a i f => List.mem_range.mpr (w u a i f)

end Stratification.FiniteBounds

/-! The exact same primitive recursive relation, its formation proof
and the eventual inhabitant are checked against a single budget. -/
namespace Annotated.Layered
open Stratification.FiniteBounds GeneralIIR.Tight
open Annotated.Layered.Script.Arithmetic

def Obtained (k b : Nat) (q : SetLogic.PR 2) : Prop :=
  letI := ledger k b
  Have (Section.point table) (K (Counting.allPoints q))

theorem formFree (q : SetLogic.PR 2) :
    ∃ p : GeneralIIR.Tree GeneralIIR.Builder.finished.display (.ty [] (AccAll q) 0),
      height p ≤ 2 ∧ Covers (fun _ => False) (heads p) := by
  letI : Book := ⟨2,fun _ => False,by decide⟩
  exact (sameJudgments table _).mp (wellFormed q)

theorem finish {k b : Nat} {q : SetLogic.PR 2} (f : Obtained k b q) :
    front (k+2) b q := by
  letI := ledger k b
  obtain ⟨m,n⟩ := f
  have e := n.has (Γ := []) (x := ()) ⟨.empty⟩
  obtain ⟨p,h,c⟩ := (sameJudgments table _).mp (wellFormed q)
  obtain ⟨u,g,t⟩ := (sameJudgments table _).mp e
  exact ⟨⟨AccAll q,p⟩, rfl, ⟨m () [],u⟩, basisOfBound _ p h, basisOfBound _ u g,
    (GeneralIIR.Tight.Tree.costAppend (fun i => i < b) (heads p) (heads u)).mpr ⟨c,t⟩⟩

theorem result {k b : Nat} {q : SetLogic.PR 2} (f : Obtained k b q) :
    joint (k+2) b q := (finish f).joint

end Annotated.Layered

/-! Object equalities from typed judgments and transport along a numerical family. -/
namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] [WithData] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def equalN (n m : Obj X) : Obj X := fun x => ident 0 ℕᵢ (n x) (m x)
abbrev IsEqual (E : Base X) (n m : Obj X) := Have E (equalN n m)

variable {D F₀ : Family X}
theorem reflAt (t : Num E n) : IsEqual E n n :=
  given (reflexive (nat E) t)

theorem pathTypeEq (t : Num E n) (t' : Num E x₀) (u : Num E m) (u' : Num E y₀)
    (w : EqAt E n x₀ (K ℕᵢ)) (v : EqAt E m y₀ (K ℕᵢ)) :
    Same E (equalN n m) (equalN x₀ y₀) 0 := by
  let k := nat E
  let h := nat k.bind
  exact together k h t t' w u u' v (idForm (nat _) (k.var.pull h.drop) h.var)

theorem fromJudgment (t : Num E n) (u : Num E m) (w : EqAt E n m (K ℕᵢ)) :
    IsEqual E n m :=
  (reflAt t).convert (pathTypeEq t t t u t.same w)

theorem along [Fits l] (p : Over E D l) (t : Num E n) (u : Num E m)
    (e : IsEqual E n m) (v : Have E (fill D n)) : Have E (fill D m) := by
  obtain ⟨_,h⟩ := e
  obtain ⟨_,q⟩ := v
  let r := nat E
  let b := q.conv (letType r p t).rev
  exact given ((move r (chooseType r p) t u h b).conv (letType r p u))

theorem congruence (d : Num (nat E).bind F₀) (t : Num E n) (u : Num E m)
    (e : IsEqual E n m) : IsEqual E (fill F₀ n) (fill F₀ m) := by
  let b := nat E
  let a := specialize b d t
  let p := idForm (nat _) (a.pull b.drop) d
  exact along p t u e (reflAt a)

end Annotated.Layered.Script.Arithmetic

section
/-! Zero and successor cases for an arbitrary numeral, with object-level evidence. -/
namespace Annotated.Layered.Script.Arithmetic.Range
open Write Counting
variable [Book] [WithElim] {X Y : Type} {E : Base X} {L : Base Y}
variable {a b c d x y z k n m : Obj X}

theorem casesAt (i : Num E x) (p : Form E a 0)
    (z : ∀ {Y : Type} {L : Base Y} {f : Y → X}, Arrow L E f →
      IsEqual L (x ∘ f) (K Counting.zero) → Have L (a ∘ f))
    (s : ∀ {Y : Type} {L : Base Y} {f : Y → X} {y}, Arrow L E f →
      Num L y → IsEqual L (x ∘ f) (succ y) → Have L (a ∘ f)) : Have E a := by
  let h := nat E
  let b := idForm (nat E) i (start E)
  let c := idForm (nat h.bind) (i.pull h.drop) (increment h.var)
  let t := funSpace (idForm (nat h.bind) (i.pull h.drop) h.var) (p.wk h.drop)
  let h₀ := imply b p (z b.drop (given b.var))
  let hs := imply c (p.wk h.drop) (s (h.drop.comp c.drop) (h.var.pull c.drop) (given c.var))
  exact Have.use (splitNumber t h₀ hs i) (idForm h i i) p (reflAt i)

end Annotated.Layered.Script.Arithmetic.Range

namespace Annotated.Layered.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X : Type} {E : Base X}
  {j : Nat} {x y : Obj X} {ρ σ : Vector X j}

def editAt (ρ : Vector X j) (i : Fin j) (x : Obj X) : Vector X j :=
  fun p k => if k = i then x p else ρ p k

theorem changeArg (f : SetLogic.PR j) (i : Fin j) (d : Defined E ρ) (u : Num E x) (v : Num E y)
    (e : IsEqual E x y) :
    IsEqual E (programAt f (editAt ρ i x)) (programAt f (editAt ρ i y)) := by
  let b := nat E
  let w : Vector (X × Term) j := fun p k => if k = i then p.2 else ρ p.1 k
  have h : Defined b.bind w := by
    intro k
    by_cases g : k = i
    · simp only [w,g,ite_true]
      exact b.var
    · simp only [w,g,ite_false]
      exact (d k).pull b.drop
  exact congruence (program f w h) u v e

end Annotated.Layered.Script.Arithmetic

end

namespace Annotated.Layered.Script.Arithmetic
open Write Counting

section
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat} [Deep l]
variable (q : SetLogic.PR 2)

section
/-! Turn a function on proof-relevant predecessors into the recursive field. -/
theorem lower (t : Num E n) (p : TermAt E f (Below q n)) :
    Num E (belowAt q n f) := proj₁ (nat E) (link q t) p

theorem condition (t : Num E n) (p : TermAt E f (Below q n)) :
    TermAt E (proofAt q n f) (holds q (belowAt q n f) n) := by
  let b := relates q (nat E).var (t.pull (nat E).drop)
  exact (proj₂ (nat E) (link q t) p).conv (letType (nat E) b (lower q t p))

theorem priorForm (t : Num E n) : Form E (Prior q n) 0 := by
  let h := nat E
  exact makePi h (funSpace (relates q h.var (t.pull h.drop)) (member q h.var))

theorem priorValue (t : Num E n) (s : TermAt E h (Prior q n)) (u : Num E m) :
    TermAt E (fun x => priorApp q (n x) (h x) (m x)) (fun x => holds q m n x ⟶ Reached q m x) := by
  let b := nat E
  exact applyTerm b (funSpace (relates q b.var (t.pull b.drop)) (member q b.var)) s u

theorem subpoint (t : Num E n) (s : TermAt E h (Prior q n)) (u : Num E m)
    (e : TermAt E f (holds q m n)) :
    TermAt E (fun x => val (holds q m n x) (Reached q m x) (priorApp q (n x) (h x) (m x)) (f x)) (Reached q m) :=
  use (relates q u t) (member q u) (priorValue q t s u) e

theorem fieldFormFor (t : Num E n) : Form E (address q n) 0 :=
  ((access E).decoder (accessible q E)).fields (below q t) (index q t)

theorem branchesAt (t : Num E n) (s : TermAt E h (Prior q n)) :
    TermAt E (fun x => familyOf q (n x) (h x)) (address q n) := by
  let b := below q t
  let t' := t.pull b.drop
  let s' := s.pull b.drop
  let k := lower q t' b.var
  let w := subpoint q t' s' k (condition q t' b.var)
  let v := use (below q t') (nat _) (index q t') b.var
  let d := below q t'
  let e := beta d (nat _) (lower q (t'.pull d.drop) d.var) b.var
  let c := sameFill (nat _) (member q (nat b.bind).var) v k e
  exact lambda b (member q v) (w.conv c.rev)

end

section
/-! The witness at the end of an indexed node carries the actual equality path. -/
theorem reader (E : Base X) :
    Decoder E acc.r (K acc.I) (K acc.O) (K (acc.family (tree q))) (K (acc.out (tree q))) :=
  (access E).decoder (accessible q E)

theorem inside (t : Num E n) (s : Signature E S) : Form E (Cargo q n S) 0 :=
  (reader q E).payload s t

theorem switch (t : Num E n) (s : Signature E S) (r : Signature E R)
    (e : EqAt E S R (K acc.sig)) : Same E (Cargo q n S) (Cargo q n R) 0 := by
  let k := (access E).sig
  exact sameFill k (inside q (t.pull k.drop) k.var) s r e

theorem rightIndex (t : Num E n) :
    TermAt E (fun x => equalityTag (n x)) (Cargo q n (fun x => acc.stop (n x) (star 0))) := by
  let k := (sole E 0).conv (constBeta (nat E) t (one _ 0)).rev
  let proof := pairOf (idForm (nat E) t t) (one E 0) (reflexive (nat E) t) (sole E 0)
  exact proof.conv ((reader q E).endEq t k t).rev

theorem inputFor (t : Num E n) (u : TermAt E f (address q n)) :
    Signature E (followAt q n f) :=
  use (argsType q t) (access E).sig (endBranch q t)
    ((reader q E).values (below q t) (index q t) u)

theorem assembleParts (t : Num E n) (u : TermAt E f (address q n)) :
    TermAt E (fun x => (request q (n x)).pair (f x) (equalityTag (n x)))
      (Cargo q n (fun x => Counting.node q (n x))) := by
  let w := reader q E
  let v := w.values (below q t) (index q t) u
  let b := unchanged (argsType q t) (access E).sig (closing t) v
  let c := switch q t (inputFor q t u) (closing t) b
  let a := fieldFormFor q t
  let j := t.pull a.drop
  let d := inside q j (inputFor q j a.var)
  let e := letType a d u
  let r := (rightIndex q t).conv (e.thenEq c).rev
  exact (pack a (chooseType a d) u r).conv
    (w.recEq (below q t) (index q t) (endBranch q t) t).rev

end

section
/-! Construct a new accessibility proof in the same context. -/
theorem attachTerm (r : Num E n) (k : TermAt E h (Prior q n)) :
    TermAt E (attach q n h) (Reached q n) := by
  let a := nat E
  let p := access E
  let w := segment q r
  let u := use a p.sig (nodes q E) r
  let e := beta a (p.sig.wk a.drop) (segment q a.var) r
  let c := switch q r u w e
  let d := use (nat _) (access _).sig (nodes q _) a.var
  let b := inside q (r.pull a.drop) d
  let t := assembleParts q r (branchesAt q r k)
  let j := t.conv ((letType a b r).thenEq c).rev
  let y := pack a (chooseType a b) r j
  let f := (reader q E).argEq a (nodes q E) r
  exact p.intro (accessible q E) r (y.conv f.rev)

end

end

section
/-! A beta step of the method initially has the labels of the signature
fold. Move both labels to those of the decoded tag. -/
variable [Book] [WithElim] {X : Type} {E : Base X}
  {b a f g n m h : Obj X} {l : Nat} [Deep l] {D : Family X} {z : Obj X} {s : Success X}

def actOn (l : Nat) (D : Family X) (z : Obj X) (s : Success X) (f h : Obj X) :=
  call (Reason l D (K signature) f) (value l D (root f)) (detail l D z s f) h

namespace Course
variable (c : Course E l D z s)
include c

theorem useWorker (t : Tagged E f) (j : TermAt E h (Reason l D (K signature) f)) :
    EqAt E (call (Reason l D (K signature) f) (value l D (root f))
      (serves Counting.plain.r l (K Counting.plain.I) (K Counting.plain.O) (K signature) (pred l D)
        (worker l D z s) (K (star 0)) f) h)
      (actOn l D z s f h) (fill D (root f)) := by
  let u := t.conv (chooseShape E).rev
  let a := shape (sig E)
  let q := c.pull a.drop
  let r := beta a (q.methodType a.var) (q.fullAt (a.var.conv (chooseShape _))) u
  let d := reason c.motive (sig E) u
  let v := mapType (nat E) (chooseType (nat E) c.motive) (roll t)
  exact (arrowEq d v r j j.same).conv (letType (nat E) c.motive (roll t))

theorem atTag (p : Bit E b) (t : TermAt E f (Input b))
    (j : TermAt E h (Reason l D (K signature) (tag b f))) :
    EqAt E (actOn l D z s (tag b f) h)
      (call (Demand l D b f) (fill D (reconstruct b f)) (detail l D z s (tag b f)) h)
      (fill D (reconstruct b f)) := by
  let u := explicitDemand c.motive p t
  let v := letType (nat E) c.motive (assemble p t)
  exact (arrowAlong u v (c.fullAt (toTag p t)).same j.same).conv v

end Course

end

end Annotated.Layered.Script.Arithmetic

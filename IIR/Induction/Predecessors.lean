module

public import IIR.Induction.Accessibility

@[expose] public section

set_option autoImplicit false

/-! Formation of the entire indexed accessibility formula at every object context. -/
namespace Annotated.Script.Arithmetic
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
    GeneralIIR.Section.Check table (.ty [] (AccAll q) 0) :=
  (total q (GeneralIIR.Section.point table)).has (x := ()) ⟨.empty⟩

end Annotated.Script.Arithmetic

/-! Turn a function on proof-relevant predecessors into the recursive field. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable (q : SetLogic.PR 2)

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

end Annotated.Script.Arithmetic

/-! The witness at the end of an indexed node carries the actual equality path. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable (q : SetLogic.PR 2)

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

end Annotated.Script.Arithmetic

/-! Taking a closed annotated derivation to arbitrary contexts also
changes the type label of the explicit substitution. -/
namespace Annotated.Script.Arithmetic
open Write
variable [Book] {X : Type} {i : Nat}

abbrev single := GeneralIIR.Section.point table
def Instantiated (a : Term) :=
  ∃ t : GeneralIIR.Term, GeneralIIR.Section.Check table (.has [] t (run a))

theorem expand {a : Term} (p : Form single (K a) i)
    {t : GeneralIIR.Term} (w : GeneralIIR.Tree table (.has [] t (run a))) :
    TermAt single (K (fun _ => .sub [] (run a) t .nil)) (K a) := by
  have em : single.pt [] () := ⟨.empty⟩
  obtain ⟨h⟩ := p.has em
  constructor
  · intro Γ x b
    obtain ⟨g⟩ := single.valid b
    let σ := GeneralIIR.Tree.terminal g
    obtain ⟨e⟩ := p.sub (x := x) (y := ()) (σ := .nil) (Γ := Γ) (Δ := []) ⟨σ⟩
    exact ⟨(GeneralIIR.Tree.reflSubst h w σ).convert e⟩
  · intro Γ x Δ y σ b
    obtain ⟨g⟩ := single.typing b
    let τ := GeneralIIR.Tree.terminal g.toCtx
    let ρ := GeneralIIR.Tree.comp g.toCtx τ g
    obtain ⟨e⟩ := p.sub (x := y) (y := ()) (σ := .nil) (Γ := Δ) (Δ := []) ⟨τ⟩
    obtain ⟨z⟩ := p.sub (x := x) (y := ()) (σ := .comp Δ .nil σ) (Γ := Γ) (Δ := []) ⟨ρ⟩
    obtain ⟨u⟩ := p.sub b
    let l := GeneralIIR.Tree.subst g.toCtx e.symm ((GeneralIIR.Tree.reflSubst h w τ).convert e) g
    let r := (GeneralIIR.Tree.substComp h w τ g).trans (GeneralIIR.Tree.subst .empty h w (.unique ρ))
    exact ⟨(l.convert u).trans (r.convert z)⟩

theorem sectionIff {a : Term} (p : Form single (K a) i) :
    Instantiated a ↔ Have single (K a) := by
  constructor
  · rintro ⟨_,⟨u⟩⟩
    exact given (expand p u)
  · rintro ⟨_,u⟩
    exact ⟨_,u.has (x := ()) ⟨.empty⟩⟩

theorem liftTo {a : Term} (p : Form single (K a) i) (w : Instantiated a) (E : Base X) :
    Have E (K a) :=
  ((sectionIff p).mp w).pull (GeneralIIR.Section.pointMap E)

end Annotated.Script.Arithmetic

/-! Construct a new accessibility proof in the same context. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable (q : SetLogic.PR 2)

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

theorem proveAtAll {f : Family Unit}
    (s : TermAt (nat single).bind f (Prior q Prod.snd)) : Instantiated (allPoints q) := by
  let h := nat single
  let t := lambda h (member q h.var) (attachTerm q h.var s)
  exact ⟨_,t.has (x := ()) ⟨.empty⟩⟩

theorem proofIff : Instantiated (allPoints q) ↔ Have single (K (allPoints q)) :=
  sectionIff (total q single)

end Annotated.Script.Arithmetic

/-! Induction on a shrinking relation is expressed inside the labelled calculus. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

variable {q : SetLogic.PR 2} {D : Family X}
structure Shrinks (q : SetLogic.PR 2) : Prop where
  bottom : ∀ {X : Type} {E : Base X} {a y}, Num E y → Form E a 0 →
    Have E (holds q y (K Counting.zero)) → Have E a
  contract : ∀ {X : Type} {E : Base X} {y x}, Num E y → Num E x →
    Have E (holds q (succ y) (succ x)) → Have E (holds q y x)

def premise (q : SetLogic.PR 2) (n : Obj X) (D : Family X) : Family X :=
  fun a => edge q a.2 (n a.1) ⟶ D a

def initial (q : SetLogic.PR 2) (n : Obj X) (D : Family X) :=
  prod (K ℕᵢ) (premise q n D)

def offset (D : Family X) : Family X := fun y => D (y.1,Counting.next y.2)

theorem atNumber (p : Over E D l) (i : Num E n) : Form E (fill D n) l :=
  specialize (nat E) p i

theorem offsetType (p : Over E D l) : Over E (offset D) l :=
  atNumber (reindex p (nat E).drop) (increment (nat E).var)

theorem premiseType (q : SetLogic.PR 2) (p : Over E D 0) (i : Num E n) :
    Over E (premise q n D) 0 :=
  funSpace (relates q (nat E).var (i.pull (nat E).drop)) p

theorem initialType (q : SetLogic.PR 2) (p : Over E D 0) (i : Num E n) :
    Form E (initial q n D) 0 := makePi (nat E) (premiseType q p i)

theorem examine (p : Over E D 0) (i : Num E n) (r : Have E (initial q n D))
    (y : Num E m) (e : Have E (holds q m n)) : Have E (fill D m) :=
  (Have.atArg r (nat E) (premiseType q p i) y).use (relates q y i) (atNumber p y) e

theorem nothing (h : Shrinks q) (p : Over E D 0) :
    Have E (initial q (K Counting.zero) D) := by
  let a := nat E
  let b := relates q a.var (start _)
  exact abstractArg a (premiseType q p (start _))
    (imply b p (h.bottom (a.var.pull b.drop) (p.wk b.drop) (given b.var)))

theorem raise (h : Shrinks q) (p : Over E D 0) (i : Num E n)
    (z : Have E (fill D (K Counting.zero))) (v : Have E (initial q n (offset D))) :
    Have E (initial q (succ n) D) := by
  let a := nat E
  let u := premiseType q p (increment i)
  apply abstractArg a u
  let A := a.bind
  let e := a.drop
  let w := reindex u e
  apply splitNumber w _ _ a.var
  · let k := relates q (start A) ((increment i).pull e)
    exact imply k ((atNumber p (start E)).wk e) (z.pull (e.comp k.drop))
  · let y := (nat A).var
    let j := e.comp (nat A).drop
    let x := i.pull j
    let k := relates q (increment y) (increment x)
    let r := j.comp k.drop
    let c := h.contract (y.pull k.drop) (i.pull r) (given k.var)
    exact imply k (atNumber (reindex p j) (increment y))
      (examine (reindex (offsetType p) r) (i.pull r) (v.pull r) (y.pull k.drop) c)

end Annotated.Script.Arithmetic

/-! Order-theoretic progress under the shift on the actual numerals. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

def conditionAt (q : SetLogic.PR 2) (D : Family X) : Family X :=
  fun a => initial q Prod.snd (rebase D Prod.fst) a ⟶ D a
def progressive (q : SetLogic.PR 2) (D : Family X) := prod (K ℕᵢ) (conditionAt q D)

variable {q : SetLogic.PR 2} {D L : Family X}

theorem condType (q : SetLogic.PR 2) (p : Over E D 0) : Over E (conditionAt q D) 0 := by
  let a := nat E
  exact funSpace (initialType q (reindex p a.drop) a.var) p

theorem progType (q : SetLogic.PR 2) (p : Over E D 0) : Form E (progressive q D) 0 :=
  makePi (nat E) (condType q p)

theorem closeAt (p : Over E D 0) (v : Have E (progressive q D))
    (t : Num E n) (r : Have E (initial q n D)) : Have E (fill D n) :=
  (Have.atArg v (nat E) (condType q p) t).use (initialType q p t) (atNumber p t) r

theorem byStep (q : SetLogic.PR 2) (p : Over E D 0)
    (g : ∀ {Y : Type} {F : Base Y} {m : Y → X} {n}, Arrow F E m →
      Num F n → Have F (initial q n (rebase D m)) → Have F (fill (rebase D m) n)) :
    Have E (progressive q D) := by
  let a := nat E
  let b := initialType q (reindex p a.drop) a.var
  exact abstractArg a (condType q p) (imply b p
    (g (a.drop.comp b.drop) (a.var.pull b.drop) (given b.var)))

theorem offsetStep (h : Shrinks q) (p : Over E D 0) (v : Have E (progressive q D)) :
    Have E (progressive q (offset D)) := by
  let z := closeAt p v (start E) (nothing h p)
  apply byStep q (offsetType p)
  intro Y F m n e i r
  let w := reindex p e
  exact closeAt (D := rebase D m) (n := succ n) w (v.pull e) (increment i) (raise h w i (z.pull e) r)

theorem initialEq (q : SetLogic.PR 2) (t : Num E n) (w : Same (nat E).bind D L 0) :
    Same E (initial q n D) (initial q n L) 0 := by
  let a := nat E
  let r := relates q a.var (t.pull a.drop)
  exact piEq a a.same (funEq r r.same w)

theorem progEq (q : SetLogic.PR 2) (p : Over E D 0) (w : Same (nat E).bind D L 0) :
    Same E (progressive q D) (progressive q L) 0 := by
  let a := nat E
  let r := initialType q (reindex p a.drop) a.var
  let f := initialEq q a.var (w.pull (a.drop.pair a))
  exact piEq a a.same (funEq r f w)

end Annotated.Script.Arithmetic

/-! Instantiating a progressive family at the actual predecessors of each node. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

theorem indexType (q : SetLogic.PR 2) (p : Over E D l) (t : Num E n) :
    Over E (premise q n D) l :=
  (funSpace (relates q (nat E).var (t.pull (nat E).drop)) p).level (Nat.zero_max _)

theorem priorType (q : SetLogic.PR 2) (p : Over E D l) (t : Num E n) :
    Form E (initial q n D) l :=
  (makePi (nat E) (indexType q p t)).level (Nat.zero_max _)

theorem clause (q : SetLogic.PR 2) (p : Over E D l) : Over E (conditionAt q D) l :=
  (funSpace (priorType q (reindex p (nat E).drop) (nat E).var) p).level (Nat.max_self _)

theorem stepType (q : SetLogic.PR 2) (p : Over E D l) : Form E (progressive q D) l :=
  (makePi (nat E) (clause q p)).level (Nat.zero_max _)

theorem pay (p : Over E D l) (w : Have E (progressive q D))
    (t : Num E n) (g : Have E (initial q n D)) : Have E (fill D n) :=
  (Have.atArg w (nat E) (clause q p) t).use (priorType q p t) (atNumber p t) g

theorem enough (p : Over E D l) (q : SetLogic.PR 2) (t : Num E n)
    (w : ∀ {Y : Type} {F : Base Y} {m : Y → X} {y e}, Arrow F E m →
      Num F y → TermAt F e (holds q y (n ∘ m)) → Have F (fill (rebase D m) y)) :
    Have E (initial q n D) := by
  let h := nat E
  let a := relates q h.var (t.pull h.drop)
  let r := h.drop.comp a.drop
  exact abstractArg h (indexType q p t)
    (imply a p (w r (h.var.pull a.drop) a.var))

def position (q : SetLogic.PR 2) (n m e : Obj X) : Obj X :=
  fun x => (earlier q (n x)).pair (m x) (e x)

theorem entry (t : Num E n) (u : Num E m) (e : TermAt E a (holds q m n)) :
    TermAt E (position q n m a) (Below q n) :=
  pack (nat E) (link q t) u
    (e.conv (letType (nat E) (relates q (nat E).var (t.pull (nat E).drop)) u).rev)

theorem identify (t : Num E n) (u : Num E m) (e : TermAt E a (holds q m n)) :
    EqAt E (call (Below q n) (K ℕᵢ) (predIndex q n) (position q n m a)) m (K ℕᵢ) := by
  let b := below q t
  let k := beta b (nat _) (lower q (t.pull b.drop) b.var) (entry t u e)
  let v := letType (nat E) (relates q (nat E).var (t.pull (nat E).drop)) u
  exact k.thenEq (firstBeta (nat E) (link q t) u (e.conv v.rev))

end Transfinite

end Annotated.Script.Arithmetic

/-! The motive for accessibility only reads the index. Its label also mentions the proof type. -/
namespace Annotated.Script.Arithmetic
open Write Counting
variable [Book] [WithElim] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
  {a b f g T V x₀ y₀ n m u v₀ w P Q R S H d h t₀ : Obj X} {i j k l : Nat}

theorem familyOfProofs (E : Base X) (q : SetLogic.PR 2) :
    Form (nat E).bind (Reached q Prod.snd) 0 := member q (nat E).var

namespace Transfinite
variable {D L : Family X} {q : SetLogic.PR 2} {c d₀ k₀ : Obj X}

def motive (q : SetLogic.PR 2) (l : Nat) (D : Family X) : Obj X :=
  fun x => lam ℕᵢ (fun n => atPoint q n ⟶ U l) fun n =>
    fn (atPoint q n) (U l) fun _ => D (x,n)
def statement (q : SetLogic.PR 2) (D : Family X) (n : Obj X) : Obj X :=
  fun x => Reached q n x ⟶ fill D n x

def premiseAt (q : SetLogic.PR 2) (l : Nat) (D : Family X) (S n f : Obj X) :=
  IHAt acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (K (acc.out (tree q)))
    (motive q l D) S n f

abbrev partialMotive (q : SetLogic.PR 2) (l : Nat) : Family X :=
  fun x => Reached q Prod.snd x ⟶ U l

theorem propertyType (q : SetLogic.PR 2) (E : Base X) (l : Nat) :
    Form (nat E).bind (partialMotive q l) (l+1) := by
  exact (funSpace (familyOfProofs E q) (univ _ l)).level (Nat.zero_max _)

theorem motivation (q : SetLogic.PR 2) (p : Over E D l) :
    Induction E acc.r (K acc.I) (K acc.O) (K (tree q)) (motive q l D) l :=
  (access E).byMotive (accessible q E)
    (lambda (nat E) (propertyType q E l) (constant (familyOfProofs E q) p))

theorem betaAt (p : Over E D l) (t : Num E n) (u : TermAt E a (Reached q n)) :
    Same E (claim acc.r l (K acc.I) (K acc.O) (K (acc.family (tree q))) (motive q l D) n a) (fill D n) l := by
  let j := beta (nat E) (propertyType q E l) (constant (familyOfProofs E q) p) t
  let h := member q t
  exact (arrowEq h (univ E l) j u u.same).thenEq (constBeta h u (atNumber p t))

theorem premisesType (p : Over E D l) (t : Num E n) (s : Signature E S)
    (u : TermAt E f (Cargo q n S)) :
    Form E (premiseAt q l D S n f) l :=
  ((motivation q p).ihForm s t u).level (Nat.zero_max _)

theorem replaceNode (p : Over E D l) (t : Num E n) (s : Signature E S)
    (s' : Signature E R) (e : EqAt E S R (K acc.sig)) (u : TermAt E f (Cargo q n S)) :
    Same E (premiseAt q l D S n f) (premiseAt q l D R n f) l := by
  let a := (access E).sig
  let r := inside q (t.pull a.drop) a.var
  let w := a.drop.comp r.drop
  let d := premisesType (reindex p w) (t.pull w) (a.var.pull r.drop) r.var
  exact together a r s s' e u (u.conv (switch q t s s' e)) u.same d

end Transfinite

end Annotated.Script.Arithmetic

module

public import IIR.Constructible.Closure

@[expose] public section

set_option autoImplicit false

/-!
# The finite basis for first-order definability

The two atomic tests read the first two places of a list. Omitting the
second slot increases the distance between the two variables and omitting
the first slot shifts both indices. This avoids giving either formulas
or arities a privileged internal encoding.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X T P A B C R S r : D}

def Left (M : Model D) (X T z : D) :=
  ∃ x, M.mem x X ∧ ∃ r, M.mem r T ∧ ordered M.mem z x r ∧
    ∃ y, M.mem y X ∧ ∃ t, M.mem t T ∧ ordered M.mem r y t ∧ M.mem x y

def Right (M : Model D) (X T z : D) :=
  ∃ x, M.mem x X ∧ ∃ r, M.mem r T ∧ ordered M.mem z x r ∧
    ∃ y, M.mem y X ∧ ∃ t, M.mem t T ∧ ordered M.mem r y t ∧ M.mem y x

def skip (M : Model D) (X T A z : D) :=
  ∃ x, M.mem x X ∧ ∃ r, M.mem r T ∧ ordered M.mem z x r ∧ M.mem r A

def omitSecond (M : Model D) (X T A z : D) :=
  ∃ x, M.mem x X ∧ ∃ r, M.mem r T ∧ ordered M.mem z x r ∧
    ∃ y, M.mem y X ∧ ∃ t, M.mem t T ∧ ordered M.mem r y t ∧ row M.mem A x t

def below : Processor where
  relates M X T _ _ z := Left M X T z
  bounded := by unfold Left; repeat' first | apply dOrdered | formula_step

def above : Processor where
  relates M X T _ _ z := Right M X T z
  bounded := by unfold Right; repeat' first | apply dOrdered | formula_step

def tail : Processor where
  relates M X T A _ z := skip M X T A z
  bounded := by unfold skip; repeat' first | apply dOrdered | formula_step

def stretch : Processor where
  relates M X T A _ z := omitSecond M X T A z
  bounded := by unfold omitSecond; repeat' first | apply dOrdered | apply dRow | formula_step

def complement : Processor where
  relates M _ _ A _ z := ¬ M.mem z A
  bounded := by compile_formula

def meet : Processor where
  relates M _ _ A B z := M.mem z A ∧ M.mem z B
  bounded := by compile_formula

def project : Processor where
  relates M X _ A _ z := ∃ x, M.mem x X ∧ row M.mem A x z
  bounded := by repeat' first | apply dRow | formula_step

def select : Processor where
  relates M _ _ A r z := row M.mem A z r
  bounded := by repeat' first | apply dRow | formula_step

def basis := [below,above,tail,stretch,complement,meet,project]

theorem useBelow : below ∈ basis := .head _
theorem useAbove : above ∈ basis := .tail _ (.head _)
theorem useTail : tail ∈ basis := .tail _ (.tail _ (.head _))
theorem useStretch : stretch ∈ basis := .tail _ (.tail _ (.tail _ (.head _)))
theorem useComplement : complement ∈ basis := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem useMeet : meet ∈ basis := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem useProject : project ∈ basis :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def Computed (M : Model D) (w X B U : D) :=
  ∃ T, M.mem T U ∧ ∃ P, M.mem P U ∧
  (∃ W, M.mem W U ∧ prependStep.Certificate M X X w T W) ∧
  (∃ V, M.mem V U ∧ (operate basis).Certificate M X T w P V) ∧
    Image [slice select] M T X P T B

def defineStep : Processor where
  relates M w _ X B U := Computed M w X B U
  bounded := by
    unfold Computed
    repeat' first | apply prependStep.checked | apply (operate basis).checked |
      apply onImage [slice select] | formula_step

def Def (M : Model D) (w X B : D) := defineStep.Gives M w w X B

theorem Def.unpack (t : Def M w X B) :
    ∃ T P, Tuples M w X T ∧ Predicates basis M w X T P ∧ Image [slice select] M T X P T B := by
  obtain ⟨_,T,_,P,_,⟨_,_,g⟩,⟨_,_,p⟩,d⟩ := t
  exact ⟨T,P,g.input,p.input,d⟩

theorem Def.at (t : Def M w X B) (a : M.mem A B) :
    ∃ T P R r, Tuples M w X T ∧ Predicates basis M w X T P ∧ M.mem R P ∧ M.mem r T ∧
      Slice select M T X R r A := by
  obtain ⟨T,P,t,h,s⟩ := t.unpack
  obtain ⟨g,l,R,j,r,m,f⟩ := s.2 A a
  obtain rfl := List.mem_singleton.mp l
  exact ⟨T,P,R,r,t,h,j,m,f⟩

variable (k : KPRules M) (e : Extensional M)
include k e

theorem application (T X : D) : Regular [slice select] M T X := sliceRegular k e [select] T X

theorem definition (w : D) : defineStep.Law M w w := by
  constructor
  · intro X
    obtain ⟨T,t⟩ := tuples k e w X
    obtain ⟨W,g⟩ := Processor.Input.certify k t
    obtain ⟨P,h⟩ := predicates k e basis w X T
    obtain ⟨V,p⟩ := Processor.Input.certify k h
    obtain ⟨B,l⟩ := (application k e T X).image k e P T
    let s := Horn.modelStock k
    let L := [T,P,W,V]
    exact ⟨B,s.finite L,T,s.member (xs := L) (.head _),P,s.member (xs := L) (.tail _ (.head _)),
      ⟨W,s.member (xs := L) (.tail _ (.tail _ (.head _))),g⟩,
      ⟨V,s.member (xs := L) (.tail _ (.tail _ (.tail _ (.head _)))),p⟩,l⟩
  intro X B C b c
  obtain ⟨T,P,v,h,g⟩ := Def.unpack b
  obtain ⟨T',P',v',h',g'⟩ := Def.unpack c
  obtain rfl := Processor.Input.unique e k (validPrefix k e X) v v'
  obtain rfl := Processor.Input.unique e k (operates k e basis X T) h h'
  exact g.unique e (application k e T X) g'

theorem Def.build (t : Def M w X B) (tu : Tuples M w X T) (pv : Predicates basis M w X T P)
    (a : M.mem A P) (b : M.mem r T) (v : Slice select M T X A r C) : M.mem C B := by
  obtain ⟨T',P',tu',pv',g⟩ := t.unpack
  obtain rfl := Processor.Input.unique e k (validPrefix k e X) tu tu'
  obtain rfl := Processor.Input.unique e k (operates k e basis X T) pv pv'
  exact g.apply (application k e T X) (.head _) a b v

end MahloDomains.Godel

/-!
# Assignment semantics of the seven operations

We only test a generated predicate on lists of the arity currently in use.
This makes it possible to quantify over external formulas with no
standardness assumption on the model.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X T P A B C r s t : D}

abbrev Env (M : Model D) (X : D) (n : Nat) := Fin n → {x // M.mem x X}
def Listed (M : Model D) {X : D} (ρ : Env M X n) (s : D) :=
  Spells M (Subtype.val ∘ ρ) s

def Reads (M : Model D) (X A : D) (q : F n) :=
  ∀ ρ : Env M X n, ∀ r, Listed M ρ r → (M.mem r A ↔ Sat (onDomain M X) ρ q)

theorem Listed.push {ρ : Env M X n} {x : {x // M.mem x X}} (l : Listed M ρ r)
    (p : ordered M.mem s x.val r) : Listed M (cons x ρ) s := by
  unfold Listed
  rw [Horn.cons_map]
  exact Spells.push l p

theorem Listed.head {ρ : Env M X (n+1)} (l : Listed M ρ r) :
    ∃ t, Listed M (ρ ∘ Fin.succ) t ∧ ordered M.mem r (ρ 0).val t := l

theorem Listed.retail {ρ : Env M X (n+2)} (l : Listed M ρ r) :
    ∃ s t, Listed M (ρ ∘ Fin.succ) s ∧ ordered M.mem r (ρ 0).val s ∧
    Listed M (ρ ∘ Fin.succ ∘ Fin.succ) t ∧ ordered M.mem s (ρ 1).val t := by
  obtain ⟨s,h,b⟩ := l.head
  obtain ⟨t,g,d⟩ := h.head
  exact ⟨s,t,h,b,g,d⟩

def after (n : Nat) : Ren (n+1) (n+2) := up Fin.succ

theorem omit_one (ρ : Env M X (n+2)) :
    ρ ∘ after n = cons (ρ 0) (ρ ∘ Fin.succ ∘ Fin.succ) := by
  funext i
  cases i using Fin.cases <;> rfl

variable (e : Extensional M)
include e

omit e in
theorem Reads.row {q : F (n+1)} (a : Reads M X A q) (ρ : Env M X n)
    (x : {x // M.mem x X}) (u : Listed M ρ r)
    (p : ∃ z, ordered M.mem z x.val r) :
    row M.mem A x.val r ↔ Sat (onDomain M X) (cons x ρ) q := by
  constructor
  · rintro ⟨v,b,g⟩
    exact (a _ v (u.push g)).mp b
  intro h
  obtain ⟨t,b⟩ := p
  exact ⟨t,(a _ t (u.push b)).mpr h,b⟩

variable (k : KPRules M)
include k

theorem Listed.here (o : Origin.Omega M w) (v : Tuples M w X T)
    {ρ : Env M X n} (h : Listed M ρ r) : M.mem r T :=
  v.store k e o (ρ := Subtype.val ∘ ρ) (fun i => (ρ i).property) h

variable (o : Origin.Omega M w) (v : Tuples M w X T)
include o v

theorem atomLeft (p : Slice below M X T A B C) (n : Nat) :
    Reads M X C (SetLogic.F.mem (n := n+2) 0 1) := by
  intro ρ z g
  obtain ⟨u,t,a,b,c,d⟩ := g.retail
  rw [p.test (g.here e k o v)]
  constructor
  · rintro ⟨x,_,y,_,h,f,_,l,_,j,m⟩
    obtain ⟨rfl,rfl⟩ := unpair e b h
    obtain ⟨rfl,_⟩ := unpair e d j
    exact m
  exact fun h => ⟨_,(ρ 0).property,u,a.here e k o v,b,_,(ρ 1).property,t,c.here e k o v,d,h⟩

theorem atomRight (p : Slice above M X T A B C) (n : Nat) :
    Reads M X C (SetLogic.F.mem (n := n+2) 1 0) := by
  intro ρ z g
  obtain ⟨u,t,a,b,c,d⟩ := g.retail
  rw [p.test (g.here e k o v)]
  constructor
  · rintro ⟨x,_,y,_,h,f,_,l,_,j,m⟩
    obtain ⟨rfl,rfl⟩ := unpair e b h
    obtain ⟨rfl,_⟩ := unpair e d j
    exact m
  exact fun h => ⟨_,(ρ 0).property,u,a.here e k o v,b,_,(ρ 1).property,t,c.here e k o v,d,h⟩

theorem omitFirst {q : F n} (a : Reads M X A q) (p : Slice tail M X T A B C) :
    Reads M X C (ren Fin.succ q) := by
  intro ρ z g
  obtain ⟨r,d,b⟩ := g.head
  rw [p.test (g.here e k o v),sat_ren,←a _ _ d]
  constructor
  · rintro ⟨x,_,u,_,j,h⟩
    obtain ⟨_,rfl⟩ := unpair e b j
    exact h
  exact fun h => ⟨_,(ρ 0).property,r,d.here e k o v,b,h⟩

theorem omitNext {q : F (n+1)} (a : Reads M X A q) (p : Slice stretch M X T A B C) :
    Reads M X C (ren (after n) q) := by
  intro ρ z g
  obtain ⟨u,t,m,b,c,d⟩ := g.retail
  rw [p.test (g.here e k o v),sat_ren,omit_one,←a.row _ _ c ((kp_valid k).make_ordered _ _)]
  constructor
  · rintro ⟨x,_,y,_,h,f,_,l,_,j,r⟩
    obtain ⟨rfl,rfl⟩ := unpair e b h
    obtain ⟨_,rfl⟩ := unpair e d j
    exact r
  exact fun h => ⟨_,(ρ 0).property,u,m.here e k o v,b,_,(ρ 1).property,t,c.here e k o v,d,h⟩

theorem invert {q : F n} (a : Reads M X A q) (p : Slice complement M X T A B C) :
    Reads M X C (neg q) := by
  intro ρ z g
  rw [p.test (g.here e k o v),sat_neg,←a _ _ g]
  rfl

theorem intersect {q t : F n} (a : Reads M X A q) (b : Reads M X B t)
    (p : Slice meet M X T A B C) : Reads M X C (.and q t) := by
  intro ρ z g
  rw [p.test (g.here e k o v),Sat,←a _ _ g,←b _ _ g]
  rfl

theorem projectOne {q : F (n+1)} (a : Reads M X A q) (p : Slice project M X T A B C) :
    Reads M X C (.ex q) := by
  intro ρ z g
  rw [p.test (g.here e k o v),Sat]
  constructor
  · rintro ⟨x,l,b⟩
    exact ⟨⟨x,l⟩,(a.row _ _ g ((kp_valid k).make_ordered _ _)).mp b⟩
  rintro ⟨x,h⟩
  exact ⟨x.val,x.property,(a.row _ _ g ((kp_valid k).make_ordered _ _)).mpr h⟩

end MahloDomains.Godel

/-!
# Atom coverage

The two deletion operations generate all pairs of variable indices.
Equal indices use the empty predicate, by set induction in the ambient
model. No decision about equality of elements is used.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X T P A : D}
    {q : F n}

def Realizes (M : Model D) (X P : D) (q : F n) :=
  ∃ A, M.mem A P ∧ Reads M X A q

variable (e : Extensional M) (k : KPRules M) (o : Origin.Omega M w)
    (v : Tuples M w X T) (h : Predicates basis M w X T P)
include e k o h

theorem bottom : ∃ z, empty M.mem z ∧ M.mem z P := by
  let H := Horn.modelStock k
  exact ⟨_,H.void,h.initial k e o useMeet H.void
    ⟨fun _ t => (H.void _ t).elim,fun _ _ x => x.1⟩⟩

include v

theorem offLeft (n : Nat) : Realizes M X P (F.mem (n := n+2) 0 1) := by
  obtain ⟨_,_,m⟩ := bottom e k o h
  obtain ⟨c,b,a⟩ := h.build k e o useBelow m m
  exact ⟨c,b,atomLeft e k o v a n⟩

theorem offRight (n : Nat) : Realizes M X P (F.mem (n := n+2) 1 0) := by
  obtain ⟨_,_,m⟩ := bottom e k o h
  obtain ⟨c,b,a⟩ := h.build k e o useAbove m m
  exact ⟨c,b,atomRight e k o v a n⟩

theorem Realizes.shift (a : Realizes M X P q) : Realizes M X P (ren Fin.succ q) := by
  obtain ⟨_,m,g⟩ := a
  obtain ⟨c,b,t⟩ := h.build k e o useTail m m
  exact ⟨c,b,omitFirst e k o v g t⟩

theorem Realizes.stretch {q : F (n+1)} (a : Realizes M X P q) :
    Realizes M X P (ren (after n) q) := by
  obtain ⟨_,m,g⟩ := a
  obtain ⟨c,b,t⟩ := h.build k e o useStretch m m
  exact ⟨c,b,omitNext e k o v g t⟩

theorem atoms : ∀ {n} (i j : Fin n), Realizes M X P (.mem i j) := by
  intro m
  induction m with
  | zero => exact fun i => Fin.elim0 i
  | succ m ih =>
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        obtain ⟨a,f,g⟩ := bottom e k o h
        exact ⟨a,g,fun ρ r _ => iff_of_false (f r) (Origin.no_self k e (ρ 0).val)⟩
      | succ j =>
        cases m with
        | zero => exact Fin.elim0 j
        | succ m =>
          cases j using Fin.cases with
          | zero => exact offLeft e k o v h m
          | succ j => exact (ih 0 j.succ).stretch e k o v h
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        cases m with
        | zero => exact Fin.elim0 i
        | succ m =>
          cases i using Fin.cases with
          | zero => exact offRight e k o v h m
          | succ i => exact (ih i.succ 0).stretch e k o v h
      | succ j => exact (ih i j).shift e k o v h

end MahloDomains.Godel

/-!
# Every ordinary definition appears

Here "ordinary" means an external first-order formula with finitely many
parameters in the indicated set. The result is valid for every internal
set in any extensional KP model, even if its integer object is nonstandard.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X T P A B r : D}
    {q s : F n}

def CutsOut (M : Model D) (X : D) (q : F (n+1)) (ρ : Env M X n) (A : D) :=
  ∀ z, M.mem z A ↔ ∃ b : M.mem z X, Sat (onDomain M X) (cons ⟨z,b⟩ ρ) q

def Definable (M : Model D) (X A : D) :=
  ∃ n, ∃ q : F (n+1), Pure q ∧ ∃ ρ : Env M X n, CutsOut M X q ρ A

theorem CutsOut.unique {q : F (n+1)} {ρ : Env M X n} (e : Extensional M)
    (a : CutsOut M X q ρ A) (b : CutsOut M X q ρ B) : A = B :=
  e _ _ fun _ => (a _).trans (b _).symm

theorem Realizes.exchange (a : Realizes M X P q)
    (d : ∀ ρ, Sat (onDomain M X) ρ q ↔ Sat (onDomain M X) ρ s) :
    Realizes M X P s := by
  obtain ⟨c,t,f⟩ := a
  exact ⟨c,t,fun ρ z m => (f ρ z m).trans (d ρ)⟩

variable (e : Extensional M) (k : KPRules M)
include e k

omit e in
theorem asSlice {q : F (n+1)} {ρ : Env M X n} {R : D}
    (t : Slice select M T X R r A) (v : Listed M ρ r) (p : Reads M X R q) :
    CutsOut M X q ρ A := by
  intro z
  rw [t.iff]
  constructor
  · rintro ⟨m,g⟩
    exact ⟨m,(p.row ρ ⟨z,m⟩ v ((kp_valid k).make_ordered _ _)).mp g⟩
  rintro ⟨m,h⟩
  exact ⟨m,(p.row ρ ⟨z,m⟩ v ((kp_valid k).make_ordered _ _)).mpr h⟩

variable (o : Origin.Omega M w) (v : Tuples M w X T) (h : Predicates basis M w X T P)
include o v h

theorem Realizes.negate (a : Realizes M X P q) : Realizes M X P (neg q) := by
  obtain ⟨_,m,g⟩ := a
  obtain ⟨c,b,t⟩ := h.build k e o useComplement m m
  exact ⟨c,b,invert e k o v g t⟩

theorem Realizes.both (a : Realizes M X P q) (b : Realizes M X P s) :
    Realizes M X P (.and q s) := by
  obtain ⟨_,m,g⟩ := a
  obtain ⟨_,l,t⟩ := b
  obtain ⟨c,d,u⟩ := h.build k e o useMeet m l
  exact ⟨c,d,intersect e k o v g t u⟩

theorem Realizes.existsOne {q : F (n+1)} (a : Realizes M X P q) :
    Realizes M X P (.ex q) := by
  obtain ⟨_,m,g⟩ := a
  obtain ⟨c,b,t⟩ := h.build k e o useProject m m
  exact ⟨c,b,projectOne e k o v g t⟩

theorem realize (a : Pure q) : Realizes M X P q := by
  induction a with
  | pos => exact atoms e k o v h _ _
  | negative =>
    rename_i x y
    exact (atoms e k o v h x y).negate e k o v h
  | both _ _ ih jh => exact ih.both e k o v h jh
  | some _ ih => exact ih.existsOne e k o v h
  | join _ _ ih jh =>
    apply ((ih.negate e k o v h).both e k o v h (jh.negate e k o v h)).negate e k o v h |>.exchange
    intro ρ
    simp only [sat_neg,Sat]
    exact ⟨fun d => Classical.or_iff_not_imp_left.mpr (fun a =>
      Classical.byContradiction fun b => d ⟨a,b⟩),fun d b => d.elim b.1 b.2⟩
  | each _ ih =>
    apply ((ih.negate e k o v h).existsOne e k o v h).negate e k o v h |>.exchange
    intro ρ
    simp only [sat_neg,Sat]
    exact ⟨fun f x => Classical.byContradiction fun c => f ⟨x,c⟩,
      by rintro f ⟨x,m⟩; exact m (f x)⟩

omit v h in
theorem Def.every (d : Def M w X B) (q : F (n+1)) (a : Pure q) (ρ : Env M X n) :
    ∃ A, M.mem A B ∧ CutsOut M X q ρ A := by
  obtain ⟨T,P,v,h,_⟩ := d.unpack
  obtain ⟨z,m,t⟩ := realize e k o v h a
  obtain ⟨r,s⟩ := existsList k (Subtype.val ∘ ρ)
  obtain ⟨A,c⟩ := sliceExists k e select T X z r
  exact ⟨A,d.build k e v h m (Listed.here e k o v (ρ := ρ) s) c,asSlice k c s t⟩

omit v h in
theorem Def.containsDefinable (d : Def M w X B) (p : Definable M X A) : M.mem A B := by
  obtain ⟨_,q,f,ρ,c⟩ := p
  obtain ⟨y,s,t⟩ := d.every e k o q f ρ
  exact t.unique e c ▸ s

end MahloDomains.Godel

/-!
# No extra truth sets over standard integers

Each externally generated predicate has an ordinary definition at every
arity, including arities too short for a binary test. This is the first
direction about formulas that uses external induction on the integer part.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X T P A B C r : D}

def FormulaAt (M : Model D) (X A : D) (n : Nat) :=
  ∃ q : F n, Pure q ∧ Reads M X A q

def Forbidden (M : Model D) (X A : D) (n : Nat) :=
  ∀ ρ : Env M X n, ∀ z, Listed M ρ z → ¬ M.mem z A

def TwoPlaces (M : Model D) (A : D) :=
  ∀ z, M.mem z A → ∃ x r y t, ordered M.mem z x r ∧ ordered M.mem r y t

theorem Forbidden.formula (f : Forbidden M X A n) : FormulaAt M X A n := by
  refine ⟨.ex (.and (.mem 0 0) (.nmem 0 0)),.some (.both .pos .negative),?_⟩
  intro ρ t a
  exact iff_of_false (f ρ _ a) (by rintro ⟨_,b,c⟩; exact c b)

theorem listedEmpty {ρ : Env M X 0} {x t : D}
    (v : Listed M ρ r) (p : ordered M.mem r x t) : False := by
  obtain ⟨u,h,_⟩ := p
  exact (show empty M.mem r from v) u h

theorem fromTwo (e : Extensional M) (t : TwoPlaces M A)
    (f : ∀ n, FormulaAt M X A (n+2)) : ∀ n, FormulaAt M X A n := by
  intro m
  match m with
  | 0 =>
    apply Forbidden.formula
    intro ρ z a h
    obtain ⟨_,_,_,_,u,_⟩ := t _ h
    exact listedEmpty a u
  | 1 =>
    apply Forbidden.formula
    intro ρ z a h
    obtain ⟨_,_,_,_,u,b⟩ := t _ h
    obtain ⟨_,s,g⟩ := a.head
    obtain ⟨_,rfl⟩ := unpair e g u
    exact listedEmpty s b
  | n+2 => exact f n

theorem leftTwo (v : Slice below M X T A B C) : TwoPlaces M C := by
  intro z m
  obtain ⟨x,_,r,_,a,y,_,t,_,b,_⟩ := (v.1 _ m).2
  exact ⟨x,r,y,t,a,b⟩

theorem rightTwo (v : Slice above M X T A B C) : TwoPlaces M C := by
  intro z m
  obtain ⟨x,_,r,_,a,y,_,t,_,b,_⟩ := (v.1 _ m).2
  exact ⟨x,r,y,t,a,b⟩

theorem stretchTwo (v : Slice stretch M X T A B C) : TwoPlaces M C := by
  intro z m
  obtain ⟨x,_,r,_,a,y,_,t,_,b,_⟩ := (v.1 _ m).2
  exact ⟨x,r,y,t,a,b⟩

variable (e : Extensional M) (k : KPRules M)
    (o : Origin.Omega M w) (v : Tuples M w X T)
include e k o v

theorem grow (f : Processor) (m : f ∈ basis)
    (a : ∀ n, FormulaAt M X A n) (b : ∀ n, FormulaAt M X B n)
    (g : Slice f M X T A B C) : ∀ n, FormulaAt M X C n := by
  simp only [basis,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromTwo e (leftTwo g) fun n => ⟨_,.pos,atomLeft e k o v g n⟩
  · exact fromTwo e (rightTwo g) fun n => ⟨_,.pos,atomRight e k o v g n⟩
  · intro n
    cases n with
    | zero =>
      apply Forbidden.formula
      intro ρ z l m
      obtain ⟨_,_,_,_,h,_⟩ := (g.1 _ m).2
      exact listedEmpty l h
    | succ n =>
      obtain ⟨q,h,t⟩ := a n
      exact ⟨_,h.rename _,omitFirst e k o v t g⟩
  · apply fromTwo e (stretchTwo g)
    intro n
    obtain ⟨q,h,t⟩ := a (n+1)
    exact ⟨_,h.rename _,omitNext e k o v t g⟩
  · intro n
    obtain ⟨q,h,t⟩ := a n
    exact ⟨_,h.dual,invert e k o v t g⟩
  · intro n
    obtain ⟨q,h,t⟩ := a n
    obtain ⟨s,j,d⟩ := b n
    exact ⟨_,.both h j,intersect e k o v t d g⟩
  · intro n
    obtain ⟨q,h,t⟩ := a (n+1)
    exact ⟨_,.some h,projectOne e k o v t g⟩

theorem formulaAt (h : Predicates basis M w X T P) (s : Standard M w) (y : M.mem A P) :
    ∀ n, FormulaAt M X A n :=
  h.induct e s (Good := fun a => ∀ n, FormulaAt M X a n)
    (fun _ u _ => Forbidden.formula fun _ _ _ => u _)
    (fun f m _ _ a b _ => grow e k o v f m a b) _ y

omit v in
theorem Def.iff (s : Standard M w) (d : Def M w X B) :
    M.mem A B ↔ Definable M X A := by
  refine ⟨fun m => ?_,d.containsDefinable e k o⟩
  obtain ⟨T,P,R,r,v,h,g,l,c⟩ := d.at m
  obtain ⟨n,ρ,a,t⟩ := v.decompose k e s l
  obtain ⟨q,f,p⟩ := formulaAt e k o v h s g (n+1)
  exact ⟨n,q,f,Slice.down a,asSlice k c t p⟩

omit v in
theorem exactDef (s : Standard M w) :
    Def M w X B ↔ ∀ A, M.mem A B ↔ Definable M X A := by
  refine ⟨fun d _ => d.iff e k o s,fun a => ?_⟩
  obtain ⟨C,t⟩ := (definition k e w).total X
  have eq : C = B := e _ _ fun y => (Def.iff e k o s t).trans (a y).symm
  exact eq ▸ t

end MahloDomains.Godel

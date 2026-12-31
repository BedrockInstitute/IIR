module

public import IIR.Arithmetization.Certificates

@[expose] public section

set_option autoImplicit false

/-! Read a binary code for a bounded formula on h using the decoded H. The resulting
relation is still bounded in the ambient domain. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i x r : D} {n : Nat}

def Run (m : D → D → Prop) (h g r : D) : Prop :=
  m r h ∧ ∃ i, m i h ∧ LocalCode m h g i ∧
    ∃ A, m A h ∧ ∃ R, m R h ∧ Graph.book m A R ∧ Graph.truth m A R i r

def dTruth {a b i r : Val n} (aa : Formula.Index a) (bb : Formula.Index b)
    (ii : Formula.Index i) (rr : Formula.Index r) :
    Defines .bounded (n := n) (fun D M ρ => Graph.truth M.mem
      (a D M ρ) (b D M ρ) (i D M ρ) (r D M ρ)) :=
  ⟨_, (Seven.truth aa.pos bb.pos ii.pos rr.pos).cert, fun M _ ρ => by
    rw [aa.read, bb.read, ii.read, rr.read]; exact holds_truth M ρ ..⟩

def dLocalCodeVar {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y)
    (c : Formula.Index z) : Defines .bounded (n := n)
      (fun D M ρ => LocalCode M.mem (x D M ρ) (y D M ρ) (z D M ρ)) :=
  (dLocalCode.place (cons a.pos (cons b.pos (cons c.pos Fin.elim0)))).change
    (fun M _ ρ => by rw [a.read,b.read,c.read]; rfl)

def dRun : Defines .bounded (n := 3)
    (fun _ M ρ => Run M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Run
  repeat' first | apply dLocalCodeVar | apply dBook | apply dTruth | formula_step

def dRunVar {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y)
    (c : Formula.Index z) : Defines .bounded (n := n)
      (fun D M ρ => Run M.mem (x D M ρ) (y D M ρ) (z D M ρ)) :=
  (dRun.place (cons a.pos (cons b.pos (cons c.pos Fin.elim0)))).change
    (fun M _ ρ => by rw [a.read,b.read,c.read]; rfl)

variable (k : KPRules M) (em : Extensional M) (s : Interior M h table)
include k em s

theorem run_iff (i r : {x // M.mem x h}) (w : Code M.mem g i.val) :
    Run M.mem h g r.val ↔ proved (onDomain M h).mem i r := by
  constructor
  · rintro ⟨_,j,_,⟨_,_,I,_,R,_,ib,fb,p⟩,A,hA,S,hS,b,t⟩
    have e := code_unique k em w ⟨I,R,ib,fb,p⟩
    subst j
    exact ⟨⟨A,hA⟩,⟨S,hS⟩,(book_domain s.trans _ _).mpr b,(truth_domain s.trans _ _ _ _).mpr t⟩
  · rintro ⟨A,R,b,t⟩
    exact ⟨r.property,i.val,i.property,code_local k em s w,A.val,A.property,R.val,R.property,
      (book_domain s.trans _ _).mp b,(truth_domain s.trans _ _ _ _).mp t⟩

theorem read_iff (i r x : {x // M.mem x h}) (w : Recode.Index M.mem g i.val) :
    RawRead M.mem h g r.val x.val ↔ readAt (onDomain M h).mem i r x := by
  let a : {z // M.mem z h} := ⟨g,(index_local k em s w).1⟩
  rw [rawRead_in em s.trans a r x]
  constructor
  · rintro ⟨j,p,l⟩
    have eq : i = j := Subtype.ext (index_unique k em w ((index_inside k em s a j).mp p))
    exact eq.symm ▸ l
  · exact fun t => ⟨i, (index_inside k em s a i).mpr w,t⟩

theorem run_pair (i r x : {x // M.mem x h}) (w : Code M.mem g i.val) :
    (∃ u, Graph.ordered M.mem u x.val r.val ∧ Run M.mem h g u) ↔
      answer (onDomain M h).mem i x r := by
  constructor
  · rintro ⟨u,ou,q⟩
    exact ⟨⟨u,q.1⟩,(ordered_domain s.trans _ _ _).mpr ou,(run_iff k em s i _ w).mp q⟩
  · rintro ⟨u,ou,q⟩
    exact ⟨u.val,(ordered_domain s.trans u x r).mp ou,(run_iff k em s i u w).mpr q⟩

theorem run_double (i r x y : {x // M.mem x h}) (w : Code M.mem g i.val) :
    (∃ u v, Graph.ordered M.mem u x.val r.val ∧ Graph.ordered M.mem v y.val u ∧
      Run M.mem h g v) ↔ reply (onDomain M h).mem i y x r := by
  constructor
  · rintro ⟨u,v,ou,ov,q⟩
    exact ⟨⟨u,right_part s.trans q.1 ov⟩,⟨v,q.1⟩,(ordered_domain s.trans _ _ _).mpr ou,
      (ordered_domain s.trans _ _ _).mpr ov,(run_iff k em s i _ w).mp q⟩
  · rintro ⟨u,v,ou,ov,q⟩
    exact ⟨u.val,v.val,(ordered_domain s.trans _ _ _).mp ou,(ordered_domain s.trans _ _ _).mp ov,
      (run_iff k em s i v w).mpr q⟩

end SetLogic.Seven.Recode

/-! Express the finite collection of operations in the original formula language. Both
address lookup and evaluation require tables of witnessing rows. -/
namespace SetLogic.Seven.Original
open Graph Recode Formula
variable {D : Type} {M : Model D} {n : Nat}

def dAccess : Defines .unbounded (n := 3)
    (fun _ M ρ => readAt M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold readAt
  repeat' first | (apply Defines.weaken; first | apply dBook | apply dLookup) | formula_step

def dHolds : Defines .unbounded (n := 2)
    (fun _ M ρ => proved M.mem (ρ 0) (ρ 1)) := by
  unfold proved
  repeat' first | (apply Defines.weaken; first | apply dBook | apply dTruth) | formula_step

def atAccess {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y) (c : Formula.Index z) :
    Defines .unbounded (n := n) (fun D M ρ => readAt M.mem (x D M ρ) (y D M ρ) (z D M ρ)) :=
  at3 (P := fun _ M => readAt M.mem) dAccess a b c

def atHolds {x y : Val n} (a : Formula.Index x) (b : Formula.Index y) :
    Defines .unbounded (n := n) (fun D M ρ => proved M.mem (x D M ρ) (y D M ρ)) :=
  at2 (P := fun _ M => proved M.mem) dHolds a b

def dAnswer : Defines .unbounded (n := 3)
    (fun _ M ρ => answer M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold answer
  repeat' first | apply op | apply atHolds | formula_step

def dReply : Defines .unbounded (n := 4)
    (fun _ M ρ => reply M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold reply
  repeat' first | apply op | apply atHolds | formula_step

def atAnswer {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y) (c : Formula.Index z) :
    Defines .unbounded (n := n) (fun D M ρ => answer M.mem (x D M ρ) (y D M ρ) (z D M ρ)) :=
  at3 (P := fun _ M => answer M.mem) dAnswer a b c

def atReply {x y z t : Val n} (a : Formula.Index x) (b : Formula.Index y)
    (c : Formula.Index z) (d : Formula.Index t) :
    Defines .unbounded (n := n)
      (fun D M ρ => reply M.mem (x D M ρ) (y D M ρ) (z D M ρ) (t D M ρ)) :=
  at4 (P := fun _ M => reply M.mem) dReply a b c d

def dOp (k : Nat) : Defines .unbounded (n := 3)
    (fun _ M ρ => shape M.mem k (ρ 0) (ρ 1) (ρ 2)) := by
  unfold shape
  repeat' first | apply op | (apply Defines.weaken; apply dGlyphVar) | formula_step

def atOp (k : Nat) {x y z : Val n} (a : Formula.Index x) (b : Formula.Index y)
    (c : Formula.Index z) :
    Defines .unbounded (n := n) (fun D M ρ => shape M.mem k (x D M ρ) (y D M ρ) (z D M ρ)) :=
  at3 (P := fun _ M => shape M.mem k) (dOp k) a b c

end SetLogic.Seven.Original

/-! Spell out the local semantics and the elementary rules for the empty set, exact
pairs, union, Infinity and address lookup. The formulas give the range of each
quantifier. -/
namespace SetLogic.Seven.Original
open Graph Recode Formula
variable {D : Type} {M : Model D} {n : Nat}

def basics (m : D → D → Prop) : Prop :=
  (∃ z, Graph.empty m z) ∧
  (∀ x y, ∃ z, Graph.exactPair m z x y) ∧
  (∀ b, ∃ u, ∀ x, m x u ↔ ∃ z, m z b ∧ m x z) ∧
  (∃ a, (∃ x, m x a) ∧ ∀ x, m x a → ∃ y, m y a ∧ m x y)

def look (m : D → D → Prop) : Prop :=
  (∀ z d x b a, Graph.empty m z → Graph.ordered m d b a →
    (readAt m z d x ↔ Graph.same m x b)) ∧
  (∀ k i d x b a, Graph.single m k i → Graph.ordered m d b a →
    (readAt m k d x ↔ readAt m i a x))

def uniform (m : D → D → Prop) : Prop :=
  (∀ X e f a, (∀ x, m x X → (answer m e x a ↔ ¬ answer m f x a)) →
    ∃ Z, Graph.sub m Z X ∧ ∀ x, m x X → (m x Z ↔ answer m e x a)) ∧
  (∀ X e a, (∀ x, m x X → ∃ y, reply m e y x a) →
    ∃ B, ∀ x, m x X → ∃ y, m y B ∧ reply m e y x a)

def law (m : D → D → Prop) (n : Nat) : Prop :=
  ∀ e i j d, shape m n e i j → (proved m e d ↔ effect m i j d n)

def clauses (m : D → D → Prop) : Prop :=
  basics m ∧ look m ∧ law m 0 ∧ law m 1 ∧ law m 2 ∧ law m 3 ∧ law m 4 ∧ law m 5 ∧ uniform m

def dBasic : Defines .unbounded (n := 0) (fun _ M _ => basics M.mem) := by
  unfold basics Graph.exactPair Graph.allIn Graph.same Graph.sub
  repeat' first | apply nil | formula_step

def dLook : Defines .unbounded (n := 0) (fun _ M _ => look M.mem) := by
  unfold look Graph.same Graph.sub
  repeat' first | apply nil | apply op | apply atAccess |
    (apply Defines.weaken; apply dSingle) | formula_step

def dUniform : Defines .unbounded (n := 0) (fun _ M _ => uniform M.mem) := by
  unfold uniform Graph.sub
  repeat' first | apply atAnswer | apply atReply | formula_step

def dLaw : (k : Nat) → k < 6 → Defines .unbounded (n := 0) (fun _ M _ => law M.mem k)
  | 0, _ => by
    unfold law
    simp only [effect]
    repeat' first | apply atOp | apply atAccess | apply atHolds | apply atAnswer | formula_step
  | 1, _ => by
    unfold law
    simp only [effect]
    repeat' first | apply atOp | apply atAccess | apply atHolds | apply atAnswer | formula_step
  | 2, _ => by
    unfold law
    simp only [effect]
    repeat' first | apply atOp | apply atAccess | apply atHolds | apply atAnswer | formula_step
  | 3, _ => by
    unfold law
    simp only [effect]
    repeat' first | apply atOp | apply atAccess | apply atHolds | apply atAnswer | formula_step
  | 4, _ => by
    unfold law
    simp only [effect]
    repeat' first | apply atOp | apply atAccess | apply atHolds | apply atAnswer | formula_step
  | 5, _ => by
    unfold law
    simp only [effect]
    repeat' first | apply atOp | apply atAccess | apply atHolds | apply atAnswer | formula_step
  | k+6, lt => by omega

end SetLogic.Seven.Original

/-! State equations for the six operations. The row checker excludes every other tag
from verified truth rows. -/
namespace SetLogic.Seven.Original
open Graph Recode Formula
variable {D : Type} {M : Model D} {n : Nat}

theorem glyph_number {k : Nat} {x : D} (em : Extensional M)
    (a : glyph M.mem n x) (b : glyph M.mem k x) : n = k := by
  induction n generalizing x k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨y,hy,_⟩ := b
      exact (a y hy.1).elim
  | succ n ih =>
    obtain ⟨u,s,f⟩ := a
    cases k with
    | zero => exact (b u s.1).elim
    | succ k =>
      obtain ⟨z,t,g⟩ := b
      obtain rfl := rep em (s.2 z t.1)
      exact congrArg Nat.succ (ih f g)

theorem unknown {e i j d : D} (em : Extensional M)
    (a : shape M.mem (n+6) e i j) : proved M.mem e d ↔ effect M.mem i j d (n+6) := by
  refine ⟨?_,False.elim⟩
  rintro ⟨A,R,b,r,hr,u⟩
  obtain ⟨k,e',_,_,_,s,tag,ready₀⟩ := read_instruction (b r hr) u
  obtain rfl := rep em (truth_parts s u).1
  obtain ⟨t,_,f,g,_⟩ := a
  obtain ⟨_,_,_,_,l,v,_⟩ := tag
  obtain rfl := (unpair em g v).1
  obtain rfl := glyph_number em f (glyph_of_tag _ l)
  exact False.elim ready₀

theorem gives (em : Extensional M) (s : clauses M.mem) : LocalRules M := by
  obtain ⟨⟨a,b,c,d⟩,⟨l,r⟩,f₀,f₁,f₂,f₃,f₄,f₅,h,t⟩ := s
  refine ⟨fun _ _ _ e => rep em e ▸ id,a,b,c,d,l _ _ _ _ _,r _ _ _ _ _ _,?_,h,t⟩
  intro k e i j x p
  match k with
  | 0 => exact f₀ e i j x p
  | 1 => exact f₁ e i j x p
  | 2 => exact f₂ e i j x p
  | 3 => exact f₃ e i j x p
  | 4 => exact f₄ e i j x p
  | 5 => exact f₅ e i j x p
  | _ + 6 => exact unknown em p

theorem extract (s : LocalRules M) : clauses M.mem :=
  ⟨⟨s.zero,s.pair,s.union,s.inf⟩,⟨fun _ _ _ _ _ => s.read_zero,fun _ _ _ _ _ _ => s.read_next⟩,
    fun _ _ _ _ => s.eval,
    fun _ _ _ _ => s.eval,
    fun _ _ _ _ => s.eval,
    fun _ _ _ _ => s.eval,
    fun _ _ _ _ => s.eval,
    fun _ _ _ _ => s.eval,
    s.separate,s.collect⟩

end SetLogic.Seven.Original

/-! The explicit conjunction of local rules suffices to pass between the single-branch
U presentation and the seven-axiom C presentation for any table containing the leaves
of its proof. The conjunction with additional conditions on limit ordinals and pairs
has separate syntax. -/
namespace SetLogic.Seven.Original
open Graph Recode Formula
variable {D : Type} {M : Model D} {n : Nat}

def contract : Defines .unbounded (n := 0) (fun _ M _ => clauses M.mem) :=
  dBasic.conj (dLook.conj
    ((dLaw 0 (by decide)).conj 
    ((dLaw 1 (by decide)).conj 
    ((dLaw 2 (by decide)).conj 
    ((dLaw 3 (by decide)).conj 
    ((dLaw 4 (by decide)).conj 
    ((dLaw 5 (by decide)).conj dUniform)))))))

def B : F 0 := contract.form

theorem specification (em : Extensional M) : TrueIn M B ↔ LocalRules M :=
  (contract.spec M em Fin.elim0).trans ⟨gives em,extract⟩

end SetLogic.Seven.Original

/-! Add, in order, a least nonzero limit ordinal, an exact ordered-pair graph,
injectivity, prepending to a sequence and unique decomposition of each ordered pair.
The parameter for the preceding sequence can be any set. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open Seven

def Exact (M : Model D) :=
  ∀ x y, ∃ p, Graph.ordered M.mem p x y ∧ ∀ q, Graph.ordered M.mem q x y → p = q

def Injective (M : Model D) :=
  ∀ p x y u v, Graph.ordered M.mem p x y → Graph.ordered M.mem p u v → x = u ∧ y = v

def Attach (M : Model D) :=
  ∀ x a, ∃ p, Graph.ordered M.mem p x a ∧ ∀ u b, Graph.ordered M.mem p u b → x = u ∧ a = b

def Split (M : Model D) :=
  ∀ p, (∃ x a, Graph.ordered M.mem p x a) →
    ∃ x a, Graph.ordered M.mem p x a ∧ ∀ u b, Graph.ordered M.mem p u b → x = u ∧ a = b

def Additions (M : Model D) :=
  (∃ w, Omega M w) ∧ Exact M ∧ Injective M ∧ Attach M ∧ Split M

def dAdditions : Defines .unbounded (n := 0) (fun _ M _ => Additions M) := by
  unfold Additions Exact Injective Attach Split
  apply Defines.conj
  · apply Defines.ex
    exact (dOmega .bounded).weaken
  repeat' first | apply op | formula_step

theorem pairing (s : LocalRules M) (e : Extensional M) :
    Exact M ∧ Injective M ∧ Attach M ∧ Split M := by
  have mk : ∀ x y, ∃ p, Graph.ordered M.mem p x y := by
    intro x y
    obtain ⟨u,h,_,i⟩ := s.pair x x
    obtain ⟨v,g⟩ := s.pair x y
    obtain ⟨p,f⟩ := s.pair u v
    exact ⟨p,u,f.1,v,f.2.1,⟨h,fun w t => (i w t).elim id id⟩,g,f⟩
  refine ⟨?_, fun _ _ _ _ _ f g => unpair e f g,?_,?_⟩
  · intro x y
    obtain ⟨p,h⟩ := mk x y
    exact ⟨p,h,fun _ f => pair_unique e h f⟩
  · intro x a
    obtain ⟨p,h⟩ := mk x a
    exact ⟨p,h,fun _ _ f => unpair e h f⟩
  · rintro p ⟨x,a,h⟩
    exact ⟨x,a,h,fun _ _ f => unpair e h f⟩

theorem exact_additions (s : LocalRules M) (e : Extensional M) :
    Additions M ↔ ∃ w, Omega M w :=
  ⟨And.left,fun t => ⟨t,pairing s e⟩⟩

end SetLogic.Origin

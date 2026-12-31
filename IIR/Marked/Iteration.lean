module

public import IIR.Marked.Admissibility

@[expose] public section

set_option autoImplicit false

/-!
# Reflecting answers for a whole generated level

The input of the reflected question is an arbitrary generator. Its reply
contains its level, a local certificate, and a collection of individual
answers for all elements at that level. A generator containing the parameter
is retained with the question.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat}
variable {w h a x y z W : D} {A : F 3}

def Request (A : F 3) (M : Model D) (w z x W : D) :=
  ∃ b, M.mem b W ∧ ∃ R, M.mem R W ∧ Trace M w R x b ∧
  ∃ S, M.mem S W ∧ Settled A M w z b S

def dRequest (f : Matrix A) : Defines .bounded (n := 5)
    (fun _ M ρ => Request A M (ρ 2) (ρ 3) (ρ 1) (ρ 0)) := by
  unfold Request Settled
  repeat' first | apply onTrace | apply onAnswer f | formula_step

def dInterior : Defines .bounded (n := 1)
    (fun _ M ρ => Interior M (ρ 0) Seven.table) :=
  ⟨inside 0 Seven.table,matrix_inside ..,fun _ _ _ => sat_inside ..⟩

theorem admissibleUp (K : KPRules M) (e : Extensional M)
    (t : Transitive M h) {s : {x // M.mem x h}} (p : admissible (onDomain M h) s) :
    admissible M s.val := by
  have g : Interior M s.val Seven.table :=
    (absolute dInterior e t (cons s Fin.elim0)).mp (p.interior _)
  exact ⟨g.trans,Seven.all_KP K e g⟩

def Opened (A : F 3) (M : Model D) (a z : D) :=
  ∀ x, M.mem x a → ∃ y, M.mem y a ∧ Evaluate A M y x z

theorem opened_iff (f : Matrix A) (e : Extensional M)
    (t : Transitive M a) (m : M.mem z a) :
    Move.ForAll A (onDomain M a) (one ⟨z,m⟩) ↔ Opened A M a z := by
  constructor
  · intro g x u
    obtain ⟨y,b⟩ := g ⟨x,u⟩
    exact ⟨y.val,y.property,(eval_iff f e t _ ⟨x,u⟩ ⟨z,m⟩).mp b⟩
  · intro g x
    obtain ⟨y,q,r⟩ := g x.val x.property
    exact ⟨⟨y,q⟩,(eval_iff f e t ⟨y,q⟩ x ⟨z,m⟩).mpr r⟩

namespace Context
variable (v : Context M w h a)
include v

theorem ask (f : Matrix A) (m : M.mem z a)
    (t : Opened A M a z) (l : M.mem x h) :
    ∃ W, M.mem W h ∧ Request A M w z x W := by
  obtain ⟨b,p,R,j,g⟩ := internalTrace v.ext v.adm v.wall l
  have u := (v.contains ⟨x,l,R,g⟩).2.1
  obtain ⟨S,s,q⟩ := v.collect f m u (fun y yb => t y (v.trans u yb))
  obtain ⟨U,n,d,e,c⟩ := pack v.adm p j s
  exact ⟨U,n,b,d,R,e,g,S,c,q⟩

theorem respond
    (t : ∀ x, M.mem x h → ∃ W, M.mem W h ∧ Request A M w z x W) : Opened A M a z := by
  intro u f
  obtain ⟨b,⟨x,p,s⟩,l⟩ := v.one f
  obtain ⟨W,g,b',_,R,_,r,S,m,q⟩ := t x p
  have z' : b' = b := deterministic v.kp v.ext w x b' b ⟨R,r⟩ s
  subst b'
  obtain ⟨d,j,i⟩ := v.decode (v.adm.1 g m) q
  obtain ⟨y,o,a⟩ := i u l
  exact ⟨y,v.trans j o,a⟩

theorem reflectOne (mah : mahlo M h) (f : Matrix A) (m : M.mem z a)
    (t : Opened A M a z) :
    ∃ b, M.mem b a ∧ Marked M b ∧ M.mem z b ∧ Opened A M b z := by
  obtain ⟨s,⟨r,hr,sr⟩,q⟩ := v.one m
  let r' : {x // M.mem x h} := ⟨r,hr⟩
  let z' : {x // M.mem x h} := ⟨z,v.subset _ m⟩
  let w' : {x // M.mem x h} := ⟨w,v.wall⟩
  let ρ := cons w' (cons z' (cons r' Fin.elim0))
  let B := dRequest f
  have E := ext_domain v.ext v.adm.1
  have ready : Move.ForAll B.form (onDomain M h) ρ := by
    intro x
    obtain ⟨U,p,j⟩ := v.ask f m t x.property
    let U' : {x // M.mem x h} := ⟨U,p⟩
    exact ⟨U',(B.spec _ E _).mpr
      ((absolute B v.ext v.adm.1 (cons U' (cons x ρ))).mpr j)⟩
  obtain ⟨d,i,l,g⟩ := ((models E).mp mah.2).2 B.form B.valid ρ ready
  have ad := admissibleUp v.kp v.ext v.adm.1 i
  obtain ⟨b,u,mk⟩ := image v.kp v.ext v.omega ad
  have rIn : M.mem r d.val := l 2
  refine ⟨b,(v.contains ⟨d.val,d.property,u.stage⟩).2.1,mk,
    (u.stage.below v.kp v.ext sr rIn).1 _ q,u.respond ?_⟩
  intro x p
  let x' : {x // M.mem x h} := ⟨x,v.adm.1 d.property p⟩
  let x'' : {x // (onDomain M h).mem x d} := ⟨x',p⟩
  obtain ⟨U,wit⟩ := g x''
  refine ⟨U.val.val,U.property,?_⟩
  have g' := B.valid
  change Matrix B.form at g'
  have st := (sat_domain (onDomain M h) d (cons U (cons x'' (Slice.down l))) B.form).mp wit
  have hi := (g'.absolute i.1 (fun j => (cons U (cons x'' (Slice.down l)) j).property)).mp st
  have l1 := (B.spec _ E _).mp hi
  exact (absolute B v.ext v.adm.1 (cons U.val (cons x' ρ))).mp l1

end Context
end Stratification.Hierarchy

/-!
# Arbitrary finite parameter lists

First keep the single code of the old matrix and its parameter list, then
recover every entry inside the reflected marked domain. The parameter tuple
is not assumed to belong to that domain in advance.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {w h a : D}

def Full (M : Model D) := ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Move.ForAll A M ρ →
  ∃ d, Marked M d ∧ ∃ m : Members M d ρ, Move.ForAll A (onDomain M d) (Slice.down m)

def Unary (M : Model D) :=
  ∀ z, Move.ForAll Triple.universal.delta M (one z) →
    ∃ d, Marked M d ∧ ∃ m : M.mem z d,
      Move.ForAll Triple.universal.delta (onDomain M d) (one ⟨z,m⟩)

theorem Unary.all (k : KPRules M) (e : Extensional M) (r : Unary M) : Full M := by
  intro n A f ρ t
  obtain ⟨p,u⟩ := Move.make k f ρ
  obtain ⟨d,g,i,v⟩ := r p ((u.eq k e).mpr t)
  have a := g.admissibleProof k e
  obtain ⟨m,b⟩ := u.lower e a.1 i
  exact ⟨d,g,m,(b.eq ((kp_rules _).mp a.2) (ext_domain e a.1)).mp v⟩

theorem Full.ordinary (k : KPRules M) (e : Extensional M) (t : Full M) :
    Models M KPM := by
  apply (models e).mpr
  refine ⟨(kp_rules M).mpr k,?_⟩
  intro n A f ρ r
  obtain ⟨d,b,g⟩ := t A f ρ r
  exact ⟨d,b.admissibleProof k e,g⟩

theorem promote {A : F 3} (f : Matrix A) (e : Extensional M) (t : Transitive M h)
    (d z : {x // M.mem x h}) (u : Opened A M d.val z.val) :
    Opened A (onDomain M h) d z := by
  intro x b
  obtain ⟨y,m,p⟩ := u x.val b
  exact ⟨⟨y,t d.property m⟩,m,(eval_iff f e t ⟨y,t d.property m⟩ x z).mpr p⟩

theorem Context.unary (v : Context M w h a) (s : mahlo M h) :
    Unary (onDomain M a) := by
  intro z u
  have f := Triple.universal.bounded
  obtain ⟨b,r,p,j,t⟩ := v.reflectOne s f z.property
    ((opened_iff f v.ext v.trans z.property).mp u)
  let d : {x // M.mem x a} := ⟨b,r⟩
  have g := (marked_iff v.ext v.trans d).mpr p
  exact ⟨d,g,j,(opened_iff f (ext_domain v.ext v.trans) g.1.trans j).mpr
    (promote f v.ext v.trans d z t)⟩

theorem Context.full (v : Context M w h a) (s : mahlo M h) :
    Full (onDomain M a) :=
  (v.unary s).all ((kp_rules _).mp v.admissibleOut.2) (ext_domain v.ext v.trans)

theorem Context.mahloOut (v : Context M w h a) (s : mahlo M h) :
    mahlo M a :=
  ⟨v.trans,Full.ordinary ((kp_rules _).mp v.admissibleOut.2) (ext_domain v.ext v.trans) (v.full s)⟩

theorem mahloImage (k : KPRules M) (e : Extensional M)
    (o : Origin.Omega M w) (s : mahlo M h) :
    ∃ a, Stage M w h a ∧ Marked M a ∧ Full (onDomain M a) ∧ mahlo M a := by
  have p : admissible M h := ⟨s.1,fun _ b => s.2 (.base b)⟩
  obtain ⟨a,v,g⟩ := image k e o p
  exact ⟨a,v.stage,g,v.full s,v.mahloOut s⟩

end Stratification.Hierarchy

/-!
# The marked language and its finite upper chain

Relativization retains a binder already bounded by a variable. Foundation
allows every formula, separation and collection allow either sign of Ad,
and the basic Mahlo matrices are pure. No global limit axiom is included.
-/
namespace Stratification.MarkedTheory
open SetLogic
variable {n : Nat} {D : Type} {M : Model D} {d : D}

inductive Bounded : {n : Nat} → F n → Prop where
  | mem {n : Nat} {x y : Fin n} : Bounded (.mem x y)
  | nmem {n : Nat} {x y : Fin n} : Bounded (.nmem x y)
  | ad {n : Nat} {x : Fin n} : Bounded (.ad x)
  | nad {n : Nat} {x : Fin n} : Bounded (.nad x)
  | both {n : Nat} {A B : F n} : Bounded A → Bounded B → Bounded (.and A B)
  | either {n : Nat} {A B : F n} : Bounded A → Bounded B → Bounded (.or A B)
  | every {n : Nat} {x : Fin n} {A : F (n+1)} : Bounded A → Bounded (ball x A)
  | some {n : Nat} {x : Fin n} {A : F (n+1)} : Bounded A → Bounded (bex x A)

def guardedAll : F (n+1) → Bool
  | .or (.nmem i j) _ => decide (i = 0 ∧ j ≠ 0)
  | _ => false

def guardedEx : F (n+1) → Bool
  | .and (.mem i j) _ => decide (i = 0 ∧ j ≠ 0)
  | _ => false

def rel {n : Nat} (u : Fin n) : F n → F n
  | .mem i j => .mem i j
  | .nmem i j => .nmem i j
  | .ad i => .ad i
  | .nad i => .nad i
  | .and A B => .and (rel u A) (rel u B)
  | .or A B => .or (rel u A) (rel u B)
  | .all A => if guardedAll A then .all (rel u.succ A) else ball u (rel u.succ A)
  | .ex A => if guardedEx A then .ex (rel u.succ A) else bex u (rel u.succ A)

theorem relAll (u v : Fin n) (A : F (n+1)) :
    rel u (ball v A) = ball v (rel u.succ A) := by
  simp [ball,rel,guardedAll, Fin.succ_ne_zero]

theorem relEx (u v : Fin n) (A : F (n+1)) :
    rel u (bex v A) = bex v (rel u.succ A) := by
  simp [bex,rel,guardedEx, Fin.succ_ne_zero]

def WithinOrSelf (M : Model D) (d : D) (ρ : Fin n → D) :=
  ∀ i, M.mem (ρ i) d ∨ ρ i = d

theorem WithinOrSelf.cons {ρ : Fin n → D} (a : WithinOrSelf M d ρ) {x}
    (b : M.mem x d) : WithinOrSelf M d (cons x ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact .inl b
  | succ i => exact a i

theorem guardOutside (t : Transitive M d) {ρ : Fin n → D}
    (r : WithinOrSelf M d ρ) {x} (h : ¬ M.mem x d) {i : Fin (n+1)} (p : i ≠ 0) :
    ¬ M.mem x (cons x ρ i) := by
  cases i using Fin.cases with
  | zero => exact (p rfl).elim
  | succ i =>
    intro q
    rcases r i with a|a
    · exact h (t a q)
    · exact h (a ▸ (show M.mem x (ρ i) from q))

theorem allOutside (t : Transitive M d) {ρ : Fin n → D}
    (r : WithinOrSelf M d ρ) {x} (h : ¬ M.mem x d) (u : Fin n) (A : F (n+1))
    (b : guardedAll A = true) : Sat M (cons x ρ) (rel u.succ A) := by
  unfold guardedAll at b
  split at b
  · obtain ⟨rfl,p⟩ := of_decide_eq_true b
    exact .inl (guardOutside t r h p)
  · contradiction

theorem exOutside (t : Transitive M d) {ρ : Fin n → D}
    (r : WithinOrSelf M d ρ) {x} (h : ¬ M.mem x d) (u : Fin n) (A : F (n+1))
    (b : guardedEx A = true) : ¬ Sat M (cons x ρ) (rel u.succ A) := by
  unfold guardedEx at b
  split at b
  · obtain ⟨rfl,p⟩ := of_decide_eq_true b
    exact fun g => guardOutside t r h p g.1
  · contradiction

theorem relative {ρ : Fin n → D} (u : Fin n) (A : F n)
    (t : Transitive M d) (e : ρ u = d) (r : WithinOrSelf M d ρ) :
    Sat M ρ (rel u A) ↔ Scoped M d ρ A := by
  induction A generalizing d with
  | mem | nmem | ad | nad => rfl
  | and _ _ p q => exact and_congr (p u t e r) (q u t e r)
  | or _ _ p q => exact or_congr (p u t e r) (q u t e r)
  | all A ih =>
    rw [rel,Scoped]
    split
    · rename_i b
      constructor
      · exact fun g x m => (ih u.succ t e (r.cons m)).mp (g x)
      · intro g x
        by_cases m : M.mem x d
        · exact (ih u.succ t e (r.cons m)).mpr (g x m)
        · exact allOutside t r m u A b
    · rw [sat_ball,e]
      exact forall_congr' fun _ => forall_congr' fun m => ih u.succ t e (r.cons m)
  | ex A ih =>
    rw [rel,Scoped]
    split
    · rename_i b
      constructor
      · rintro ⟨x,g⟩
        have m : M.mem x d := Classical.byContradiction fun v => exOutside t r v u A b g
        exact ⟨x,m,(ih u.succ t e (r.cons m)).mp g⟩
      · rintro ⟨x,m,g⟩
        exact ⟨x,(ih u.succ t e (r.cons m)).mpr g⟩
    · rw [sat_bex,e]
      exact exists_congr fun _ => and_congr_right fun m => ih u.succ t e (r.cons m)

theorem relClosed (t : Transitive M d) (C : F 0) :
    Sat M (one d) (rel 0 (wk C)) ↔ TrueIn (onDomain M d) C := by
  have m : WithinOrSelf M d (one d) :=
    fun i => Fin.cases (.inr rfl) (fun j => Fin.elim0 j) i
  rw [relative 0 _ t rfl m,one,scoped_wk]
  exact (true_domain ..).symm

def ext : F 0 := .all (.all (.all (imp (eqv 2 1)
  (.and (imp (.mem 2 0) (.mem 1 0)) (imp (.ad 2) (.ad 1))))))

def ad₁ : F 0 := .all (imp (.ad 0) (.and (tran 0) (bex 0 (infinite 0))))
def ad₂ : F 0 := .all (.all (imp (.and (.ad 1) (.ad 0))
    (.or (.mem 1 0) (.or (eqv 1 0) (.mem 0 1)))))
def ad₃ (C : F 0) : F 0 := .all (imp (.ad 0) (rel 0 (wk C)))
def omega : F 0 := .ex (PR.Arith.NatSet 0)

inductive Closure : F 0 → Prop where
  | pair : Closure SetLogic.pair
  | union : Closure unionAx
  | sep {n : Nat} (A : F (n+1)) : Bounded A → Closure (close (separate A))
  | col {n : Nat} (A : F (n+2)) : Bounded A → Closure (close (collect A))

def reflect (A : F (n+2)) : F n :=
  imp (.all (.ex A)) (.ex (.and (.ad 0) (parameters (n := n) Fin.succ 0
    (ball 0 (bex 1 (ren (up (up Fin.succ)) A))))))

inductive Instances : F 1 → Prop where
  | basis : Instances (.ad 0)
  | step {k : Nat} {P : F 1} (A : F (k+2)) : Matrix A → Instances P →
      Instances (.and (rel 0 (wk (close (reflect A)))) P)

def chain {n : Nat} : Nat → Fin n → F n
  | 0, i => .ad i
  | k+1, i => .ex (.and (.mem i.succ 0) (.and (.ad 0) (chain k 0)))

inductive Base : AxSet where
  | ext : Base MarkedTheory.ext
  | ind {n : Nat} (A : F (n+1)) : Base (close (found A))
  | global {C : F 0} : Closure C → Base C
  | first : Base ad₁
  | line : Base ad₂
  | local {C : F 0} : Closure C → Base (ad₃ C)
  | natural : Base omega
  | plus {P : F 1} (k : Nat) : Instances P → Base (.ex (.and P (chain k 0)))

end Stratification.MarkedTheory

/-!
# Eliminating the marked predicate

The expansion changes no element or membership relation. Its interpretation
of each formula is pure, and each bounded formula remains bounded. Negative
uses of the predicate use the dual of the very same bounded definition.
-/
namespace Stratification.MarkedTheory
open SetLogic Formula Hierarchy IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D}

def expand (M : Model D) : Model D := { M with ad := Marked M }

def atom (i : Fin n) : F n := (onMarked (Formula.Index.var i)).form

theorem matrix (i : Fin n) : Matrix (atom i) :=
  (onMarked (Formula.Index.var i)).valid

def translate : {n : Nat} → F n → F n
  | _, .mem i j => .mem i j
  | _, .nmem i j => .nmem i j
  | _, .ad i => atom i
  | _, .nad i => neg (atom i)
  | _, .and A B => .and (translate A) (translate B)
  | _, .or A B => .or (translate A) (translate B)
  | _, .all A => .all (translate A)
  | _, .ex A => .ex (translate A)

theorem clean (A : F n) : Pure (translate A) := by
  induction A with
  | mem => exact .pos
  | nmem => exact .negative
  | ad i => exact (matrix i).pure
  | nad i => exact (matrix i).pure.dual
  | and _ _ a b => exact .both a b
  | or _ _ a b => exact .join a b
  | all _ a => exact .each a
  | ex _ a => exact .some a

theorem Bounded.translated {A : F n} (p : Bounded A) : Matrix (translate A) := by
  induction p with
  | mem => exact .pos
  | nmem => exact .negated
  | ad => exact matrix _
  | nad => exact (matrix _).dual
  | both _ _ a b => exact .both a b
  | either _ _ a b => exact .either a b
  | every _ p => exact .every p
  | some _ p => exact .some p

theorem noChange {A : F n} (p : Pure A) : translate A = A := by
  induction p <;> simp only [translate, *]

theorem read (e : Extensional M) (ρ : Fin n → D) (A : F n) :
    Sat (expand M) ρ A ↔ Sat M ρ (translate A) := by
  induction A with
  | mem | nmem => rfl
  | ad i => exact ((onMarked (Formula.Index.var i)).spec M e ρ).symm
  | nad i =>
    rw [translate,sat_neg]
    exact not_congr ((onMarked (Formula.Index.var i)).spec M e ρ).symm
  | and _ _ a b => exact and_congr (a ρ) (b ρ)
  | or _ _ a b => exact or_congr (a ρ) (b ρ)
  | all _ p => exact forall_congr' fun x => p (cons x ρ)
  | ex _ p => exact exists_congr fun x => p (cons x ρ)

theorem pureSat (e : Extensional M) (ρ : Fin n → D) {A : F n} (p : Pure A) :
    Sat (expand M) ρ A ↔ Sat M ρ A := by
  rw [read e,noChange p]

theorem domain (e : Extensional M) (t : Transitive M d) :
    onDomain (expand M) d = expand (onDomain M d) := by
  have g : (onDomain (expand M) d).ad = (expand (onDomain M d)).ad :=
    funext fun x => propext (marked_iff e t x).symm
  exact congrArg (Model.mk (onDomain M d).mem) g

theorem under (e : Extensional M) (t : Transitive M d) {C : F 0} :
    Sat (expand M) (one d) (rel 0 (wk C)) ↔ TrueIn (expand (onDomain M d)) C := by
  rw [relClosed (M := expand M) (d := d) t,domain e t]
  exact Iff.rfl

theorem closure (k : KPRules M) (e : Extensional M) {C : F 0} (p : Closure C) :
    TrueIn (expand M) C := by
  cases p with
  | pair => exact (true_pair ..).mpr k.pair
  | union => exact (true_union ..).mpr k.union
  | sep A h =>
    apply (true_sep ..).mpr
    intro ρ
    simp only [read e]
    exact k.sep _ h.translated ρ
  | col A h =>
    apply (true_col ..).mpr
    intro ρ
    simp only [read e]
    exact k.col _ h.translated ρ

theorem foundation (k : KPRules M) (e : Extensional M) (A : F (n+1)) :
    TrueIn (expand M) (close (found A)) := by
  apply (true_ind ..).mpr
  intro ρ
  simp only [read e]
  exact k.induction _ (clean A) ρ

theorem localClosure (k : KPRules M) (e : Extensional M) {C : F 0} (p : Closure C) :
    TrueIn (expand M) (ad₃ C) := by
  intro d
  rw [sat_imp]
  intro h
  have b := Marked.admissibleProof k e (show Marked M d from h)
  exact (under e b.1).mpr (closure ((kp_rules _).mp b.2) (ext_domain e b.1) p)

theorem first (k : KPRules M) (e : Extensional M) :
    TrueIn (expand M) ad₁ := by
  intro d
  rw [sat_imp,Sat,Sat,sat_tran,sat_bex]
  intro a
  have b := Marked.admissibleProof k e (show Marked M d from a)
  obtain ⟨z,r,f⟩ := (b.interior []).2.1
  exact ⟨b.1,z,r,(sat_infinite ..).mpr f⟩

theorem line (k : KPRules M) (e : Extensional M) :
    TrueIn (expand M) ad₂ := by
  intro x y
  rw [sat_imp,Sat,Sat,Sat,Sat,Sat,Sat,sat_eqv]
  rintro ⟨p,q⟩
  rcases Marked.comparable k e (show Marked M x from p) (show Marked M y from q) with h|h|h
  · exact .inl h
  · subst y
    exact .inr (.inl fun _ => Iff.rfl)
  · exact .inr (.inr h)

theorem extensional (e : Extensional M) : TrueIn (expand M) ext := by
  intro x y z
  rw [sat_imp,sat_eqv]
  intro h
  obtain rfl := e x y h
  rw [Sat,sat_imp,sat_imp]
  exact ⟨id,id⟩

theorem natural (k : KPRules M) (e : Extensional M) :
    TrueIn (expand M) omega := by
  obtain ⟨w,o⟩ := Origin.has_natural k e
  exact ⟨w,(pureSat e _ PR.Arith.mNatSet.pure).mpr ((PR.Arith.satNatSet e _ _).mpr o)⟩

end Stratification.MarkedTheory

module

public import IIR.Calibration.FourSentences
public import IIR.Marked.Iteration

@[expose] public section

set_option autoImplicit false

/-!
# External transitive segments

The carrier predicate need not be definable or represented by a set in M.
Consequently induction for arbitrary formulas must not simply be pulled
into this substructure.  The three individual sentences have direct proofs.
-/
namespace MahloDomains.Section
open SetLogic IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {X : D → Prop} {n : Nat} {u : D}

def model (M : Model D) (X : D → Prop) : Model (Subtype X) where
  mem x y := M.mem x.val y.val
  ad x := M.ad x.val

def closed (M : Model D) (X : D → Prop) :=
  ∀ ⦃x y⦄, X x → M.mem y x → X y

def cofinal (M : Model D) (X : D → Prop) :=
  ∀ ⦃x y⦄, X x → X y → ∃ d, X d ∧ M.mem x d ∧ M.mem y d ∧ admissible M d

theorem same {B : F n} (t : closed M X) (m : Matrix B) (ρ : Fin n → Subtype X) :
    Sat (model M X) ρ B ↔ Sat M (Subtype.val ∘ ρ) B := by
  induction m with
  | pos | negated => rfl
  | both _ _ ih jh => rw [Sat,Sat,ih,jh]
  | either _ _ ih jh => rw [Sat,Sat,ih,jh]
  | @every n i A _ ih =>
    rw [sat_ball,sat_ball]
    constructor
    · intro f x r
      have a := (ih (cons ⟨x,t (ρ i).property r⟩ ρ)).mp (f _ r)
      rw [Horn.cons_map] at a
      exact a
    · intro f x r
      rw [ih,Horn.cons_map]
      exact f x.val r
  | @some n i A _ ih =>
    rw [sat_bex,sat_bex]
    constructor
    · rintro ⟨x,h,f⟩
      have a := (ih (cons x ρ)).mp f
      rw [Horn.cons_map] at a
      exact ⟨x.val,h,a⟩
    · rintro ⟨x,h,f⟩
      refine ⟨⟨x,t (ρ i).property h⟩,h,?_⟩
      rw [ih,Horn.cons_map]
      exact f

theorem sameOne {B : F 1} (t : closed M X) (z : Subtype X) (m : Matrix B) :
    Sat (model M X) (one z) B ↔ Sat M (one z.val) B := by
  have e : Subtype.val ∘ one z = one z.val := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [same t m,e]

theorem three (k : Models M KP) (t : closed M X) (c : cofinal M X) :
    Models (model M X) Three.Theory := by
  intro C h
  cases h with
  | extensional =>
    apply (true_ext _).mpr
    intro x y z s m
    apply ((kp_rules _).mp k).ext x.val y.val z.val _ m
    intro a
    exact ⟨fun r => (s ⟨a,t x.property r⟩).mp r,fun r => (s ⟨a,t y.property r⟩).mpr r⟩
  | foundation =>
    apply Three.regularity.mpr
    rintro x ⟨y,m⟩
    have rg : TrueIn M Three.regular := k (.ind (n := 1) (.nmem 0 1) .negative)
    obtain ⟨z,r,g⟩ := Three.regularity.mp rg x.val ⟨y.val,m⟩
    exact ⟨⟨z,t x.property r⟩,r,fun a h => g a.val h⟩
  | joint =>
    apply Three.read.mpr
    intro x y
    obtain ⟨d,i,r,s,a⟩ := c x.property y.property
    refine ⟨⟨d,i⟩,s,r,(sat_inside (model M X) (one ⟨d,i⟩) 0 _).mp ?_⟩
    rw [sameOne t _ (matrix_inside ..),sat_inside]
    exact a.interior _

theorem four {i : Nat} (k : Models M KP) (t : closed M X) (c : cofinal M X)
    (v : X u) (s : Sat M (one u) (many Fstar i)) :
    Models (model M X) (Three.Four i) := by
  intro C h
  cases h with
  | base r => exact three k t c r
  | demand => exact ⟨⟨u,v⟩,(sameOne t _ (Three.matrix ..)).mpr s⟩

end MahloDomains.Section

/-!
# Passing the actual well-foundedness test through a transitive segment

No assumption that the external segment is admissible is made.  A true
well-foundedness test descends to its small transitive member.  Ascent to
the original ambient structure uses the previously established rank lemma
at a recursively Mahlo member.
-/
namespace MahloDomains.Section
open SetLogic PR.Arith IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {X : D → Prop} {n : Nat} {h : D} {C : F 0}

inductive Universal : {n : Nat} → F n → Prop where
  | matrix {n : Nat} {A : F n} : Matrix A → Universal A
  | either {n : Nat} {A B : F n} : Universal A → Universal B → Universal (.or A B)
  | both {n : Nat} {A B : F n} : Universal A → Universal B → Universal (.and A B)
  | each {n : Nat} {A : F (n+1)} : Universal A → Universal (.all A)

theorem Universal.closeAll {A : F n} (t : Universal A) : Universal (close A) := by
  induction n with
  | zero => exact t
  | succ _ ih => exact ih (.each t)

theorem graph (q : PR 2) : Universal (PR.WF q) :=
  .closeAll (.either (.matrix (PR.matrix_good q).dual) (.each (.matrix mTI)))

theorem search (q : PR 2) : Universal (PR.«Π₂» q) :=
  .closeAll (.matrix (.either (PR.matrix_good q).dual (.every (.some mHolds))))

theorem descend {A : F n} (p : Universal A) (t : closed M X)
    (v : X h) (tr : Transitive M h) (ρ : Fin n → Subtype X)
    (m : Members M h (Subtype.val ∘ ρ))
    (s : Sat (model M X) ρ A) : Scoped M h (Subtype.val ∘ ρ) A := by
  induction p with
  | matrix b => exact (b.absolute tr m).mpr ((same t b ρ).mp s)
  | either _ _ ih jh => exact Or.imp (ih ρ m) (jh ρ m) s
  | both _ _ ih jh => exact ⟨ih ρ m s.1,jh ρ m s.2⟩
  | each _ ih =>
    intro x l
    let y : Subtype X := ⟨x,t v l⟩
    have eq := Horn.cons_map Subtype.val y ρ
    have z : Members M h (Subtype.val ∘ cons y ρ) := by
      rw [eq]
      exact m.extend l
    exact eq ▸ ih (cons y ρ) z (s y)

theorem through (a : Universal C) (u : Ascends C) (e : Extensional M) (k : Models M KP)
    (t : closed M X) (v : X h) (r : mahlo M h) (s : TrueIn (model M X) C) :
    TrueIn M C := by
  apply u ((kp_rules _).mp k) e r
  apply (true_domain M h C).mpr
  have move := descend a t v r.1 Fin.elim0 (fun i => Fin.elim0 i) s
  have eq : Subtype.val ∘ (Fin.elim0 : Fin 0 → Subtype X) = (Fin.elim0 : Fin 0 → D) :=
    funext fun i => Fin.elim0 i
  rw [eq] at move
  exact move

theorem wfUp (q : PR 2) : Ascends (PR.WF q) := fun k e m => upward k e m

end MahloDomains.Section

/-!
# Arbitrarily long finite tails in a linear marked class

A marked set is deep when every externally specified finite length
can be accommodated above it.  Depth is not a first-order predicate.
The two minimum selections use definability of a bounded test among
marked sets, without any reference to depth.
-/
namespace MahloDomains.Section
open SetLogic IIR.RecursiveMahlo Stratification.Hierarchy
variable {D : Type} {M : Model D} {n : Nat} {x y z : D}

def high (M : Model D) : Nat → D → Prop
  | 0, x => Marked M x
  | n+1, x => Marked M x ∧ ∃ y, M.mem x y ∧ high M n y

def deep (M : Model D) (x : D) := ∀ n, high M n x

theorem marked (p : high M n x) : Marked M x := by
  cases n with
  | zero => exact p
  | succ n => exact p.1

theorem earlier {i : Nat} (a : Marked M x) (p : high M i y)
    (l : x = y ∨ M.mem x y) : high M i x := by
  cases i with
  | zero => exact a
  | succ i =>
    obtain ⟨_,z,g,v⟩ := p
    exact ⟨a,z,l.elim (fun h => h ▸ g) (fun r => (marked v).1.trans g r),v⟩

variable (k : KPRules M) (e : Extensional M)
include k e

theorem first {A : F (n+1)} (m : Matrix A) (ρ : Fin n → D)
    (g : ∀ i, ∃ x, high M i x ∧ Sat M (cons x ρ) A) :
    ∃ x, deep M x ∧ Sat M (cons x ρ) A := by
  let B := F.and (ren (fun _ : Fin 1 => (0 : Fin (n+1))) dMarked.form) A
  have b : Matrix B := .both ((show Matrix dMarked.form from dMarked.valid).rename _) m
  have read (x : D) :
      Sat M (cons x ρ) B ↔ Marked M x ∧ Sat M (cons x ρ) A := by
    rw [show B = F.and _ _ from rfl,Sat,sat_ren,dMarked.spec M e]
    rfl
  have min : ∃ x, Sat M (cons x ρ) B ∧ ∀ y, M.mem y x → ¬Sat M (cons y ρ) B := by
    apply Classical.byContradiction
    intro h
    have p := k.induction _ b.dual.pure ρ
    obtain ⟨x,i,a⟩ := g 0
    have q : Sat M (cons x ρ) (neg B) :=
      p (fun y ih => (sat_neg ..).mpr fun l =>
        h ⟨y,l,fun z u => (sat_neg ..).mp (ih z u)⟩) x
    exact (sat_neg ..).mp q ((read x).mpr ⟨marked i,a⟩)
  obtain ⟨x,f,r⟩ := min
  obtain ⟨a,v⟩ := (read x).mp f
  refine ⟨x,fun i => ?_,v⟩
  obtain ⟨y,j,t⟩ := g i
  apply earlier a j
  rcases Marked.comparable k e a (marked j) with l|l|l
  · exact .inr l
  · exact .inl l
  · exact (r y l ((read y).mpr ⟨marked j,t⟩)).elim

theorem next (p : deep M x) : ∃ y, deep M y ∧ M.mem x y := by
  apply first k e (A := .mem 1 0) .pos (one x)
  intro i
  obtain ⟨_,z,g,v⟩ := p (i+1)
  exact ⟨z,v,g⟩

def segment (M : Model D) (x : D) := ∃ d, deep M d ∧ M.mem x d

theorem enters (p : deep M x) : segment M x := next k e p

omit k e in
theorem down : closed M (segment M) := by
  rintro x y ⟨d,u,v⟩ r
  exact ⟨d,u,(marked (u 0)).1.trans v r⟩

theorem joins : cofinal M (segment M) := by
  rintro x y ⟨a,p,g⟩ ⟨b,q,m⟩
  have l := marked (p 0)
  have r := marked (q 0)
  rcases Marked.comparable k e l r with h|h|h
  · exact ⟨b,enters k e q,r.1.trans h g,m,r.admissibleProof k e⟩
  · exact ⟨b,enters k e q,h ▸ g,m,r.admissibleProof k e⟩
  · exact ⟨a,enters k e p,g,l.1.trans h m,l.admissibleProof k e⟩

end MahloDomains.Section

/-!
# A single external segment from arbitrary finite upper towers

First mark each finite configuration using the same hierarchy in the
ambient KP model.  The first-order minimum in the preceding file then
gives a deep bottom, even if the original configurations were unrelated.
-/
namespace MahloDomains.Section
open SetLogic IIR.RecursiveMahlo Stratification.Hierarchy Stratification.Finite
variable {D : Type} {M : Model D} {x y w : D} {i j n : Nat}

theorem head {P : D → Prop} (c : chain M P i x) : P x := by
  cases i with
  | zero => exact c
  | succ k => exact c.1

theorem initial (c : chain M (mahlo M) i x) : admissible M x :=
  ⟨(head c).1,fun _ a => (head c).2 (.base a)⟩

theorem top (g : Tower M (chain M (mahlo M) i) (admissible M) n x) : admissible M x := by
  cases n with
  | zero => exact initial g
  | succ k => exact g.1

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem destination (c : mahlo M x) (q : Stage M w x y) : mahlo M y := by
  obtain ⟨z,s,_,_,h⟩ := mahloImage k e o c
  exact deterministic k e w x z y s q ▸ h

theorem align (c : chain M (mahlo M) i x) (q : Stage M w x y) :
    chain M (mahlo M) i y := by
  induction i generalizing x y with
  | zero => exact destination k e o c q
  | succ i ih =>
    obtain ⟨h,b,r,p⟩ := c
    obtain ⟨a,f,_,_,_⟩ := mahloImage k e o (head p)
    exact ⟨destination k e o h q,a,(q.below k e f r).2.1,ih p f⟩

theorem forward (g : Tower M (chain M (mahlo M) i) (admissible M) n x)
    (q : Stage M w x y) (v : high M j y) :
    ∃ d, high M (n+j) d ∧ chain M (mahlo M) i d := by
  induction n generalizing x y j with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨y,v,align k e o g q⟩
  | succ n ih =>
    obtain ⟨_,b,r,p⟩ := g
    obtain ⟨a,f,m⟩ := image k e o (top p)
    rw [Nat.succ_add,← Nat.add_succ]
    exact ih p f.stage (j := j+1) ⟨m,y,(q.below k e f.stage r).2.1,v⟩

omit o in
theorem rich (g : ∀ n, ∃ x, Tower M (chain M (mahlo M) i) (admissible M) n x) :
    ∃ h, deep M h ∧ Sat M (one h) (many Fstar i) := by
  obtain ⟨u,v⟩ := Origin.exists_omega k e
  refine first k e (Three.matrix Fstar i) Fin.elim0 ?_
  intro n
  obtain ⟨x,p⟩ := g n
  obtain ⟨a,f,m⟩ := image k e v (top p)
  obtain ⟨d,h,c⟩ := forward k e v p f.stage (j := 0) m
  exact ⟨d,h,(read_many ..).mpr (chain.map (fun _ r => mahlo.supports r) c)⟩

end MahloDomains.Section

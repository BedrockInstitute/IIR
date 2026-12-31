module

public import IIR.Height.Corollaries

@[expose] public section

set_option autoImplicit false

namespace MahloDomains.Signed

section
/-!
# Signed calls in a weak ambient structure

Only use the bounded part of ambient induction. This file does not
change the syntax of the inner rule or its partial truth graphs.
-/
open SetLogic SetLogic.Formula SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Truth

structure Basis {D : Type} (M : Model D) : Prop where
  ext : Extensional M
  si : Models M Floor.Theory
  col : ∀ {n : Nat} (A : F (n+2)), Matrix A → ∀ ρ,
    CanCollect M (fun x y => Sat M (cons y (cons x ρ)) A)

variable {D : Type} {M : Model D} {n : Nat}

theorem internalInd (b : Basis M) {Q : Rel (n+1)} (a : Defines .bounded Q)
    (ρ : Fin n → D) : SetInd M (fun x => Q D M (cons x ρ)) := by
  have s := Floor.boundedInduction b.si a.form a.valid ρ
  simpa only [a.spec M b.ext] using s

theorem internalCol (b : Basis M) {Q : Rel (n+2)} (a : Defines .bounded Q)
    (ρ : Fin n → D) : CanCollect M (fun x y => Q D M (cons y (cons x ρ))) := by
  have s := b.col a.form a.valid ρ
  simpa only [a.spec M b.ext] using s

def reply (m : D → D → Prop) (h a r x R : D) :=
  graph m h R ∧ ∃ v, m v h ∧ ordered m v x r ∧ row m R a v

def choice (m : D → D → Prop) (h a c r x R : D) :=
  reply m h a r x R ∨ reply m h c r x R

def check (m : D → D → Prop) (h a r W x : D) :=
  m x h → ∃ R, m R W ∧ reply m h a r x R

def dChoice : Defines .bounded (n := 6)
    (fun _ M ρ => choice M.mem (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 1) (ρ 0)) := by
  unfold choice reply
  repeat' first | apply onGraph | apply dRow | pair_step

def dCheck : Defines .bounded (n := 5)
    (fun _ M ρ => check M.mem (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0)) := by
  unfold check reply
  repeat' first | apply onGraph | apply dRow | pair_step

variable {h a c r : D} {push : D → D → D}

theorem chooseAll (b : Basis M) (pack : ∀ x y, ordered M.mem (push x y) x y)
    (inward : ∀ x, M.mem x h → M.mem (push x r) h) (ds : Dual M.mem h a c) :
    ∃ W, ∀ x, M.mem x h → ∃ R, M.mem R W ∧ choice M.mem h a c r x R := by
  apply internalCol b dChoice (cons h (cons a (cons c (one r)))) h
  intro x hx
  have v := inward x hx
  by_cases p : Eval M.mem h a (push x r)
  · obtain ⟨R,g,t⟩ := p
    exact ⟨R,.inl ⟨g,_,v,pack _ _,t⟩⟩
  · obtain ⟨R,g,t⟩ := (ds _ v).mpr p
    exact ⟨R,.inr ⟨g,_,v,pack _ _,t⟩⟩

theorem induction_on_dual (b : Basis M) (pack : ∀ x y, ordered M.mem (push x y) x y)
    (unique : ∀ v x y, ordered M.mem v x y → v = push x y)
    (inward : ∀ x, M.mem x h → M.mem (push x r) h) (ds : Dual M.mem h a c) :
    SetInd M (fun x => M.mem x h → Eval M.mem h a (push x r)) := by
  obtain ⟨W,w⟩ := chooseAll b pack inward ds
  have conj (x) : (M.mem x h → Eval M.mem h a (push x r)) ↔ check M.mem h a r W x := by
    constructor
    · intro ok hx
      obtain ⟨R,i,u|u⟩ := w x hx
      · exact ⟨R,i,u⟩
      obtain ⟨g,v,j,e,t⟩ := u
      exact False.elim ((ds v j).mp ⟨R,g,t⟩ (unique v x r e ▸ ok hx))
    · intro s hx
      obtain ⟨R,_,g,v,_,j,t⟩ := s hx
      exact ⟨R,g,unique v x r j ▸ t⟩
  intro step x
  apply (conj x).mpr
  apply internalInd b dCheck (cons h (cons a (cons r (one W)))) _ x
  intro y ih
  exact (conj y).mp (step y fun t l => (conj t).mpr (ih t l))

end

section
/-!
# A rank table inside a member and a new progressive set in the parent

No well-foundedness of the membership relation is assumed. The parameter
E need not lie in the transitive member. Induction uses only a bounded
formula about a single *fixed* rank table.
-/
open SetLogic SetLogic.Formula SetLogic.PR SetLogic.Seven.Graph SetLogic.Seven.Recode
open IIR IIR.Access IIR.Epoch
variable {D : Type} {M : Model D} {d : D}

def cell (m : D → D → Prop) (R i z : D) :=
  ∃ p, m p R ∧ ordered m p i z

def rowOK (m : D → D → Prop) (w θ R E i : D) :=
  m i θ → ∀ z, m z w → cell m R i z → m z E

def dCell : Defines .bounded (n := 3)
    (fun _ M ρ => cell M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold cell
  repeat' pair_step

def dOK : Defines .bounded (n := 5)
    (fun _ M ρ => rowOK M.mem (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0)) := by
  unfold rowOK cell
  repeat' pair_step

variable {w θ R : Digits M d} {r : Digits (onDomain M d) w → Digits (onDomain M d) w → Prop}

theorem entry_iff (e : Extensional M) (t : Transitive M d)
    (i : Digits M d) (x : Digits (onDomain M d) w) :
    Entry (onDomain M d) R i x ↔ cell M.mem R.val i.val x.val.val :=
  absolute dCell e t (cons R (cons i (one x.val)))

theorem useRecord (e : Extensional M) (b : Models M Floor.Theory) (t : Transitive M d)
    (ord : Origin.Ordinal (onDomain M d) θ)
    (rnk : Record (onDomain M d) (required r) R θ)
    (seen : ∀ x, Prior (onDomain M d) R θ (w := w) x) (E : D)
    (step : ∀ x, (∀ y, r y x → M.mem y.val.val E) → M.mem x.val.val E)
    (x : Digits (onDomain M d) w) : M.mem x.val.val E := by
  have safe : ∀ i, rowOK M.mem w.val θ.val R.val E i := by
    let s := cons w.val (cons θ.val (cons R.val (one E)))
    have byRows := Floor.boundedInduction b dOK.form dOK.valid s
    simp only [dOK.spec M e] at byRows
    apply byRows
    intro i ih hi z hz c
    let j : Digits M d := ⟨i,t θ.property hi⟩
    let u : Digits (onDomain M d) w := ⟨⟨z,t w.property hz⟩,hz⟩
    have g := (rnk j hi u).mp ((entry_iff e t j u).mpr c)
    apply step u
    intro y ry
    obtain ⟨k,hk,l⟩ := g y ry
    exact ih k.val hk (ord.1 j hi k hk) y.val.val y.property ((entry_iff e t k y).mp l)
  obtain ⟨i,hi,c⟩ := seen x
  exact safe i.val hi x.val.val x.property ((entry_iff e t i x).mp c)

end

section
/-!
# Exporting the rank of an internally inductive program

Produce the old rank table in the inner structure, before the new
progressive subset is chosen. The parent does not get an arithmetic
structure or a hypothesis of external well-foundedness.
-/
open SetLogic SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
open IIR IIR.RecursiveMahlo IIR.FiniteTarget IIR.Access IIR.Epoch IIR.Arithmetic IIR.Numeric

noncomputable section
variable {D : Type} {M : Model D} {d a w B : D} {k : Digits M w}

theorem oldRank (f : Frame M w) (inside : Interior M a Seven.table)
    (bag : M.mem B a) (ti : SetInduction M w (Action.Edge f.ops B k)) :
    ∃ θ R, Origin.Ordinal M θ ∧ Record M (required (Action.Edge f.ops B k)) R θ ∧
      ∀ x : Digits M w, Prior M R θ x := by
  obtain ⟨l,v⟩ := holdsDigits f inside.trans
    ((kp_rules _).mp (Seven.all_KP f.kp f.ext inside))
  have root : Bounded M w (required (Action.Edge f.ops B k)) :=
    parent f (required_check (edge_here f B k))
  have low := edge_there f B k inside.trans l v bag
  have end₀ : Bounded (onDomain M a) ⟨w,l⟩
      (toInner inside.trans l (required (Action.Edge f.ops B k))) :=
    child f inside.trans l v (required_check low)
  have e := ordinal_height f inside.trans
  obtain ⟨R,s⟩ := root.records f _ e
  obtain ⟨Y,i,h⟩ := root.actual f e
  have all : ∀ x : Digits M w, M.mem x.val Y := by
    apply ti Y i
    intro x j
    apply (h x).mpr
    apply Access.close f inside.trans l v.kp root end₀
      (fun z => subject f inside.trans l v (required_screen low z))
    exact fun y p => (h y).mp (j y p)
  exact ⟨_,_,e,s,fun x => (congrFun (s.prior f e) x).mpr ((h x).mp (all x))⟩

theorem importTI (e : Extensional M) (b : Models M Floor.Theory)
    (old : supports M d Fstar) {w B : Digits M d} {k : Digits (onDomain M d) w}
    (f : Frame (onDomain M d) w)
    (ti : SetInduction (onDomain M d) w (Action.Edge f.ops B k))
    (E : D) (step : ∀ x, (∀ y, Action.Edge f.ops B k y x → M.mem y.val.val E) →
      M.mem x.val.val E) (x : Digits (onDomain M d) w) : M.mem x.val.val E := by
  obtain ⟨tr,m⟩ := (Floor.atModel b).mp old
  obtain ⟨_,g,i,_⟩ := RecursiveMahlo.reflects_cover f.ext m B
  obtain ⟨_,_,o,r,s⟩ := oldRank f i g ti
  exact useRecord e b tr o r s E step x

end

end

section
/-!
# From a single relative assertion L to actual preceding edges

All arithmetic and all computations of test certificates are performed
in the old domain. The subset indexed by E can live in the parent.
-/
open SetLogic SetLogic.PR SetLogic.Seven.Graph IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D}

theorem importEdge (e : Extensional M) (b : Models M Floor.Theory)
    (old : supports M d Fstar) {w : Digits M d} (f : Frame (onDomain M d) w)
    (k : Digits (onDomain M d) w) (l : Scoped M d (Algebra.single k.val.val) Action.L)
    (E : D) (step : ∀ x, (∀ y, (∃ t, Line.edge Uniform.actionEdge f.ops k t y x) →
      M.mem y.val.val E) → M.mem x.val.val E)
    (x : Digits (onDomain M d) w) : M.mem x.val.val E := by
  have s : Sat (onDomain M d) (Algebra.single k.val) Action.L := by
    rw [sat_domain]
    have h : Subtype.val ∘ Algebra.single k.val = Algebra.single k.val.val := by
      funext i
      exact Fin.cases rfl (fun t => Fin.elim0 t) i
    exact h.symm ▸ l
  obtain ⟨G,g⟩ := f.ops_graph
  obtain ⟨B,h,z⟩ := Action.use_L s f f.ops rfl rfl f.pair_law G g k.property
  apply importTI e b old (B := B) (k := k) f z E _ x
  intro u paid
  apply step u
  rintro y ⟨t,p⟩
  exact paid y (Uniform.in_closed f h p)

end

end MahloDomains.Signed

namespace MahloDomains.Fresh

section
open SetLogic SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph

section
/-!
# Mixed bounded tests on a transitive member

Use the uniform arithmetic of the member together with parameters that
need not lie in that member. All induction is inside the structure, on
the actual membership relation. There is no induction on its elements
as if they were standard numerals.
-/
variable {D X : Type} {M : Model D} {d : D} {w : Digits M d} {s : Scope D X}

abbrev Num (M : Model D) {d : D} (w : Digits M d) := Digits (onDomain M d) w

def see (x : Num M w) : D := x.val.val

def narrow (M : Model D) (d : D) (s : Scope D X) : Scope (Digits M d) X where
  available u := s.available (Subtype.val ∘ u)
  const x := s.const x.val

theorem old {P : X → Prop} (tr : Transitive M d)
    (a : Express (onDomain M d) .bounded (narrow M d s) P) :
    Express M .bounded s P := by
  obtain ⟨n,ρ,t,A,g,b⟩ := a
  refine ⟨n,fun j => Subtype.val ∘ ρ j,t,A,g,fun x => ?_⟩
  exact (Seven.absolute_expr tr (fun j => ρ j x) ⟨A,g⟩).symm.trans (b x)

def inside (tr : Transitive M d) (x : Digits M w.val) : Num M w :=
  ⟨⟨x.val,tr w.property x.property⟩,x.property⟩

def outside (x : Num M w) : Digits M w.val := ⟨see x,x.property⟩

theorem each {P : X → Num M w → Prop} (tr : Transitive M d)
    (a : Express M .bounded (s.extend see) (fun t => P t.1 t.2)) :
    Express M .bounded s (fun x => ∀ y, P x y) := by
  have r : (s.extend see).map (s.extend (Subtype.val : Digits M w.val → D))
      (fun x => (x.1,inside (w := w) tr x.2)) := by
    rintro v (rfl|⟨b,h,e⟩)
    · exact .inl rfl
    · exact .inr ⟨b,h,fun y => e _⟩
  exact (Express.ball (p := fun x y => P x (inside tr y)) (a.reindex r)).transport
    (fun _ => ⟨fun h y => h (outside y),fun h y => h (inside tr y)⟩)

abbrev TestAt (M : Model D) {d : D} (w : Digits M d) :=
  Express M .bounded (Scope.one (see (M := M) (w := w)))

theorem descend (b : Models M Floor.Theory) {W : D} {p : Digits M W → Prop}
    (a : Express M .bounded (Scope.one Subtype.val) p)
    (step : ∀ x, (∀ y, M.mem y.val x.val → p y) → p x) (x) : p x := by
  obtain ⟨n,ρ,A,g,f⟩ := a.expose W
  let u := ren (up Fin.succ) A
  have h : Matrix (imp (.mem 0 1) u) := .either .negated (Matrix.rename g _)
  have ind := Floor.boundedInduction b _ h (cons W ρ)
  have e (z : Digits M W) : Sat M (cons z.val (cons W ρ)) u ↔ p z := by
    unfold u
    rw [sat_ren]
    have he : cons z.val (cons W ρ) ∘ up Fin.succ = cons z.val ρ := by
      funext i
      cases i using Fin.cases <;> simp [up]
    rw [he]
    exact f _
  apply (e x).mp
  suffices z : ∀ t, M.mem t W → Sat M (cons t (cons W ρ)) u from z _ x.property
  simp only [SetInd,sat_imp,Sat] at ind
  apply ind
  intro t ih ht
  apply (e ⟨t,ht⟩).mpr
  exact step ⟨t,ht⟩ fun y hy => (e y).mp (ih y.val hy y.property)

theorem digits (b : Models M Floor.Theory) (tr : Transitive M d) {P : Num M w → Prop}
    (a : TestAt M w P) (step : ∀ x, (∀ y, M.mem (see y) (see x) → P y) → P x)
    (x) : P x := by
  have g : (Scope.one (see (w:=w))).map (Scope.one Subtype.val) (inside tr) :=
    by
      apply Scope.from_one
      exact Or.inl rfl
  exact descend b (a.reindex g) (fun x ih =>
    step (inside tr x) fun y hy => ih (outside y) hy) (outside x)

end

section
/-!
# Import a program induction instance for any bounded test in the host

The test may use parameters outside the member. There is no need to
separate in the host, or to treat the test as a set in the member.
-/
open IIR IIR.RecursiveMahlo IIR.Access IIR.Epoch
open MahloDomains.Signed
variable {D : Type} {M : Model D} {d : D} {w θ R : Digits M d}
  {r : Num M w → Num M w → Prop} {P : Num M w → Prop}

theorem columns (em : Extensional M) (tr : Transitive M d)
    (p : TestAt M w P) (θ R : Digits M d) :
    TestAt M θ (fun i => ∀ x, Entry (onDomain M d) R i.val x → P x) := by
  apply each tr
  apply Express.imp
  · refine (Express.apply dCell em
      (cons (fun _ => R.val) (cons (fun x => see x.1) (one (fun x => see x.2)))) ?_).transport ?_
    · intro i
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl|rfl
      · exact Scope.const _ _
      · exact Scope.extend_prev _ (Scope.only _)
      · exact Scope.extend_last _ _
    · exact fun t => (entry_iff em tr _ _).symm
  · exact p.reindex (Scope.from_one (Scope.extend_last _ _))

theorem ranked (em : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d)
    (p : TestAt M w P) (ord : Origin.Ordinal (onDomain M d) θ)
    (rnk : Record (onDomain M d) (required r) R θ)
    (seen : ∀ x : Num M w, Prior (onDomain M d) R θ x)
    (step : ∀ x, (∀ y, r y x → P y) → P x) (x) : P x := by
  have safe : ∀ i : Num M θ, ∀ y, Entry (onDomain M d) R i.val y → P y := by
    apply digits b tr (columns em tr p θ R)
    intro i ih u c
    have hit := (rnk i.val i.property u).mp c
    apply step u
    intro y ry
    obtain ⟨k,hk,l⟩ := hit y ry
    exact ih ⟨k,ord.1 i.val i.property k hk⟩ hk y l
  obtain ⟨j,hj,c⟩ := seen x
  exact safe ⟨j,hj⟩ x c

theorem edgeInd (e : Extensional M) (b : Models M Floor.Theory)
    (old : supports M d Fstar) (f : Frame (onDomain M d) w)
    (k : Num M w) (l : Scoped M d (Algebra.single (see k)) Action.L) (p : TestAt M w P)
    (step : ∀ x, (∀ y, (∃ t, Line.edge Uniform.actionEdge f.ops k t y x) → P y) →
      P x) (x) : P x := by
  have s : Sat (onDomain M d) (Algebra.single k.val) Action.L := by
    rw [sat_domain]
    have h : Subtype.val ∘ Algebra.single k.val = Algebra.single (see k) := by
      funext i
      exact Fin.cases rfl (fun t => Fin.elim0 t) i
    exact h.symm ▸ l
  obtain ⟨G,g⟩ := f.ops_graph
  obtain ⟨B,h,z⟩ := Action.use_L s f f.ops rfl rfl f.pair_law G g k.property
  obtain ⟨tr,m⟩ := (Floor.atModel b).mp old
  obtain ⟨_,bg,i,_⟩ := RecursiveMahlo.reflects_cover f.ext m B
  obtain ⟨_,_,o,a,q⟩ := oldRank (k:=k) f i bg z
  apply ranked e b tr p o a q _ x
  intro u paid
  apply step u
  rintro y ⟨t,pr⟩
  exact paid y (Uniform.in_closed f h pr)

end

end

section
/-!
# Code, coordinate and representative tests with external parameters

All three levels of the linearization can be tested by bounded formulas.
The computed certificate predicates are lifted out of the old arithmetic
model. The progressive predicate P is expressed directly in its parent.
-/
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Formula SetLogic.Line
variable {D X : Type} {M : Model D} {d : D} {w : Digits M d}
  {s : Scope D X} {P : Num M w → Prop}
  (tr : Transitive M d) (f : Frame (onDomain M d) w)
  (H : Test.B 2) (E : Test.B 4)

def cellAt (P : Num M w → Prop) (k i u : Num M w) : Prop :=
  ∀ t, g H E f.ops k i t u → P u

def block (P : Num M w → Prop) (k i : Num M w) := ∀ u, cellAt f H E P k i u

include tr

theorem good {k i t u : X → Num M w}
    (a : s.available (fun x => see (k x))) (b : s.available (fun x => see (i x)))
    (c : s.available (fun x => see (t x))) (e : s.available (fun x => see (u x))) :
    Express M .bounded s (fun x => g H E f.ops (k x) (i x) (t x) (u x)) :=
  old tr (f.g_def H E (k:=k) (i:=i) (b:=t) (u:=u) a b c e)

variable (p : TestAt M w P)
include p

theorem allCells {k i u : X → Num M w}
    (a : s.available (fun x => see (k x))) (b : s.available (fun x => see (i x)))
    (c : s.available (fun x => see (u x))) :
    Express M .bounded s (fun x => cellAt f H E P (k x) (i x) (u x)) := by
  unfold cellAt
  apply each tr
  apply Express.imp
  · apply good tr f
    · exact Scope.extend_prev _ a
    · exact Scope.extend_prev _ b
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ c
  · exact p.reindex (Scope.from_one (π:=fun t : X × Num M w => u t.1) (Scope.extend_prev _ c))

theorem allBlocks {k i : X → Num M w}
    (a : s.available (fun x => see (k x))) (b : s.available (fun x => see (i x))) :
    Express M .bounded s (fun x => block f H E P (k x) (i x)) := by
  unfold block
  apply each tr
  exact allCells tr f H E p (Scope.extend_prev _ a) (Scope.extend_prev _ b) (Scope.extend_last _ _)

theorem inOrder : TestAt M w (fun k => ∀ i, block f H E P k i) := by
  apply each tr
  apply allBlocks tr f H E p
  · exact Scope.extend_prev _ (Scope.only _)
  · exact Scope.extend_last _ _

theorem position (k : Num M w) : TestAt M w (block f H E P k) :=
  allBlocks tr f H E p (k:=fun _ => k) (i:=id) (Scope.const _ _) (Scope.only _)

theorem representative (k i : Num M w) : TestAt M w (cellAt f H E P k i) :=
  allCells tr f H E p (k:=fun _ => k) (i:=fun _ => i) (u:=id)
    (Scope.const _ _) (Scope.const _ _) (Scope.only _)

theorem bad : TestAt M w (fun u => ¬ valid H E f.ops u → u ≠ f.zero → P u) := by
  apply Express.imp
  · apply old tr
    apply Express.not
    unfold valid
    apply Express.bex
    apply Express.bex
    apply Express.bex
    apply f.g_def
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_last _ _))
    · exact Scope.extend_prev _ (Scope.extend_last _ _)
    · exact Scope.extend_last _ _
    · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.extend_prev _ (Or.inl rfl)))
  · apply Express.imp
    · apply old tr
      apply Express.not
      apply Named.equal
      · apply Named.of_var f.ext
        exact Or.inl rfl
      · apply Named.fixed f.ext
    · exact p

end

section
/-!
# The linearization, above a weak host, for tests with new parameters

A successful header has to imply a local statement L only. Neither L
nor the representation of lines mentions the later progressive test.
-/
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Line SetLogic.Uniform
open IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D} {w : Digits M d}
  {P : Num M w → Prop}
  (e : Extensional M) (b : Models M Floor.Theory) (old : supports M d Fstar)
  (f : Frame (onDomain M d) w)
  {H : Test.B 2}
  (l : ∀ k t, header H f.ops k t → Scoped M d (Algebra.single (see k)) Action.L)
  (p : TestAt M w P) (step : ∀ u, (∀ v, r H actionEdge f.ops v u → P v) → P u)
include e b old l p step

theorem completeBlocks : ∀ k i, block f H actionEdge P k i := by
  have tr := ((Floor.atModel b).mp old).1
  apply digits b tr (inOrder tr f H actionEdge p)
  intro k earlier i u t g
  suffices h : ∀ j, block f H actionEdge P k j from h i u t g
  apply edgeInd e b old f k (l _ t g.permit) (position tr f H actionEdge p k)
  intro j smaller
  apply digits b tr (representative tr f H actionEdge p k j)
  intro x prev m gx
  apply step x
  intro y r
  obtain ⟨a,w₀,c,gy,h⟩ := good_step gx r
  rcases h with z|⟨rfl,h⟩
  · exact earlier a z w₀ y c gy
  rcases h with ⟨rfl,z⟩|z
  · exact prev y z c gy
  · exact smaller w₀ z y c gy

theorem joined : ∀ u, P u := by
  have tr := ((Floor.atModel b).mp old).1
  have core (u) (v : valid H actionEdge f.ops u) : P u := by
    obtain ⟨k,i,t,g⟩ := v
    exact completeBlocks e b old f l p step k i u t g
  have ext : ∀ u, ¬valid H actionEdge f.ops u → u ≠ f.zero → P u := by
    apply digits b tr (bad tr f H actionEdge p)
    intro u ih inv nz
    apply step u
    intro v a
    obtain ⟨nv,alt⟩ := bad_step inv nz a
    by_cases ok : valid H actionEdge f.ops v
    · exact core _ ok
    · exact ih v (alt.resolve_left ok) ok nv
  have nonzero (u) (h : u ≠ f.zero) : P u := by
    by_cases ok : valid H actionEdge f.ops u
    · exact core _ ok
    · exact ext u ok h
  intro u
  by_cases h : u = f.zero
  · subst u
    exact step _ fun v a => nonzero v (top_step a)
  · exact nonzero _ h

omit l step in
theorem increment (C : F 0)
    (validateHeader : ∀ k t, header (Increment.approval C) f.ops k t →
      Scoped M d (Algebra.single (see k)) Action.L)
    (prog : ∀ u, (∀ v, f.arithmetic.rel (Increment.order C) v u → P v) → P u) :
    ∀ u, P u := by
  apply joined e b old f validateHeader p
  intro u paid
  apply prog u
  intro v rel
  exact paid _ ((Line.eval_U (Increment.approval C) actionEdge f.ops v u).mp
    ((f.test_ok (U (Increment.approval C) actionEdge) _).mp rel))

end

end MahloDomains.Fresh

/-!
# Comparing two graphs without an arithmetic frame in the ambient model

The tuple is inspected directly, even when there is no ambient pairing
axiom. Only the graph entries at the indicated digit arguments matter.
-/
namespace MahloDomains.Mixed
open SetLogic SetLogic.PR SetLogic.PR.Arith SetLogic.Seven.Graph
variable {D : Type} {M : Model D} {w v : D} {n k l : Nat}

structure Host (M : Model D) (w : D) : Prop where
  ext : Extensional M
  nat : Natural M w
  theory : Models M Floor.Theory

theorem Host.sub (f : Host M w) (a : Natural M v) : Seven.Graph.sub M.mem w v := by
  have ih := Floor.boundedInduction (n:=2) f.theory (imp (.mem 0 1) (.mem 0 2))
    (.either .negated .pos) (args w v)
  simp only [SetInd, sat_imp, Sat] at ih
  apply ih
  intro z holds m
  rcases f.nat.cases z m with h | ⟨u,l,s⟩
  · obtain ⟨x,g,e⟩ := a.first
    exact (equalZero f.ext e h) ▸ g
  · obtain ⟨x,g,e⟩ := a.closed u (holds u l (f.nat.trans m l))
    exact (equalNext f.ext e s) ▸ g

theorem Host.unique (f : Host M w) (a : Natural M v) : v = w := by
  have g : Host M v := ⟨f.ext,a,f.theory⟩
  exact f.ext _ _ fun x => ⟨g.sub f.nat x,f.sub a x⟩

def shape (M : Model D) : {k : Nat} → (Fin k → D) → D → D → Prop
  | 0, _, y, z => z = y
  | _+1, xs, y, z => ∃ r, M.mem r z ∧ ∃ d, M.mem d r ∧
    ordered M.mem z (xs 0) d ∧ shape M (fun i => xs i.succ) y d

def Host.read (_f : Host M w) (g : D) (x : Fin k → D) (y : D) :=
  ∃ t, M.mem t g ∧ shape M x y t

def Host.At (f : Host M w) (g : D) (x : Fin k → Digits M w) (y : Digits M w) :=
  f.read g (values x) y.val

variable (f : Host M w)

include f in
theorem tuple (ρ : Fin n → D) (xs : Args k n) (y t : Fin n) :
    Sat M ρ (Tuple xs y t) ↔ shape M (fun i => ρ (xs i)) (ρ y) (ρ t) := by
  induction k generalizing n with
  | zero => exact satEq f.ext ρ t y
  | succ k ih =>
    rw [Tuple, shape]
    simp only [Sat, sat_bex, satPairOf, ih, up₂, cons_zero, cons_succ]

theorem look (ρ : Fin n → D) (g : Fin n) (xs : Args k n) (y : Fin n) :
    Sat M ρ (At g xs y) ↔ f.read (ρ g) (fun i => ρ (xs i)) (ρ y) := by
  simp [At, tuple f, Host.read]

end MahloDomains.Mixed

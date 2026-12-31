module

public import IIR.Bounds.Observations
public import IIR.Universal.Address

@[expose] public section

set_option autoImplicit false

/-! The two-number address is a single fixed primitive recursive program.
A checked source edge yields one direct move into the lower row and
a second move to its canonical location. The converse is unconditional. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Line SetLogic.Uniform

def locate : PR 2 :=
  Algebra.code (.join (.var 0) (.join (.var 1) .zero))

theorem address (k x : Nat) : locate.eval (PR.args k x) = ref k x := by
  change standard.run (Algebra.code (.join (.var 0) (.join (.var 1) .zero))) (PR.args k x) = _
  rw [Algebra.code_ok standard (· < ·),Algebra.inputs_nat]
  rfl

theorem uniqueAddress {k x l y : Nat}
    (e : locate.eval (PR.args k x) = locate.eval (PR.args l y)) : k = l ∧ x = y := by
  rw [address,address] at e
  exact ⟨(one e).1,(one e).2.1⟩

theorem positive (k x d : Nat) : row k x d ≠ 0 :=
  Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) (join_left _ _))

variable {C : F 0} {q : PR 2} {k x y u d t : Nat}

theorem lower (C : F 0) (k x d : Nat) : PR.holds (master C) (row k x d) 0 :=
  (view ..).mpr ⟨positive _ _ _,.inl rfl⟩

theorem returnEdge (C : F 0) (k x : Nat) (h : d ≠ 0) :
    PR.holds (master C) (ref k x) (row k x d) :=
  (view ..).mpr ⟨positive _ _ _,.inr ⟨k,x,0,k,x,d,indexed ..,indexed ..,rfl,.inl ⟨rfl,h,rfl⟩⟩⟩

theorem previousRow (r : PR.holds (master C) u (row k x t)) :
    ∃ y d, Tag usual k y d u ∧
      ((d = 0 ∧ t ≠ 0 ∧ y = x) ∨ d ≠ 0 ∧ header (Increment.approval C) usual k d ∧
        ∃ b, b < d ∧ edge actionEdge usual k b y x) := by
  rcases ((view ..).mp r).2 with e|⟨j,y,d,l,z,b,p,g,h⟩
  · exact False.elim (positive _ _ _ e)
  · obtain ⟨rfl,rfl,rfl⟩ := g.same (indexed k x t)
    obtain ⟨rfl,l⟩ := h
    exact ⟨_,_,p,l⟩

def point (q : PR 2) (x : Nat) := locate.eval (PR.args (Action.compile q) x)

theorem move (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (PR.WF q))
    (h : PR.holds q y x) :
    ∃ d : Nat, d ≠ 0 ∧ ∀ t, PR.holds (master C)
      (row (Action.compile q) y d) (row (Action.compile q) x t) := by
  let k := Action.compile q
  obtain ⟨b,m⟩ := (edge_iff q y x).mp h
  obtain ⟨n,permit⟩ := Increment.eventual_permit (Increment.claim_of a p)
  let d := n+b+1
  have nz : d ≠ 0 := Nat.succ_ne_zero _
  refine ⟨d,nz,fun t => (view ..).mpr ⟨positive _ _ _,.inr ?_⟩⟩
  exact ⟨k,y,d,k,x,t,indexed ..,indexed ..,rfl,.inr ⟨nz,permit d (by unfold d; omega),
    b,show b < d by unfold d; omega,m⟩⟩

def twice (R : Nat → Nat → Prop) (u v : Nat) := ∃ z, R u z ∧ R z v

theorem decode (r : twice (PR.holds (master C)) (point q y) (point q x)) :
    PR.holds q y x := by
  let k := Action.compile q
  unfold point at r
  rw [address,address] at r
  obtain ⟨z,h,g⟩ := r
  obtain ⟨j,d,a,⟨_,bad,_⟩|⟨_,_,b,_,e⟩⟩ := previousRow g
  · exact False.elim (bad rfl)
  · have eq : z = row k j d := a.code
    rw [eq] at h
    obtain ⟨i,t,l,⟨_,_,rfl⟩|⟨nz,_⟩⟩ := previousRow h
    · obtain ⟨_,rfl,_⟩ := (indexed k y 0).same l
      exact (edge_iff q _ _).mpr ⟨b,e⟩
    · exact False.elim (nz (l.same (indexed k y 0)).2.2)

theorem direct (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (PR.WF q))
    (y x : Nat) : PR.holds q y x ↔
      twice (PR.holds (master C)) (point q y) (point q x) := by
  refine ⟨fun h => ?_,decode⟩
  obtain ⟨d,l,f⟩ := move a p h
  unfold point
  rw [address,address]
  exact ⟨_,returnEdge _ _ _ l,f 0⟩

end Stratification.FiniteBounds.Ribbon

/-! Proof-independent address, arbitrary positive finite response lengths.
A source step can be answered by a path chosen after seeing it. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.PR
variable {R S Q : Nat → Nat → Prop} {x y z : Nat}

inductive Route (R : Nat → Nat → Prop) : Nat → Nat → Prop where
  | one {x y : Nat} : R x y → Route R x y
  | more {x y z : Nat} : Route R x y → R y z → Route R x z

theorem Route.chain (a : Route R x y) (b : Route R y z) : Route R x z := by
  induction b with
  | one e => exact a.more e
  | more _ e ih => exact ih.more e

def Follows (R S Q : Nat → Nat → Prop) :=
  ∀ x y, Q x y → ∀ u, R u x → ∃ v, Route S v y ∧ Q u v

def Sim (R S : Nat → Nat → Prop) :=
  ∃ Q : Nat → Nat → Prop, (∃ y, Q 0 y) ∧ Follows R S Q

theorem responds (r : Follows R S Q) (h : Q x y) (e : Route R z x) :
    ∃ u, Route S u y ∧ Q z u := by
  induction e generalizing y with
  | one a => exact r _ _ h _ a
  | more _ a ih =>
    obtain ⟨u,b,h'⟩ := r _ _ h _ a
    obtain ⟨v,c,l⟩ := ih h'
    exact ⟨v,c.chain b,l⟩

theorem noLoop (w : WellFounded R) (r : Follows R R Q) :
    ∀ x y, Q x y → ¬Route R y x := by
  intro x
  induction x using w.induction with
  | h x ih =>
    intro y b p
    cases p with
    | one e =>
      obtain ⟨v,c,l⟩ := r _ _ b _ e
      exact ih _ e v l c
    | more h e =>
      obtain ⟨v,c,l⟩ := r _ _ b _ e
      exact ih _ e v l (c.chain h)

variable {q : PR 2} {C : F 0}

def series (q : PR 2) (x : Nat) := row (Action.compile q) x

theorem travel (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (PR.WF q))
    {y x : Nat} (r : Route (PR.holds q) y x) :
    ∃ d, ∀ t, Route (PR.holds (master C)) (series q y d) (series q x t) := by
  induction r with
  | one e =>
    obtain ⟨d,_,h⟩ := move a p e
    exact ⟨d,fun t => .one (h t)⟩
  | more _ e ih =>
    obtain ⟨d,_,h⟩ := move a p e
    obtain ⟨u,l⟩ := ih
    exact ⟨u,fun t => (l d).more (h t)⟩

theorem noReverse (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (PR.WF q))
    (w : WellFounded (PR.holds (master C))) :
    ¬Sim (PR.holds (master C)) (PR.holds q) := by
  rintro ⟨Q,⟨x,h⟩,r⟩
  let L := fun u v => ∃ y t, Q u y ∧ series q y t = v
  have f : Follows (PR.holds (master C)) (PR.holds (master C)) L := by
    rintro i _ ⟨j,t,ij,rfl⟩ u e
    obtain ⟨y,b,jy⟩ := r _ _ ij _ e
    obtain ⟨d,g⟩ := travel a p b
    exact ⟨_,g t,y,d,jy,rfl⟩
  exact noLoop w f 0 _ ⟨x,0,h,rfl⟩ (.one (lower _ _ _ _))

end Stratification.FiniteBounds.Ribbon

/-! Uniform witnesses for arbitrary PR relations, using the same
arithmetic code, on both sides of each finite interval. -/
namespace Stratification.FiniteBounds.Ribbon
open IIR SetLogic SetLogic.PR
open IIR.RecursiveMahlo (add KPM stage)
variable {m : Nat} {q p : PR 2}

theorem total (h : Provable (stage m) (PR.WF q)) : WellFounded (PR.holds q) :=
  SetLogic.HC.well_founded _ (SetLogic.translate Origin.original (IIR.Heights.move
    (IIR.FiniteTarget.into ((RecursiveMahlo.same_stage _ _).mp h))))

theorem condition (m : Nat) : Intervals.condition 2 m = Thin.requirement m := by
  cases m <;> rfl

def graph (m : Nat) := master (Thin.requirement m)

theorem permitted (m : Nat) : Provable (Intervals.system 3 m) (PR.WF (graph m)) := by
  apply Increment.in_theory (Intervals.pure 3 m)
  intro D M w f u
  have h := Intervals.above 2 m f.kp u
  rw [condition] at h
  exact well f (Increment.funds f (Thin.pure m) h)

theorem obtained (m : Nat) : Provable (add KPM m) (PR.WF (graph m)) :=
  Intervals.lift (j:=2) (permitted m)

theorem installed (m : Nat) : Provable (stage m) (PR.WF (graph m)) :=
  RecursiveMahlo.proof_up (obtained m)

theorem checked (m : Nat) : WellFounded (PR.holds (graph m)) :=
  total (installed m)

theorem noSimulation (h : Provable (Thin.theory m) (PR.WF p)) :
    ¬Sim (PR.holds (graph m)) (PR.holds p) :=
  noReverse (Thin.pure m) h (checked m)

theorem price (u : AnyBook m p) : ¬Sim (PR.holds (graph m)) (PR.holds p) :=
  noSimulation ((steps _ _).1 u)

theorem stiff (m : Nat) (h : limited m (graph m)) : False := by
  exact noSimulation (fixed h)
    ⟨Eq,⟨0,rfl⟩,fun x _ e y s => ⟨y,e ▸ Route.one s,rfl⟩⟩

end Stratification.FiniteBounds.Ribbon

/-! A standard permit actually certifies a proof in the stated theory.
The converse from a coded claim to the original well-foundedness
sentence checks all the digits of every internal arithmetic frame. -/
namespace Stratification.FiniteBounds.Ribbon
open SetLogic SetLogic.Test SetLogic.Line SetLogic.Uniform SetLogic.PR SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {n : Nat}
  {k x y d r : Nat} {C : F 0} {q : PR 2}

theorem quoteOnly (h : Produces quoted (joinNat k r)) : r = numCode k := by
  have atZero (u : Nat) : usual.join usual.zero u = joinNat 0 u := rfl
  have atSucc (u v : Nat) : usual.join (usual.succ u) v = joinNat (u+1) v := rfl
  let P := fun u => ∃ i, u = joinNat i (numCode i)
  have c : Test.Closed usual quoted P := by
    refine (quote_closed (a:=usual) (Q:=P)).mpr ?_
    constructor
    · refine ⟨0,?_⟩
      rw [atZero,initial_nat]
    · rintro j t ⟨i,e⟩
      change joinNat j t = joinNat i (numCode i) at e
      obtain ⟨rfl,rfl⟩ := join_inj e
      refine ⟨j+1,?_⟩
      rw [atSucc,grow_nat]
  have z : ∀ u, Produces quoted u → P u := by
    intro u p
    induction p with
    | step g hg v _ ih => exact c g hg v ih
  obtain ⟨i,e⟩ := z _ h
  obtain ⟨rfl,eq⟩ := join_inj e
  exact eq

theorem claimOfHeader (p : header (Increment.approval C) usual k d) :
    Provable (Increment.theory C) (claim k) := by
  obtain ⟨v,_,h,e⟩ := (Increment.read_approval C usual k d).mp p
  have eq := quoteOnly (hit_iff.mp ⟨d,h⟩)
  rw [eq,finish_nat] at e
  exact (Increment.checker C [claim k]).mp (ofHorn_hit.mp ⟨d,e⟩)

theorem notRejected (f : Frame M w) (k : Nat) (ρ : Fin n → D) :
    ¬ Sat M (cons (f.numeral k).val ρ) (reject k) := by
  induction k generalizing n with
  | zero =>
    rw [reject,sat_neg,satEmpty]
    exact fun h => h f.emp
  | succ k ih =>
    intro r
    rw [reject,Sat] at r
    have e := r (f.numeral k).val
    rw [Sat,sat_neg,satNext f.ext] at e
    exact ih _ (e.resolve_left fun a => a (f.follows _))

theorem fromClaim (a : SetLogic.Pure C) (p : Provable (Increment.theory C) (claim (Action.compile q))) :
    Provable (Increment.theory C) (PR.WF q) := by
  apply complete_extensional (.base .extAx) (Increment.pure a) (pure_wf q)
  intro D M e t
  letI : Nonempty D := (Increment.base_kp t).nonempty
  apply (wf_arithmetic (Increment.base_kp t) e q).mpr
  intro w f
  let k := Action.compile q
  let x := f.numeral k
  have h := SetLogic.sound t p
  rw [TrueIn,claim,Sat] at h
  have b := h x.val
  rw [Sat] at b
  obtain ⟨G,g⟩ := f.ops_graph
  have l := Action.use_L (b.resolve_left (notRejected f k _)) f f.ops
    rfl rfl f.pair_law G g x.property
  exact Action.read_induction (f:=f) ⟨rfl,rfl,g⟩ f.pair_law q l

theorem approved (a : SetLogic.Pure C) (q : PR 2) :
    Provable (Increment.theory C) (PR.WF q) ↔
      ∃ d, header (Increment.approval C) usual (Action.compile q) d := by
  refine ⟨fun p => ?_,fun ⟨_,p⟩ => fromClaim a (claimOfHeader p)⟩
  obtain ⟨d,h⟩ := Increment.eventual_permit (Increment.claim_of a p)
  exact ⟨d,h d (Nat.le_refl _)⟩

theorem exactEdge (a : SetLogic.Pure C) (q : PR 2) (y x : Nat) :
    twice (PR.holds (master C)) (point q y) (point q x) ↔
      Provable (Increment.theory C) (PR.WF q) ∧ PR.holds q y x := by
  refine ⟨fun h => ⟨?_,decode h⟩,fun ⟨p,g⟩ => (direct a p _ _).mp g⟩
  apply (approved a _).mpr
  obtain ⟨z,_,h⟩ := h
  unfold point at h
  rw [address] at h
  obtain ⟨_,d,_,⟨_,falsum,_⟩|⟨_,p,_⟩⟩ := previousRow h
  · exact False.elim (falsum rfl)
  · exact ⟨d,p⟩

end Stratification.FiniteBounds.Ribbon

/-! One fixed displayed proof per stage suffices after the indicated
uniform change of graph. A lower level fails even with arbitrary
finite nonempty paths in arbitrary PR target graphs. -/
namespace Stratification.FiniteBounds.Ribbon
open IIR SetLogic SetLogic.PR MahloDomains
open IIR.RecursiveMahlo (add stage KPM)
variable {m n : Nat} {p q : PR 2}

def reflects (r q : PR 2) := ∀ y x, PR.holds q y x ↔
  twice (PR.holds r) (point q y) (point q x)

def below (r q : PR 2) := Tracks (PR.holds q) (PR.holds r) ∧ reflects r q

theorem allEdges (m : Nat) (q : PR 2) (y x : Nat) :
    twice (PR.holds (graph m)) (point q y) (point q x) ↔
      Provable (Thin.theory m) (PR.WF q) ∧ PR.holds q y x :=
  exactEdge (Thin.pure _) q y x

theorem simulated (p : Provable (Thin.theory m) (PR.WF q)) : below (graph m) q := by
  refine ⟨?_,direct (Thin.pure _) p⟩
  let Q := fun i j => ∃ d, series q i d = j
  refine ⟨Q,⟨_,0,rfl⟩,?_⟩
  rintro i _ ⟨d,rfl⟩ j h
  obtain ⟨s,_,e⟩ := move (Thin.pure _) p h
  exact ⟨_,e d,s,rfl⟩

theorem uncharged (q : PR 2) (m : Nat) (a : AnyBook m q) : below (graph m) q :=
  simulated ((steps m q).1 a)

theorem strictIncrease (m : Nat) : below (graph (m+1)) (graph m) ∧
    ¬Sim (PR.holds (graph (m+1))) (PR.holds (graph m)) := by
  have g := fromTails ((steps m _).2.2.1 (installed m))
  exact ⟨simulated g,noSimulation g⟩

theorem lifts {R S : Nat → Nat → Prop} (p : Tracks R S) : Sim R S := by
  obtain ⟨Q,h,r⟩ := p
  refine ⟨Q,h,fun i j a k b => ?_⟩
  obtain ⟨v,u,e⟩ := r i j a k b
  exact ⟨v,.one u,e⟩

theorem cannotMove (m : Nat) (q : PR 2) (a : AnyBook m q) :
    ¬Tracks (PR.holds (graph m)) (PR.holds q) :=
  fun t => price a (lifts t)

end Stratification.FiniteBounds.Ribbon

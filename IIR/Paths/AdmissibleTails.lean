module

public import IIR.Paths.Thresholds

@[expose] public section

set_option autoImplicit false

/-! Each extra admissible domain above a fixed nonempty Mahlo
chain contains the preceding witness. Both domains are available
before reading any program or progressive subset. -/
namespace Stratification.FiniteBounds.Above
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo MahloDomains
variable {D : Type} {M : Model D} {a d w : D} {i j k l n : Nat} {C : F 0} {Γ : Seq l}

def rung (i n : Nat) := Increment.theory (Tails.request i n)

theorem pure (i n : Nat) : SetLogic.Pure (Tails.request i n) := .some (Tails.matrix i n).pure

theorem domain (r : admissible M d) (z : M.mem a d) (t : Sat M (one a) (Tails.tower i n)) :
    Models (onDomain M d) (rung i n) := by
  have h : Section.closed M (fun x => M.mem x d) := fun _ _ g e => r.1 g e
  intro F b
  cases b with
  | base c => exact r.2 c
  | step => exact ⟨⟨a,z⟩,(Section.sameOne h ⟨a,z⟩ (Tails.matrix i n)).mpr t⟩

theorem two (u : KPRules M) (g : TrueIn M (Tails.request i (n+1))) :
    ∃ d a, M.mem a d ∧ Interior M a Seven.table ∧ Interior M d Seven.table ∧
      Models (onDomain M d) (rung i n) := by
  have t := (kp_rules _).mpr u
  obtain ⟨d,r,a,z,h⟩ := (Tails.read t i (n+1)).mp g
  exact ⟨d,a,z,(Section.top h).interior _,r.interior _,domain r z ((Tails.entry t i n a).mpr h)⟩

theorem admitNext (i n : Nat) (c : SetLogic.Pure C)
    (v : Provable (rung i n) C) :
    Provable (rung i (n+1)) (PR.WF (Scale.schedule C)) := by
  apply Increment.in_theory (pure i (n+1)) _
  intro D M w f g
  obtain ⟨d,a,z,p,r,t⟩ := two f.kp g
  letI : Nonempty {x // M.mem x d} := ⟨⟨a,z⟩⟩
  exact Browse.realize f (Ribbon.certify f (paid f z p r c
    ((true_domain ..).mp (SetLogic.sound t v))))

theorem zeroStage (i : Nat) : SetLogic.Deriv (stage i) Γ ↔ SetLogic.Deriv (rung i 0) Γ := by
  constructor
  · intro p
    apply p.replace
    intro _ c
    cases c with
    | base b => exact ax_theorem (.base b)
    | levels L =>
      apply complete
      intro N t
      exact (exactStage i).mpr ⟨fun _ a => t (.base a),
        (exactHeight (fun _ a => t (.base a)) i).mp (t .step)⟩ (.levels L)
  · intro p
    apply p.replace
    intro _ c
    cases c with
    | base b => exact ax_theorem (.base b)
    | step => exact ax_theorem (.levels Fstar)

theorem original (i : Nat) :
    Provable (rung i 1) (PR.WF (Scale.mesh 0 (i+1))) :=
  admitNext i 0 (Intervals.pure 0 (i+1))
    ((zeroStage i).mp ((Scale.asStage i).mpr (ax_theorem .step)))

end Stratification.FiniteBounds.Above

/-! The exact order of each fixed admissible tail is certified as
soon as the next admissible is present. The union is the external
scheme of all finite tails. -/
namespace Stratification.FiniteBounds.Above
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo MahloDomains
variable {D : Type} {M : Model D} {a d w : D} {i j k l n : Nat} {C : F 0} {Γ : Seq l}

theorem includeAll (p : SetLogic.Deriv (rung i n) Γ) : SetLogic.Deriv (Tails.Theory i) Γ := by
  apply p.replace
  intro _ r
  cases r with
  | base k => exact ax_theorem (.base k)
  | step => exact ax_theorem (.top n)

theorem increase (b : k ≤ n) (p : SetLogic.Deriv (rung i k) Γ) : SetLogic.Deriv (rung i n) Γ := by
  apply p.replace
  intro _ c
  cases c with
  | base h => exact ax_theorem (.base h)
  | step =>
    apply complete
    intro N t
    have l : Models N KP := fun _ a => t (.base a)
    obtain ⟨d,z⟩ := (Tails.read l i n).mp (t .step)
    exact (Tails.read l i k).mpr (Finite.Tower.shorten z b)

theorem fragment (p : SetLogic.Deriv (Tails.Theory i) Γ) : ∃ n, SetLogic.Deriv (rung i n) Γ := by
  obtain ⟨n,c⟩ := Tails.bound p
  refine ⟨n,c.replace ?_⟩
  intro _ h
  cases h with
  | base k => exact ax_theorem (.base k)
  | top b => exact increase b (ax_theorem .step)

theorem trust (i n : Nat) : Reliable (rung i n) :=
  fun _ h => Ribbon.rel (i+1) _ ⟨h.1,fromTails (includeAll h.2)⟩

def limit (i n : Nat) := Scale.schedule (Tails.request i n)
theorem linear (i n : Nat) : Line.Strict (PR.holds (limit i n)) := Scale.law _
theorem sound (i n : Nat) : WellFounded (PR.holds (limit i n)) :=
  Scale.soundLine (pure i n) (trust i n)

theorem matching (i n : Nat) :
    lineType (limit i n) (linear i n) (sound i n) = o (rung i n) :=
  Scale.exactly (pure i n) (sound i n)

theorem follows (i n : Nat) : Provable (rung i (n+1)) (PR.WF (limit i n)) :=
  admitNext i n (pure i n) (ax_theorem .step)

theorem grows (i n : Nat) : o (rung i n) < o (rung i (n+1)) := by
  rw [← matching i n]
  exact Scale.below (pure i (n+1)) (trust i (n+1)) (q:=limit i n) ⟨linear i n,follows i n⟩

theorem optimum (i n j : Nat) :
    Provable (rung i j) (PR.WF (limit i n)) ↔ n < j := by
  refine ⟨fun p => Nat.lt_of_not_ge (fun l => ?_),fun h => increase h (follows i n)⟩
  exact Scale.escapes (pure i n) (trust i n) (increase l p)

theorem top (i : Nat) : o (Tails.Theory i) = sup (fun n => o (rung i n)) := by
  apply le_antisymm
  · apply o_le
    intro q g w
    obtain ⟨n,p⟩ := fragment g.2
    exact le_trans (line_le ⟨g.1,p⟩ w) (le_sup (fun n => o (rung i n)) n)
  · exact sup_le fun _ => Increment.relation fun _ => includeAll

theorem less (i n : Nat) : o (rung i n) < o (Tails.Theory i) :=
  lt_of_le (grows i n) (Increment.relation fun _ => includeAll)

theorem above (i : Nat) : o (stage i) < o (Tails.Theory i) := by
  rw [RecursiveMahlo.compare (fun _ => zeroStage i)]
  exact less i 0

end Stratification.FiniteBounds.Above

/-!
# One prescribed bottom condition, admissible domains above it

Each line carries an index in the ground model. At the empty index the line
must pass a fixed bounded test. Any other line only checks the seven clauses
and the availability of earlier lines, using membership between domains.
-/
namespace Stratification.Charts
open SetLogic Seven.Graph Seven.Recode Formula SetLogic.Rank
variable {D : Type} {M : Model D} {n : Nat} {S d x w : D} {A : F 1}

def entry (A : F 1) : F 2 :=
  .and (inside 0 Seven.table) (imp (PR.Arith.Empty 1) (ren (fun _ => 0) A))

theorem valid (a : Matrix A) : Matrix (entry A) :=
  .both (matrix_inside ..) (PR.Arith.mImp PR.Arith.mEmpty (a.rename _))

theorem readEntry (A : F 1) (M : Model D) (d x : D) :
    Sat M (two d x) (entry A) ↔
      Interior M d Seven.table ∧ (empty M.mem x → Sat M (one d) A) := by
  rw [entry,Sat,sat_inside,sat_imp,PR.Arith.satEmpty,sat_ren]
  have e : two d x ∘ (fun _ : Fin 1 => 0) = one d :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [e]
  exact Iff.rfl

def Item (A : F 1) (M : Model D) (S d x : D) :=
  Sat M (two d x) (entry A) ∧
    ∀ c, M.mem c x → ∃ u, M.mem u d ∧ row M.mem S u c

def Chart (A : F 1) (M : Model D) (S : D) :=
  ∀ r, M.mem r S → parts M.mem r (Item A M S)

def Exhibit (A : F 1) (M : Model D) (x y : D) :=
  ∃ d, M.mem d y ∧ ∃ S, M.mem S y ∧ Chart A M S ∧ row M.mem S d x

def Stack (A : F 1) (M : Model D) (w b : D) :=
  Origin.Omega M w ∧ ∀ x, M.mem x w → ∃ y, M.mem y b ∧ Exhibit A M x y

def dChart (a : Matrix A) : Defines .bounded (n := 1)
    (fun _ M ρ => Chart A M (ρ 0)) := by
  unfold Chart
  apply Defines.ball (.var 0)
  unfold Formula.enter
  apply dParts (p := fun _ M ρ => Item A M (ρ 1)) (.var 0)
  unfold unpacked Item
  repeat' first | apply dTwo (valid a) | apply dRow | formula_step

def atChart (a : Matrix A) {v : Val n} (x : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => Chart A M (v D M ρ)) :=
  ((dChart a).place (one x.pos)).change (fun _ _ _ => by rw [x.read]; rfl)

def dExhibit (a : Matrix A) : Defines .bounded (n := 2)
    (fun _ M ρ => Exhibit A M (ρ 1) (ρ 0)) := by
  unfold Exhibit
  repeat' first | apply atChart a | apply dRow | formula_step

def dStack (a : Matrix A) : Defines .bounded (n := 2)
    (fun _ M ρ => Stack A M (ρ 1) (ρ 0)) := by
  unfold Stack
  formula_step
  · exact at1 (P := fun _ => Origin.Omega) (Origin.dOmega .bounded) (.var 1)
  unfold Exhibit
  repeat' first | apply atChart a | apply dRow | formula_step

def sentence (a : Matrix A) : F 0 := .ex (.ex (dStack a).form)

theorem pure (a : Matrix A) : Pure (sentence a) := .some (.some (dStack a).valid.pure)

theorem meaning (a : Matrix A) (e : Extensional M) :
    TrueIn M (sentence a) ↔ ∃ w b, Stack A M w b :=
  exists_congr fun w => exists_congr fun b => (dStack a).spec M e (two b w)

theorem get (g : Chart A M S) (e : Extensional M) (r : row M.mem S d x) :
    Item A M S d x := by
  obtain ⟨t,i,o⟩ := r
  obtain ⟨x,y,f,j⟩ := g t i
  obtain ⟨rfl,rfl⟩ := unpair e o f
  exact j

theorem down (f : PR.Frame M w) (g : Chart A M S) (i : Nat)
    (r : row M.mem S d (f.numeral i).val) :
    Finite.Tower M (fun y => Sat M (one y) A) (fun y => Interior M y Seven.table) i d := by
  induction i generalizing d with
  | zero => exact ((readEntry ..).mp (get g f.ext r).1).2 f.emp
  | succ i ih =>
    obtain ⟨p,t⟩ := get g f.ext r
    obtain ⟨z,v,u⟩ := t _ (f.correct.next (f.numeral i)).1
    exact ⟨((readEntry ..).mp p).1,z,v,ih u⟩

theorem layers (a : Matrix A) (f : PR.Frame M w) (p : TrueIn M (sentence a)) (i : Nat) :
    ∃ d, Finite.Tower M (fun y => Sat M (one y) A)
      (fun y => Interior M y Seven.table) i d := by
  obtain ⟨v,b,z,t⟩ := (meaning a f.ext).mp p
  obtain rfl := Origin.omega_unique f.kp f.ext z ((Origin.natural_iff f.kp f.ext).mp f.nat)
  obtain ⟨_,_,d,_,_,_,c,r⟩ := t _ (f.numeral i).property
  exact ⟨d,down f c i r⟩

end Stratification.Charts

/-!
# Internal tower charts at arbitrary set indices

KP collection is used for all predecessors of a set. We merge only
charts which passed the bounded test. At a nonempty index we ask once
for a transitive admissible cover of all the selected witnesses.
-/
namespace Stratification.Charts
open SetLogic Seven.Graph Seven.Recode Formula IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {S V d x w : D} {A : F 1}

def Seed (A : F 1) (M : Model D) :=
  ∃ d, Interior M d Seven.table ∧ Sat M (one d) A

theorem grow (p : Item A M S d x) (i : sub M.mem S V) : Item A M V d x := by
  refine ⟨p.1,fun z m => ?_⟩
  obtain ⟨u,v,r,b,g⟩ := p.2 z m
  exact ⟨u,v,r,i r b,g⟩

theorem gather (a : Matrix A) (k : KPRules M) (e : Extensional M) (b : D) :
    ∃ V, Chart A M V ∧ ∀ S, M.mem S b → Chart A M S → sub M.mem S V := by
  obtain ⟨s,f⟩ := (dChart a).sep k e Fin.elim0 b
  obtain ⟨u,g⟩ := (kp_valid k).exact_union s
  have inc (y : D) (i : M.mem y s) : sub M.mem y u :=
    fun z m => (g z).mpr ⟨y,i,m⟩
  refine ⟨u,?_,fun t m c => inc t ((f t).mpr ⟨m,c⟩)⟩
  intro z m
  obtain ⟨y,i,j⟩ := (g z).mp m
  obtain ⟨h,l,p,q⟩ := (show Chart A M y from ((f y).mp i).2) z j
  exact ⟨h,l,p,grow q (inc y i)⟩

theorem append (k : KPRules M) (e : Extensional M)
    (g : Chart A M S) (p : Item A M S d x) : ∃ y, Exhibit A M x y := by
  obtain ⟨r,o⟩ := (kp_valid k).make_ordered d x
  obtain ⟨V,i⟩ := Horn.insert_rule k r S
  have j : sub M.mem S V := fun z m => (i z).mpr (.inl m)
  obtain ⟨y,m,t⟩ := k.pair d V
  refine ⟨y,d,m,V,t,?_,r,(i r).mpr (.inr (.refl ..)),o⟩
  intro z f
  rcases (i z).mp f with u | u
  · obtain ⟨l,b,w,h⟩ := g z u
    exact ⟨l,b,w,grow h j⟩
  · obtain rfl := rep e u
    exact ⟨d,x,o,grow p j⟩

theorem collect (a : Matrix A) (k : KPRules M) (e : Extensional M) (x : D)
    (g : ∀ z, M.mem z x → ∃ y, Exhibit A M z y) :
    ∃ b, ∀ z, M.mem z x → ∃ y, M.mem y b ∧ Exhibit A M z y := by
  have q (z y : D) := (dExhibit a).spec M e (two y z)
  obtain ⟨b,p⟩ := k.col (dExhibit a).form (dExhibit a).valid Fin.elim0 x fun z i => by
    obtain ⟨y,h⟩ := g z i
    exact ⟨y,(q z y).mpr h⟩
  refine ⟨b,fun z i => ?_⟩
  obtain ⟨y,j,h⟩ := p z i
  exact ⟨y,j,(q z y).mp h⟩

theorem step (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (lim : TrueIn M (cover Seven.table)) (s : Seed A M) (x : D)
    (g : ∀ z, M.mem z x → ∃ y, Exhibit A M z y) : ∃ y, Exhibit A M x y := by
  by_cases m : empty M.mem x
  · obtain ⟨d,i,t⟩ := s
    exact append k e (S := x) (fun z p => (m z p).elim)
      (d := d) ⟨(readEntry ..).mpr ⟨i,fun _ => t⟩,fun z p => (m z p).elim⟩
  obtain ⟨b,p⟩ := collect a k e x g
  obtain ⟨d,i,t⟩ := (coverage _).mp lim b
  obtain ⟨S,c,j⟩ := gather a k e d
  apply append k e c (d := d)
  refine ⟨(readEntry ..).mpr ⟨t,fun h => (m h).elim⟩,?_⟩
  intro z h
  obtain ⟨y,v,u,r,U,w,l,o,q,b⟩ := p z h
  have yd := t.trans i v
  exact ⟨u,t.trans yd r,o,j U (t.trans yd w) l o q,b⟩

def dHas (a : Matrix A) : Defines .unbounded (n := 1)
    (fun _ M ρ => ∃ y, Exhibit A M (ρ 0) y) := Defines.ex (dExhibit a).weaken

theorem all (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (lim : TrueIn M (cover Seven.table)) (s : Seed A M) :
    ∀ x, ∃ y, Exhibit A M x y :=
  (dHas a).induction k e Fin.elim0 (step a k e lim s)

theorem stack (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (lim : TrueIn M (cover Seven.table)) (s : Seed A M) :
    ∃ w b, Stack A M w b := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨b,g⟩ := collect a k e w (fun z _ => all a k e lim s z)
  exact ⟨w,b,o,g⟩

theorem capture (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (lim : TrueIn M (cover Seven.table)) (s : Seed A M) :
    TrueIn M (Increment.next (sentence a)) := by
  obtain ⟨w,b,t⟩ := stack a k e lim s
  apply (Increment.read ..).mpr
  intro x
  obtain ⟨y,i,j⟩ := k.pair w b
  obtain ⟨z,v,r⟩ := k.pair x y
  obtain ⟨d,h,p⟩ := (coverage _).mp lim z
  refine ⟨d,p.trans h v,p,(true_domain ..).mp ?_⟩
  let w' : {u // M.mem u d} := ⟨w,p.trans (p.trans h r) i⟩
  let b' : {u // M.mem u d} := ⟨b,p.trans (p.trans h r) j⟩
  exact (meaning a (ext_domain e p.trans)).mpr ⟨w',b',
    (absolute (dStack a) e p.trans (two b' w')).mpr t⟩

end Stratification.Charts

/-!
# The gap below one more admissible cover

The number i is the number of Mahlo membership edges, so the bottom
condition calls for exactly i+1 recursively Mahlo domains.
-/
namespace Stratification.Charts
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {d : D}

def statement (i : Nat) := sentence (FiniteTarget.matrix i)
def middle (i : Nat) := Increment.theory (statement i)
def bound (i : Nat) := Increment.order (statement i)

theorem pureStatement (i : Nat) : SetLogic.Pure (statement i) := pure _

theorem fullSeed (t : Models M (add KPl (n+1))) : Seed (FiniteTarget.layers n) M := by
  obtain ⟨x,p⟩ := (FiniteTarget.meaning ..).mp (to_old n (t (.layers rfl fixedPart)))
  refine ⟨x,?_,(FiniteTarget.read ..).mpr p⟩
  cases n with
  | zero => exact p.1
  | succ _ => exact p.1.1

theorem covering (i : Nat) : Provable (add KPl (i+1)) (Increment.next (statement i)) := by
  apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ c => KPl.pure c) _)
    (Increment.pure_next (pureStatement _))
  intro D M e t
  have k := (kp_rules _).mp (show Models M KP from fun _ a => t (.base (.base a)))
  exact capture _ k e (t (.base (.limit Seven.table))) (fullSeed t)

theorem paid (i : Nat) : L (add KPl (i+1)) (bound i) := by
  refine ⟨Increment.ordered _,(Increment.from_next (pureStatement i)).replace ?_⟩
  intro C c
  cases c with
  | base g => exact ax_theorem (.base (.base g))
  | step => exact covering i

theorem founded (i : Nat) : WellFounded (PR.holds (bound i)) :=
  FiniteTarget.reliable _ ⟨(paid i).1,in_bundle
    (lift_stage (proof_up (mono weaker (paid i).2)))⟩

theorem strict (i : Nat) : o (middle i) < o (add KPl (i+1)) :=
  gap _ (paid i) (Increment.top _) (Increment.includes (pureStatement i)) (founded i)

theorem external (t : Models M (middle n)) (e : Extensional M) (i : Nat) :
    ∃ d, Finite.Tower M (chain M (mahlo M) n) (admissible M) i d := by
  have k := Increment.base_kp t
  obtain ⟨w,o⟩ := Origin.has_natural k e
  let f : PR.Frame M w := ⟨k,e,o⟩
  obtain ⟨x,j⟩ := layers (FiniteTarget.matrix n) f (t .step) i
  refine ⟨x,Finite.Tower.map (fun _ g => ?_) (fun _ g => ⟨g.trans,Seven.all_KP k e g⟩) j⟩
  exact chain.map (fun _ y => (domain_iff k e).mp y)
    ((nested ..).mpr ((FiniteTarget.read ..).mp g))

theorem via {B : AxSet} {i : Nat}
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M KP →
      (∀ j, ∃ d, Finite.Tower M (chain M (mahlo M) i) (admissible M) j d) → Models M B)
    (q : PR 2) (p : Provable B (PR.WF q)) : Provable (middle i) (PR.WF q) := by
  apply complete_extensional (.base .extAx) (Increment.pure (pureStatement i)) (PR.pure_wf q)
  intro D M e t
  have k : Models M KP := fun _ c => t (.base c)
  letI := ((kp_rules _).mp k).nonempty
  exact SetLogic.sound (h M e k (external t e)) p

theorem strictFor {B : AxSet} {i : Nat}
    (h : ∀ {D : Type} (M : Model D), Extensional M → Models M KP →
      (∀ j, ∃ d, Finite.Tower M (chain M (mahlo M) i) (admissible M) j d) → Models M B) :
    o B < o (add KPl (i+1)) :=
  le_lt (Increment.relation (via h)) (strict i)

end Stratification.Charts

/-! Exact thresholds for the fixed mesh program when the ambient
theory allows only finitely many admissibles over its Mahlo members.
No admissible cover at arbitrary parameters is supplied by those axioms. -/
namespace Stratification.FiniteBounds.Above
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo MahloDomains
variable {D : Type} {M : Model D} {a d w : D} {i j k l n : Nat} {C : F 0} {Γ : Seq l}

theorem location (i : Nat) :
    o (stage i) < o (Tails.Theory i) ∧
    o (Tails.Theory i) < o (add KPl (i+1)) ∧
    o (add KPl (i+1)) < o (Thin.theory (i+1)) ∧
    o (Thin.theory (i+1)) < o (add KPM (i+1)) ∧
    o (add KPM (i+1)) < o (stage (i+1)) := by
  obtain ⟨_,_,_,a,b⟩ := Intervals.placement i
  exact ⟨above i,Charts.strictFor (i:=i) (fun _ _ k h => (Tails.meaning i).mpr ⟨k,h⟩),
    a,b,cap_strict _⟩

theorem historical :
    o KPM < o (stage 0) ∧ o (stage 0) < o Finite.Theory ∧
    o Finite.Theory < o (add KPl 1) := by
  rw [← Tails.finiteValue,Tails.value]
  exact ⟨RecursiveMahlo.first,(location 0).1,(location 0).2.1⟩

theorem atTail (j m i : Nat) :
    Provable (Tails.Theory i) (PR.WF (Scale.mesh j m)) ↔
      m < i+1 ∨ m = i+1 ∧ j = 0 := by
  constructor
  · intro p
    exact (Scale.atLimit j m (i+1)).mp (RecursiveMahlo.mono
      (fun a => Limits.larger false a) ((Tails.weakCodes i _).mpr p))
  · rintro (l|⟨rfl,rfl⟩)
    · exact (steps i _).2.2.1 ((Scale.atStage j m i).mpr (Nat.le_of_lt_succ l))
    · exact includeAll (original i)

theorem atRung (j m i n : Nat) :
    Provable (rung i n) (PR.WF (Scale.mesh j m)) ↔
      m < i+1 ∨ m = i+1 ∧ j = 0 ∧ 0 < n := by
  cases n with
  | zero =>
    refine (zeroStage i).symm.trans ((Scale.atStage j m i).trans ?_)
    omega
  | succ n =>
    refine ⟨fun p => ?_,?_⟩
    · have := (atTail j m i).mp (includeAll p)
      omega
    · rintro (l|⟨rfl,rfl,_⟩)
      · exact increase (Nat.zero_le _) ((zeroStage i).mp
          ((Scale.atStage j m i).mpr (Nat.le_of_lt_succ l)))
      · exact increase (Nat.succ_le_succ (Nat.zero_le _)) (original i)

theorem nextRow {q : PR 2} (l : i < j) (p : Provable (Tails.Theory i) (PR.WF q)) :
    Provable (stage j) (PR.WF q) :=
  (same_stage j _).mpr (FiniteTarget.step l ((same_stage (i+1) _).mp
    ((steps (i+1) _).2.1 (fromTails p))))

theorem dominates {q : PR 2} (l : i < j) (p : Provable (rung i n) (PR.WF q)) :
    Provable (rung j k) (PR.WF q) :=
  increase (Nat.zero_le _) ((zeroStage j).mp (nextRow l (includeAll p)))

theorem grid (i n j k : Nat) :
    Provable (rung j k) (PR.WF (limit i n)) ↔ i < j ∨ i = j ∧ n < k := by
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact iff_of_true (dominates l (follows i n)) (.inl l)
  · exact (optimum i n k).trans (by omega)
  · exact iff_of_false (fun p => Nat.lt_irrefl n ((optimum i n n).mp
      (dominates l p))) (by omega)

theorem lex (i n j k : Nat) :
    o (rung i n) < o (rung j k) ↔ i < j ∨ i = j ∧ n < k := by
  have lift (i n j k : Nat) (h : i < j ∨ i = j ∧ n < k) :
      o (rung i n) < o (rung j k) := by
    rw [← matching i n]
    exact Scale.below (pure j k) (trust j k) (q:=limit i n)
      ⟨linear i n,(grid i n j k).mpr h⟩
  refine ⟨fun h => ?_,lift i n j k⟩
  apply Classical.byContradiction
  intro g
  by_cases a : j < i ∨ j = i ∧ k < n
  · exact lt_not_ge.mp h (lt_le (lift j k i n a))
  obtain ⟨rfl,rfl⟩ : i = j ∧ n = k := by omega
  exact irrefl _ h

theorem atOther (i n j : Nat) :
    Provable (Tails.Theory j) (PR.WF (limit i n)) ↔ i ≤ j := by
  constructor
  · intro p
    obtain ⟨k,e⟩ := fragment p
    have := (grid i n j k).mp e
    omega
  · intro h
    exact includeAll ((grid i n j (n+1)).mpr (by omega))

end Stratification.FiniteBounds.Above

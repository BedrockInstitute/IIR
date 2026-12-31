module

public import IIR.Profiles.Verification

@[expose] public section

set_option autoImplicit false

namespace MahloDomains.Extra

section
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo

section
/-!
# Replacing an ambient KP model by one more admissible member

The original model only needs an admissible member to carry the rank
comparison.  No recursive Mahlo assumption is used in this step.
-/
def put (A : F 1) : F 1 :=
  .and (inside 0 Seven.table) (bex 0 (ren (fun _ => 0) A))

theorem bounded {A : F 1} (u : Matrix A) : Matrix (put A) :=
  .both (matrix_inside ..) (.some (u.rename _))

inductive Ground (A : F 1) : AxSet where
  | basic {C} : KP C → Ground A C
  | grant : Ground A (.ex A)

inductive Outside (A : F 1) : AxSet where
  | basic {C} : Floor.Theory C → Outside A C
  | grant : Outside A (.ex (put A))

variable {D : Type} {M : Model D} {h : D} {A : F 1}

theorem coordinates (x : {z // M.mem z h}) : Subtype.val ∘ one x = one x.val :=
  funext fun i => Fin.cases rfl (fun t => Fin.elim0 t) i

theorem get (v : Models M Floor.Theory) (a : Matrix A) :
    Sat M (one h) (put A) ↔
    Transitive M h ∧ Models (onDomain M h) (Ground A) := by
  rw [put,Sat,sat_inside,Floor.admits v,sat_bex]
  constructor
  · rintro ⟨⟨s,k⟩,x,r,m⟩
    refine ⟨s,?_⟩
    intro C t
    cases t with
    | basic u => exact k u
    | grant =>
      refine ⟨⟨x,r⟩,?_⟩
      rw [sat_ren] at m
      have u : cons x (one h) ∘ (fun _ : Fin 1 => 0) = one x :=
        funext fun i => Fin.cases rfl (fun t => Fin.elim0 t) i
      rw [u] at m
      rw [sat_domain,coordinates]
      exact (a.absolute s (ρ := one x) (fun i => Fin.cases r (fun j => Fin.elim0 j) i)).mpr m
  · rintro ⟨s,k⟩
    obtain ⟨x,g⟩ := k .grant
    refine ⟨⟨s,fun _ u => k (.basic u)⟩,x.val,x.property,?_⟩
    rw [sat_ren]
    have u : cons x.val (one h) ∘ (fun _ : Fin 1 => 0) = one x.val :=
      funext fun i => Fin.cases rfl (fun t => Fin.elim0 t) i
    rw [u]
    have z := (sat_domain M h (one x) A).mp g
    rw [coordinates] at z
    exact (a.absolute s (ρ := one x.val)
      (fun i => Fin.cases x.property (fun j => Fin.elim0 j) i)).mp z

def Room (A : F 1) :=
  ∀ {X : Type} {N : Model X}, Extensional N → Models N (Ground A) →
    ∃ d, Interior N d Seven.table

theorem ramp {q : PR 2} (e : Extensional M) (v : Models M Floor.Theory)
    (t : Transitive M h) (k : Models (onDomain M h) KP)
    (u : ∃ d, Interior (onDomain M h) d Seven.table)
    (p : TrueIn (onDomain M h) (WF q)) : TrueIn M (WF q) := by
  have l := ext_domain e t
  have g := (kp_rules _).mp k
  obtain ⟨w,i⟩ := Origin.has_natural g l
  let f : Frame (onDomain M h) w := ⟨g,l,i⟩
  obtain ⟨_,z⟩ := u
  have o := (wf_arithmetic g l q).mp p w f
  obtain ⟨_,_,j,r,s⟩ := Signed.program f z o
  exact (Mixed.exact e v t f q).mpr fun E _ => Signed.useRecord e v t j r s E

end

section
/-! Uniform same-code comparison with one additional top set. -/
variable {D : Type} {M : Model D} {A : F 1} {C : F 0}

theorem valid (p : Matrix A) (a : Ground A C) : Pure C := by
  cases a with
  | basic r => exact r.pure
  | grant => exact .some p.pure

theorem validOut (p : Matrix A) (a : Outside A C) : Pure C := by
  cases a with
  | basic r => exact Floor.valid r
  | grant => exact .some (bounded p).pure

theorem extModel (a : Matrix A) (e : Extensional M) (k : Models M (Ground A)) :
    Models (Shift.extra M) (Outside A) := by
  have f := Shift.floor e ((kp_rules _).mp (fun _ r => k (.basic r)))
  intro C h
  cases h with
  | basic r => exact f r
  | grant => exact ⟨none,(get f a).mpr ⟨Shift.trans M,Shift.inherits k⟩⟩

theorem lift (a : Matrix A) (c : Pure C)
    (t : ∀ {D : Type} {M : Model D} {h : D}, Extensional M → Models M Floor.Theory →
      Transitive M h → Models (onDomain M h) (Ground A) →
      TrueIn (onDomain M h) C → TrueIn M C)
    (p : Provable (Ground A) C) : Provable (Outside A) C := by
  apply complete_extensional (.basic .extensional) (fun _ r => validOut a r) c
  intro X N e y
  have b : Models N Floor.Theory := fun _ r => y (.basic r)
  obtain ⟨d,m⟩ := y .grant
  obtain ⟨u,k⟩ := (get b a).mp m
  letI := ((kp_rules _).mp (fun _ r => k (.basic r))).nonempty
  exact t e b u k (sound k p)

theorem drop (a : Matrix A) (c : Pure C)
    (t : ∀ {D : Type} {M : Model D}, Extensional M → KPRules M →
      TrueIn (Shift.extra M) C → TrueIn M C)
    (p : Provable (Outside A) C) : Provable (Ground A) C := by
  apply complete_extensional (.basic .extAx) (fun _ h => valid a h) c
  intro X N e k
  exact t e ((kp_rules _).mp fun _ r => k (.basic r)) (sound (extModel a e k) p)

theorem same (a : Matrix A) (w : Room A) (q : PR 2) :
    Provable (Outside A) (WF q) ↔ Provable (Ground A) (WF q) :=
  ⟨drop a (pure_wf q) Shift.recover, lift a (pure_wf q)
    fun e b t k => ramp e b t (fun _ r => k (.basic r)) (w (ext_domain e t) k)⟩

theorem search (a : Matrix A) (q : PR 2) :
    Provable (Outside A) («Π₂» q) ↔ Provable (Ground A) («Π₂» q) := by
  refine ⟨drop a (pure_search q) ?_, lift a (pure_search q) ?_⟩
  · intro X N e l m
    exact (Shift.on_sentence N _).mp ((Mixed.move (Shift.ext e l) (Shift.floor e l)
      (Shift.trans N) ((kp_rules _).mp (Shift.inherits ((kp_rules _).mpr l))) q).mp m)
  · intro X N h e b t k
    exact (Mixed.move e b t ((kp_rules _).mp (fun _ r => k (.basic r))) q).mpr

theorem ordinal (a : Matrix A) (w : Room A) : o (Outside A) = o (Ground A) :=
  le_antisymm (Increment.relation fun q => (same a w q).mp)
    (Increment.relation fun q => (same a w q).mpr)

end

end

section
/-!
# An ordinary admissible tail with a bounded induction parent
Each external choice of length already works, before taking the union.
-/
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo Stratification.Finite

abbrev One (i n : Nat) := Ground (Tails.tower i n)
abbrev Less (i n : Nat) := Outside (Tails.tower i n)

theorem room (i n : Nat) : Room (Tails.tower i n) := by
  intro D M _ k
  have b : Models M KP := fun _ a => k (.basic a)
  obtain ⟨d,t⟩ := (Tails.read b i n).mp (k .grant)
  exact ⟨d,(Section.top t).interior _⟩

theorem oneCode (i n : Nat) (q : PR 2) :
    Provable (Less i n) (WF q) ↔ Provable (One i n) (WF q) :=
  same (Tails.matrix i n) (room i n) q

theorem oneSearch (i n : Nat) (q : PR 2) :
    Provable (Less i n) («Π₂» q) ↔ Provable (One i n) («Π₂» q) :=
  search (Tails.matrix i n) q

theorem oneValue (i n : Nat) : o (Less i n) = o (One i n) :=
  ordinal (Tails.matrix i n) (room i n)

inductive Slim (i : Nat) : AxSet where
  | basic {C} : Floor.Theory C → Slim i C
  | top (n : Nat) : Slim i (Tails.request i (n+1))

variable {i n m r : Nat} {C : F 0} {Γ : Seq r}

theorem save (h : Less i n C) : Slim i C := by
  cases h with
  | basic b => exact .basic b
  | grant => exact .top n

theorem reuse (h : Slim i C) : Tails.Theory i C := by
  cases h with
  | basic b => exact .base (Floor.included b)
  | top j => exact .top (j+1)

theorem more (k : n ≤ m) (p : SetLogic.Deriv (One i n) Γ) : SetLogic.Deriv (One i m) Γ := by
  apply p.replace
  intro C a
  cases a with
  | basic b => exact ax_theorem (.basic b)
  | grant =>
    apply complete
    intro D u
    have g : Models D KP := fun _ c => u (.basic c)
    obtain ⟨x,t⟩ := (Tails.read g i m).mp (u .grant)
    exact (Tails.read g i n).mpr (Tower.shorten t k)

theorem witness (p : SetLogic.Deriv (Tails.Theory i) Γ) : ∃ n, SetLogic.Deriv (One i n) Γ := by
  induction p with
  | init A => exact ⟨0,.init A⟩
  | ax a =>
    cases a with
    | base u => exact ⟨0,.ax (.basic u)⟩
    | top t => exact ⟨t,.ax .grant⟩
  | sub e _ h =>
    obtain ⟨n,a⟩ := h
    exact ⟨n,.sub e a⟩
  | cut A _ _ h j =>
    obtain ⟨n,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max n l,.cut A (more (Nat.le_max_left ..) a) (more (Nat.le_max_right ..) b)⟩
  | and _ _ h j =>
    obtain ⟨n,a⟩ := h
    obtain ⟨l,b⟩ := j
    exact ⟨max n l,.and (more (Nat.le_max_left ..) a) (more (Nat.le_max_right ..) b)⟩
  | or _ h =>
    obtain ⟨n,a⟩ := h
    exact ⟨n,.or a⟩
  | all _ h =>
    obtain ⟨n,a⟩ := h
    exact ⟨n,.all a⟩
  | ex A x _ h =>
    obtain ⟨n,a⟩ := h
    exact ⟨n,.ex A x a⟩
  | fresh _ h =>
    obtain ⟨n,a⟩ := h
    exact ⟨n,.fresh a⟩

end

section
/-! The finite-tail target requires only one bounded-induction exterior.
The length requested in that exterior is one greater. -/
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo

theorem take {i : Nat} {C : F 0}
    (both : ∀ n, Provable (Less i n) C ↔ Provable (One i n) C) :
    Provable (Slim i) C ↔ Provable (Tails.Theory i) C := by
  refine ⟨fun t => t.replace fun _ a => ax_theorem (reuse a), ?_⟩
  intro h
  obtain ⟨n,t⟩ := witness h
  exact ((both n).mpr t).replace fun _ a => ax_theorem (save a)

theorem allCodes (i : Nat) (q : PR 2) :
    Provable (Slim i) (WF q) ↔ Provable (Tails.Theory i) (WF q) :=
  take fun n => oneCode i n q

theorem allSearch (i : Nat) (q : PR 2) :
    Provable (Slim i) («Π₂» q) ↔ Provable (Tails.Theory i) («Π₂» q) :=
  take fun n => oneSearch i n q

theorem allValues (i : Nat) : o (Slim i) = o (Tails.Theory i) :=
  le_antisymm (Increment.relation fun q => (allCodes i q).mp)
    (Increment.relation fun q => (allCodes i q).mpr)

theorem first (q : PR 2) :
    Provable (Slim 0) (WF q) ↔ Provable Stratification.Finite.Theory (WF q) :=
  (allCodes 0 q).trans Tails.zeroProof

theorem oneStep (i : Nat) (q : PR 2) :
    Provable (Less i 0) (WF q) ↔ Provable (stage i) (WF q) := by
  rw [oneCode]
  constructor
  · intro p
    refine p.replace ?_
    intro a h
    cases h with
    | basic b => exact ax_theorem (.base b)
    | grant => exact ax_theorem (.levels Fstar)
  · intro p
    apply complete
    intro D k
    have b : Models D KP := fun _ a => k (.basic a)
    obtain ⟨x,t⟩ := (read_demand i Fstar).mp (k .grant)
    apply SetLogic.sound _ p
    intro a h
    cases h with
    | base s => exact b s
    | levels t₀ =>
      exact (read_demand ..).mpr
        ⟨x,chain.map (fun _ u => ((atModel b).mp u).supports) t⟩

end

end MahloDomains.Extra

namespace MahloDomains.Shadow

section
/-!
# An admissible member under the validating domain suffices

Only the arithmetic relation, with its finite execution traces, has to
be shared.  The arbitrary closed graph obtained by reading L need not
belong to the inner admissible member.
-/
open SetLogic SetLogic.PR SetLogic.Formula SetLogic.Seven.Graph
open IIR IIR.RecursiveMahlo IIR.Access IIR.Epoch IIR.Numeric
open MahloDomains.Signed MahloDomains.Fresh Stratification.Visible
variable {D : Type} {M : Model D} {d : D} {w : Digits M d}
  {P : Num M w → Prop}

def Below (M : Model D) (d : D) :=
  ∃ a, Interior (onDomain M d) a Seven.table

theorem edgeInd (e : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d)
    (low : Below M d) (f : Frame (onDomain M d) w)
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
  obtain ⟨C,h,z⟩ := Action.use_L s f f.ops rfl rfl f.pair_law G g k.property
  obtain ⟨a,v⟩ := low
  obtain ⟨i,u⟩ := holdsDigits f v.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext v))
  obtain ⟨B,kb,r⟩ := innerTable f k v.trans i u
  have t : SetInduction (onDomain M d) w (Action.Edge f.ops B k) := by
    rw [r]
    intro Y sub prog
    apply z Y sub
    intro j ih
    apply prog j
    rintro m ⟨_,p⟩
    exact ih m (Uniform.in_closed f h p)
  obtain ⟨_,_,o,c,q⟩ := oldRank (k:=k) f v kb t
  rw [r] at c
  exact ranked e b tr p o c q step x

end

section
/-!
# Block induction for the arithmetic subrelation

The descending test can still use arbitrary
parameters of the surrounding structure.
-/
open MahloDomains.Fresh
open SetLogic SetLogic.PR SetLogic.Test SetLogic.Line SetLogic.Uniform
open IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D} {w : Digits M d}
  {P : Num M w → Prop}
  (e : Extensional M) (b : Models M Floor.Theory) (tr : Transitive M d) (low : Below M d)
  (f : Frame (onDomain M d) w)
  {H : Test.B 2}
  (l : ∀ k t, header H f.ops k t → Scoped M d (Algebra.single (see k)) Action.L)
  (p : TestAt M w P) (step : ∀ u, (∀ v, r H actionEdge f.ops v u → P v) → P u)
include e b tr low l p step

theorem completeBlocks : ∀ k i, block f H actionEdge P k i := by
  apply digits b tr (inOrder tr f H actionEdge p)
  intro k earlier i u t g
  suffices h : ∀ j, block f H actionEdge P k j from h i u t g
  apply Shadow.edgeInd e b tr low f k (l _ t g.permit) (position tr f H actionEdge p k)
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
  have core (u) (v : valid H actionEdge f.ops u) : P u := by
    obtain ⟨k,i,t,g⟩ := v
    exact Shadow.completeBlocks e b tr low f l p step k i u t g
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
  apply Shadow.joined e b tr low f validateHeader p
  intro u paid
  apply prog u
  intro v rel
  exact paid _ ((Line.eval_U (Increment.approval C) actionEdge f.ops v u).mp
    ((f.test_ok (U (Increment.approval C) actionEdge) _).mp rel))

end

section
/-! The same fixed program works one admissible step above a pure
bounded request, even over the bounded-induction host below. -/
open SetLogic SetLogic.PR SetLogic.PR.Arith SetLogic.Ordinal SetLogic.Formula
open IIR IIR.RecursiveMahlo MahloDomains.Extra MahloDomains.Fresh

inductive Stage (A : F 1) : AxSet where
  | floor {C} : Floor.Theory C → Stage A C
  | pairAx : Stage A pair
  | union : Stage A unionAx
  | sep {k} (B : F (k+1)) : Matrix B → Stage A (close (separate B))
  | col {k} (B : F (k+2)) : Matrix B → Stage A (close (collect B))
  | numbers {k} (B : F (k+1)) : Pure B → Stage A (close (Window.ask B))
  | grant : Stage A (.ex (put A))

variable {A : F 1} {C : F 0} {D : Type} {M : Model D}

theorem pureA (a : Matrix A) (s : Stage A C) : Pure C := by
  cases s with
  | grant => exact .some (Extra.bounded a).pure
  | floor g => exact Floor.valid g
  | pairAx => exact KP.pure .pairAx
  | union => exact KP.pure .union
  | sep B b => exact KP.pure (.sep B b)
  | col B b => exact KP.pure (.col B b)
  | numbers B b => exact (Window.askPure b).closed

theorem host (m : Models M (Stage A)) : Seven.Valid M := by
  intro a t
  simp only [Seven.table,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact m .pairAx
  · exact m .union
  · exact m (.sep _ Seven.sPair.cert)
  · exact m (.sep _ Seven.sUnion.cert)
  · exact m (.sep _ Seven.sRow.cert)
  · exact m (.sep _ Seven.sPack.cert)
  · exact m (.col _ Seven.bounded)

theorem numbers (e : Extensional M) (m : Models M (Stage A)) (v : D)
    (g : Natural M v) : Checks.Arithmetic M v := by
  apply Checks.course
  intro n B b ρ z s
  have t := (sat_close ..).mp (m (.numbers B b)) (cons v ρ)
  exact (Window.read e v ρ).mp t g z (fun x hx p y hy u => s x hx y hy u p)

theorem read {d : D} {w : Digits M d} (f : Frame (onDomain M d) w) (r : Desk M d)
    (low : Below M d) (ni : Checks.Arithmetic M w.val) (p : Pure C)
    (g : Within M d C) {q : PR 2} (st : q = Increment.order C) : TrueIn M (PR.WF q) := by
  apply (Mixed.exact r.ext r.si r.part.trans f q).mpr
  intro X _ step
  have u : TestAt M w (fun x => M.mem (see x) X) :=
    Express.mem (Scope.only _) (Scope.const _ _)
  have k := Shadow.increment r.ext r.si r.part.trans low f u C
      (fun _ _ h => Checks.pay f r ni p g h)
  rw [← st] at k
  exact k step

theorem test (a : Matrix A) (old : Room A) {q : PR 2} (st : q = Increment.order (.ex A)) :
    Provable (Stage A) (PR.WF q) := by
  apply complete_extensional (.floor .extensional) (fun _ r => pureA a r) (pure_wf _)
  intro D M e m
  have b : Signed.Basis M :=
    ⟨e,fun _ s => m (.floor s),fun B v => (true_col ..).mp (m (.col B v))⟩
  obtain ⟨d,t⟩ := m .grant
  obtain ⟨tr,k⟩ := (Extra.get b.si a).mp t
  have h : admissible M d := ⟨tr,fun _ c => k (.basic c)⟩
  let r : Desk M d := ⟨b,host m,h.interior _,fun B v => (true_sep ..).mp (m (.sep B v))⟩
  have ed := ext_domain e tr
  obtain ⟨w,u⟩ := Origin.has_natural r.oldKP ed
  let f : Frame (onDomain M d) w := ⟨r.oldKP,ed,u⟩
  have n := (Mixed.frameHost e b.si tr f).nat
  exact read f r (old ed k) (numbers e m _ n) (.some a.pure) ((true_domain ..).mp (k .grant)) st

end

section
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo MahloDomains.Extra

section
/-! A weak outer theory already proves an order above every order
provable with the old bounded request over full KP. -/
variable {A : F 1} {C : F 0}

def code (A : F 1) := Increment.order (.ex A)

theorem accepted (a : Matrix A) (old : Room A) :
    L (Stage A) (code A) := ⟨Increment.ordered _,test a old rfl⟩

theorem upward (h : Stage A C) : Provable (Ground (put A)) C := by
  cases h with
  | floor b => exact ax_theorem (.basic (Floor.included b))
  | pairAx => exact ax_theorem (.basic .pairAx)
  | union => exact ax_theorem (.basic .union)
  | sep B b => exact ax_theorem (.basic (.sep B b))
  | col B b => exact ax_theorem (.basic (.col B b))
  | numbers B b => exact (Window.elementary b).replace fun _ s => ax_theorem (.basic s)
  | grant => exact ax_theorem .grant

theorem embeddings (a : Matrix A) (q : PR 2) (h : L (Ground A) q) :
    ∃ f : Nat → Nat, (∀ n, f n ≠ 0) ∧
      (∀ x y, PR.holds q x y → PR.holds (code A) (f x) (f y)) := by
  apply Increment.includes (.some a.pure) q
  refine ⟨h.1,h.2.replace ?_⟩
  intro c u
  cases u with
  | basic k => exact ax_theorem (.base k)
  | grant => exact ax_theorem .step

theorem increase (a : Matrix A) (old : Room A)
    (s : WellFounded (PR.holds (code A))) : o (Ground A) < o (Stage A) := by
  exact SetLogic.Ordinal.gap _ (accepted a old) (Increment.top _) (embeddings a) s

theorem misses (a : Matrix A) (old : Room A)
    (s : WellFounded (PR.holds (code A))) :
    ¬ Provable (Ground A) (PR.WF (code A)) := by
  intro p
  have e : o (Ground A) < o (Ground A) := by
    exact SetLogic.Ordinal.gap (code A) ⟨(accepted a old).1,p⟩ (Increment.top _) (embeddings a) s
  exact irrefl _ e

theorem ordinary (a : Matrix A) (old : Room A)
    (s : WellFounded (PR.holds (code A))) :
    o (Outside A) = o (Ground A) ∧ o (Ground A) < o (Stage A) ∧
      o (Stage A) ≤ o (Ground (put A)) :=
  ⟨ordinal a old,increase a old s,Increment.relation fun _ t => t.replace fun _ h => upward h⟩

end

section
/-! Exact separation at every step of the ordinary admissible tail,
after any fixed nonzero number of recursively Mahlo members. -/
abbrev Cut (i n : Nat) := Stage (Tails.tower i n)
abbrev testCode (i n : Nat) := code (Tails.tower i n)

theorem append {i n : Nat} {C : F 0} (p : Cut i n C) : Provable (One i (n+1)) C :=
  upward p

theorem tail {i n : Nat} {q : PR 2} (p : Provable (One i n) (WF q)) :
    Provable (Tails.Theory i) (WF q) := by
  apply p.replace
  intro C a
  cases a with
  | basic b => exact ax_theorem (.base b)
  | grant => exact ax_theorem (.top n)

theorem witnessIn (i n : Nat) : L (Cut i n) (testCode i n) :=
  accepted (Tails.matrix i n) (room i n)

theorem solid (i n : Nat) : WellFounded (PR.holds (testCode i n)) := by
  have p := witnessIn i n
  have x := (Tails.weakCodes i _).mpr
    (tail (n:=n+1) (p.2.replace fun _ r => append r))
  exact FiniteTarget.reliable _ ⟨p.1, in_bundle
    (lift_stage (proof_up (mono (Limits.below false) x)))⟩

theorem step (i n : Nat) :
    o (Less i n) = o (One i n) ∧ o (One i n) < o (Cut i n) ∧
    o (Cut i n) ≤ o (One i (n+1)) :=
  ordinary (Tails.matrix i n) (room i n) (solid i n)

theorem split (i n : Nat) :
    Provable (Cut i n) (PR.WF (testCode i n)) ∧
    ¬Provable (Less i n) (PR.WF (testCode i n)) :=
  ⟨(witnessIn i n).2, fun p => misses (Tails.matrix i n) (room i n) (solid i n)
    ((oneCode i n _).mp p)⟩

theorem strict (i n : Nat) : o (One i n) < o (One i (n+1)) :=
  lt_of_le (step i n).2.1 (step i n).2.2

theorem stillBelow (i n : Nat) : o (Cut i n) < o (Tails.Theory i) :=
  le_lt (step i n).2.2 (lt_of_le (strict i (n+1)) (Increment.relation fun _ h => tail h))

end

section
/-! A bounded host with *all* induction formulas still has the shorter
order. At the limit, the order is the supremum of the explicit separating
lines, independently of how many of the strengthened windows are taken. -/
inductive Large (A : F 1) : AxSet where
  | base {C} : Outside A C → Large A C
  | ind {k} (F : SetLogic.F (k+1)) : Pure F → Large A (close (found F))

variable {A : F 1} {C : F 0}

theorem legitimate (a : Matrix A) (v : Large A C) : Pure C := by
  cases v with
  | base p => exact validOut a p
  | ind _ p => exact (KP.ind _ p).pure

theorem reduction (a : Matrix A) (p : Pure C)
    (t : ∀ {D : Type} {M : Model D}, Extensional M → KPRules M →
      TrueIn (Shift.extra M) C → TrueIn M C)
    (h : Provable (Large A) C) : Provable (Ground A) C := by
  apply complete_extensional (.basic .extAx) (fun _ r => valid a r) p
  intro D M e k
  have f := (kp_rules _).mp (show Models M KP from fun _ r => k (.basic r))
  apply t e f
  refine SetLogic.sound ?_ h
  intro F u
  cases u with
  | base b => exact extModel a e k b
  | ind F v => exact (true_ind _ _).mpr (Shift.all_ind f v)

theorem sameCodes (a : Matrix A) (old : Room A) (q : PR 2) :
    Provable (Large A) (WF q) ↔ Provable (Ground A) (WF q) :=
  ⟨reduction a (pure_wf q) Shift.recover,
    fun p => ((same a old q).mpr p).replace fun _ v => ax_theorem (.base v)⟩

theorem noLarge (i n : Nat) :
    ¬ Provable (Large (Tails.tower i n)) (WF (testCode i n)) :=
  fun p => misses (Tails.matrix i n) (room i n) (solid i n)
    ((sameCodes (Tails.matrix i n) (room i n) _).mp p)

theorem towers (i : Nat) :
    o (Tails.Theory i) = sup (fun n => o (One i n)) := by
  apply le_antisymm
  · apply o_le
    intro q h t
    obtain ⟨n,r⟩ := Extra.witness h.2
    exact le_trans (line_le ⟨h.1,r⟩ t) (le_sup _ n)
  · exact sup_le fun _ => Increment.relation fun _ h => tail h

theorem limit (i : Nat) :
    o (Tails.Theory i) = sup (fun n => o (Cut i n)) := by
  apply le_antisymm
  · rw [towers]
    exact sup_le fun n => le_trans (lt_le (step i n).2.1) (le_sup _ n)
  · exact sup_le fun n => lt_le (stillBelow i n)

def extent (i n : Nat) := lineType (testCode i n) (witnessIn i n).1 (solid i n)

theorem interleave (i n : Nat) :
    o (One i n) < extent i n ∧ extent i n ≤ o (Cut i n) := by
  obtain ⟨p,q,r⟩ := SetLogic.Ordinal.bounds _ (witnessIn i n) (Increment.top _)
    (embeddings (Tails.matrix i n)) (solid i n)
  exact ⟨le_lt p q,r⟩

theorem growing (i n : Nat) : extent i n < extent i (n+1) :=
  le_lt (le_trans (interleave i n).2 (step i n).2.2) (interleave i (n+1)).1

theorem exactLimit (i : Nat) : o (Three.Four i) = sup (extent i) := by
  rw [Tails.value]
  apply le_antisymm
  · rw [towers]
    exact sup_le fun n => le_trans (lt_le (interleave i n).1) (le_sup _ n)
  · rw [limit]
    exact sup_le fun n => le_trans (interleave i n).2 (le_sup _ n)

end

end

end MahloDomains.Shadow

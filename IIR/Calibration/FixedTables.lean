module

public import IIR.Judgments.Contradiction

@[expose] public section

set_option autoImplicit false

/-!
# One finite list at a specified set

The list, the requested fragment, and the length of a chain are external syntax.
The set and all the parameters interpreted in it range over the ambient model;
there is no assumption of external well-foundedness or standard arithmetic.
-/

namespace MahloDomains
open SetLogic IIR IIR.RecursiveMahlo

abbrev Fstar : Part := fixedPart

/-- One reflection instance and seven axioms of KP. Transitivity and the
existence of an infinite member are imposed separately by `insidePart`. -/
theorem inventory : Fstar.map Subtype.val =
    principle Seven.table Triple.universal.delta :: Seven.table.map Subtype.val := by
  rfl

theorem length_Fstar : Fstar.length = 8 := rfl

/-- The axiom instance is an actual sentence of the object language. -/
def onSet (L : Part) : F 0 :=
  close (imp (insidePart (n := 1) 0 Fstar) (insidePart 0 L))

theorem compress (L : Part) : Provable KP (onSet L) := by
  apply completeKP (C := onSet L) ((bounded (n := 1) 0 Fstar).pure.imp (bounded 0 L).pure).closed
  intro D M e k
  rw [onSet, sat_close]
  intro ρ
  rw [sat_imp, read_part, read_part]
  exact fun r => ((domain_iff k e).mp (sufficient r)).supports

variable {D : Type} {M : Model D} {d : D}

/-- No quotient or extensionality side condition is imposed on the given model.
Using soundness after completeness transports the theorem to this very set. -/
theorem atSet (k : Models M KP) (h : supports M d Fstar) (L : Part) :
    supports M d L := by
  letI := ((kp_rules M).mp k).nonempty
  have g := (sat_close ..).mp (sound k (compress L)) (one d)
  rw [sat_imp, read_part, read_part] at g
  exact g h

theorem atModel (k : Models M KP) : supports M d Fstar ↔ mahlo M d := by
  refine ⟨fun h => ⟨h.1.1, ?_⟩, fun h => h.supports⟩
  intro a u
  exact (atSet k h [⟨a,u⟩]).2 ⟨a,u⟩ (List.mem_singleton_self _)

theorem allParts (k : Models M KP) :
    supports M d Fstar ↔ ∀ L : Part, supports M d L :=
  ⟨atSet k, fun f => f Fstar⟩

/-- Even the predicate on the chain's root can be held fixed. -/
def onChain (n : Nat) (L : Part) : F 0 :=
  close (imp (many Fstar n) (many L n))

theorem pure_many (n : Nat) (L : Part) : Pure (many L n) := by
  have b : Matrix (many L n) := by
    induction n with
    | zero => exact bounded _ _
    | succ i h => exact .both (bounded _ _) (.some (h.rename _))
  exact b.pure

theorem compressChain (n : Nat) (L : Part) : Provable KP (onChain n L) := by
  apply complete
  intro M h
  rw [onChain,sat_close]
  intro ρ
  rw [← Slice.one_eq ρ, sat_imp, read_many, read_many]
  exact chain.map (fun _ r => atSet h r L)

/-- The witnesses and every membership edge are unchanged. -/
theorem atChain (k : Models M KP) (n : Nat) :
    chain M (fun x => supports M x Fstar) n d ↔ chain M (mahlo M) n d :=
  ⟨chain.map (fun _ => (atModel k).mp), chain.map (fun _ => (atModel k).mpr)⟩

theorem demandAll (n : Nat) (L : Part) :
    Provable KP (imp (demand n Fstar) (demand n L)) := by
  apply complete
  intro M h
  rw [show TrueIn M _ ↔ _ from sat_imp M Fin.elim0 _ _]
  change TrueIn M (demand n Fstar) → TrueIn M (demand n L)
  rw [read_demand, read_demand]
  exact fun ⟨x,t⟩ => ⟨x,chain.map (fun _ r => atSet h r L) t⟩

end MahloDomains

/-!
# The target is admissible in the given model

All semantics below is first-order semantics. In particular `d` is never
replaced by a constructible level and no choice of standard numerals is made.
-/
namespace MahloDomains
open SetLogic IIR IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {d : D}

def onAdmissible (L : Fragment) : F 0 :=
  close (imp (inside (n := 1) 0 Seven.table) (inside 0 L))

theorem seven (L : Fragment) : Provable KP (onAdmissible L) := by
  apply completeKP (C := onAdmissible L)
    ((matrix_inside (n := 1) 0 Seven.table).pure.imp (matrix_inside 0 L).pure).closed
  intro E N e u
  rw [onAdmissible,sat_close]
  intro ρ
  rw [sat_imp,sat_inside,sat_inside]
  exact fun r => Seven.all_fragments u e r L

theorem admits (k : Models M KP) : Interior M d Seven.table ↔ admissible M d := by
  refine ⟨fun h => ⟨h.trans, ?_⟩, fun h => h.interior _⟩
  intro a r
  letI := ((kp_rules M).mp k).nonempty
  have g := (sat_close ..).mp (sound k (seven [⟨a,r⟩])) (one d)
  rw [sat_imp,sat_inside,sat_inside] at g
  exact (true_domain ..).mpr ((g h).2.2 ⟨a,r⟩ (List.mem_singleton_self _))

theorem readsKPM :
    Models M KPM ↔ Models M KP ∧ reflects M := by
  constructor
  · intro t
    have h : Models M KP := fun _ a => t (.base a)
    refine ⟨h,?_⟩
    intro n A m ρ g
    obtain ⟨v,l,p⟩ := (read_principle ..).mp (t (.reflect Seven.table A m)) ρ g
    exact ⟨v,(admits h).mp l,p⟩
  · rintro ⟨k,t⟩ a r
    cases r with
    | base h => exact k h
    | reflect L A m =>
      apply (read_principle L A).mpr
      intro ρ g
      obtain ⟨v,l,p⟩ := t A m ρ g
      exact ⟨v,l.interior _,p⟩

theorem fromRule {a : F 0} (r : KPM a) :
    Provable KP (imp Triple.universal.rule a) := by
  apply completeKP (Triple.universal.pure_rule.imp r.pure)
  intro E N e u
  exact (sat_imp ..).mpr (fun g => (single u e).mp g r)

/-- The ambient KP model is allowed duplicate representatives. -/
theorem oneRule (k : Models M KP) :
    TrueIn M Triple.universal.rule ↔ Models M KPM := by
  refine ⟨fun g _ r => ?_, fun h => unary (readsKPM.mp h).2 _⟩
  letI := ((kp_rules M).mp k).nonempty
  exact (sat_imp ..).mp (sound k (fromRule r)) g

def recursiveSet (M : Model D) (d : D) :=
  Transitive M d ∧ Models (onDomain M d) KP ∧ reflects (onDomain M d)

theorem exactSet (k : Models M KP) :
    supports M d Fstar ↔ recursiveSet M d :=
  (atModel k).trans (and_congr_right' readsKPM)

theorem exactDomain (k : Models M KP) :
    Heights.Domain M d ↔ recursiveSet M d := by
  refine ⟨fun g => ?_, fun g => sufficient ((exactSet k).mpr g)⟩
  have h := ((admits k).mp g.1).2
  exact ⟨g.1.trans,readsKPM.mp ((oneRule h).mp ((true_domain ..).mpr g.2))⟩

theorem exactHeight (k : Models M KP) (n : Nat) :
    TrueIn M (demand n Fstar) ↔ ∃ d, chain M (recursiveSet M) n d := by
  rw [read_demand]
  exact exists_congr (fun _ => ⟨chain.map (fun _ => (exactSet k).mp),
    chain.map (fun _ => (exactSet k).mpr)⟩)

theorem exactStage (n : Nat) :
    Models M (stage n) ↔ Models M KP ∧ ∃ d, chain M (recursiveSet M) n d := by
  constructor
  · intro t
    have k : Models M KP := fun _ a => t (.base a)
    exact ⟨k, (exactHeight k n).mp (t (.levels Fstar))⟩
  · rintro ⟨k,g⟩ _ a
    cases a with
    | base h => exact k h
    | levels L =>
      letI := ((kp_rules M).mp k).nonempty
      exact (sat_imp ..).mp (sound k (demandAll n L)) ((exactHeight k n).mpr g)

/-- Each external length gets a chain. Different lengths need not be coherent. -/
theorem exactUnion :
    Models M external ↔ Models M KP ∧ ∀ n : Nat, ∃ d, chain M (recursiveSet M) n d := by
  constructor
  · intro t
    have h : ∀ n, Models M (stage n) := fun n _ a => t ⟨n,a⟩
    exact ⟨((exactStage 0).mp (h 0)).1,fun n => ((exactStage n).mp (h n)).2⟩
  · rintro ⟨k,t⟩ _ ⟨n,a⟩
    exact (exactStage n).mpr ⟨k,t n⟩ a

end MahloDomains

/-!
# Reflection without a separate parameter-membership clause

In the target the bounded matrix is evaluated in the mother structure.
Non-emptiness and transitivity of the target are essential for extracting
the parameters from the strengthened answer.  No fixed number of parameters
is assumed.
-/
namespace MahloDomains.Parameters
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D}
  {d : D} {A : F (n+2)} {ρ : Fin n → D}

def answers (M : Model D) (d : D) (A : F (n+2)) (ρ : Fin n → D) :=
  ∀ x, M.mem x d → ∃ y, M.mem y d ∧ Sat M (cons y (cons x ρ)) A

theorem inner (tr : Transitive M d) (b : Matrix A) (v : Members M d ρ) :
    Move.ForAll A (onDomain M d) (Slice.down v) ↔ answers M d A ρ := by
  change Sat (onDomain M d) (Slice.down v) (ask A) ↔ _
  rw [sat_domain]
  change (∀ x, M.mem x d → ∃ y, M.mem y d ∧
    Scoped M d (cons y (cons x ρ)) A) ↔ _
  exact forall_congr' fun x => forall_congr' fun hx =>
    exists_congr fun y => and_congr_right fun hy => b.absolute tr ((v.extend hx).extend hy)

/-- A package contains every parameter and at least one successful answer. -/
def pack (A : F (n+2)) : F (n+2) :=
  parameters (n := n) shift₂ 0 (bex 0 (Sharing.ignore A))

theorem bounded (b : Matrix A) : Matrix (pack A) :=
  Sharing.parameters_bounded _ _ (.some (b.rename _))

theorem read (w x : D) :
    Sat M (cons w (cons x ρ)) (pack A) ↔
      Members M w ρ ∧ ∃ y, M.mem y w ∧ Sat M (cons y (cons x ρ)) A := by
  simp only [pack,sat_parameters,sat_bex,Sharing.ignore,sat_ren,cons_up]
  rfl

theorem give (k : KPRules M) (g : Move.ForAll A M ρ) :
    Move.ForAll (pack A) M ρ := by
  intro x
  obtain ⟨y,h⟩ := g x
  let s := Horn.modelStock k
  refine ⟨s.finite (y :: List.ofFn ρ),(read ..).mpr ⟨?_,y,s.member (List.mem_cons_self ..),h⟩⟩
  intro i
  exact s.member (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem take (tr : Transitive M d) (ne : ∃ x, M.mem x d)
    (g : answers M d (pack A) ρ) : Members M d ρ ∧ answers M d A ρ := by
  constructor
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨w,hw,hit⟩ := g x hx
    exact fun i => tr hw (((read ..).mp hit).1 i)
  intro x hx
  obtain ⟨w,hw,hit⟩ := g x hx
  obtain ⟨y,hy,a⟩ := ((read ..).mp hit).2
  exact ⟨y,tr hw hy,a⟩

def bare (M : Model D) (P : D → Prop) :=
  ∀ {n : Nat} (A : F (n+2)), Matrix A → ∀ ρ, Move.ForAll A M ρ →
    ∃ d, P d ∧ answers M d A ρ

def withParams (M : Model D) (P : D → Prop) :=
  ∀ {n : Nat} (A : F (n+2)), Matrix A → ∀ ρ, Move.ForAll A M ρ →
    ∃ d, P d ∧ ∃ m : Members M d ρ, Move.ForAll A (onDomain M d) (Slice.down m)

theorem equivalence (k : KPRules M) (P : D → Prop)
    (valid : ∀ d, P d → Transitive M d ∧ ∃ x, M.mem x d) :
    bare M P ↔ withParams M P := by
  constructor
  · intro h n A b ρ g
    obtain ⟨d,p,s⟩ := h (pack A) (bounded b) ρ (give k g)
    obtain ⟨t,u⟩ := valid d p
    obtain ⟨m,r⟩ := take t u s
    exact ⟨d,p,m,(inner t b m).mpr r⟩
  · intro h n A b ρ g
    obtain ⟨d,p,m,s⟩ := h A b ρ g
    exact ⟨d,p,(inner (valid d p).1 b m).mp s⟩

theorem iffKPM (k : Models M KP) :
    bare M (admissible M) ↔ Models M KPM := by
  rw [readsKPM, and_iff_right k]
  exact equivalence ((kp_rules _).mp k) _
    fun _ h => ⟨h.1,(h.interior []).inhabited⟩

end MahloDomains.Parameters

/-!
# Explicit KP derivations connecting the two reflection clauses

The premise of the reverse implication only asks for a non-empty transitive
target with the seven KP axioms and an infinite member.  All unbounded quantifiers
in the target of the original test must be scoped; its bounded matrix may still
be evaluated externally.
-/

namespace MahloDomains.Parameters
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {A : F (n+2)}

/-- The reflected bounded matrix is tested in the outer structure. -/
def clause (L : Fragment) (A : F (n+2)) : F 0 :=
  close (imp (ask A) (.ex (.and (inside 0 L)
    (ball 0 (bex 1 (ren (up (up Fin.succ)) A))))))

theorem meaning (L : Fragment) (A : F (n+2)) :
    TrueIn M (clause L A) ↔ ∀ ρ, Move.ForAll A M ρ →
      ∃ d, Interior M d L ∧ answers M d A ρ := by
  simp only [clause,sat_close,sat_imp,Sat,sat_inside,sat_ball,sat_bex,sat_ren,cons_up]
  exact Iff.rfl

theorem outward (L : Fragment) (b : Matrix A) :
    Provable KP (imp (principle L A) (clause L A)) := by
  apply complete
  intro N _
  rw [TrueIn,sat_imp]
  intro h
  apply (meaning L A).mpr
  intro ρ g
  obtain ⟨d,s,m,t⟩ := (read_principle ..).mp h ρ g
  exact ⟨d,s,(inner s.trans b m).mp t⟩

theorem inward (L : Fragment) (b : Matrix A) :
    Provable KP (imp (clause Seven.table (pack A)) (principle L A)) := by
  apply complete
  intro N k
  rw [TrueIn,sat_imp]
  intro h
  apply (read_principle ..).mpr
  intro ρ g
  obtain ⟨d,s,t⟩ := (meaning ..).mp h ρ (give ((kp_rules _).mp k) g)
  obtain ⟨m,u⟩ := take s.trans s.inhabited t
  exact ⟨d,((admits k).mp s).interior L,m,(inner s.trans b m).mpr u⟩

/-- A single fixed target test suffices, irrespective of parameter count. -/
inductive Theory : AxSet where
  | kp {c : F 0} : KP c → Theory c
  | step {n : Nat} (A : F (n+2)) : Matrix A → Theory (clause Seven.table A)

theorem equivalent : Models M Theory ↔ Models M KPM := by
  constructor
  · intro t a r
    have k : Models M KP := fun _ p => t (.kp p)
    letI := ((kp_rules _).mp k).nonempty
    cases r with
    | base b => exact k b
    | reflect L A b =>
      exact (sat_imp ..).mp (sound k (inward L b)) (t (.step (pack A) (bounded b)))
  · intro t a r
    have k := (readsKPM.mp t).1
    letI := ((kp_rules _).mp k).nonempty
    cases r with
    | kp b => exact k b
    | step A b =>
      exact (sat_imp ..).mp (sound k (outward _ b)) (t (.reflect _ A b))

theorem atSet (k : Models M KP) (d : D) : supports M d Fstar ↔
    Transitive M d ∧ Models (onDomain M d) Theory :=
  (atModel k).trans (and_congr_right' equivalent.symm)

theorem theoryProof (c : F 0) : Provable Theory c ↔ Provable KPM c := by
  constructor
  · intro h
    apply complete
    intro N m
    exact sound (equivalent.mpr m) h
  · intro h
    apply complete
    intro N m
    exact sound (equivalent.mp m) h

end MahloDomains.Parameters

/-!
# Turning a marked operation-closed witness into an admissible target

The marked class can be strictly smaller than the class of admissible sets.
The theorem only goes from reflection into the marked class to unmarked
reflection.  Non-emptiness of the selected targets cannot be suppressed
when the parameter list does not occur in the conclusion.
-/
namespace MahloDomains.Parameters
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {P : D → Prop} {n : Nat}
  {A : F (n+2)} {ρ : Fin n → D} {d : D}

/-- Add an infinite member to the package. -/
def load (A : F (n+2)) : F (n+2) := .and (pack A) (bex 0 (infinite 0))

theorem matrix_load (b : Matrix A) : Matrix (load A) :=
  .both (bounded b) (.some (matrix_infinite 0))

theorem giveMore (k : KPRules M) (g : Move.ForAll A M ρ) :
    Move.ForAll (load A) M ρ := by
  obtain ⟨w,hw⟩ := k.inf
  intro x
  obtain ⟨y,h⟩ := g x
  let s := Horn.modelStock k
  refine ⟨s.finite (w :: y :: List.ofFn ρ),(read ..).mpr ⟨?_,y,s.member (by simp),h⟩,?_⟩
  · intro i
    exact s.member (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  rw [sat_bex]
  exact ⟨w,s.member (List.mem_cons_self ..),(sat_infinite ..).mpr hw⟩

theorem extract (tr : Transitive M d) (ne : ∃ x, M.mem x d)
    (g : answers M d (load A) ρ) :
    (∃ x, M.mem x d ∧ Infinite M x) ∧ Members M d ρ ∧ answers M d A ρ := by
  refine ⟨?_,take tr ne (A := A) (fun x hx => ?_)⟩
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy,_,z,hz,i⟩ := g x hx
    exact ⟨z,tr hy hz,(sat_infinite ..).mp i⟩
  obtain ⟨y,hy,r,_⟩ := g x hx
  exact ⟨y,hy,r⟩

/-- The operation clauses in the pure language, read over the marked domain. -/
structure Operations (N : Model D) : Prop where
  pair : TrueIn N SetLogic.pair
  union : TrueIn N unionAx
  sep : ∀ {n : Nat} (B : F (n+1)), Matrix B → TrueIn N (close (separate B))
  col : ∀ {n : Nat} (B : F (n+2)), Matrix B → TrueIn N (close (collect B))

theorem entries (g : Operations M) : Seven.Valid M := by
  intro c m
  change c ∈ [_,_,_,_,_,_,_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact g.pair
  · exact g.union
  · exact g.sep _ Seven.sPair.cert
  · exact g.sep _ Seven.sUnion.cert
  · exact g.sep _ Seven.sRow.cert
  · exact g.sep _ Seven.sPack.cert
  · exact g.col _ Seven.bounded

def Operates (M : Model D) (P : D → Prop) :=
  ∀ d, P d → Transitive M d ∧ (∃ x, M.mem x d) ∧ Operations (onDomain M d)

theorem toMarked (k : Models M KP) (ops : Operates M P) (r : bare M P) :
    withParams M (fun d => P d ∧ admissible M d) := by
  intro n B b σ g
  obtain ⟨v,p,h⟩ := r (load B) (matrix_load b) σ (giveMore ((kp_rules _).mp k) g)
  obtain ⟨t,ne,o⟩ := ops v p
  obtain ⟨i,m,a⟩ := extract t ne h
  refine ⟨v,⟨p,(admits k).mp ⟨t,i,?_⟩⟩,m,(inner t b m).mpr a⟩
  exact fun c mem => (true_domain ..).mp (entries o c mem)

theorem toKPM (k : Models M KP) (ops : Operates M P) (r : bare M P) :
    Models M KPM := by
  refine readsKPM.mpr ⟨k,?_⟩
  intro n A b σ g
  obtain ⟨d,⟨_,a⟩,h⟩ := toMarked k ops r A b σ g
  exact ⟨d,a,h⟩

/-- If the empty set is allowed, the bare schema holds for a trivial reason. -/
theorem already (p : P d) (e : Seven.Graph.empty M.mem d) : bare M P := by
  intro n A b σ g
  exact ⟨d,p,fun x hx => (e x hx).elim⟩

end MahloDomains.Parameters

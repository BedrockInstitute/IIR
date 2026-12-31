module

public import IIR.Profiles.Programs

@[expose] public section

set_option autoImplicit false

/-!
# One specific program from the bounded host

The external premise is the usual zero and successor induction on the
internal natural numbers, for formulas of the host with parameters.
-/
namespace MahloDomains.Checks
open SetLogic SetLogic.PR SetLogic.Seven SetLogic.Seven.Graph IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {h v : D}

def Successive (M : Model D) (v : D) :=
  ∀ {n : Nat} (A : F (n+1)), Pure A → ∀ ρ : Fin n → D,
    (∀ x, M.mem x v → Seven.Graph.empty M.mem x → Sat M (cons x ρ) A) →
    (∀ x, M.mem x v → ∀ y, M.mem y v → Follows M x y →
        Sat M (cons x ρ) A → Sat M (cons y ρ) A) →
    ∀ z, M.mem z v → Sat M (cons z ρ) A

theorem course (s : Successive M v) : Arithmetic M v := by
  intro n A p ρ step
  let C := ball 0 (ren (up Fin.succ) A)
  have c : Pure C := .each (.join .negative (p.rename _))
  have e (x : D) : Sat M (cons x ρ) C ↔ ∀ y, M.mem y x → Sat M (cons y ρ) A := by
    rw [sat_ball,cons_zero]
    refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [sat_ren]
    have he : cons y (cons x ρ) ∘ up Fin.succ = cons y ρ := by
      funext i
      cases i using Fin.cases <;> simp [up]
    rw [he]
  have g : ∀ x, M.mem x v → Sat M (cons x ρ) C := by
    apply s C c ρ
    · exact fun x _ h => (e x).mpr fun y l => (h y l).elim
    · intro x hx y _ b k
      apply (e y).mpr
      intro z hz
      rcases b.2.2 z hz with a|rfl
      · exact (e x).mp k z a
      · exact step z hx fun t _ ht => (e z).mp k t ht
  exact fun x hx => step x hx fun t _ ht => (e x).mp (g x hx) t ht

/-- The parent does not need to supply arithmetic tables. Nor must the
natural numbers it contains be externally standard. -/
theorem actual {q : PR 2} (eq : q = Increment.order (capped 0))
    (b : Signed.Basis M) (k : Seven.Valid M)
    (sep : ∀ {n : Nat} (A : F (n+1)), Matrix A → ∀ ρ,
      CanSeparate M (fun x => Sat M (cons x ρ) A))
    (old : supports M h Fstar) (ni : ∀ v, Natural M v → Successive M v) :
    TrueIn M (PR.WF q) := by
  obtain ⟨t,l⟩ := tested _ _ old
  let r : Desk M h := ⟨b,k,t,sep⟩
  have e := ext_domain b.ext t.trans
  obtain ⟨w,u⟩ := Origin.has_natural r.oldKP e
  let f : Frame (onDomain M h) w := ⟨r.oldKP,e,u⟩
  have n := (Mixed.frameHost b.ext b.si t.trans f).nat
  exact uniform f r (capped 0) eq (course (ni _ n)) old (pureCap 0) ((true_domain ..).mp l)

end MahloDomains.Checks

/-!
# A pure first-order host theory

The induction scheme for numbers is written out in the original
language. It does not introduce a predicate for external numerals.
-/
namespace MahloDomains.Window
open SetLogic SetLogic.PR SetLogic.PR.Arith IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat} {A : F (n+1)}

def ask (A : F (n+1)) : F (n+1) :=
  let first := ren (up Fin.succ) A
  let last := ren (up shift₂) A
  imp (NatSet 0)
    (imp (ball 0 (imp (Empty 0) first))
      (imp (ball 0 (imp first (ball 1 (imp (Next 1 0) last))))
        (ball 0 first)))

theorem askPure (p : Pure A) : Pure (ask A) := by
  have a := p.rename (up Fin.succ)
  have b := p.rename (up shift₂)
  have i : Pure (ball 0 (ren (up Fin.succ) A)) := .each (.join .negative a)
  exact mNatSet.pure.imp ((Pure.each (.join .negative (mEmpty.pure.imp a))).imp
    ((Pure.each (.join .negative (a.imp (.each (.join .negative (mNext.pure.imp b)))))).imp i))

theorem read (e : Extensional M) (v : D) (ρ : Fin n → D) :
    Sat M (cons v ρ) (ask A) ↔
      (Natural M v →
       (∀ x, M.mem x v → Seven.Graph.empty M.mem x → Sat M (cons x ρ) A) →
       (∀ x, M.mem x v → Sat M (cons x ρ) A → ∀ y, M.mem y v → Follows M x y →
        Sat M (cons y ρ) A) →
       ∀ z, M.mem z v → Sat M (cons z ρ) A) := by
  simp only [ask,sat_imp,satNatSet e,sat_ball,satEmpty,satNext e,
    cons_zero,sat_ren,cons_up]
  rfl

inductive Theory : AxSet where
  | floor {C} : Floor.Theory C → Theory C
  | pairAx : Theory pair
  | union : Theory unionAx
  | sep {k} (B : F (k+1)) : Matrix B → Theory (close (separate B))
  | col {k} (B : F (k+2)) : Matrix B → Theory (close (collect B))
  | numbers {k} (B : F (k+1)) : Pure B → Theory (close (ask B))
  | root : Theory (demand 0 Fstar)

theorem pure {C : F 0} (a : Theory C) : Pure C := by
  cases a with
  | floor g => exact Floor.valid g
  | pairAx => exact KP.pure .pairAx
  | union => exact KP.pure .union
  | sep B b => exact KP.pure (.sep B b)
  | col B b => exact KP.pure (.col B b)
  | numbers B b => exact (askPure b).closed
  | root => exact pure_demand 0 Fstar

theorem arithmetic (e : Extensional M) (k : Models M Theory) (v : D) (g : Natural M v) :
    Checks.Successive M v := by
  intro n B b ρ z s
  have t := (sat_close ..).mp (k (.numbers B b)) (cons v ρ)
  exact (read e v ρ).mp t g z (fun x hx p y hy u => s x hx y hy u p)

theorem table (k : Models M Theory) : Seven.Valid M := by
  intro a t
  simp only [Seven.table,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact k .pairAx
  · exact k .union
  · exact k (.sep _ Seven.sPair.cert)
  · exact k (.sep _ Seven.sUnion.cert)
  · exact k (.sep _ Seven.sRow.cert)
  · exact k (.sep _ Seven.sPack.cert)
  · exact k (.col _ Seven.bounded)

theorem derivation (q : PR 2) (eq : q = Increment.order (capped 0)) :
    Provable Theory (PR.WF q) := by
  apply complete_extensional (.floor .extensional) (fun _ h => pure h) (pure_wf q)
  intro D M e k
  obtain ⟨h,g⟩ := (read_demand ..).mp (k .root)
  have b : Signed.Basis M :=
    ⟨e,fun _ s => k (.floor s),fun B m => (true_col ..).mp (k (.col B m))⟩
  exact Checks.actual eq b (table k) (fun B m => (true_sep ..).mp (k (.sep B m))) g
    (arithmetic e k)

end MahloDomains.Window

/-!
# The two fixed-height bounds are separated by a single concrete PR program

This file concerns the set theories only. It has no hypothesis about any
calculus of signatures, and in particular does not postulate an interpretation.
-/
namespace MahloDomains.TwoCosts
open SetLogic SetLogic.Ordinal IIR IIR.RecursiveMahlo

def short (i : Nat) := add KPM i

def witness (i : Nat) := Increment.order (capped i)

theorem stagePays (i : Nat) : L (stage i) (witness i) :=
  ⟨(capOrder i).1, (same_stage i _).mpr (capOrder i).2⟩

theorem longPays (i : Nat) : L (Tails.Theory i) (witness i) :=
  ⟨(stagePays i).1, (Tails.codes i _).mp (Three.wf (stagePays i).2)⟩

theorem includes (i : Nat) (q : PR 2) (l : L (short i) q) :
    ∃ f : Nat → Nat, (∀ n, f n ≠ 0) ∧
      (∀ x y, PR.holds q x y → PR.holds (witness i) (f x) (f y)) :=
  Increment.includes (pureCap i) q ⟨l.1, (equivalent i).mp l.2⟩

theorem sound (i : Nat) : WellFounded (PR.holds (witness i)) :=
  HC.small_reliable Origin.original _
    ⟨(capOrder i).1, Heights.move (FiniteTarget.into (capOrder i).2)⟩

theorem gapAt (i : Nat) : o (short i) < o (Tails.Theory i) :=
  gap _ (longPays i) (Increment.top _) (includes i) (sound i)

theorem notPaid (i : Nat) : ¬ Provable (short i) (PR.WF (witness i)) := by
  intro p
  have g : o (short i) < o (short i) :=
    gap _ ⟨(longPays i).1,p⟩ (Increment.top _) (includes i) (sound i)
  exact irrefl _ g

theorem passive (i : Nat) (q : PR 2) (p : Provable (short i) (PR.WF q)) :
    Provable (Tails.Theory i) (PR.WF q) :=
  (Tails.codes i _).mp (Three.wf (proof_up p))

end MahloDomains.TwoCosts

/-!
# Ordinal location of the bounded-induction environment

The strict lower estimate uses the same primitive recursive order.
The upper estimate is inclusion of derivations.
-/
namespace MahloDomains.Window
open SetLogic SetLogic.PR SetLogic.Ordinal IIR.RecursiveMahlo TwoCosts

theorem placed : L Theory (witness 0) :=
  ⟨(capOrder 0).1,derivation _ rfl⟩

theorem strict : o (short 0) < o Theory :=
  gap _ placed (Increment.top _) (includes 0) (TwoCosts.sound 0)

variable {D : Type} {M : Model D} {n : Nat} {A : F (n+1)}

theorem successive (f : KPRules M) (v : D) (g : Natural M v) : Checks.Successive M v := by
  intro k a p ρ b s
  have h := f.induction (imp (.mem 0 1) (ren (up Fin.succ) a))
    (Pure.imp .pos (p.rename _)) (cons v ρ)
  simp only [SetInd,sat_imp,Sat,sat_ren,cons_up,cons_zero] at h
  apply h
  intro x ih m
  rcases g.cases x m with z|⟨u,l,t⟩
  · exact b x m z
  · exact s u (g.trans m l) x m t (ih u l (g.trans m l))

theorem elementary (p : Pure A) : Provable KP (close (ask A)) := by
  apply complete_extensional .extAx (fun _ a => a.pure) (askPure p).closed
  intro E N e k
  rw [sat_close]
  intro ρ
  have z : ρ = cons (ρ 0) (fun i => ρ i.succ) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [z,read e]
  intro g b s
  exact successive ((kp_rules _).mp k) _ g A p _ b (fun x hx y hy t a => s x hx a y hy t)

theorem upper {a : F 0} (v : Theory a) : Provable (stage 0) a := by
  cases v with
  | floor g => exact ax_theorem (.base (Floor.included g))
  | pairAx => exact ax_theorem (.base .pairAx)
  | union => exact ax_theorem (.base .union)
  | sep B b => exact ax_theorem (.base (.sep B b))
  | col B b => exact ax_theorem (.base (.col B b))
  | numbers B b => exact (elementary b).replace fun _ s => ax_theorem (.base s)
  | root => exact ax_theorem (.levels Fstar)

theorem ceiling : o Theory ≤ o (stage 0) := by
  apply o_le
  intro q r w
  exact line_le ⟨r.1,r.2.replace fun _ h => upper h⟩ w

end MahloDomains.Window

namespace MahloDomains.Shift

section
/-! Adding the principles used in the historical roster construction
changes the available order at every finite bound. -/
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo TwoCosts

def Rich (i : Nat) : AxSet := fun C => Window.Theory C ∨ Host i C

theorem derived (i : Nat) (q : PR 2) (eq : q = Increment.order (capped i)) :
    Provable (Rich i) (PR.WF q) := by
  apply complete_extensional (.inl (.floor .extensional))
    (fun _ h => h.elim Window.pure pure) (pure_wf _)
  intro D M e m
  have k : Models M Window.Theory := fun _ a => m (.inl a)
  obtain ⟨d,t⟩ := (read_demand ..).mp (m (.inr .height))
  have g : supports M d Fstar := by
    cases i with
    | zero => exact t
    | succ _ => exact t.1
  have b : Signed.Basis M :=
    ⟨e,fun _ s => k (.floor s),fun B v => (true_col ..).mp (k (.col B v))⟩
  let r : Desk M d := ⟨b,Window.table k,(tested _ _ g).1,
    fun B v => (true_sep ..).mp (k (.sep B v))⟩
  have ed := ext_domain e r.part.trans
  obtain ⟨w,u⟩ := Origin.has_natural r.oldKP ed
  let f : Frame (onDomain M d) w := ⟨r.oldKP,ed,u⟩
  have n := (Mixed.frameHost e b.si r.part.trans f).nat
  exact Checks.uniform f r (capped i) eq (Checks.course (Window.arithmetic e k _ n))
    g (pureCap i) (capped_inside ((nested i).mp (chain.map (fun _ => sufficient) t))).2

theorem richer (i : Nat) : Provable (Rich i) (PR.WF (witness i)) := derived i _ rfl

theorem increase (i : Nat) : o (Host i) < o (Rich i) := by
  rw [ordinal]
  exact gap _ ⟨(capOrder i).1,richer i⟩ (Increment.top _) (includes i) (TwoCosts.sound i)

theorem unprovable (i : Nat) : ¬ Provable (Host i) (PR.WF (witness i)) :=
  fun p => notPaid i ((same i _).mp p)

theorem stageProof {i : Nat} {C : F 0} (h : Rich i C) : Provable (stage i) C := by
  rcases h with t|a
  · exact atSucc.mp (advance (fun a => ax_theorem a) (Nat.succ_le_succ (Nat.zero_le i))
      (atSucc.mpr (Window.upper t)))
  · cases a with
    | base k => exact ax_theorem (.base (Floor.included k))
    | height => exact ax_theorem (.levels Fstar)

theorem below (i : Nat) : o (Rich i) ≤ o (stage i) := by
  apply o_le
  intro q a v
  exact line_le ⟨a.1,a.2.replace fun _ h => stageProof h⟩ v

end

section
/-! At the union every intermediate axiom system has the same PR
consequences as the system of all externally given finite heights. -/
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo

def allHosts : AxSet := fun C => ∃ i, Host i C

def allRich : AxSet := fun C => ∃ i, Rich i C

theorem upAll : leProof allRich external := by
  rintro _ ⟨i,h⟩
  exact lift_stage (stageProof h)

theorem away {q : PR 2} (h : Provable external (WF q)) :
    Provable allHosts (WF q) := by
  obtain ⟨i,t⟩ := bounded_use rise ((all_codes rise (fun a => ax_theorem a) q).mpr h)
  exact (lower t).replace fun _ k => ax_theorem (show allHosts _ from ⟨i,k⟩)

theorem awaySearch {q : PR 2} (h : Provable external («Π₂» q)) :
    Provable allHosts («Π₂» q) := by
  obtain ⟨i,t⟩ := bounded_use rise ((same_search rise (fun a => ax_theorem a) q).mpr h)
  exact ((asked i q).mpr t).replace fun _ k => ax_theorem (show allHosts _ from ⟨i,k⟩)

theorem between {A : AxSet} (l : leProof allHosts A) (u : leProof A external)
    (q : PR 2) :
    (Provable A (WF q) ↔ Provable external (WF q)) ∧
    (Provable A («Π₂» q) ↔ Provable external («Π₂» q)) :=
  ⟨⟨fun t => t.replace fun _ a => u a,fun t => (away t).replace fun _ a => l a⟩,
    ⟨fun t => t.replace fun _ a => u a,fun t => (awaySearch t).replace fun _ a => l a⟩⟩

theorem value {A : AxSet} (l : leProof allHosts A) (u : leProof A external) :
    o A = o external :=
  le_antisymm (Increment.relation fun q => (between l u q).1.mp)
    (Increment.relation fun q => (between l u q).1.mpr)

theorem liftAll : leProof allHosts allRich := by
  rintro _ ⟨i,k⟩
  exact ax_theorem ⟨i,.inr k⟩

theorem limits : o allHosts = o external ∧ o allRich = o external :=
  ⟨value (fun h => ax_theorem h) (fun a => (liftAll a).replace fun _ k => upAll k),
    value liftAll upAll⟩

end

section
/-! Every pure instance of set induction can be added on the short side
of the strict comparison. Even the fixed target PR code is unchanged. -/
open SetLogic SetLogic.PR SetLogic.Ordinal IIR IIR.RecursiveMahlo TwoCosts

inductive WithInd (i : Nat) : AxSet where
  | host {A} : Host i A → WithInd i A
  | full {n : Nat} (A : F (n+1)) : Pure A → WithInd i (close (found A))

theorem withPure {i : Nat} {A : F 0} (h : WithInd i A) : Pure A := by
  cases h with
  | host g => exact pure g
  | full B p => exact KP.pure (KP.ind B p)

theorem withModels {D : Type} {M : Model D} {i : Nat}
    (e : Extensional M) (k : Models M (add KPM i)) : Models (extra M) (WithInd i) := by
  intro C h
  cases h with
  | host g => exact models e k g
  | full A p =>
    exact (true_ind _ _).mpr (all_ind ((kp_rules _).mp fun _ a => k (.base (.base a))) p)

theorem withSame (i : Nat) (q : PR 2) :
    Provable (WithInd i) (WF q) ↔ Provable (Host i) (WF q) := by
  refine ⟨fun h => lower ?_,fun h => h.replace fun _ a => ax_theorem (.host a)⟩
  apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ h => h.pure) _) (pure_wf q)
  intro W N e k
  exact recover e ((kp_rules _).mp (fun _ a => k (.base (.base a))))
    (SetLogic.sound (withModels e k) h)

theorem withAsked (i : Nat) (q : PR 2) :
    Provable (WithInd i) («Π₂» q) ↔ Provable (Host i) («Π₂» q) := by
  refine ⟨fun h => (asked i q).mpr ?_,fun h => h.replace fun _ a => ax_theorem (.host a)⟩
  apply complete_extensional (.base (.base .extAx)) (add.pure (fun _ h => h.pure) _) (pure_search q)
  intro W N e k
  have b := (kp_rules _).mp (fun _ a => k (.base (.base a)))
  exact (on_sentence N _).mp ((Mixed.move (ext e b) (floor e b) (trans N)
    ((kp_rules _).mp (inherits ((kp_rules _).mpr b))) q).mp (SetLogic.sound (withModels e k) h))

theorem withSameValue (i : Nat) : o (WithInd i) = o (Host i) :=
  le_antisymm (Increment.relation fun q => (withSame i q).mp)
    (Increment.relation fun q => (withSame i q).mpr)

theorem withLess (i : Nat) : o (WithInd i) < o (Rich i) := by
  rw [withSameValue]
  exact increase i

theorem withMisses (i : Nat) : ¬ Provable (WithInd i) (WF (witness i)) :=
  fun t => unprovable i ((withSame i _).mp t)

end

end MahloDomains.Shift

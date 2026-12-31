module

public import IIR.Interpretation.Inclusion

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.StableTest

section
/-! One transfer of the same bounded formula and parameters suffices for the local
test and for recovering induction. -/
open Annotated.Layered.Mahlo.VTree Annotated.Layered.Mahlo.VTree.Tower
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.NamesModel
open SetLogic (PR F AxSet Matrix cons neg ren)
open SetLogic.PR.Arith (TI v₁ count)
open GeneralIIR.Subgraph (Test Goal)
variable [Book] [Recipes] [WithTrees]
variable {q : PR 2} {w : Tower.World} {T : AxSet}

def Dismiss {k} (B : F k) : Prop :=
  ∀ (v : Tower.World), v.height = 0 → ∀ η : v.args k, At v η B → v.endAt

theorem stableOnce {k} (A : F k) (C : F (k+1))
    (hide : Dismiss (.and (ren Fin.succ A) (neg C)))
    (h : w.height = 0) (e : w.args k) (x : w.D) (t : At w e A) :
    At w (cons x e) C := by
  apply (localDiagram.val C).stable (w:=w) (ρ:=cons x e)
  intro v r a
  let η := move r (cons x e)
  have z : At v (η ∘ Fin.succ) A := pushAt (A:=A) (ρ:=e) r t
  have u : At v η (neg C) := (atNeg v η C).mpr a
  exact hide v ((flatHeight r).trans h) η
    ((atBoth v η (ren Fin.succ A) (neg C)).mpr ⟨(atRename v η Fin.succ A).mpr z,u⟩)

theorem Moves.dismiss (m : Moves q T) (p : SetLogic.Provable T (Goal q)) : Dismiss (clash q) := by
  intro v h η u
  obtain ⟨s,g,b,f,o⟩ := m v h η u
  exact b (settled p s g f o)

theorem Moves.read (m : Moves q T) (p : SetLogic.Provable T (Goal q))
    (h : w.height = 0) (e : w.args (count q + 2)) (x : w.D)
    (t : At w e (Test q)) :
    At w (cons x e) (TI (Fin.succ 0) (Fin.succ v₁) 0) :=
  stableOnce (Test q) (TI (Fin.succ 0) (Fin.succ v₁) 0) (m.dismiss p) h e x t

variable [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [WithComputation]

theorem Moves.trial (m : Moves q T) (p : SetLogic.Provable T (Goal q)) : Trial q := by
  intro ρ r
  apply (localAt q (TI (Fin.succ 0) (Fin.succ v₁) 0) Endpoint.start _).mpr
  exact m.read p (w:=ground q Endpoint.start) rfl ρ (test q Endpoint.start)
    ((localAt q (Test q) Endpoint.start ρ).mp r)

theorem Moves.answer (m : Moves q T) (base : ∀ ⦃A⦄, SetLogic.KP A → T A)
    (p : SetLogic.Provable T (PR.WF q)) : Answers q :=
  fromTrial (m.trial (GeneralIIR.Subgraph.convert base p))

end

section
/-! Require the closed axioms used in the proof only at the site receiving the bounded
counterexample. The receiving graph may have other roots, and a transfer need not
traverse the entire external theory. -/
open IIR.Beth IIR.Beth.Frame IIR.Beth.Frame.Truth IIR.Beth.Diagram
open SetLogic (AxSet F Seq neg embed Provable)
variable {M : Frame} {d : Diagram M} {w v : M.World}
variable {A B : F 0} {T : AxSet} {k : Nat} {Γ : Seq k}

def Present (d : Diagram M) (w : M.World) (A : F 0) : Prop :=
  d.Holds (w:=w) Fin.elim0 A

theorem Present.any (a : Present d w A) (e : M.Env 0 w) : d.Holds e A := by
  have t : e = Fin.elim0 := funext fun i => Fin.elim0 i
  rw [t]
  exact a

theorem Present.next (a : Present d w A) (u : M.Map w v) : Present d v A := by
  have t : M.move u (Fin.elim0 : M.Env 0 w) = Fin.elim0 := funext fun i => Fin.elim0 i
  unfold Present
  rw [← t]
  exact (d.val A).push u a

def Check (T : AxSet) (Γ : Seq k) : Prop :=
  ∀ {M : Frame} (d : Diagram M) {w : M.World},
  (∀ ⦃A⦄, T A → Present d w A) →
  ∀ ρ : M.Env k w, d.Refute ρ Γ → M.stop w

theorem Check.take {C : F k} (h : Check T (C :: Γ))
    (p : ∀ ⦃A⦄, T A → Present d w A) {ρ : M.Env k w} (e : d.Refute ρ Γ) :
    d.Holds ρ C :=
  (d.val C).stable fun a n => h d (fun _ b => (p b).next a) _ ((e.push a).more n)

theorem inspect (p : SetLogic.Deriv T Γ) : Check T Γ := by
  induction p with
  | init A =>
    intro M d w a ρ h
    have u : (d.val (neg A)).deny.atW ρ := h.tail.head
    rw [opposite,involution] at u
    exact IIR.Beth.Frame.Truth.clash (P := d.val A) h.head u
  | @ax _ C c =>
    intro M d w a ρ h
    refine IIR.Beth.Frame.Truth.clash (P := d.val (embed C)) h.head ?_
    unfold embed
    rw [renamed]
    exact (a c).any (ρ ∘ Fin.elim0)
  | sub s _ h =>
    intro M d w a ρ e
    exact h d a ρ (e.select s)
  | cut A _ _ h g =>
    intro M d w a ρ e
    have t : d.Holds ρ (neg A) := g.take a e
    unfold Holds at t
    rw [opposite] at t
    exact h d a ρ (e.more t)
  | @and _ A B _ _ _ h g =>
    intro M d w a ρ e
    exact IIR.Beth.Frame.Truth.clash (P := (d.val A).meet (d.val B)) e.head ⟨h.take a e.tail,g.take a e.tail⟩
  | @or _ A B _ _ h =>
    intro M d w a ρ e
    have u : ((d.val A).deny.meet (d.val B).deny).atW ρ :=
      (denyDeny _ ρ).mp e.head
    exact h d a ρ ((e.tail.more u.2).more u.1)
  | @all _ A _ _ h =>
    intro M d w a ρ e
    refine IIR.Beth.Frame.Truth.clash (P := (d.val A).each) e.head ?_
    intro v b x
    exact h.take (fun _ z => (a z).next b) ((e.tail.push b).weaken x)
  | ex A x _ h =>
    intro M d w a ρ e
    have r := (d.replace A x).mp (h.take a e.tail)
    exact IIR.Beth.Frame.Truth.clash (P := (d.val A).someAt) e.head (pack _ (ρ x) r)
  | fresh _ h =>
    intro M d w a ρ e
    exact h d a _ (e.weaken (M.seed w))

theorem atBase (p : Provable T A) (a : ∀ ⦃C⦄, T C → Present d w C) : Present d w A :=
  Check.take (inspect p) a (evacuate d Fin.elim0)

end

section
/-! Extract a finite axiom list directly from the given proof, preserving cuts of
arbitrary height. -/
open SetLogic (F AxSet Seq Deriv)
variable {k : Nat} {T : AxSet} {Γ : Seq k}

abbrev Sheet (T : AxSet) := List {A : F 0 // T A}
def Marks (L : Sheet T) : AxSet := fun B => ∃ a ∈ L, B = a.val

theorem add {L K : Sheet T} (h : L ⊆ K) (p : Deriv (Marks L) Γ) :
    Deriv (Marks K) Γ := by
  apply p.replace
  rintro _ ⟨a,e,rfl⟩
  exact SetLogic.ax_theorem ⟨a,h e,rfl⟩

theorem finite (p : Deriv T Γ) : ∃ L : Sheet T, Deriv (Marks L) Γ := by
  induction p with
  | init A => exact ⟨[],.init A⟩
  | @ax _ C c =>
    let a : {B : F 0 // T B} := ⟨C,c⟩
    exact ⟨[a],.ax ⟨a,.head _,rfl⟩⟩
  | sub s _ u =>
    obtain ⟨L,p⟩ := u
    exact ⟨L,.sub s p⟩
  | cut A _ _ h j =>
    obtain ⟨L,p⟩ := h
    obtain ⟨K,q⟩ := j
    exact ⟨L++K,.cut A (add (List.subset_append_left _ _) p) (add (List.subset_append_right _ _) q)⟩
  | and _ _ h j =>
    obtain ⟨L,p⟩ := h
    obtain ⟨K,q⟩ := j
    exact ⟨L++K,.and (add (List.subset_append_left _ _) p) (add (List.subset_append_right _ _) q)⟩
  | or _ h =>
    obtain ⟨L,p⟩ := h
    exact ⟨L,.or p⟩
  | all _ h =>
    obtain ⟨L,p⟩ := h
    exact ⟨L,.all p⟩
  | ex A x _ h =>
    obtain ⟨L,p⟩ := h
    exact ⟨L,.ex A x p⟩
  | fresh _ h =>
    obtain ⟨L,p⟩ := h
    exact ⟨L,.fresh p⟩

end

section
/-! The receiving frame may be any model in which the axioms and the bounded
counterexample are checked at the receiving site. It need not support a further
passage to another level. -/
open Annotated.Layered.Mahlo.VTree Annotated.Layered.Mahlo.VTree.Tower
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open IIR.Beth IIR.Beth.Diagram IIR.Beth.Frame
open SetLogic (PR F AxSet Matrix cons neg ren)
open SetLogic.PR.Arith (TI v₁ count)
open GeneralIIR.Subgraph (Test Goal)
variable {k : Nat} {q : PR 2} {T : AxSet}
variable {M : Frame} {w : M.World} {d : Diagram M}

def Occupied (d : Diagram M) (w : M.World) (T : AxSet) :=
  ∀ ⦃C⦄, T C → Present d w C

def ForcesEnd (T : AxSet) (B : F k) :=
  ∀ {M : Frame} (d : Diagram M) {w : M.World}, Occupied d w T →
    ∀ ρ : M.Env k w, d.Holds ρ B → M.stop w

theorem collision (A : F k) (C : F (k+1)) (ρ : M.Env (k+1) w)
    (p : Present d w (SetLogic.close (SetLogic.imp A (.all C))))
    (h : d.Holds ρ (.and (ren Fin.succ A) (neg C))) : M.stop w := by
  let η : M.Env k w := ρ ∘ Fin.succ
  have z : d.Holds ρ (ren Fin.succ A) := h.1
  have t : d.Holds η A := by
    unfold Diagram.Holds at z
    rw [renamed] at z
    exact z
  have f : d.Holds η (SetLogic.imp A (.all C)) :=
    openAll (d:=d) (w:=w) (A:=SetLogic.imp A (.all C)) p η
  have y : d.Holds (cons (ρ 0) η) C :=
    allAt (d:=d) (w:=w) (ρ:=η) (B:=C)
      (applyAt (d:=d) (w:=w) (A:=A) (B:=.all C) f t) (ρ 0)
  have a : d.Holds ρ (neg C) := h.2
  unfold Diagram.Holds at a
  rw [opposite] at a
  unfold η at y
  rw [uncons] at y
  exact IIR.Beth.Frame.Truth.clash (P:=d.val C) a y

theorem direct (p : SetLogic.Provable T (Goal q)) : ForcesEnd T (clash q) := by
  intro M d w a ρ h
  exact collision (Test q) (TI (Fin.succ 0) (Fin.succ v₁) 0) ρ
    (atBase p a) h

theorem usedOnce (p : SetLogic.Provable T (Goal q)) :
    ∃ L : Sheet T, ForcesEnd (Marks L) (clash q) := by
  obtain ⟨L,d⟩ := finite p
  exact ⟨L,direct d⟩

variable [Book] [Recipes] [WithTrees]

def Visits (B : F k) (T : AxSet) :=
  ∀ L : Sheet T, ForcesEnd (Marks L) B → Dismiss B

theorem Visits.dismiss (h : Visits (clash q) T) (p : SetLogic.Provable T (Goal q)) :
    Dismiss (clash q) := by
  obtain ⟨L,g⟩ := usedOnce p
  exact h L g

end

end Annotated.Layered.StableTest

/-! A bounded test on a pair (domain,index) suffices for the chart argument.
An empty ground index may require a specified bottom domain. At any other
index one asks for a transitive domain containing the previous witnesses.

This version generalizes Stratification.Chart and Stratification.AllHeights. In particular
one can put an admissible cover, rather than just admissibility, on *every*
row. The certificate need not be a function of the indices. -/
namespace UniverseLevels.Certificate
open SetLogic Seven.Graph Seven.Recode Formula SetLogic.Rank
variable {D : Type} {M : Model D} {n : Nat} {S V d x w : D} {A : F 2}

def Item (A : F 2) (M : Model D) (S d x : D) :=
  Sat M (two d x) A ∧
    ∀ c, M.mem c x → ∃ u, M.mem u d ∧ row M.mem S u c

def Chart (A : F 2) (M : Model D) (S : D) :=
  ∀ r, M.mem r S → parts M.mem r (Item A M S)

def Exhibit (A : F 2) (M : Model D) (x y : D) :=
  ∃ d, M.mem d y ∧ ∃ S, M.mem S y ∧ Chart A M S ∧ row M.mem S d x

def Stack (A : F 2) (M : Model D) (w b : D) :=
  Origin.Omega M w ∧ ∀ x, M.mem x w → ∃ y, M.mem y b ∧ Exhibit A M x y

def dChart (a : Matrix A) : Defines .bounded (n := 1)
    (fun _ M ρ => Chart A M (ρ 0)) := by
  unfold Chart
  apply Defines.ball (.var 0)
  unfold Formula.enter
  apply dParts (p := fun _ M ρ => Item A M (ρ 1)) (.var 0)
  unfold unpacked Item
  repeat' first | apply dTwo a | apply dRow | formula_step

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

/-- No common choice operation for the witnesses is required. -/
def Extensible (M : Model D) (A : F 2) :=
  ∀ x b, ∃ d, Transitive M d ∧ Sat M (two d x) A ∧
    ∀ z, M.mem z x → M.mem b d

theorem step (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (s : Extensible M A) (x : D)
    (g : ∀ z, M.mem z x → ∃ y, Exhibit A M z y) : ∃ y, Exhibit A M x y := by
  obtain ⟨b,p⟩ := collect a k e x g
  obtain ⟨d,t,r,i⟩ := s x b
  obtain ⟨S,c,j⟩ := gather a k e d
  apply append k e c (d := d)
  refine ⟨r,?_⟩
  intro z h
  obtain ⟨y,v,u,h₁,U,h₂,l,o,h₃,r₀⟩ := p z h
  have yd := t (i z h) v
  exact ⟨u,t yd h₁,o,j U (t yd h₂) l o h₃,r₀⟩

def dHas (a : Matrix A) : Defines .unbounded (n := 1)
    (fun _ M ρ => ∃ y, Exhibit A M (ρ 0) y) := Defines.ex (dExhibit a).weaken

theorem all (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (s : Extensible M A) :
    ∀ x, ∃ y, Exhibit A M x y :=
  (dHas a).induction k e Fin.elim0 (step a k e s)

theorem stack (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (s : Extensible M A) :
    ∃ w b, Stack A M w b := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨b,g⟩ := collect a k e w (fun z _ => all a k e s z)
  exact ⟨w,b,o,g⟩

theorem capture (a : Matrix A) (k : KPRules M) (e : Extensional M)
    (lim : ∀ z, ∃ d, M.mem z d ∧ Interior M d Seven.table) (s : Extensible M A) :
    TrueIn M (Increment.next (sentence a)) := by
  obtain ⟨w,b,t⟩ := stack a k e s
  apply (Increment.read ..).mpr
  intro x
  obtain ⟨y,i,j⟩ := k.pair w b
  obtain ⟨z,v,r⟩ := k.pair x y
  obtain ⟨d,h,p⟩ := lim z
  refine ⟨d,p.trans h v,p,(true_domain ..).mp ?_⟩
  let w' : {u // M.mem u d} := ⟨w,p.trans (p.trans h r) i⟩
  let b' : {u // M.mem u d} := ⟨b,p.trans (p.trans h r) j⟩
  exact (meaning a (ext_domain e p.trans)).mpr ⟨w',b',
    (absolute (dStack a) e p.trans (two b' w')).mpr t⟩

end UniverseLevels.Certificate

namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch

section
/-! An externally finite chain of recursively inaccessible sets above the
requested Mahlo sets. No closure of the ambient universe under either
operation, and no quantifier over coded chains of arbitrary length. -/
variable {D : Type} {M : Model D} {w d y : D} {b n i : Nat} {q : PR 2}

/-- The count is the number of recursively Mahlo members, including zero. -/
def mahloRequest : Nat → F 0
  | 0 => SetLogic.ext
  | m+1 => FiniteTarget.sentence m

theorem pureMahlo (b : Nat) : SetLogic.Pure (mahloRequest b) := by
  cases b with
  | zero => exact KP.pure .extAx
  | succ i => exact FiniteTarget.pure i

/-- The same finite test for admissibility as in the upper interpretation.
The extra sentence requires an admissible containing each parameter. -/
def inaccessibleTest : F 1 := .and (inside 0 Seven.table) (restrict 0 (embed (ax 1)))

def column (b : Nat) : Nat → F 1
  | 0 => .and inaccessibleTest (restrict 0 (embed (mahloRequest b)))
  | n+1 => .and inaccessibleTest (bex 0 (ren (fun _ => 0) (column b n)))

def request (b n : Nat) : F 0 := .ex (column b n)

def finite (b n : Nat) := Increment.theory (request b n)

/-- The n-th axiom requests n+1 ordinary domains above b Mahlo domains. -/
inductive External (b : Nat) : AxSet where
  | base {C : F 0} : KP C → External b C
  | step (n : Nat) : External b (request b n)

theorem boundedInaccessible : Matrix inaccessibleTest :=
  .both (matrix_inside ..) (((pureAx 1).rename Fin.elim0).within 0)

theorem boundedColumn (b n : Nat) : Matrix (column b n) := by
  induction n with
  | zero => exact .both boundedInaccessible (((pureMahlo b).rename Fin.elim0).within 0)
  | succ n ih => exact .both boundedInaccessible (.some (ih.rename _))

theorem pureRequest (b n : Nat) : SetLogic.Pure (request b n) := .some (boundedColumn b n).pure

def Ordinary (M : Model D) (x : D) :=
  Interior M x Seven.table ∧ Within M x (ax 1)

def Stack (M : Model D) (b : Nat) : Nat → D → Prop
  | 0, x => Ordinary M x ∧ Within M x (mahloRequest b)
  | n+1, x => Ordinary M x ∧ ∃ y, M.mem y x ∧ Stack M b n y

theorem readOrdinary : Sat M (one d) inaccessibleTest ↔ Ordinary M d := by
  simp only [inaccessibleTest, Sat, sat_inside, sat_restrict, scoped_embed]
  rfl

theorem readColumn (b n : Nat) (d : D) :
    Sat M (one d) (column b n) ↔ Stack M b n d := by
  induction n generalizing d with
  | zero =>
    rw [column, Sat, readOrdinary, sat_restrict, scoped_embed]
    rfl
  | succ n ih =>
    rw [column, Sat, readOrdinary, sat_bex, Stack]
    apply and_congr_right
    intro _
    apply exists_congr
    intro x
    rw [sat_ren]
    have e : cons x (one d) ∘ (fun _ : Fin 1 => 0) = one x := by
      funext i
      have : i = 0 := by omega
      subst i
      rfl
    rw [e, ih]
    rfl

theorem meaning (M : Model D) (b n : Nat) :
    TrueIn M (request b n) ↔ ∃ d, Stack M b n d :=
  exists_congr (readColumn b n)

theorem Stack.ordinary (h : Stack M b n d) : Ordinary M d := by
  cases n <;> exact h.1

theorem Stack.supply (h : Stack M b n d) : Supply M (insideD M d) b := by
  induction n generalizing d with
  | zero =>
    cases b with
    | zero => trivial
    | succ b =>
      have a : TrueIn (onDomain M d) (FiniteTarget.sentence b) := (true_domain ..).mpr h.2
      obtain ⟨⟨x,l⟩,t⟩ := (FiniteTarget.meaning ..).mp a
      exact ⟨x,l,(FiniteTarget.subdomain h.1.1.trans l).mp t⟩
  | succ n ih =>
    obtain ⟨t,y,e,u⟩ := h
    cases b with
    | zero => trivial
    | succ b =>
      obtain ⟨x,m,k⟩ := ih u
      exact ⟨x,t.1.trans e m,k⟩

theorem Ordinary.weak (f : Frame M w) (h : Ordinary M d) : Weak M w d :=
  ⟨Table.inside f h.1, ladder f h.1 h.2⟩

end

section
/-! At the highest level requiring Mahlo reflection all remaining
allocations can be made inside that domain. Only the ordinary levels
above it need any additional sets in the ambient model. -/
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}
variable {A : Nat → Prop} {L : List Nat}

theorem activeAllocation (f : Frame M w) (s : Supply M (insideD M d) b)
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L) (a : A k) :
    ∃ y, M.mem y d ∧ Plan M w A k y := by
  obtain ⟨y,m,j,e,t,r⟩ := takeOne s l (covers k (Nat.le_refl _) a)
  obtain ⟨u,v⟩ := withinDomain f e
  refine ⟨y,j,?_⟩
  cases k with
  | zero => exact ⟨u,fun _ => e⟩
  | succ k =>
    obtain ⟨x,o,h⟩ := plan f v t (n := k) r (F := A) fun i lt h =>
      (List.mem_erase_of_ne (by omega)).mpr (covers i (by omega) h)
    exact ⟨u,fun _ => e,x,o,h⟩

/-- Beyond the suffix of n+1 ordinary layers, the very next layer must
be a marked one. At the bottom the antecedent is empty. -/
def Reached (A : Nat → Prop) (k n : Nat) : Prop :=
  k ≤ n ∨ ∃ i, i ≤ k ∧ k ≤ i + n + 1 ∧ A i

theorem allocate (f : Frame M w) (s : Stack M b n d)
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L) (h : Reached A k n) :
    ∃ y, (y = d ∨ M.mem y d) ∧ Plan M w A k y := by
  induction n generalizing d k with
  | zero =>
    by_cases e : A k
    · obtain ⟨y,j,t⟩ := activeAllocation f s.supply l covers e
      exact ⟨y,.inr j,t⟩
    refine ⟨d,.inl rfl,?_⟩
    have w := s.ordinary.weak f
    cases k with
    | zero => exact ⟨w,fun q => (e q).elim⟩
    | succ k =>
      have a : A k := by
        rcases h with bound | ⟨i,r,m,u⟩
        · omega
        · by_cases g : i = k+1
          · exact (e (g ▸ u)).elim
          have p : i = k := by omega
          exact p ▸ u
      have c (i) (v : i ≤ k) := covers i (Nat.le_succ_of_le v)
      exact ⟨w,fun q => (e q).elim,activeAllocation f s.supply l c a⟩
  | succ n ih =>
    by_cases e : A k
    · obtain ⟨y,j,t⟩ := activeAllocation f s.supply l covers e
      exact ⟨y,.inr j,t⟩
    refine ⟨d,.inl rfl,?_⟩
    have w := s.ordinary.weak f
    cases k with
    | zero => exact ⟨w,fun q => (e q).elim⟩
    | succ k =>
      obtain ⟨o,x,j,t⟩ := s
      have r : Reached A k n := by
        rcases h with bound | ⟨i,r,m,u⟩
        · exact .inl (by omega)
        · by_cases g : i = k+1
          · exact (e (g ▸ u)).elim
          exact .inr ⟨i,by omega,by omega,u⟩
      obtain ⟨y,a,c⟩ := ih t (fun i v => covers i (Nat.le_succ_of_le v)) r
      have p : M.mem y d := a.elim (fun eq => eq.symm ▸ j) (o.1.trans j)
      exact ⟨w,fun q => (e q).elim,y,p,c⟩

theorem tracksFor (f : Frame M w) (c : TrueIn M (request b n))
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L) (h : Reached A k n) :
    ∃ T, Track (machine f) (rules (machine f)) k T ∧ Covered (machine f) T k A := by
  obtain ⟨d,s⟩ := (meaning ..).mp c
  obtain ⟨_,_,p⟩ := allocate f s l covers h
  obtain ⟨T,t,_,a,_⟩ := build f p
  exact ⟨T,t,a⟩

end

end UniverseLevels

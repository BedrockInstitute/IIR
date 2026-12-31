module

public import IIR.MahloStep.FiniteLists

@[expose] public section

set_option autoImplicit false

/-! Give the finite parameter tuples addresses, then combine all the separation and
collection requirements specified externally or by bounded formula codes. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open LocalTruth (Meant unitEnv unitAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem readers [Charged 0] [Charged i] [Deep i] (s : Valid E i M a π p) (P : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : All E i M a π p (candidates i M) (script i M P ρ))
    (v : Ready E i (candidates i M) t) (B : Data) (S : List Index) :
    ∃ W V A C, Branches E i W V A C (localNames i M) ∧
      Recorded E i W V A (candidates i M) t ∧ Intact E i M W A S ∧
      Due E i M a π p W A (script i M P ρ) B := by
  let k := inputs s P h
  let o₀ := s.view.source
  obtain ⟨T,b,o,W,V,A,C,D,d,j,z,l,y,q,g⟩ := makeAtlasWith s.localSite s.view v
    (All.team u s (Guard.read s.view).namesTy k.ask) k _
    (Supply.add (green o₀) (Supply.add (fileReady o₀ (pad :: B)) (intactReady o₀ S)))
  let m := recordBook i M a π p (script i M P ρ) T b o W V A C D
  have d₀ : Built E i m := d
  obtain ⟨c,t,u,z₁⟩ := d₀.mounted j (sound i M) l y
  refine ⟨_,_,_,_,d₀.book.names.toBranches,z,g,?_⟩
  exact Folio.ask (V:=V) (T:=T) (b₀:=b) (o:=o) (D₀:=D) s k j z₁ q

theorem teamBill [Charged i] [Charged 0] [Deep i] (s : Valid E i M a π p) (P : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : All E i M a π p (candidates i M) (script i M P ρ)) (B : Data) (S : List Index) :
    ∃ W V A C, Branches E i W V A C (localNames i M) ∧
      Inscribed E i M W A ρ ∧ Intact E i M W A S ∧
      Due E i M a π p W A (script i M P ρ) B := by
  let d := (Guard.read s.view).namesTy
  let q₀ := tagAt d (voidType E i) (Guard.clearAt d)
  obtain ⟨y,y₀,_,k⟩ := arguments d q₀ h
  obtain ⟨W,V,A,C,b,t,g⟩ := readers s P h u y₀ B S
  exact ⟨_,_,_,_,b,fun v => (k v).register t,g⟩

end Folio
end VTree.Guard.Outer
end Annotated.Layered.Mahlo

section
set_option maxRecDepth 3000
set_option maxHeartbeats 540000

/-! The common guard at this point yields transitivity, replies to every initial
question and the evidence for each collection instance. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.DomainTests
open Guard Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open VTree.Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Guard.Outer.Folio (Row Data pad stamp bill billMove teamBill)
open AddressClosure.LocalFields.LocalTruth (unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Deck X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

structure Issued (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Deck X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Data) (w W V A C : Obj X) : Prop where
  shape : Branches E i W V A C (localNames i M)
  args : Inscribed E i M W A ρ
  domain : TransitiveDomain E i (i+1) (localNames i M) N G (Outer.domain i M W A) ρ
  answers : AllSolved E i (i+1) (localNames i M) N G R
    (Outer.domain i M W A) (Outer.domain i M W A) w
  collected : DomainTests.LocalTruth.Meant E i (i+1) (localNames i M) N G
    (stamp B) (AddressClosure.LocalFields.LocalTruth.unitEnv (Outer.domain i M W A)) w

variable {B : Data}

omit [WithComputation] in
theorem Issued.select [Deep i] (u : Issued E i M N D R ρ B w W V A C)
    (s : Sense E i (i+1) (localNames i M) N D) (w₀ : Here E N w)
    (r : Row) (v : r ∈ pad :: B) : Actual E i M N D R ρ r.2 w W V A C :=
  ⟨u.shape,u.args,u.domain,u.answers,(certs s u.domain.typed w₀ B).mp u.collected r v⟩

theorem readAt [Charged i] [Charged 0] [Deep i] (s : Guard.Outer.Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E (c.room i) w)
    (b : Outer.Valid E i M a π p) (e : Step E i M a π p (c.entry w) σ)
    (z : Live E i M a π p (bill i M W A f y B)) :
    Issued E i M (c.room i) (localDeck i M G) R ρ B w W V A C := by
  let m := s.positions.actual w₀
  let x₀ := servesAt b.view v.base.small v.names h y₀.typed
  let t₀ := Outer.Folio.available b.view v B
  obtain ⟨hx,ht⟩ := splitMeet b x₀ t₀ z
  have d : TransitiveDomain E i (i+1) (localNames i M) (c.room i) (localDeck i M G) (Outer.domain i M W A) ρ :=
    House.bundle (DomainTests.Interpretation.top s) (s.lit b.origin.source) v h₀ g
  refine ⟨v,g,d,DomainTests.Interpretation.closed s v h y₀ q₀ p₀ w₀ (e.force b m (liveForce b x₀ hx)),?_⟩
  exact (DomainTests.Interpretation.matrix s (stamp B) (AddressClosure.LocalFields.LocalTruth.unitAt d.typed) w₀).mp
    (e.force b m (liveForce b t₀ ht))

variable {S : List Index}

def Excluded (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Deck X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Data) (S : List Index) (w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
    Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      Intact L i (M.to m) W A S →
      Issued L i (M.to m) (N.to m) (G ∘ m) (R ∘ m) (change ρ m) B v W V A C →
      Halt L (N.to m) v

omit [WithTrees] [WithComputation] in
theorem Excluded.pull (z : Excluded E i M N D R ρ B S w) (r : Arrow L E m) :
    Excluded L i (M.to m) (N.to m) (D ∘ m) (R ∘ m) (change ρ m) B S (w ∘ m) :=
  fun u => z (r.comp u)

theorem Excluded.impossible [Deep i] [Charged 0] [Charged i] (s : Guard.Outer.Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E (c.room i) w)
    (z : Excluded E i M (c.room i) (localDeck i M G) R ρ B S w)
    (e₀ : Intact E i M W A S) (b : Outer.Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u : Live E i M a π p (bill i M W A f y B)) : Stop E i M a π p := by
  obtain ⟨t,t₀,r,j,l⟩ := s.positions.advance w₀ b e
  apply l
  exact z (.refl _) t₀ r e₀ (readAt s v h y₀ q₀ p₀ h₀ g t₀ b j u)

theorem Excluded.refute [Deep i] [Charged 0] [Charged i] (s : Guard.Outer.Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E (c.room i) w) (z : Excluded E i M (c.room i) (localDeck i M G) R ρ B S w)
    (e₀ : Intact E i M W A S) (b : Outer.Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ) :
    Refute E i M a π p (bill i M W A f y B) := by
  intro Y L m t τ r d k u
  rw [billMove] at u
  exact Excluded.impossible (s.pull r) (v.pull r) (h.pull r) (y₀.pull r) (q₀.pull r)
    (p₀.pull r) (h₀.pull r) (pullInscribed g r) (w₀.pull r) (Excluded.pull z r) (e₀.pull r)
    d ((e.pull r).compose k ((s.positions.actual w₀).pull r) (b.pull r) d) u

theorem Excluded.pay [Deep i] [Charged 0] [Charged i] (s : Guard.Outer.Interpretation E i M a π c G)
    (P : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w)
    (z : Excluded E i M (c.room i) (localDeck i M G)
      (DomainTests.Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) P ρ) ρ B S w)
    (b : Outer.Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (u₀ : All E i M a π p (candidates i M) (script i M P ρ)) :
    Response E i M p.field (p.route a π) p.test p.prior := by
  obtain ⟨W,V,A,C,v,t,j₀,d,τ,j,y,d₀,g,y₀,u⟩ := teamBill b P h u₀ B S
  let a₁ := (inputs b P h).ask
  let k := servesAt b.view v.base.small v.names a₁ y₀.typed
  let r := meetAt b.view k (Outer.Folio.available b.view v B)
  apply Response.before g
  exact Refute.reclaim (Excluded.refute s v a₁ y₀ (DomainTests.Interpretation.questions s P h)
    (DomainTests.Bounded.regular (DomainTests.Interpretation.top s) P h) h t w₀ z j₀ b e) b r d₀ g.down y₀.typed u

theorem beginAt [Charged i] [Charged 0] [Deep i] (s : Guard.Outer.Interpretation E i M a π c G)
    (P : Code (k+2)) (B : Data) (S : List Index)
    (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w)
    (u₀ : Has E (DomainTests.demand i M c G P ρ) w)
    (z : Excluded E i M (c.room i) (localDeck i M G)
      (DomainTests.Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) P ρ) ρ B S w) :
    Halt E (c.room i) w := by
  have l : All E i M a π (c.entry w) (candidates i M) (script i M P ρ) :=
    (DomainTests.Interpretation.total s P h w₀).mpr u₀
  let b := s.positions.actual w₀
  apply (s.positions.stopAt w₀).mpr
  apply b.stops
  intro Y L m d σ j d₀ u
  let t := b.pull j
  obtain ⟨v,e⟩ := focusStep t d₀ u (u.view.form t.small) (rawGrows u.view t.rising)
    (fun _ _ y => y)
  apply unfocus t u v
  have l₁ : All L i (M.to m) (a.to m) (π ∘ m) (Outer.focus (a.to m) ((c.entry w).to m) d σ _)
      (candidates i (M.to m)) (script i M P ρ ∘ m) :=
    Step.all e t v (All.later l j)
  rw [scriptMove] at l₁
  have z₁ : Excluded L i (M.to m) ((c.to m).room i) (localDeck i M G ∘ m)
      (DomainTests.Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) P ρ ∘ m)
      (change ρ m) B S (w ∘ m) := Excluded.pull z j
  rw [DomainTests.Bounded.binaryChange] at z₁
  exact Excluded.pay (s.pull j) P (h.pull j) (w₀.pull j) z₁ v e l₁

theorem extractList [Deep i] [Charged i] [Charged 0] (s : Guard.Outer.Interpretation E i M a π c G)
    (P : Code (k+2)) (B : Data) (S : List Index) (h : Env E i (localNames i M) ρ)
    (w₀ : Here E (c.room i) w) (u₀ : Has E (DomainTests.demand i M c G P ρ) w) (q : Fixed E (c.room i) j Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v W V A C : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      Intact L i (M.to m) W A S →
      Issued L i (M.to m) ((c.room i).to m) (localDeck i M G ∘ m)
        (DomainTests.Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) P ρ ∘ m)
        (change ρ m) B v W V A C → Has L (Q ∘ m) v) : Has E Q w := by
  let t := s.names.site
  refine q.extract w₀ (t.dismiss (t.fitsNo q.typed) w₀ ?_)
  intro Y L m v r v₀ e n₀
  have h₁ : Has L (DomainTests.demand i M c G P ρ ∘ m) v :=
    (((DomainTests.Interpretation.questions s P h).typed s.positions).valid t).move r (w₀.pull r) v₀ e (u₀.pull r)
  rw [DomainTests.demandMove] at h₁
  refine beginAt (s.pull r) P B S (h.pull r) v₀ h₁ ?_
  intro Z K n u W V A C b u₁ e₁ e₂ g
  let p := r.comp b
  refine (t.pull p).refute (q.typed.pull p) (v₀.pull b) (n₀.pull b) u₁ e₁ ?_
  refine f₀ p u₁ (t.chain p (w₀.pull p) (v₀.pull b) u₁ (e.pull b) e₁)
    (W:=W) (V:=V) (A:=A) (C:=C) e₂ ?_
  change Issued K i ((M.to m).to n) (((c.room i).to m).to n) ((localDeck i M G ∘ m) ∘ n)
    ((DomainTests.Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) P ρ ∘ m) ∘ n)
    (change (change ρ m) n) B u W V A C
  rw [DomainTests.Bounded.binaryChange]
  exact g

end Folio
end VTree.DomainTests
end Annotated.Layered.Mahlo

end

section
set_option maxRecDepth 4096
set_option maxHeartbeats 520000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)
variable [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [Charged 0] [Charged i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)

/-- A witness computed now still separates the intended section after any move. -/
def Segmented (v : Point) (A : Code (k+1)) :=
  ∀ (ρ : v.args k) (x : v.D), ∃ z : v.D, ∀ ⦃t : Point⦄ (g : Step v t) (y : t.D),
    inside t y (send g z) ↔ inside t y (send g x) ∧ At t (SetLogic.cons y (move g ρ)) (formula A)

theorem segments (A : Code (k+1)) : Segmented (point s d w₀) A := by
  intro ρ x
  have b := Guard.Model.outer s d
  let h := valuesAt _ ρ
  let q := DomainTests.showSelect b A h x.property
  refine ⟨⟨_,q.code⟩,?_⟩
  intro t f
  let v := point s d w₀
  refine single f (fun t g => ∀ y, inside t y (g ⟨_,q.code⟩) ↔ inside t y (g x) ∧
    At t (SetLogic.cons y (g ∘ ρ)) (formula A)) ?_
  intro Y L m u r a₀ _ y
  unfold At
  rw [matrixAt blank _ _ A]
  unfold reads test
  rw [valuesCons]
  change Has L (DomainTests.member i (i+1) (localNames i M ∘ m) ((c.room i).to m)
    (DomainTests.localDeck i M G ∘ m) y.val
    (Imprint.select i (family i M.pt) (bright i M) x.val A (values v ρ) ∘ m)) u ↔ _
  rw [Imprint.selectMove i (family i M.pt) (bright i M) x.val A (values v ρ) m]
  exact DomainTests.selectLaw (b.pull r) A (h.pull r) (x.property.pull r) y.property a₀

theorem filters {B : SetLogic.F (k+1)} (b : SetLogic.Matrix B) :
    Filter localDiagram (point s d w₀) B := by
  obtain ⟨A,rfl⟩ := Bounded.reify b
  intro v a
  change Segmented v A
  refine single a (fun t _ => Segmented t A) ?_
  intro Y L m u r a₀ _
  rw [pointMove s d w₀ r a₀]
  exact segments (s.pull r) (d.pull r) a₀ A

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

/-! A small index suffices in both cases. The semantic comparison
uses the new room while the number chain stays at the old level. -/
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
open Place.Registry (pad up forget retract)
variable [Book] [Recipes] [WithTrees] {X Y Z : Type}
  {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
  {i j l : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {P Q π : Place.Row X}
open Annotated.Layered.Script.Arithmetic hiding K
open scoped Annotated.Layered.Starting
variable [Layered.Fits j]

namespace BaseChain
open FirstNumerals
variable [BottomRoom] (s : Sense E 0 j F M D) (p : Lit E F M (marks D) t)
include s p

theorem course : Course E 1 (next (Name 0 F)) (Vacant.nil F) (advance F t) := by
  refine ⟨s.core.namesTy.wk (nat E).drop,Vacant.nilAt s.core.syntaxTy,?_⟩
  intro Y L m n b r _ h
  exact (s.core.pull r).pairedAt (p.pull r) h h

theorem termsAt : TermAt E (terms F t) (line num (Name 0 F)) :=
  Wide.full s.core.namesTy (course s p)

theorem numberAt (q : TermAt E a num) : TermAt E (eachName F t a) (Name 0 F) :=
  use (nat E) s.core.namesTy (termsAt s p) q

theorem full : Shows E 0 j F M (marks D) num (unrestricted j) (terms F t) (forever F t) :=
  s.core.entire p (nat E) (termsAt s p)

theorem successor (q : TermAt E a num) (w₀ : Here E M w) :
    Has E (member 0 j F M D (eachName F t a) (eachName F t (succ a))) w := by
  let h := numberAt s p q
  let b := s.core.pairedAt p h h
  let c := numberAt s p (increment q)
  let e := Wide.endEq s.core.namesTy (course s p) q
  exact s.changeSet h b c w₀ (s.conform b c w₀ e.rev) (s.pairing p h h w₀).1

end BaseChain

namespace HighChain
open HigherNumerals
variable [Deep i] [Deep (i+1)] (s : Sense E (i+1) j F M D) (p : Lit E F M (marks D) t)
include s p
theorem successor (q : TermAt E a (num i)) (w₀ : Here E M w) :
    Has E (member (i+1) j F M D (eachName i F t a) (eachName i F t (succ i a))) w := by
  let k := keyType E (i+1) true
  let h := (labels E i).field k
  let u : TermAt E (hold (star (i+1))) (see (i+1) (flag (i+1)) (arityOf i) (key (i+1) true)) :=
    (Script.sole E (i+1)).conv (keyBeta E i true).rev
  let f := termsAt s.core p
  let r := compose h (numType E i) s.core.namesTy f (nextType q)
  let e := composeBeta h (numType E i) s.core.namesTy f (nextType q) u
  let a₀ := use h (numType E i) (nextType q) u
  let q₀ := Script.beta h ((numType E i).wk h.drop) (q.pull h.drop) u
  let d := e.thenEq (arrowEq (numType E i) s.core.namesTy f.same a₀ q₀)
  let h₀ := numberAt s.core p q
  let part := s.each p h r w₀ u h₀ d
  let e₀ := termSucc s.core p q
  let i₀ := (s.core.entire p h r).code
  let i₁ := numberAt s.core p (succType q)
  exact s.changeSet h₀ i₀ i₁ w₀ (s.conform i₀ i₁ w₀ e₀.rev) part

end HighChain

namespace Infinite
open VTree.Infinite
variable [BottomRoom] [Deep i] (s : Sense E i j F M D) (p : Lit E F M (marks D) t)
include s p
theorem full : Shows E i j F M (marks D) (num i) (unrestricted j) (terms i F t) (forever i F t) := by
  cases i with
  | zero => exact BaseChain.full s p
  | succ k =>
    letI := lowerDepth k
    exact HigherNumerals.full s.core p

theorem successor (q : TermAt E a (num i)) (w₀ : Here E M w) :
    Has E (member i j F M D (eachName i F t a) (eachName i F t (succ i a))) w := by
  cases i with
  | zero => exact BaseChain.successor s p q w₀
  | succ k =>
    letI := lowerDepth k
    exact HighChain.successor s p q w₀

end Infinite

end Annotated.Layered.Mahlo.VTree.DomainTests

section
set_option maxRecDepth 4096
set_option maxHeartbeats 520000
namespace Annotated.Layered.Mahlo.VTree.ReflectionStep
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place IIR.Beth
variable [Book] [Recipes] [WithTrees]
open Guard Guard.Outer StableTest StableTest.Rise
open Bounded (Code Env formula)

section
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [Charged i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)
open scoped Annotated.Layered.Starting
namespace Chain
open VTree.Infinite
variable {u v : Point} {t : Obj u.X}
variable (p : Lit u.base u.F u.room (DomainTests.marks u.deck) t)

def carrier : u.D := ⟨_,(DomainTests.Infinite.full u.view p).code⟩

theorem starts : ∃ y : u.D, inside u y (carrier p) := by
  let c := DomainTests.Infinite.full u.view p
  let z := zeroType u.base u.i
  exact ⟨⟨_,c.actual u.view.core z⟩,u.view.put c u.here z (yesAt u.base _ _)⟩

theorem later (x : u.D) (h : inside u x (carrier p))
    (k : ∀ {v : Point} (r : Step u v) (z : v.D),
      inside v z (send r (carrier p)) → inside v (send r x) z → v.endAt) :
    u.endAt := by
  let c := DomainTests.Infinite.full u.view p
  refine u.view.casesAt c x.property u.here u.site.stopped h ?_
  intro Y L m v a r v₀ e a₀ _ q
  let s := u.view.pull r
  let l := p.pull r
  let z := DomainTests.Infinite.full s l
  let a₁ := succType (i:=u.i) (a:=a) a₀
  refine k (.along u r v₀ e) ⟨_,z.actual s.core a₁⟩
    (s.put z v₀ a₁ (yesAt L _ _)) ?_
  exact s.changeMember (z.actual s.core a₀) (x.property.pull r) (z.actual s.core a₁) v₀
    (s.sym (x.property.pull r) (z.actual s.core a₀) v₀ q)
    (DomainTests.Infinite.successor s l a₀ v₀)

theorem along (r : Step u v) (x : v.D) (h : inside v x (send r (carrier p)))
    (k : ∀ {t : Point} (e : Step v t) (z : t.D),
      inside t z (send e (send r (carrier p))) → inside t (send e x) z → t.endAt) :
    v.endAt := by
  revert x
  refine single r (fun v f => ∀ x, inside v x (f (carrier p)) →
    (∀ {t : Point} (e : Step v t) (z : t.D),
      inside t z (send e (f (carrier p))) → inside t (send e x) z → t.endAt) → v.endAt) ?_
  intro Y L m y j b _ x t h
  exact later (u:=u.after j b) (p.pull j) x t h

include p in
theorem infinity : Present localDiagram u SetLogic.infAx := by
  apply Frame.Truth.pack _ (carrier p)
  constructor
  · obtain ⟨x,h⟩ := starts p
    apply Frame.Truth.pack _ x
    constructor
    · exact (Diagram.lookup _ _ _).mpr h
    · apply Diagram.bounded
      intro v a y e
      exact (Diagram.lookup _ _ _).mpr e
  · apply Diagram.bounded
    intro v r y h u a n
    refine along p (.comp r a) (send a y) (persist a h) ?_
    intro z e b l g
    apply Frame.Truth.clash (n e b)
    exact ⟨(Diagram.lookup _ _ _).mpr l,(Diagram.lookup _ _ _).mpr g⟩

end Chain

end

section
variable [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [Charged 0] [Charged i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)
open IIR.RecursiveMahlo (ask)
open SetLogic (cons)
variable {u v : Point}

def rel (u : Point) (A : Code (k+2)) (ρ : u.args k) :=
  DomainTests.Bounded.binary u.i (u.i+1) u.F u.room u.deck A (values u ρ)

omit [WithComputation] [Charged 0] [WithTrees] in
theorem relMove {Y : Type} {L : Base Y} {m : Y → u.X} {t : Obj Y}
    (r : Arrow L u.base m) (z : Here L (u.room.to m) t)
    (A : Code (k+2)) (ρ : u.args k) :
    rel u A ρ ∘ m = rel (u.after r z) A (u.past r z ∘ ρ) :=
  DomainTests.Bounded.binaryChange A _ _

omit [WithComputation] [Charged 0] in
theorem relAt (u : Point) (A : Code (k+2)) (ρ : u.args k) (x y : u.D) :
    u.sees (holds (rel u A ρ) x.val y.val) ↔
      At u (cons y (cons x ρ)) (formula A) := by
  rw [At, matrixAt, reads, test, valuesCons, valuesCons]
  unfold rel
  rw [DomainTests.Bounded.binaryAt]

omit [WithComputation] [Charged 0] in
theorem expose {C : SetLogic.F (k+1)} {ρ : u.args k} (h : At u ρ (.ex C))
    (f : ∀ {Y : Type} {L : Base Y} {m : Y → u.X} {a : Obj Y}
      (r : Arrow L u.base m) (z : Here L (u.room.to m) a),
      Way L (u.room.to m) (u.term ∘ m) a → ∀ y : (u.after r z).D,
      At (u.after r z) (cons y (u.past r z ∘ ρ)) C → (u.after r z).endAt) :
    u.endAt := by
  refine StableTest.unpack (d:=localDiagram) (w:=u) (C:=C) (ρ:=ρ) h ?_
  intro t g
  refine single g (fun v l => ∀ y, At v (cons y (l ∘ ρ)) C → v.endAt) ?_
  exact fun r z b => f r z b

theorem requested (A : Code (k+2)) (ρ : (point s d w₀).args k)
    (h : At (point s d w₀) ρ (IIR.RecursiveMahlo.ask (Bounded.formula A))) :
    Has E (DomainTests.demand i M c G A (values _ ρ)) w := by
  let u := point s d w₀
  let t := DomainTests.Interpretation.questions d A (valuesAt _ ρ)
  apply (t.typed d.positions).bring w₀
  intro Y L m x r x₀
  let l := d.positions.site.pull r
  let p := (t.replies r x₀).rows
  let z := p.stops l
  apply l.dismiss z.fits (w₀.pull r)
  intro Z K n v j v₀ e k₀
  let f := r.comp j
  let q := u.after f v₀
  let y : q.D := ⟨_,x₀.pull j⟩
  let b := Step.along u f v₀ e
  have a : At q (cons y (u.past f v₀ ∘ ρ)) (.ex (formula A)) := h b y
  refine expose (u:=q) (ρ:=cons y (u.past f v₀ ∘ ρ)) (C:=Bounded.formula A) a ?_
  intro T H m₁ w₁ o w₂ e' t₁ g
  let a₁ := (j.comp o)
  let n₁ := (z.pull j).pull o
  let val := p.item a₁ t₁.property
  refine (l.pull a₁).refute val.typed (v₀.pull o)
    (n₁.apply (v₀.pull o) (k₀.pull o) t₁.property) w₂ e' ?_
  change Has H (holds (rel u A ρ ∘ (m ∘ (n ∘ m₁))) (x ∘ (n ∘ m₁)) t₁.val) w₁
  rw [relMove (u:=u) (m:=m ∘ (n ∘ m₁)) (f.comp o) w₂ A ρ]
  apply (relAt _ A _ (⟨_,x₀.pull a₁⟩) t₁).mpr
  have e₁ := Frame.insert (M:=frame) (ρ:=u.past f v₀ ∘ ρ) (x:=y) (Step.along q o w₂ e')
  change At _ (cons t₁ (frame.move (Step.along q o w₂ e') (cons y (u.past f v₀ ∘ ρ)))) _ at g
  rw [e₁] at g
  exact g

end

end Annotated.Layered.Mahlo.VTree.ReflectionStep

end

/-! One reflection instance with parameters and witnesses retained in a
single future domain. The bound quantifies over all actual old members. -/
namespace Annotated.Layered.StableTest.Rise
open IIR.Beth SetLogic
variable {M : Frame} {k : Nat}

structure Common (d : Diagram M) {w} (A : F (k+2)) (ρ : M.Env k w)
    (z : M.D w) : Prop where
  table : Here d z (SetLogic.inside 0 SetLogic.Seven.table)
  closed : ClosedUnder d z
  params : ∀ j, d.Has (ρ j) z
  response : Bound d A ρ z z

def Reflects (d : Diagram M) (w : M.World) : Prop :=
  ∀ ⦃v⦄ (_ : M.Map w v) ⦃k⦄ (A : F (k+2)), Matrix A → ∀ e : M.Env k v,
    d.Holds e (IIR.RecursiveMahlo.ask A) →
    (∀ ⦃u⦄ (f : M.Map v u) (z : M.D u), Common d A (M.move f e) z → M.stop u) → M.stop v

end Annotated.Layered.StableTest.Rise

set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P Q π H₀ θ σ τ : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
variable {l : Nat} {D₁ : Deck X}
  {η : Fin l → Obj X} {d₁ : Fin l} {g₁ : SetLogic.Ren k l}
  {u₁ v₁ : Code k} {R : Place.Matrix X}

def TogetherIn (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D₁ : Deck X)
    (z : Obj X) (ρ : Fin k → Obj X) (w : Obj X) :=
  ∀ t, Has E (DomainTests.member i j F M D₁ (ρ t) z) w

theorem TogetherIn.later [Deep i] [Layered.Fits j] {w' : Obj Y} (p : TogetherIn E i j F M D₁ z ρ w)
    (d : Sense E i j F M D₁) (e : Env E i F ρ) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E M w) (r : Arrow L E m) (v₀ : Here L (M.to m) w')
    (t : Way L (M.to m) (w ∘ m) w') :
    TogetherIn L i j (F ∘ m) (M.to m) (D₁ ∘ m) (z ∘ m) (change ρ m) w' :=
  fun u => (d.memberAt (e u) z₀).move r (w₀.pull r) v₀ t ((p u).pull r)

omit [WithTrees] in
theorem TogetherIn.more (t : TogetherIn E i j F M D₁ z ρ w)
    (g : Has E (DomainTests.member i j F M D₁ x z) w) :
    TogetherIn E i j F M D₁ z (SetLogic.cons x ρ) w := by
  intro a
  cases a using Fin.cases with
  | zero => exact g
  | succ b => exact t b

namespace LocalTruth

omit [Book] [WithTrees] in
theorem rewire (P : Code k) (f : SetLogic.Ren k l) (θ : Fin l → Obj X) :
    Bounded.val i j F M D₁ (AddressClosure.LocalFields.LocalTruth.relabel f P) θ = Bounded.val i j F M D₁ P (θ ∘ f) := by
  induction P generalizing l with
  | mem => rfl
  | meet _ _ a b => rw [AddressClosure.LocalFields.LocalTruth.relabel,Bounded.val,Bounded.val,a,b]
  | deny _ a => rw [AddressClosure.LocalFields.LocalTruth.relabel,Bounded.val,Bounded.val,a]
  | seek _ _ a =>
    rw [AddressClosure.LocalFields.LocalTruth.relabel,Bounded.val,Bounded.val]
    congr 1
    funext r v
    rw [a,SetLogic.cons_up]

end LocalTruth

namespace Relativized
open Guard.Outer.Relativized (clip clipOf output renamed formulaAll formulaInto formulaOutput)
open DomainTests.LocalTruth (Meant)
def Transmits (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Deck X)
    (z : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x y : Obj Y},
    Arrow L E m → Here L (N.to m) v → TermAt L x (Name i (F ∘ m)) →
    TermAt L y (Name i (F ∘ m)) →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) y (z ∘ m)) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x y) v →
    Has L (member i j (F ∘ m) (N.to m) (D ∘ m) x (z ∘ m)) v

structure Based (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Deck X)
    (d : Fin l) (r : SetLogic.Ren k l) (η : Fin l → Obj X) (w : Obj X) : Prop where
  s : Sense E i j F N D
  env : Env E i F η
  here : Here E N w
  down : Transmits E i j F N D (η d)
  stored : TogetherIn E i j F N D (η d) (η ∘ r) w

namespace Based
variable (h : Based E i j F N D d₁ g₁ η w)
include h
omit [WithTrees] in
theorem source : Env E i F (η ∘ g₁) := fun t => h.env (g₁ t)

theorem jump [Layered.Fits j] [Deep i] {v : Obj Y} (r : Arrow L E m)
    (v₀ : Here L (N.to m) v) (e : Way L (N.to m) (w ∘ m) v) :
    Based L i j (F ∘ m) (N.to m) (D ∘ m) d₁ g₁ (change η m) v :=
  ⟨h.s.pull r,h.env.pull r,v₀,fun u => h.down (r.comp u),
    h.stored.later h.s h.source (h.env d₁) h.here r v₀ e⟩

omit [WithTrees] in
theorem more (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x (η d₁)) w) :
    Based E i j F N D d₁.succ (SetLogic.up g₁) (SetLogic.cons x η) w := by
  refine ⟨h.s,h.env.more x₀,h.here,h.down,?_⟩
  rw [SetLogic.cons_up]
  exact TogetherIn.more h.stored x₁

end Based
end Relativized

end Annotated.Layered.Mahlo.VTree.DomainTests

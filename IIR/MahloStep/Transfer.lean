module

public import IIR.MahloStep.Model

@[expose] public section

set_option autoImplicit false

section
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
namespace Tax
open Guard.Outer.Tax (exactCode search prior trigger store small clause unpack)
open Guard.Outer (domain)
open DomainTests.Relativized (Transmits Based exactClip apart)
open DomainTests.LocalTruth (Meant rewire)
open AddressClosure.LocalFields.LocalTruth (foldCode unitEnv certificate swapAt)
variable {x₁ : Fin l} {p₁ : Code (k+1)} {p₂ : Code (k+2)}

section
theorem answer [Deep i] [Layered.Fits j] (h : Based E i j F N D d₁ g₁ η w) (b : Code (k+1)) :
    Meant E i j F N D (search d₁ g₁ b) η w ↔
      Meant E i j F N D (.seek d₁ (AddressClosure.LocalFields.LocalTruth.relabel (SetLogic.up g₁) b)) η w := by
  let s := h.s
  constructor
  · intro z
    refine z.choose s h.env h.here (Meant.valid s h.env _) ?_
    intro Y L m v x r v₀ e x₀ u q
    rw [Bounded.shiftVal]
    let t := h.jump r v₀ e
    refine Meant.item t.s t.env v₀ x₀ u ?_
    rw [Meant,rewire,SetLogic.cons_up]
    exact (apart t b (exactClip b) x₀ u).mp q
  · intro z
    refine z.choose s h.env h.here (Meant.valid s h.env _) ?_
    intro Y L m v x r v₀ e x₀ u q
    rw [Bounded.shiftVal]
    let t := h.jump r v₀ e
    rw [Meant,rewire,SetLogic.cons_up] at q
    refine Meant.item t.s t.env v₀ x₀ u ?_
    exact (apart t b (exactClip b) x₀ u).mpr q
theorem recastPrior [Deep i] [Layered.Fits j] (h : Based E i j F N D d₁ g₁ η w) (P : Code (k+2))
    (e : Has E (member i j F N D (η x₁) (η d₁)) w)
    (z : Meant E i j F N D (prior x₁ d₁ g₁ P) η w) :
    Meant E i j F N D (AddressClosure.LocalFields.LocalTruth.column P g₁ x₁ d₁) η w := by
  refine Meant.all h.s h.env h.here ?_
  intro Y L m v y r v₀ g y₀ y₁
  let t := h.jump r v₀ g
  let u := (h.s.memberAt (h.env x₁) (h.env d₁)).move r (h.here.pull r) v₀ g (e.pull r)
  let a := h.down r v₀ y₀ (t.env x₁) u y₁
  let b := (z.push h.s h.env h.here r v₀ g).member t.s t.env v₀ y₀ a
  exact (answer (t.more y₀ a) P).mp (b.mp t.s (t.env.more y₀) v₀ y₁)
theorem shift [Deep i] [Layered.Fits j] (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2))
    (e : Env E i F ρ) (w₀ : Here E N w) (a : TogetherIn E i j F N D z ρ w)
    (x₀ : TermAt E x (Name i F)) (x₁ : Has E (member i j F N D x z) w)
    (q : Meant E i j F N D (AddressClosure.LocalFields.LocalTruth.account P) (SetLogic.cons x (SetLogic.cons z ρ)) w)
    (v : Meant E i j F N D (trigger P) (SetLogic.cons x (SetLogic.cons z ρ)) w) :
    Meant E i j F N D (store P) (SetLogic.cons x (SetLogic.cons z ρ)) w := by
  let b := (e.more z₀).more x₀
  have u : Based E i j F N D (Fin.succ 0) SetLogic.shift₂
      (SetLogic.cons x (SetLogic.cons z ρ)) w := ⟨s,b,w₀,h,a⟩
  have m := recastPrior (x₁:=0) u P x₁ v
  have n := q.mp s b w₀ m
  have r : Based E i j F N D (0 : Fin (k+1)) (Fin.succ : SetLogic.Ren k (k+1))
      (SetLogic.cons z ρ) w := ⟨s,e.more z₀,w₀,h,a⟩
  apply (answer (r.more x₀ x₁) (Guard.Outer.Tax.small P)).mpr
  rw [unpack]
  exact n
theorem fromRecord [Deep i] [Layered.Fits j] (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2))
    (e : Env E i F ρ) (w₀ : Here E N w) (p : TogetherIn E i j F N D z ρ w)
    (q : Meant E i j F N D (AddressClosure.LocalFields.LocalTruth.ledger P) (SetLogic.cons z ρ) w) :
    Meant E i j F N D (Guard.Outer.Tax.clause P) (SetLogic.cons z ρ) w := by
  refine Meant.all s (e.more z₀) w₀ ?_
  intro Y L m v x r v₀ t x₀ x₁
  have b := (q.push s (e.more z₀) w₀ r v₀ t).member
    (s.pull r) ((e.more z₀).pull r) v₀ x₀ x₁
  rw [VTree.Bounded.consChange] at b ⊢
  let u := ((e.pull r).more (z₀.pull r)).more x₀
  refine Meant.intro (s.pull r) u v₀ ?_
  intro Z K n y a y₀ g d
  let k := r.comp a
  let f := s.core.site.chain k (w₀.pull k) (v₀.pull a) y₀ (t.pull a) g
  let x₂ := ((s.pull r).memberAt x₀ (z₀.pull r)).move a (v₀.pull a) y₀ g (x₁.pull a)
  have c := b.push (s.pull r) u v₀ a y₀ g
  rw [VTree.Bounded.consChange,VTree.Bounded.consChange] at c d ⊢
  exact shift (s.pull k) (z₀.pull k) (fun q => h (k.comp q)) P (e.pull k) y₀
    (p.later s e z₀ w₀ k y₀ f) (x₀.pull a) x₂ c d

end

section
def Reissue (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Deck X)
    (z : Obj X) (C B : Code (k+1)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y} {η : Fin k → Obj Y},
    Arrow L E m → Here L (N.to m) v → Env L i (F ∘ m) η →
      TogetherIn L i j (F ∘ m) (N.to m) (D ∘ m) (z ∘ m) η v →
      Meant L i j (F ∘ m) (N.to m) (D ∘ m) C (SetLogic.cons (z ∘ m) η) v →
      Meant L i j (F ∘ m) (N.to m) (D ∘ m) B (SetLogic.cons (z ∘ m) η) v

theorem up [Deep i] [Layered.Fits j] {C B : Code (k+2)} (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Reissue E i j F N D z C B) :
    Reissue E i j F N D z (AddressClosure.LocalFields.LocalTruth.wrap C) (AddressClosure.LocalFields.LocalTruth.wrap B) := by
  intro Y L m v θ r v₀ p d q
  let e := p.more (z₀.pull r)
  refine Meant.all (s.pull r) e v₀ ?_
  intro Z K n u y a u₀ g y₀ j₀
  have t := (q.push (s.pull r) e v₀ a u₀ g).member (s.pull (r.comp a))
    (e.pull a) u₀ y₀ j₀
  rw [Meant,VTree.Bounded.consChange,rewire,swapAt] at t ⊢
  let x := d.later (s.pull r) p (z₀.pull r) v₀ a u₀ g
  exact h (r.comp a) u₀ ((p.pull a).more y₀) (TogetherIn.more x j₀) t

theorem reissue [Deep i] [Layered.Fits j] {C B : Code (k+1)} (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (w₀ : Here E N w) (h : Reissue E i j F N D z C B)
    (v : Meant E i j F N D (foldCode C) (unitEnv z) w) :
    Meant E i j F N D (foldCode B) (unitEnv z) w := by
  induction k with
  | zero =>
    exact h (.refl E) (η:=Fin.elim0) w₀ (fun z => Fin.elim0 z) (fun z => Fin.elim0 z) v
  | succ k ih => exact ih (up s z₀ h) v
theorem certifies [Deep i] [Layered.Fits j] (s : Sense E i j F N D) (z₀ : TermAt E z (Name i F))
    (h : Transmits E i j F N D z) (P : Code (k+2)) (w₀ : Here E N w)
    (b : Meant E i j F N D (certificate P) (unitEnv z) w) :
    Meant E i j F N D (exactCode P) (unitEnv z) w := by
  refine reissue s z₀ w₀ ?_ b
  intro Y L m v η r v₀ e a
  exact fromRecord (s.pull r) (z₀.pull r) (fun t => h (r.comp t)) P e v₀ a

theorem fromActual [Deep i] {p₂ : Code (l+2)} (s : Sense E i (i+1) (localNames i M) N D) (w₀ : Here E N w)
    (h : DomainTests.Folio.Actual E i M N D R ρ p₂ w W V A C) :
    Meant E i (i+1) (localNames i M) N D (exactCode p₂) (unitEnv (domain i M W A)) w :=
  certifies s h.domain.typed h.domain.transitive p₂ w₀ h.collected

end

end Tax
end Annotated.Layered.Mahlo.VTree.DomainTests

namespace Annotated.Layered.Mahlo.VTree.DomainTests.Child

section
/-! The collection in the seven laws uses the audit C. The external
reflection to this domain tests the other matrix, Triple.universal.delta. -/
open VTree.Bounded (Code formula)
open DomainTests.Relativized (envelope adjoin gather subset basic)
open SetLogic

structure Script where
  a : Code 3
  b : Code 2
  c : Code 2
  d : Code 4
  e : Code 3
  pair : formula a = Seven.sPair.form
  union : formula b = Seven.sUnion.form
  row : formula c = Seven.sRow.form
  pack : formula d = Seven.sPack.form
  audit : formula e = Seven.C

def Script.conditions (s : Script) : List Guard.Outer.Imprint.Index :=
  [⟨2,s.a⟩,⟨1,s.b⟩,⟨1,s.c⟩,⟨3,s.d⟩]

def Script.charges (s : Script) : Guard.Outer.Folio.Data := [⟨1,s.e⟩]

def Script.inside (s : Script) : Code 1 :=
  .meet (envelope adjoin) <| .meet (envelope gather) <|
  .meet (envelope (subset s.a)) <| .meet (envelope (subset s.b)) <|
  .meet (envelope (subset s.c)) <| .meet (envelope (subset s.d)) <|
  .meet (Guard.Outer.Tax.exactCode s.e) (basic 0)

theorem universalTable : SetLogic.Triple.universal.table = Seven.table := rfl

theorem Script.target (s : Script) :
    formula s.inside = SetLogic.inside 0 SetLogic.Triple.universal.table := by
  rw [universalTable,inside]
  simp only [formula,Relativized.literalPair,Relativized.literalUnion,
    Relativized.literalSep,Guard.Outer.Tax.exactCodeOf,Relativized.basicOf,
    s.pair,s.union,s.row,s.pack,s.audit]
  rfl

theorem seven : Nonempty Script := by
  obtain ⟨a,ha⟩ := VTree.Bounded.reify Seven.sPair.cert
  obtain ⟨b,hb⟩ := VTree.Bounded.reify Seven.sUnion.cert
  obtain ⟨c,hc⟩ := VTree.Bounded.reify Seven.sRow.cert
  obtain ⟨d,hd⟩ := VTree.Bounded.reify Seven.sPack.cert
  obtain ⟨e,he⟩ := VTree.Bounded.reify Seven.bounded
  exact ⟨⟨a,b,c,d,e,ha,hb,hc,hd,he⟩⟩

end

section
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
open Guard.Outer
variable {a₀ : Field X} {c : Guard.Outer.Table X} {R : Place.Matrix X}
open AddressClosure.LocalFields.LocalTruth (unitEnv unitAt)
open DomainTests.LocalTruth (Meant)

section
theorem receive [Deep i] [Charged 0] (s : Script)
    (u : Relativized.Setting E i (i+1) M N G W V A C)
    (t : Imprint.Intact E i M W A s.conditions)
    (w₀ : Here E N w)
    (z : DomainTests.Folio.Issued E i M N (localDeck i M G) R ρ s.charges w W V A C) :
    Meant E i (i+1) (localNames i M) N (localDeck i M G)
      s.inside (unitEnv (domain i M W A)) w := by
  let e := unitAt z.domain.typed
  let l := u.target
  have both := Relativized.joined l e w₀
  rw [Script.inside,both,both,both,both,both,both,both]
  refine ⟨Relativized.pairActual u t w₀,Relativized.gatherActual u t w₀,
    Relativized.sliceActual u t w₀ s.a (.head _),
    Relativized.sliceActual u t w₀ s.b (.tail _ (.head _)),
    Relativized.sliceActual u t w₀ s.c (.tail _ (.tail _ (.head _))),
    Relativized.sliceActual u t w₀ s.d (.tail _ (.tail _ (.tail _ (.head _)))),
    ?_,Relativized.basicAt u t e 0 rfl w₀⟩
  exact DomainTests.Tax.fromActual l w₀ (z.select l w₀ ⟨1,s.e⟩ (.tail _ (.head _)))

end

section
/-! Choose the subdomain only when elimination of the stable goal calls
for it. The same name holds the parameters, all answers and the seven laws. -/
theorem extract [WithComputation] [Deep i] [Charged i] [Charged 0]
    (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (b : Script) (B : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (w₀ : Here E (c.room i) w) (u₀ : Has E (DomainTests.demand i M c G B ρ) w)
    (q : Fixed E (c.room i) j Q)
    (f₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v z : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      TransitiveDomain L i (i+1) (localNames i (M.to m)) ((c.room i).to m)
        (localDeck i (M.to m) (G ∘ m)) z (change ρ m) →
      AllSolved L i (i+1) (localNames i (M.to m)) ((c.room i).to m)
        (localDeck i (M.to m) (G ∘ m)) (DomainTests.Bounded.binary i (i+1) (localNames i (M.to m))
          ((c.room i).to m) (localDeck i (M.to m) (G ∘ m)) B (change ρ m)) z z v →
      Meant L i (i+1) (localNames i (M.to m)) ((c.room i).to m)
        (localDeck i (M.to m) (G ∘ m)) b.inside (unitEnv z) v →
      Has L (Q ∘ m) v) : Has E Q w := by
  refine DomainTests.Folio.extractList s B b.charges b.conditions h w₀ u₀ q ?_
  intro Y L m v W V A C r v₀ e t p
  rw [DomainTests.Bounded.binaryChange,Relativized.reindexDeck,Relativized.reindexLocalAddress] at p
  let l := s.pull r
  let a := (l.positions.actual v₀).origin.source
  let u : Relativized.Setting L i (i+1) (M.to m) ((c.room i).to m) (G ∘ m) W V A C :=
    ⟨a,Model.outer a l,l.lit a,p.shape⟩
  exact f₀ r v₀ e p.domain p.answers (receive b u t v₀ p)

end

end

end Annotated.Layered.Mahlo.VTree.DomainTests.Child

end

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

section
open SetLogic (cons)
variable {u v : Point} {A : Code (k+2)} {ρ : u.args k} {z : u.D}

abbrev ExactResponse (u : Point) (A : Code (k+2)) (ρ : u.args k) (z : u.D) :=
  DomainTests.AllSolved u.base u.i (u.i+1) u.F u.room u.deck (rel u A ρ) z.val z.val u.term

omit [WithComputation] [Charged 0] in
theorem bounds (a : ExactResponse u A ρ z) :
    Bound localDiagram (formula A) ρ z z := by
  intro v r
  refine single r (fun v f => ∀ x : v.D, inside v x (f z) →
    (∀ ⦃t : Point⦄ (j : Step v t) (y : t.D), inside t y (send j (f z)) →
      At t (cons y (cons (send j x) (move j (f ∘ ρ)))) (formula A) → t.endAt) → v.endAt) ?_
  intro Y L m t f t₀ h x x₀ b
  let p := u.after f t₀
  let c := (DomainTests.Bounded.regular u.view A (valuesAt _ ρ)).pull f
  refine c.useChoice x.property (z.property.pull f) t₀ (a f t₀ h x.property x₀)
    p.site.stopped ?_
  intro Z K n v y g v₀ e y₀ q l
  let j := Step.along p g v₀ e
  refine b j ⟨y,y₀⟩ q ?_
  apply (relAt _ A _ _ _).mp
  change Has K (holds (rel u A ρ ∘ (m ∘ n)) (x.val ∘ n) y) v at l
  rw [relMove (u:=u) (m:=m ∘ n) (f.comp g) v₀ A ρ] at l
  exact l

omit [WithComputation] [Charged 0] in
theorem readSingle (B : Code 1)
    (h : DomainTests.LocalTruth.Meant u.base u.i (u.i+1) u.F u.room u.deck
        B (AddressClosure.LocalFields.LocalTruth.unitEnv z.val) u.term) :
    Rise.Here localDiagram z (formula B) := by
  refine (matrixAt blank u (cons z Fin.elim0) B).mpr ?_
  unfold reads test
  rw [valuesCons,show values u (Fin.elim0 : u.args 0) = Fin.elim0 from funext fun n => Fin.elim0 n]
  exact h

omit [WithComputation] [Charged 0] in
theorem shared (b : DomainTests.Child.Script)
    (d₀ : DomainTests.TransitiveDomain u.base u.i (u.i+1) u.F u.room u.deck z.val (values u ρ))
    (a : ExactResponse u A ρ z)
    (h : DomainTests.LocalTruth.Meant u.base u.i (u.i+1) u.F u.room u.deck
        b.inside (AddressClosure.LocalFields.LocalTruth.unitEnv z.val) u.term) :
    Common localDiagram (formula A) ρ z := by
  refine ⟨?_,?_,fun i => d₀.contains (.refl _) u.here i,bounds a⟩
  · have t := readSingle (u:=u) (z:=z) b.inside h
    rwa [b.target,DomainTests.Child.universalTable] at t
  · intro v e y r t g x q
    have p := persist (x:=y) (y:=send e z) g r
    refine single (.comp e g) (fun v f => ∀ j, inside v j (f z) →
      ∀ x, inside v x j → inside v x (f z)) ?_ (send g y) p x q
    intro Y L m a r v₀ _ y k x l
    exact d₀.transitive r v₀ x.property y.property k l

end

section
variable {u : Point}

def ReflectAt (u : Point) : Prop :=
  ∀ ⦃k⦄ (A : SetLogic.F (k+2)), SetLogic.Matrix A → ∀ e : u.args k,
    At u e (IIR.RecursiveMahlo.ask A) →
    (∀ ⦃v : Point⦄ (f : Step u v) (z : v.D), Common localDiagram A (move f e) z → v.endAt) → u.endAt

theorem original : ReflectAt (point s d w₀) := by
  intro k A a ρ h j
  obtain ⟨B,rfl⟩ := Bounded.reify a
  obtain ⟨b⟩ := DomainTests.Child.seven
  let v := point s d w₀
  let u := requested s d w₀ B ρ h
  refine DomainTests.Child.extract d b B (valuesAt _ ρ) w₀ u d.positions.site.stopped ?_
  intro Y L m w z r w₁ e p o t
  let q := Step.along v r w₁ e
  let Z : (v.after r w₁).D := ⟨z,p.typed⟩
  exact j q Z (shared (u:=v.after r w₁) (ρ:=v.past r w₁ ∘ ρ) (z:=Z) (A:=B) b p o t)

theorem reflects : Rise.Reflects localDiagram (point s d w₀) := by
  intro v g
  change ReflectAt v
  refine single g (fun w _ => ReflectAt w) ?_
  intro Y L m v r z _
  rw [pointMove s d w₀ r z]
  exact original (s.pull r) (d.pull r) z

end

end Annotated.Layered.Mahlo.VTree.ReflectionStep

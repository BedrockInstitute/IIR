module

public import IIR.Ordinary.Choices

@[expose] public section

set_option autoImplicit false

section
set_option maxRecDepth 3800
set_option maxHeartbeats 640000
namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
open Bounded (Code Env change)
namespace Outer
variable {a d e : Field X} {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
variable {A H₀ : Obj X} {H θ σ τ : Place.Row X} {G : Grid X}
variable {p q t : World X}
variable {c : Table X} {W V A C : Obj X}

section
/-! Index the questions by the actual children of one name. -/
def narrowRate (W A B : Obj X) (R : Rate X) : Rate X :=
  fun L m x => R L m (call (W ∘ m) (B ∘ m) (A ∘ m) x)

variable [Deep i]
theorem reducedTeam (s : Valid E i M a π p) (z : All E i M a π p (candidates i M) f)
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (b : Form E W i) (v : TermAt E A (line W (candidates i M))) :
    Team E i p.field (candidates i M) W
      (narrowRate W A (candidates i M) (asked i M a π p (candidates i M) f)) := by
  let u := (read s.view).namesTy
  intro Y L m x r x₀
  exact (z.team s u h) r (use (b.wk r) (u.wk r) (v.pull r) x₀)

theorem reducedReusable (s : Valid E i M a π p)
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (b : Form E W i) (v : TermAt E A (line W (candidates i M))) :
    Reusable E i p.field (candidates i M) W
      (narrowRate W A (candidates i M) (asked i M a π p (candidates i M) f)) := by
  let u := (read s.view).namesTy
  let l := extendedAt s.view u h s.prompt
  intro Y L m x r x₀
  let t := use (b.wk r) (u.wk r) (v.pull r) x₀
  let z := use (u.wk r) ((queryType s.origin.source).wk r) (l.pull r) t
  intro Z K n d σ y r₁ b₁ c₁ y₁ o
  exact (Registering.basis (a:=p.field.to m) (s.view.pull r) (u.wk r) z).refund
    (s.small.pull r) (s.rising.pull r) r₁ b₁ c₁ y₁ o

end

section
/-! The returned menu works for every indicated child in every
extension. It need not code an entire elementary submodel. -/
variable [Deep i] [Walk i]

theorem paidForChildren (s : Valid E i M a π p) (z : All E i M a π p (candidates i M) f)
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (b : Form E W i) (v : TermAt E A (line W (candidates i M))) :
    ∃ d σ τ y, Ground E i d ∧ Enlarges E i p.field d σ τ ∧
      Ready E i (candidates i M) y ∧
      Condition E i M d (Place.raw σ (p.route a π)) (Place.raw σ p.test)
        p.prior y (serves i M W A f y) := by
  let u := (read s.view).namesTy
  obtain ⟨d,σ,τ,y,d₀,r,y₀,t⟩ := Uncharged.batch Walk.run s.localSite b u
    (reducedTeam s z h b v) (reducedReusable s h b v)
  have j : Owed E i M d (Place.raw σ (p.route a π)) (Place.raw σ p.test)
      W A f p.prior y := by
    intro Y L m x l x₀
    let x₁ := use (b.wk l) (u.wk l) (v.pull l) x₀
    let h₀ := extendedAt s.view u h s.prompt
    let h₁ := use (u.wk l) ((queryType s.origin.source).wk l) (h₀.pull l) x₁
    rw [← extendMove]
    intro Z K n e τ w q g arrow a₀ u₀ z₀
    exact Ticket.read (E:=L) (M:=M.to m) (d:=p.field.to m) (e:=d.to m)
      (H:=p.test ∘ m) (π:=p.route a π ∘ m) (θ:=σ ∘ m) (x:=y ∘ m)
      (f:=call (candidates i M ∘ m) (queries i M ∘ m)
        (extended i M (candidates i M) f p.prior ∘ m) (call (W ∘ m) (candidates i M ∘ m) (A ∘ m) x))
      (s.view.pull l) (r.down.pull l) (s.rising.pull l) h₁ (y₀.pull l) (fun q b g => t l x₀ q b g)
      q g arrow a₀ u₀ z₀
  exact ⟨d,σ,τ,y,d₀,r,y₀,j.full (s.view.compose r.down.view) b v h s.prompt y₀
    (rawGrows r.down.view s.rising)⟩

end

section
/-! The menu is introduced only where a stable goal can eliminate it.
No choice is made at the initial point. -/
def RejectLists (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (c : Table X) (W A f w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v y : Obj Y},
    Arrow L E m → Here L ((c.to m).room i) v → Way L ((c.to m).room i) (w ∘ m) v →
    Ready L i (candidates i (M.to m)) y →
    Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v)
      (serves i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) y) → Halt L ((c.to m).room i) v

omit [WithTrees] in
theorem RejectLists.pull (z : RejectLists E i M a π c W A f w) (r : Arrow L E m) :
    RejectLists L i (M.to m) (a.to m) (π ∘ m) (c.to m)
      (W ∘ m) (A ∘ m) (f ∘ m) (w ∘ m) := fun j => z (r.comp j)

variable [Deep i]
theorem RejectLists.refuse (s : Interpretation E i M a π c G)
    (b : Form E W i) (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (w₀ : Here E (c.room i) w) (z : RejectLists E i M a π c W A f w)

    (b₀ : Valid E i M a π p) (e : Step E i M a π (c.entry w) p σ)
    (y₀ : Ready E i (candidates i M) y) :
    Refute E i M a π p (serves i M W A f y) := by
  intro Y L m q τ r q₀ j l
  let t := s.positions.pull r
  let g := t.actual (w₀.pull r)
  obtain ⟨u,u₀,δ,k,t₀⟩ := t.advance (w₀.pull r) q₀ ((e.pull r).compose j g (b₀.pull r) q₀)
  apply t₀
  refine z r u₀ δ (y₀.pull r) ?_
  rw [servesMove] at l
  let readyServes := servesAt q₀.view (b.wk r) (v.pull r) (h.pull r) (y₀.pull r)
  intro Z K n x ψ l₀ x₀ d z₀
  exact k.force q₀ (t.actual u₀) (liveForce q₀ readyServes l) l₀ x₀ d z₀

end

section
theorem obtainList [Deep i] [Walk i] (s : Interpretation E i M a π c G)
    (b : Form E W i) (v : TermAt E A (line W (candidates i M)))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (w₀ : Here E (c.room i) w) (all : All E i M a π (c.entry w) (candidates i M) f)
    (z : RejectLists E i M a π c W A f w) : Halt E (c.room i) w := by
  let base := s.positions.actual w₀
  apply (s.positions.stopAt w₀).mpr
  apply base.stops
  intro Y L m d σ j d₀ u
  let t := base.pull j
  obtain ⟨k,e⟩ := focusStep t d₀ u (u.view.form t.small) (rawGrows u.view t.rising)
    (fun _ _ y => y)
  apply unfocus t u k
  obtain ⟨d₁,ρ,τ,y,d₁₀,g,y₀,pay⟩ := paidForChildren k
    (Step.all e t k (All.later all j)) (h.pull j) (b.wk j) (v.pull j)
  apply Response.before g
  exact Refute.reclaim (RejectLists.refuse (s.pull j) (b.wk j) (v.pull j) (h.pull j)
    (w₀.pull j) (z.pull j) k e y₀) k (servesAt k.view (b.wk j) (v.pull j) (h.pull j) y₀)
    d₁₀ g.down y₀ pay

end

section
open AddressClosure.LocalFields

theorem Interpretation.wordRefused [BottomRoom] [Walk i] [Deep i] (s : Interpretation E i M a π c G)
    (k : Form E I i) (h : TermAt E g (line I (localNames i M))) (w₀ : Here E (c.room i) w)
    (v : Has E (gather I (denied (c.room i) (hi G I (localNames i M) g))) w) :
    Force E i M a π (c.entry w) (plainFamily i (family i M.pt) (bright i M) I g) := by
  let z := s.positions.actual w₀
  let r := Model.fromWords z.origin.source s
  let t := ((rawRange s.names k h).flip r).all r
  have b : Force E i M a π (c.entry w) (counterList i M I g) :=
    (s.here t.code w₀).mp ((t.atPoint w₀).mpr v)
  apply Force.implies b
  intro Y L m d σ w l _ e w₁ x
  rw [listMove] at x
  rw [familyAlong]
  exact (rawList ((z.origin.pull l).compose e.view) (k.wk l) (h.pull l) w₁).mp x

theorem Interpretation.wordSome [Walk i] [BottomRoom] [Deep i] (s : Interpretation E i M a π c G)
    (h : TermAt E f (queries i M)) (y₀ : Ready E i (candidates i M) y)
    (w₀ : Here E (c.room i) w)
    (t : Force E i M a π (c.entry w) (takeSome i M f y)) :
    Has E (someAt (c.room i) (classOf i (candidates i M) y)
      (hi G (classOf i (candidates i M) y) (localNames i M) (listedAt i M (candidates i M) f y))) w := by
  let k := s.names.namesTy
  let v := s.positions.actual w₀
  let u := arity k y₀
  let l := listedTyped v.origin.source k h y₀
  let z := holdOffAt v.view h y₀
  let d := s.names.guards u l
  have n₀ := (s.invert z w₀).mp ((s.here (takeAt v.view h y₀) w₀).mpr t)
  apply s.names.site.dismiss (d.stops s.names.site).fits w₀
  intro Y L m v r v₀ b g
  apply (s.names.site.pull r).refute (s.names.light r (z.pull r)).typed (w₀.pull r) (n₀.pull r) v₀ b
  apply (s.reads r (z.pull r) v₀).mpr
  have e := (s.pull r).wordRefused (u.wk r) (l.pull r) v₀
  unfold holdOff refusal
  rw [familyAlong]
  intro Z K n t σ r₀
  exact e g r₀

theorem Interpretation.useWordSome [BottomRoom] [Walk i] [Deep i] (s : Interpretation E i M a π c G)
    (h : TermAt E f (queries i M)) (y₀ : AddressClosure.LocalFields.Entries E i W A (candidates i M) y)
    (w₀ : Here E (c.room i) w) (t : Force E i M a π (c.entry w) (takeSome i M f y))
    (q₀ : Fixed E (c.room i) j P)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      TermAt L x (candidates i M ∘ m) → Hull.Has L (candidates i M ∘ m) (W ∘ m) (A ∘ m) x →
      Force L i (M.to m) (a.to m) (π ∘ m) ((c.to m).entry v) (call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) x) →
      Has L (P ∘ m) v) : Has E P w := by
  let k := s.names.namesTy
  let p := (s.positions.actual w₀).origin.source
  let d := s.names.guards (arity k y₀.typed) (listedTyped p k h y₀.typed)
  apply d.obtainSome s.names.site q₀ w₀ (s.wordSome h y₀.typed w₀ t)
  intro Y L m v z r v₀ e z₀ g
  let y₁ := y₀.typed.pull r
  rw [hiMove,ledgerMove] at g
  exact u r v₀ e (itemAt (k.wk r) y₁ z₀) (y₀.slots r z₀)
    (listEq (s.pull r) (h.pull r) y₁ v₀ z₀ g)

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

end

section
set_option maxRecDepth 3000
set_option maxHeartbeats 540000
namespace Annotated.Layered.Mahlo.VTree.DomainTests
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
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

section
theorem Interpretation.wordAnswer [Walk i] [Deep i] [BottomRoom] (s : Guard.Outer.Interpretation E i M a₀ π c G) {B : Code (k+1)}
    (h : Env E i (localNames i M) ρ) (f₀ : Answers E i M f B ρ)
    (y₀ : TermAt E y (candidates i M)) (w₀ : Here E (c.room i) w) :
    Force E i M a₀ π (c.entry w) (call (candidates i M) (localNames i M) f y) ↔
      Has E (Bounded.val i (i+1) (localNames i M) (c.room i) (localDeck i M G) B (SetLogic.cons y ρ)) w :=
  (answerForce (s.positions.actual w₀) h f₀ y₀).trans (wordMatrix s B (h.more y₀) w₀)

theorem Interpretation.wordTwo [BottomRoom] [Walk i] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (x₀ : TermAt E x (candidates i M)) (y₀ : TermAt E y (candidates i M))
    (w₀ : Here E (c.room i) w) :
    Force E i M a₀ π (c.entry w) (call (candidates i M) (localNames i M) (call (candidates i M) (queries i M) (script i M B ρ) x) y) ↔
      Has E (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ) x y) w := by
  have v := s.positions.actual w₀
  let d := (Guard.read v.view).namesTy
  rw [Bounded.binaryAt]
  exact Interpretation.wordAnswer s (h.more x₀) (askTwo v.origin.source B h d d.var x₀) y₀ w₀

theorem Interpretation.wordQuestions [BottomRoom] [Walk i] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) :
    Inquiry E i (i+1) M a₀ π c (candidates i M) (script i M B ρ)
      (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ) := by
  refine ⟨s.names.namesTy,?_⟩
  intro Y L m x r x₀
  refine ⟨⟨s.names.namesTy.wk r,?_⟩,?_⟩
  · intro Z K n y j y₀
    exact (Bounded.regular (Interpretation.walkTop s) B h).fixed (r.comp j) (x₀.pull j) y₀
  · intro Z K n w y j w₀ y₀
    let v := r.comp j
    change Force K i _ _ _ _ (call (candidates i M ∘ (m ∘ n)) (localNames i M ∘ (m ∘ n)) (call (candidates i M ∘ (m ∘ n)) (queries i M ∘ (m ∘ n)) (script i M B ρ ∘ (m ∘ n)) (x ∘ n)) y) ↔
      Has K (holds (Bounded.binary i (i+1) (localNames i M) (c.room i) (localDeck i M G) B ρ ∘ (m ∘ n)) (x ∘ n) y) w
    rw [scriptMove,Bounded.binaryChange]
    exact Interpretation.wordTwo (s.pull v) B (h.pull v) (x₀.pull j) y₀ w₀

theorem Interpretation.wordTotal [BottomRoom] [Walk i] [Deep i] (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (B : Code (k+2)) (h : Env E i (localNames i M) ρ) (w₀ : Here E (c.room i) w) :
    All E i M a₀ π (c.entry w) (candidates i M) (script i M B ρ) ↔
      Has E (demand i M c G B ρ) w :=
  (Interpretation.wordQuestions s B h).total s.positions w₀

end

section
/-! The proposed list supplies its own bounding name. -/
def listName (i : Nat) (M : Room X) (y : Obj X) :=
  domain i M (classOf i (candidates i M) y) (guardAt i (candidates i M) y)

variable [BottomRoom] [Walk i] [Deep i]

omit [Walk i] in
theorem Interpretation.listAt (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (w₀ : Here E (c.room i) w) (y₀ : Ready E i (candidates i M) y) :
    TermAt E (listName i M y) (candidates i M) :=
  let l := s.lit (s.positions.actual w₀).origin.source
  (s.names.entire l (arity s.names.namesTy y₀) (gateAt s.names.namesTy y₀)).code

theorem Interpretation.row (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Ready E i (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a₀ π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (w₀ : Here E (c.room i) w) (x₀ : TermAt E x (candidates i M))
    (t : Force E i M a₀ π (c.entry w) (takeSome i M (call (candidates i M) (queries i M) f x) y)) :
    Has E (solves i (i+1) (localNames i M) (c.room i) (localDeck i M G) R x (listName i M y)) w := by
  let k := s.names.namesTy
  let p := (s.positions.actual w₀).origin.source
  let d := use k (queryType p) h x₀
  let b := s.names.guards (arity k y₀) (listedTyped p k d y₀)
  let l := s.lit p
  apply b.obtainSome s.names.site (p₀.answered x₀ (Interpretation.listAt s w₀ y₀)) w₀
    (s.wordSome d y₀ w₀ t)
  intro Y L m v z r v₀ _ z₀ g
  let y₁ := y₀.pull r
  let u := k.wk r
  let z₁ := itemAt u y₁ z₀
  let p₁ := p₀.pull r
  apply p₁.place (x₀.pull r) ((Interpretation.listAt s w₀ y₀).pull r) v₀ z₁
  · unfold listName Guard.Outer.domain
    rw [familyAlong]
    exact p₁.interpret.atAll (l.pull r) (arity u y₁) (gateAt u y₁) v₀ z₀
  · rw [hiMove,ledgerMove] at g
    exact ((q₀.replies r (x₀.pull r)).correct (.refl _) v₀ z₁).mp
      (listEq (s.pull r) (d.pull r) y₁ v₀ z₀ g)

end

end

section
/-! Every actual member is identified locally with an indexed child.
Use invariance in the input before discarding its guard. -/
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i j : Nat} {F I x y a b f g t w z : Obj X}
  {M N : Room X} {D : Deck X} {G H : Grid X} {P Q π : Place.Row X}
open Guard
open Menu AddressClosure AddressClosure.Registering
open VTree.Bounded (Code Env change)
open AddressClosure.LocalFields
variable {k : Nat} {ρ : Fin k → Obj X} {W V A C : Obj X}
open Guard.Outer
variable {a₀ : Field X} {c : Guard.Outer.Table X} {R : Place.Matrix X}

theorem coversChildren [Deep i] [Layered.Fits j] (u : Regular E i j F N D R)
    (x₀ : TermAt E x (Name i F)) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v r : Obj Y},
      Arrow L E m → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
      TermAt L r (Ix i (F ∘ m) (x ∘ m)) →
      Has L (solves i j (F ∘ m) (N.to m) (D ∘ m) (R ∘ m)
        (below i (F ∘ m) (x ∘ m) r) (z ∘ m)) v) :
    AllSolved E i j F N D R x z w := by
  intro Y L m v y r v₀ e y₀ p
  let t := u.pull r
  apply t.interpret.byMember y₀ (x₀.pull r) v₀ (t.answered y₀ (z₀.pull r)) p
  intro Z K n a l g a₀ e' l₀ _ o
  let f := r.comp g
  exact sameAnswers (u.pull f) (y₀.pull g) ((u.interpret.pull f).core.sub (x₀.pull f) l₀)
    (z₀.pull f) a₀ o (h f a₀ (u.interpret.core.site.chain f (w₀.pull f) (v₀.pull g) a₀ (e.pull g) e') l₀)

end

section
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
variable [BottomRoom] [Walk i] [Deep i]

theorem Interpretation.coversList (s : Guard.Outer.Interpretation E i M a₀ π c G)
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (x₀ : TermAt E x (candidates i M)) (y₀ : Ready E i (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a₀ π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R)
    (w₀ : Here E (c.room i) w)
    (t : Force E i M a₀ π (c.entry w) (serves i M
      (Ix i (localNames i M) x) (child i (localNames i M) x) f y)) :
    AllSolved E i (i+1) (localNames i M) (c.room i) (localDeck i M G) R x (listName i M y) w := by
  let d := s.positions.actual w₀
  refine coversChildren p₀ x₀ (Interpretation.listAt s w₀ y₀) w₀ ?_
  intro Y L m v u r v₀ e u₀
  let k := s.pull r
  let g := k.positions.actual v₀
  obtain ⟨_,a₁⟩ := (k.positions.later (w₀.pull r) v₀).mp e
  have h₁ : Force L i (M.to m) (a₀.to m) (π ∘ m) ((c.to m).entry v)
      (serves i M (Ix i (localNames i M) x) (child i (localNames i M) x) f y ∘ m) :=
    fun j => a₁.force (d.pull r) g (Force.pull t r) j
  rw [servesMove] at h₁
  have b := size k.names.syntaxTy (x₀.pull r)
  have j := children k.names.syntaxTy (x₀.pull r)
  have u₁ := use b k.names.namesTy j u₀
  unfold listName
  rw [domainMove]
  exact Interpretation.row k (h.pull r) (y₀.pull r) (q₀.pull r) (p₀.pull r) v₀ u₁
    (acceptedAtRow g b j (h.pull r) (y₀.pull r) u₀ h₁)

end

end Annotated.Layered.Mahlo.VTree.DomainTests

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
variable {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}
  {i : Nat} [Deep i] [BottomRoom] [AddressClosure.Walk i]
  {M : Room X} {a : AddressClosure.Field X} {π : Place.Row X} {G : Grid X}
  {c : Table X} {w : Obj X} {k : Nat}
variable (s : Site E i M) (d : Interpretation E i M a π c G)
    (w₀ : Here E (c.room i) w)
open SetLogic (cons)
variable {u v : Point}

theorem wordRequested (A : Code (k+2)) (ρ : (freePoint s d w₀).args k)
    (h : At (freePoint s d w₀) ρ (IIR.RecursiveMahlo.ask (Bounded.formula A))) :
    Has E (DomainTests.demand i M c G A (values _ ρ)) w := by
  let u := freePoint s d w₀
  let t := DomainTests.Interpretation.wordQuestions d A (valuesAt _ ρ)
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

end Annotated.Layered.Mahlo.VTree.ReflectionStep

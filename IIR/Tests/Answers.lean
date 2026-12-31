module

public import IIR.Tests.Truth

@[expose] public section

set_option autoImplicit false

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

section
/-! On a fixed list, refusal of the strengthened task entails refusal of the original
task. Only mutual reachability of the source points obtained by projecting the two
replies is required. -/
theorem Paths.transfer [Deep i] (s : Paths E i a p q d σ τ) (u : Valid E i M a π p)
    (v : Valid E i M a π q) (x₀ : TermAt E x (localNames i M)) (w₀ : Here E d.room w) :
    Has E (meaning i M d.room (Place.raw σ (p.route a π)) x) w ↔
      Has E (meaning i M d.room (Place.raw τ (q.route a π)) x) w := by
  let l := u.connect.obeys.view.compose s.old.view
  let r := v.connect.obeys.view.compose s.now.view
  exact parallelMeaning (u.view.compose s.old.view) (v.view.compose s.now.view)
    (s.sync.aim u.origin l.maps r.maps) x₀ (.refl _) w₀

theorem Paths.quiet [Deep i] (s : Paths E i a p q d σ τ) (u : Valid E i M a π p)
    (v : Valid E i M a π q) (z₀ : Ground E i d)
    (h : Admits E i M a π p.prior q.prior)
    (p₀ : Ready E i (candidates i M) x) (w₀ : Here E d.room w)
    (r : Has E (reject i M d.room (Place.raw τ (q.route a π))
      (candidates i M) q.prior x) w) :
    Has E (reject i M d.room (Place.raw σ (p.route a π))
      (candidates i M) p.prior x) w := by
  let b := (read u.view).namesTy
  let f₀ := u.prompt
  let g₀ := v.prompt
  let l := u.view.compose s.old.view
  let j := v.view.compose s.now.view
  refine (absent l b f₀ p₀ w₀).mpr ?_
  intro Y L m y t o y₀ t₀ e g
  let a₀ := itemAt (b.wk o) (p₀.pull o) y₀
  let k := use (b.wk o) ((localWords u.origin.source).namesTy.wk o) (f₀.pull o) a₀
  let x₁ := ((s.pull o).transfer (u.pull o) (v.pull o) k t₀).mp g
  exact (absent j b g₀ p₀ w₀).mp r o y₀ t₀ e (h o (z₀.pull o) ((v.connect.obeys.compose s.now).pull o) a₀ t₀ x₁)

end

section
/-! Pass each question at a successor to the original position. Recover the extension
and list it supplies, then use persistence of refusal at all further successors. -/
theorem Paths.payAt [Deep i] (s : Paths E i a p q d σ τ)
    (u : Valid E i M a π p) (v : Valid E i M a π q)
    (d₀ : Ground E i d) (l : Admits E i M a π p.prior q.prior)
    (x₀ : Ready E i (candidates i M) x)
    {w : Obj Y} (r : Arrow L E m) (w₀ : Here L (d.room.to m) w)
    (b : Has L (reject i M d.room (Place.raw τ (q.route a π))
      (candidates i M) q.prior x ∘ m) w) :
    Has L (reject i M d.room (Place.raw σ (p.route a π))
      (candidates i M) p.prior x ∘ m) w := by
  rw [moveReject] at b ⊢
  exact (s.pull r).quiet (u.pull r) (v.pull r) (d₀.pull r) (Admits.pull l r)
    (x₀.pull r) w₀ b

theorem Step.pay [Deep i] (s : Step E i M a π p q σ)
    (u : Valid E i M a π p) (v : Valid E i M a π q)
    (z : Stop E i M a π p) : Stop E i M a π q := by
  intro Y L m d f r d₀ d₁
  let k := (s.pull r).at d₁.obeys
  obtain ⟨e,e₀,t,b,e₁,x,x₀,h⟩ := z r d₀ k.old.asLink
  refine ⟨e,e₀,t,b,e₁,x,x₀,?_⟩
  let j := (k.coded (u.pull r) (v.pull r)).after e₁.link.obeys
  intro Z K n c g o c₀ c₁ T B y w l w₀ w₁ no'
  let h₀ := (j.pull o).after c₁.obeys
  let i₀ := r.comp o
  refine h o c₀ c₁ l w₀ (h₀.keep l w₀ w₁) ?_
  exact h₀.payAt (u.pull i₀) (v.pull i₀) c₀ (Admits.pull s.admits i₀) (x₀.pull o)
    l w₀ no'

end

section
/-! At each projection back, test the original guard under the small condition.
Further projections are allowed, and the paths need only agree up to pointwise mutual
reachability. -/
def Live (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p : World X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {σ : Place.Row Y} {w : Obj Y},
    Arrow L E m → Ground L i b → Projection L i (p.field.to m) b σ →
    Here L b.room w → Has L (p.test ∘ m) (atW σ w) →
    Has L (meaning i (M.to m) b.room (Place.raw σ (p.route a π ∘ m)) (x ∘ m)) w

omit [WithTrees] in
theorem Live.pull (z : Live E i M a π p x) (r : Arrow L E m) :
    Live L i (M.to m) (a.to m) (π ∘ m) (p.to m) (x ∘ m) :=
  fun o => z (r.comp o)

theorem Step.preserve [Deep i] (s : Step E i M a π p q σ)
    (u : Valid E i M a π p) (v : Valid E i M a π q)
    (x₀ : TermAt E x (localNames i M)) (z : Live E i M a π p x) :
    Live E i M a π q x := by
  intro Y L m b τ y r b₀ h y₀ t
  let k := (s.pull r).at h
  exact (k.transfer (u.pull r) (v.pull r) (x₀.pull r) y₀).mp
    (z r b₀ k.old y₀ (k.keep (.refl _) y₀ t))

theorem Valid.collectOne [Deep i] (s : Valid E i M a π p)
    (x₀ : TermAt E x (candidates i M)) (z : Live E i M a π p (call (candidates i M) (localNames i M) p.prior x)) :
    Stop E i M a π p := by
  refine singleDue s.view (read s.view).namesTy s.prompt x₀ ?_
  intro Y L m e g r b₀ h Z K n v j v₀ w
  rw [meaningMove]
  exact z (r.comp j) (b₀.pull j) (h.obeys.pull j) v₀ w

end

section
/-! Add a question for an arbitrary parameter while keeping the old field, path,
anchor and premise. -/
def askMore (i : Nat) (M : Room X) (p : World X) (I f x : Obj X) : World X :=
  { p with prior := call I (queries i M) (extended i M I f p.prior) x }

theorem Valid.asks [Deep i] (v : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    Valid E i M a π (askMore i M p I f x) :=
  { v with prompt := use b (queryType v.origin.source) (extendedAt v.view b h v.prompt) x₀ }

theorem includeAt [Deep i] (s : View E i i M N π) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (t₀ : TermAt E g (queries i M))
    (x₀ : TermAt E x I) (y₀ : TermAt E y (candidates i M)) (w₀ : Here E N w)
    (r : Has E (meaning i M N π (call (candidates i M) (localNames i M) (call I (queries i M) f x) y)) w ∨
      Has E (meaning i M N π (call (candidates i M) (localNames i M) g y)) w) :
    Has E (meaning i M N π (call (candidates i M) (localNames i M) (call I (queries i M) (extended i M I f g) x) y)) w := by
  let c := (read s).namesTy
  let k := (localWords s.source).namesTy
  let l := (original s (use c k (use b (queryType s.source) h x₀) y₀)).row
  let d := (original s (use c k t₀ y₀)).row
  exact ((extendedReads s b h t₀ x₀ y₀).atPoint w₀).mpr (grant s.target l d w₀ r)

omit [Book] [WithTrees] in
theorem askPrior (i : Nat) (M : Room X) (p : World X) (I f x : Obj X) (m : Y → X) :
    (askMore i M p I f x).prior ∘ m =
      call (I ∘ m) (queries i M ∘ m) (extended i (M.to m) (I ∘ m) (f ∘ m) (p.prior ∘ m)) (x ∘ m) := by
  change call I (queries i M) (extended i M I f p.prior) x ∘ m = _
  rw [actMove,extendMove]

theorem Valid.advances [Deep i] (v : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    Step E i M a π p (askMore i M p I f x) unitRow := by
  refine ⟨v.self.ride,v.self.advance,v.self.keeps,?_⟩
  intro Y L m d σ y w r _ k y₀ w₀ t
  rw [askPrior]
  exact includeAt ((v.origin.pull r).compose k.view) (b.wk r) (h.pull r)
    (v.prompt.pull r) (x₀.pull r) y₀ w₀ (.inr t)

end

section
/-! At any successor, one new reply suffices to answer the challenge obtained by
extending the old question. -/
theorem contributes [Deep i] (s : Valid E i M a π p) (v : Valid E i M a π q)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I)
    (e : Admits E i M a π (askMore i M p I f x).prior q.prior)
    (y₀ : TermAt E y (candidates i M))
    (d₀ : Live E i M a π q (call (candidates i M) (localNames i M) (call I (queries i M) f x) y)) : Stop E i M a π q := by
  apply v.collectOne y₀
  intro Y L m d σ w r z a₀ w₀ k
  let l := (v.connect.obeys.pull r).compose a₀
  let v₀ := (v.view.pull r).compose a₀.view
  refine e r z l (y₀.pull r) w₀ ?_
  rw [askPrior]
  exact includeAt v₀ (b.wk r) (h.pull r) (s.prompt.pull r)
    (x₀.pull r) (y₀.pull r) w₀ (.inl (d₀ r z a₀ w₀ k))

theorem contributeLater [Deep i] {q : World Y} {y : Obj Y}
    (s : Valid E i M a π p) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I)
    (r : Arrow L E m) (v : Valid L i (M.to m) (a.to m) (π ∘ m) q)
    (e : Admits L i (M.to m) (a.to m) (π ∘ m)
      ((askMore i M p I f x).prior ∘ m) q.prior)
    (y₀ : TermAt L y (candidates i M ∘ m))
    (d₀ : Live L i (M.to m) (a.to m) (π ∘ m) q (call (candidates i M ∘ m) (localNames i M ∘ m) (call (I ∘ m) (queries i M ∘ m) (f ∘ m) (x ∘ m)) y)) :
    Stop L i (M.to m) (a.to m) (π ∘ m) q := by
  rw [askPrior] at e
  exact contributes (s.pull r) v (b.wk r) (h.pull r) (x₀.pull r) e y₀ d₀

end

section
/-! Define stable truth using stopping at successors. Totality may appeal only to the
stable readings on candidates supplied later. -/
def Refute (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    Live L i (M.to m) (a.to m) (π ∘ m) q (x ∘ m) →
    Stop L i (M.to m) (a.to m) (π ∘ m) q

def Force (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (x : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    Refute L i (M.to m) (a.to m) (π ∘ m) q (x ∘ m) →
    Stop L i (M.to m) (a.to m) (π ∘ m) q

def NoAnswer (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (f : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y} {y : Obj Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    TermAt L y ((candidates i M) ∘ m) → Force L i (M.to m) (a.to m) (π ∘ m) q (call (candidates i M ∘ m) (localNames i M ∘ m) (f ∘ m) y) →
    Stop L i (M.to m) (a.to m) (π ∘ m) q

def All (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p : World X) (I f : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : World Y} {σ : Place.Row Y} {y : Obj Y},
    Arrow L E m → Valid L i (M.to m) (a.to m) (π ∘ m) q →
    Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) q σ →
    TermAt L y (I ∘ m) → NoAnswer L i (M.to m) (a.to m) (π ∘ m) q (call (I ∘ m) (queries i M ∘ m) (f ∘ m) y) →
    Stop L i (M.to m) (a.to m) (π ∘ m) q

theorem liveForce [Deep i] (s : Valid E i M a π p)
    (x₀ : TermAt E x (localNames i M)) (h : Live E i M a π p x) :
    Force E i M a π p x := by
  intro Y L m q σ r v e k
  exact k (.refl _) v v.self (e.preserve (s.pull r) v (x₀.pull r) (Live.pull h r))

end

section
/-! After adding the question, any subsequent reply forces stopping there. The stable
reading suffices without producing a candidate at the current position. -/
theorem rejectsNew [Deep i] (s : Valid E i M a π p) (b : Form E I j)
    (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    NoAnswer E i M a π (askMore i M p I f x) (call I (queries i M) f x) := by
  intro Y L m q σ y r v e y₀ c
  refine c (.refl _) v v.self ?_
  intro Z K n t τ j₀ z d z₀
  let l := (e.pull j₀).compose d ((s.asks b h x₀).pull (r.comp j₀)) (v.pull j₀) z
  intro B U α d₁ f₁ a₀ b₀ l₀
  exact contributeLater s b h x₀ (r.comp j₀) z l.admits (y₀.pull j₀) z₀ a₀ b₀ l₀

theorem All.test [Deep i] (c : All E i M a π p I f) (s : Valid E i M a π p)
    (b : Form E I j) (h : TermAt E f (line I (queries i M))) (x₀ : TermAt E x I) :
    Stop E i M a π (askMore i M p I f x) :=
  c (.refl _) (s.asks b h x₀) (s.advances b h x₀) x₀ (rejectsNew s b h x₀)

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

/-! The literal labels in F at an arbitrary output. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits 0] [Fits (r.data+1)]
open _root_.GeneralIIR.Tight.Section Words

namespace DecoderData

def answerFAt (p : DecoderData r) (l : Nat) [Fits l] (O : Word) (S : Word) : Word :=
  fn (p.input S) O

def requestFAt (p : DecoderData r) (l : Nat) [Fits l] (O : Word) (S : Word) : Word :=
  let c := U (max r.data l)
  atArg p.sig c (lam p.sig (fun _ => c) (p.answerFAt l O)) S

def stepFAt (p : DecoderData r) (l : Nat) [Fits l] (O : Word) (B R h a t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.requestFAt l O (atArg B p.sig R b)) h a
  atArg (p.input S) O f t

def increaseFAt (p : DecoderData r) (l : Nat) [Fits l] (O : Word) (A R h t : Word) : Word :=
  p.stepFAt l O A R h (p.fst A R t) (p.snd A R t)

def growFAt (p : DecoderData r) (l : Nat) [Fits l] (O : Word) (A R h t : Word) : Word :=
  p.stepFAt l O (p.types A) R h (p.values A (p.letter A R t)) (p.rest A R t)

end DecoderData
variable {k : Nat}

namespace DecoderData

def answerF (p : DecoderData r) (S : Word) : Word :=
  fn (p.input S) p.O

def requestF (p : DecoderData r) (S : Word) : Word :=
  let c := U (max r.data r.j)
  atArg p.sig c (lam p.sig (fun _ => c) (p.answerF)) S

def stepF (p : DecoderData r) (B R h a t : Word) : Word :=
  let S := atArg B p.sig R a
  let f := ap B (fun b => p.requestF (atArg B p.sig R b)) h a
  atArg (p.input S) p.O f t

def increaseF (p : DecoderData r) (A R h t : Word) : Word :=
  p.stepF A R h (p.fst A R t) (p.snd A R t)

def growF (p : DecoderData r) (A R h t : Word) : Word :=
  p.stepF (p.types A) R h (p.values A (p.letter A R t)) (p.rest A R t)

end DecoderData
variable {k : Nat}
namespace Answer
variable {l : Nat} [Fits l]

theorem inkStepF (m : Answer E r l) (A : TypeAt E k) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R)) (a : Value A)
    (t : Value (m.q.input (A.call m.q.sig R a))) (x : X) :
    (m.next A R h a t).code x =
    (m.q.ink x).stepFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x) (a.code x) (t.code x) := rfl

theorem inkOrdinaryF (m : Answer E r l) (A : TypeAt E r.i) (R : Value (A.arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis A R))
    (t : Value (m.q.input (m.q.p.arg (CoreFields m.q.rules) A R))) (x : X) :
    (m.ordinary A R h t).code x =
    (m.q.ink x).increaseFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x) (t.code x) := by
  refine (m.inkStepF A R h (m.q.left A R t) (m.q.right A R t) x).trans ?_
  rw [m.q.inkLeft A R t x,m.q.inkRight A R t x]
  rfl

theorem inkRecF (m : Answer E r l) (A : TypeAt E r.i)
    (R : Value ((m.q.p.outputs A).arrow m.q.sig))
    (h : Value (m.target.motive.hypothesis (m.q.p.outputs A) R))
    (t : Value (m.q.input (m.q.p.recField (CoreFields m.q.rules) A R))) (x : X) :
    (m.recursive A R h t).code x =
    (m.q.ink x).growFAt l (m.tail.code x) (A.code x) (R.code x) (h.code x) (t.code x) := by
  let a := m.q.letter A R t
  refine (m.inkStepF (m.q.p.outputs A) R h (m.q.values A a) (m.q.rest A R t) x).trans ?_
  rw [m.q.inkValues A a x,m.q.inkRest A R t x]
  dsimp only [a]
  rw [m.q.inkLetter A R t x]
  rfl

end Answer

namespace Algebra

theorem inkStepF (m : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow m.sig))
    (h : Value (m.reply.target.motive.hypothesis A R)) (a : Value A)
    (t : Value (m.input (A.call m.sig R a))) (x : X) :
    (m.reply.next A R h a t).code x =
    (m.ink x).stepF (A.code x) (R.code x) (h.code x) (a.code x) (t.code x) := rfl

theorem inkOrdinaryF (m : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow m.sig))
    (h : Value (m.reply.target.motive.hypothesis A R))
    (t : Value (m.input (m.p.arg (CoreFields m.rules) A R))) (x : X) :
    (m.reply.ordinary A R h t).code x =
    (m.ink x).increaseF (A.code x) (R.code x) (h.code x) (t.code x) := by
  refine (m.inkStepF A R h (m.left A R t) (m.right A R t) x).trans ?_
  rw [m.inkLeft A R t x,m.inkRight A R t x]
  rfl

theorem inkRecF (m : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((m.p.outputs A).arrow m.sig))
    (h : Value (m.reply.target.motive.hypothesis (m.p.outputs A) R))
    (t : Value (m.input (m.p.recField (CoreFields m.rules) A R))) (x : X) :
    (m.reply.recursive A R h t).code x =
    (m.ink x).growF (A.code x) (R.code x) (h.code x) (t.code x) := by
  let a := m.letter A R t
  refine (m.inkStepF (m.p.outputs A) R h (m.values A a) (m.rest A R t) x).trans ?_
  rw [m.inkValues A a x,m.inkRest A R t x]
  dsimp only [a]
  rw [m.inkLetter A R t x]
  rfl

end Algebra

end GeneralIIR.Tight.Builder.Plain

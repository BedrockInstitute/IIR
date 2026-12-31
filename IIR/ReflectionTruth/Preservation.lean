module

public import IIR.ReflectionTruth.Receipt

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)

namespace Launch
open AddressClosure.LocalFields.LocalTruth
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}
open Bounded (image)
open Relativized Speech Intake

section
/-! For any chain of covers, register the entry using the cone above the marked point.
A separate empty request handles stopping. -/
def key (d : Field X) (M : Room X) (f w y : Obj X) : World X :=
  ⟨d,f,w,Place.raw (eval M d.room f) (Place.right M.rel w),y⟩

omit [WithTrees] in
theorem keyValid [Deep i] {d₀ : Cases X} (u : Ground E i d)
    (b : Link E i ⟨M,d₀⟩ d f) (w₀ : Here E M w) (j : Quiet E i M y) :
    Valid E i M ⟨M,d₀⟩ (Place.direct X) (key d M f w y) := by
  let s : Site E i M := b.obeys.src.site
  refine ⟨(seated s).toView,u,b,w₀,?_,?_,?_,j.call⟩
  · intro Y L m z r z₀
    exact s.passage r (w₀.pull r) (b.obeys.view.maps r z₀)
  · intro Y L m x z r x₀ z₀ h t
    exact s.chain r (w₀.pull r) (b.obeys.view.maps r x₀) (b.obeys.view.maps r z₀)
      t (b.obeys.view.future r x₀ z₀ h)
  · intro Y L m z r z₀ h
    exact h

end

section
/-! Keep the point type fixed. Judgemental equality on the original objects gives a
diagonal table for the two existing projections. -/
def samePoint (M : Room X) : CheckAt X :=
  fun L m x y => EqAt L x y (M.pt ∘ m)

omit [Recipes] [WithTrees] in
theorem diagonal (s : Site E i M) :
    AddressClosure.Matrix E i M.pt M.pt (samePoint M) M.pt unitRow unitRow := by
  refine ⟨s.points,fun _ t => t,fun _ t => t,fun _ t => t.same,?_⟩
  intro Y L m u v r u₀ _ p
  exact ⟨_,u₀,u₀.same,p⟩

omit [Recipes] [WithTrees] in
theorem openPoint (s : Site E i M) : CanLift E M M (samePoint M) := by
  intro Y L m x y z r x₀ y₀ e z₀ h
  let k := stepTo (s.pull r) y₀ y₀ x₀ (s.stay r y₀) e
  exact ⟨z,z₀,s.chain r y₀ x₀ z₀ k h,z₀.same⟩

omit [Recipes] [WithTrees] in
theorem frame [Layered.Fits i] (s : Site E i M) :
    ∃ f g, Terrain.Fields E i M.pt f g ∧
      OpenMap E i M (Terrain.build i M.pt f g) unitRow := by
  obtain ⟨f,g,t⟩ := middle s s (diagonal s)
  exact ⟨_,_,t.fields,t.openAt (openPoint s)⟩

end

end Launch

namespace Trail
open AddressClosure.LocalFields.LocalTruth
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {D₁ : Cases X}
open Bounded (image)
open Relativized Speech Intake Launch

section
/-! The guard need only hold at the specified old point. Register the cover used by
that assertion without requiring the guard to hold everywhere in the field. -/
def Mark (E : Base X) (i : Nat) (M : Room X) (d : Cases X) (x w : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y}
    {σ : Place.Row Y} {v : Obj Y}, Arrow L E m → Ground L i b →
      Projection L i (Field.to ⟨M,d⟩ m) b σ → Here L b.room v →
      Way L (M.to m) (w ∘ m) (atW σ v) →
      Has L (meaning i (M.to m) b.room σ (x ∘ m)) v

theorem sign [Deep i] (s : Site E i M) (w₀ : Here E M w) (x₀ : TermAt E x (localNames i M))
    (h : Has E (meaning i M M (Place.direct X) x) w) :
    ∃ d : Cases X, InOrder E i ⟨M,d⟩ ∧ Mark E i M d x w := by
  let q := (seated s).toView
  obtain ⟨d,k,z,l⟩ := Guard.register q x₀
  refine ⟨d,⟨s,k,z⟩,?_⟩
  intro Y L m b σ v r g p v₀ e
  let u := p.view
  let j := l r g u p.passage
  have a : Fixed E M i (meaning i M M (Place.direct X) x) :=
    (Guard.read q).light (GeneralIIR.Tight.Section.Arrow.refl _) x₀
  have t := a.move r (w₀.pull r) (u.maps (GeneralIIR.Tight.Section.Arrow.refl _) v₀) e (h.pull r)
  rw [meaningMove] at t
  exact j.liftAt u v₀ t

end

section
/-! At each registered representative the initial reply supplies the truth of the old
guard and transfers stopping back from the representative. -/
omit [WithTrees] in
theorem Mark.live (h : Mark E i M D₁ x p.anchor)
    (s : Valid E i M ⟨M,D₁⟩ (Place.direct X) p) :
    Live E i M ⟨M,D₁⟩ (Place.direct X) p x := by
  intro Y L m b σ v r g t v₀ u
  exact h r g ((s.connect.pull r).obeys.compose t) v₀
    (s.above r (t.view.maps (GeneralIIR.Tight.Section.Arrow.refl _) v₀) u)

theorem witnessAt [Deep i] (s : Interpretation E i M ⟨M,D₁⟩ (Place.direct X) c G)
    (q : Quiet E i M p.prior) (h : Valid E i M ⟨M,D₁⟩ (Place.direct X) p)
    (w₀ : Here E p.field.room w) (y : Has E p.test w)
    (x₀ : TermAt E x (localNames i M)) (t : Mark E i M D₁ x p.anchor) :
    ∃ v, Here E (c.room i) v ∧ (Halt E (c.room i) v → Halt E p.field.room w) ∧
      Force E i M ⟨M,D₁⟩ (Place.direct X) (c.entry v) x := by
  obtain ⟨v,v₀,k,l⟩ := s.positions.table.place (GeneralIIR.Tight.Section.Arrow.refl E) h
  let b := s.positions.actual v₀
  exact ⟨v,v₀,fun z => q.finish h (l ((s.positions.stopAt v₀).mp z)) w₀ y,
    liveForce b x₀ (k.preserve h b x₀ (t.live h))⟩

end

section
/-! For a given guard choose the cover, construct the initial field and transport the
point in one step. -/
theorem echo [BottomRoom] [Deep i] (s : Site E i M) (w₀ : Here E M w) (x₀ : TermAt E x (localNames i M))
    (h : Has E (meaning i M M (Place.direct X) x) w) :
    ∃ d c G, Interpretation E i M ⟨M,d⟩ (Place.direct X) c G ∧
      ∃ v, Here E (c.room i) v ∧ (Halt E (c.room i) v → Halt E M w) ∧
        Force E i M ⟨M,d⟩ (Place.direct X) (c.entry v) x := by
  obtain ⟨d,u,l⟩ := sign s w₀ x₀ h
  let m := (seated s).toView
  obtain ⟨c,G,z⟩ := interpret m u
  obtain ⟨f,g,k,t⟩ := frame s
  obtain ⟨b,j,b₀⟩ := t.adopt ⟨_,_,_,k,rfl⟩ u.quoted u.dense
  let p : Projection E i ⟨M,d⟩ ⟨Terrain.build i M.pt f g,b⟩ unitRow :=
    ⟨u,j.toInOrder,t.toView,b₀⟩
  let r := GeneralIIR.Tight.Section.Arrow.refl E
  let w₁ : Here E (Terrain.build i M.pt f g) w := w₀
  let e := stepTo s w₀ w₀ (p.asLink.obeys.view.maps r w₁) (s.stay r w₀)
    (expandGraph s t.target t.maps r w₁)
  let q := silence s
  obtain ⟨v,v₀,e₀,a₀⟩ :=
    witnessAt z q (keyValid j p.asLink w₀ q) w₁ e x₀ l
  exact ⟨d,c,G,z,v,v₀,fun o => t.reflect r w₁ (e₀ o),a₀⟩

end

end Trail

end VTree.Guard.Outer

/-! A tag can be named without encoding a batch of *all* tags.
The original guard is already a member of the local family. -/
namespace VTree.Guard.Outer.Horizontal
open Speech Intake
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k : Nat} {M N : Room X} {π : Place.Row X} {x w : Obj X}

def quoteOne (i : Nat) (M : Room X) (x : Obj X) :=
  atomic i (family i M.pt) (bright i M) x

def self (i : Nat) (M : Room X) :=
  funOf (family i M.pt) (localNames i M)
    (quoteOne i (M.to Prod.fst) Prod.snd)

theorem quoteAt [Deep i] [BottomRoom] (s : Site E i M) (x₀ : TermAt E x (family i M.pt)) :
    TermAt E (quoteOne i M x) (localNames i M) :=
  atomAt (localWords s).syntaxTy (alwaysOn s).typed x₀

theorem selfAt [BottomRoom] [Deep i] (s : Site E i M) :
    TermAt E (self i M) (line (family i M.pt) (localNames i M)) :=
  funLam (localWords s).syntaxTy (localWords s).namesTy
    (quoteAt (s.pull (localWords s).syntaxTy.drop) (localWords s).syntaxTy.var)

omit [WithTrees] in
theorem quoteMove (i : Nat) (M : Room X) (x : Obj X) (m : Y → X) :
    quoteOne i M x ∘ m = quoteOne i (M.to m) (x ∘ m) := by
  unfold quoteOne atomic
  rw [negateMove, counterMove]
  rfl

omit [WithTrees] in
theorem selfMove (i : Nat) (M : Room X) (m : Y → X) :
    self i M ∘ m = self i (M.to m) :=
  congrArg (funOf (family i M.pt ∘ m) (localNames i M ∘ m))
    (quoteMove i (M.to Prod.fst) Prod.snd (fun q : Y × Word => (m q.1,q.2)))

theorem selfBeta [BottomRoom] [Deep i] (s : Site E i M) (x₀ : TermAt E x (family i M.pt)) :
    EqAt E (call (family i M.pt) (localNames i M) (self i M) x)
      (quoteOne i M x) (localNames i M) := by
  have e : fill (quoteOne i (M.to Prod.fst) Prod.snd) x = quoteOne i M x :=
    quoteMove i (M.to Prod.fst) Prod.snd (fun q => (q,x q))
  rw [← e]
  let b := (localWords s).syntaxTy
  exact Script.beta b ((localWords s).namesTy.wk b.drop) (quoteAt (s.pull b.drop) b.var) x₀

theorem reads [BottomRoom] [Deep i] (u : View E i i M N π) (x₀ : TermAt E x (family i M.pt)) (w₀ : Here E N w) :
    Has E (meaning i M N π (call (family i M.pt) (localNames i M) (self i M) x)) w ↔
    Has E (Place.reading N π (Place.right (words i M) x)) w := by
  let d := Guard.read u
  let e := d.guardEq
    (use (localWords u.source).syntaxTy d.syntaxTy (selfAt u.source) x₀)
    (quoteAt u.source x₀) (selfBeta u.source x₀) w₀
  refine Iff.trans ⟨fun p => p.byEq e, fun p => p.byEq e.rev⟩ ?_
  exact Guard.atom (Guard.along u) (litAlong u) x₀ w₀

theorem kept [BottomRoom] [Deep i] (u : View E i i M N π) (x₀ : TermAt E x (family i M.pt)) :
    Kept E M N π i i (Place.right (words i M) x)
      (Place.right (Intake.across i M N π) (call (family i M.pt) (localNames i M) (self i M) x)) := by
  let s := localWords u.source
  let q := Guard.read u
  let id := GeneralIIR.Tight.Section.Arrow.refl E
  refine ⟨s.light id x₀,q.light id (use s.syntaxTy q.syntaxTy (selfAt u.source) x₀),?_⟩
  intro Y L m w r w₀
  change _ ↔ Has L (meaning i M N π (call (family i M.pt) (localNames i M) (self i M) x) ∘ m) w
  rw [meaningMove]
  have e : call (family i M.pt) (localNames i M) (self i M) x ∘ m =
      call (family i M.pt ∘ m) (localNames i M ∘ m) (self i (M.to m)) (x ∘ m) :=
    congrArg (fun z => call (family i M.pt ∘ m) (localNames i M ∘ m) z (x ∘ m))
      (selfMove i M m)
  rw [e]
  exact (reads (u.pull r) (x₀.pull r) w₀).symm

def liftSelf (i : Nat) (M : Room X) :=
  Retag.convert i (family i M.pt) (localNames i M) (self i M)

theorem step [BottomRoom] [Deep i] (u : View E i i M N π) :
    VTree.Horizontal.Turn E i i i (family i M.pt) (localNames i M) M N (words i M)
      (Intake.across i M N π) π (self i M) (liftSelf i M) := by
  let s := localWords u.source
  let q := selfAt u.source
  let d := Guard.read u
  refine ⟨s,d,u,q,?_,Retag.retagAt s.syntaxTy d.syntaxTy q,rfl,?_⟩
  · intro Y L m f r f₀
    rw [acrossMove, selfMove]
    exact kept (u.pull r) f₀
  · intro Y L m J f g r
    unfold liftSelf
    rw [Retag.convertAlong]
    exact Retag.retagNode (s.syntaxTy.wk r) (d.syntaxTy.wk r) (q.pull r)

end VTree.Guard.Outer.Horizontal

end Annotated.Layered.Mahlo

/-! A local certificate checks each existing entry. The code of q and
the positions of all the old table parameters stay fixed. -/
namespace GeneralIIR.Subgraph
open SetLogic SetLogic.PR SetLogic.PR.Arith
variable {k l n : Nat}

def someRows : (k : Nat) → Fin n → F (n+k) → F n
  | 0, _, A => A
  | k+1, w, A => someRows k w (bex (skip k w) A)

theorem boundedRows {u : Fin n} {A : F (n+k)} (h : Matrix A) :
    Matrix (someRows k u A) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (.some h)

def combine (w d : Fin n) (gs : Args l n) (xs : Args k n) (y : Fin n) : F n :=
  someRows l w (.and
    (Together (skip l w) (fun i => skip l (gs i)) (fun j => skip l (xs j)) (front l n))
    (At (skip l d) (front l n) (skip l y)))

def recurse (w g z h a : Fin n) (xs : Args k n) (y : Fin n) : F n :=
  .or (.and (Empty a) (At z xs y))
    (bex w (bex w.succ
      (.and (Next v₁ (up₂ a))
        (.and (At (up₂ g) (cons v₁ (fun i => up₂ (xs i))) 0)
          (At (up₂ h) (cons v₁ (cons 0 (fun i => up₂ (xs i)))) (up₂ y))))))

def step : {k : Nat} → (q : PR k) → Fin n → Table q n → Args k n → Fin n → F n
  | _, .null, _, _, _, y => Empty y
  | _, .next, _, _, xs, y => Next (xs 0) y
  | _, .var i, _, _, xs, y => eqv y (xs i)
  | _, .comp p gs, w, G, xs, y =>
    combine w (G v₁) (roots gs (rest (count p+1) (fun i => G i.succ))) xs y
  | _, .prec z _, w, G, xs, y =>
    recurse w (G 0) (G v₁) (rest (count z+1) (fun i => G i.succ) 0)
      (xs 0) (fun i => xs i.succ) y

def row (q : PR k) (w : Fin n) (G : Table q n) : F n :=
  let shift : Fin n → Fin (n+1+k+1) := fun i => (skip k i.succ).succ
  let xs : Args k (n+1+k+1) := fun i => (front k (n+1) i).succ
  ball (G 0) (someRows k w.succ (bex (skip k w.succ)
    (.and (Tuple xs 0 (skip k (0 : Fin (n+1))).succ)
      (step q (shift w) (shift ∘ G) xs 0))))

def lines : {k : Nat} → (q : PR k) → Fin n → Table q n → F n
  | _, .comp p gs, w, G =>
    .and (row (.comp p gs) w G)
      (.and (lines p w (first (count p+1) (fun i => G i.succ)))
        (siblings gs (fun i => lines (gs i) w) w
          (rest (count p+1) (fun i => G i.succ))))
  | _, .prec z h, w, G =>
    .and (row (.prec z h) w G)
      (.and (lines z w (first (count z+1) (fun i => G i.succ)))
        (lines h w (rest (count z+1) (fun i => G i.succ))))
  | _, q, w, G => row q w G

def Test (q : PR k) : F (count q + 2) := .and (NatSet 0) (lines q 0 Fin.succ)
def Goal (q : PR 2) : F 0 := close (imp (Test q) (SetTI 0 v₁))

theorem boundedStep (q : PR k) {u y : Fin n} {G : Table q n} {xs : Args k n} :
    Matrix (step q u G xs y) := by
  cases q with
  | null => exact mEmpty
  | next => exact mNext
  | var i => exact mEq
  | comp p gs => exact boundedRows (.both mTogether mAt)
  | prec z h => exact .either (.both mEmpty mAt) (.some (.some (.both mNext (.both mAt mAt))))

theorem boundedRow (q : PR k) {u : Fin n} {G : Table q n} :
    Matrix (row q u G) := .every (boundedRows (.some (.both mTuple (boundedStep q))))

theorem boundedSiblings (gs : Fin l → PR k) (w : Fin n) (ρ : Ren (counts gs) n)
    (hs : ∀ i G, Matrix (lines (gs i) w G)) :
    Matrix (siblings gs (fun i => lines (gs i) w) w ρ) := by
  induction l with
  | zero => exact mEq
  | succ l ih => exact .both (hs 0 _) (ih (fun i => gs i.succ) _ (fun i => hs i.succ))

theorem boundedLines (q : PR k) (u : Fin n) (G : Table q n) : Matrix (lines q u G) := by
  induction q with
  | null | next | var _ => exact boundedRow _
  | comp p gs hp hs =>
    exact .both (boundedRow _) (.both (hp _) (boundedSiblings gs _ _ hs))
  | prec z h hz hh => exact .both (boundedRow _) (.both (hz _) (hh _))

theorem matrix (q : PR k) : Matrix (Test q) := .both mNatSet (boundedLines q _ _)

end GeneralIIR.Subgraph

/-! Encode a finite tuple in the object calculus by pairing a natural number with its
tail using a dependent sum. The empty tuple has a unit type of codes. -/
namespace Annotated.Layered.NamesModel
open Write _root_.Annotated.Layered.Script
open _root_.Annotated.Layered.Script.Arithmetic hiding K
variable [Book] [WithData] {X : Type} {E : Base X} {j l : Nat} {x : Obj X}
open Counting (ℕᵢ)

def domain : Nat → Term
  | 0 => unit 0
  | j+1 => (times 0 0 ℕᵢ (domain j)).ty

def boxes : (j : Nat) → (Fin j → Term) → Term
  | 0, _ => star 0
  | j+1, xs => (times 0 0 ℕᵢ (domain j)).pair (xs 0) (boxes j (fun i => xs i.succ))

def slots : (j : Nat) → Term → Fin j → Term
  | 0, _ => Fin.elim0
  | j+1, x =>
    let t := times 0 0 ℕᵢ (domain j)
    SetLogic.cons (t.fst x) (slots j (t.snd x))

def packet (xs : Arithmetic.Vector X j) : Obj X := fun u => boxes j (xs u)
def row (j : Nat) (x : Obj X) : Arithmetic.Vector X j := fun u => slots j (x u)

theorem domainAt (E : Base X) (j : Nat) : Form E (K (domain j)) 0 := by
  induction j with
  | zero => exact one E 0
  | succ j ih => exact timesForm (nat E) ih

theorem packetAt {xs : Arithmetic.Vector X j} (s : Defined E xs) :
    TermAt E (packet xs) (K (domain j)) := by
  induction j with
  | zero => exact sole E 0
  | succ j ih =>
    exact Script.pairOf (nat E) (domainAt E j) (s 0)
      (ih (xs := fun u i => xs u i.succ) fun i => s i.succ)

def tail (j : Nat) (x : Obj X) : Obj X := fun u => (times 0 0 ℕᵢ (domain j)).snd (x u)

theorem uncons (t : TermAt E x (K (domain (j+1)))) :
    TermAt E (tail j x) (K (domain j)) := by
  let n := nat E
  let d := domainAt E j
  exact (proj₂ n (constant n d) t).conv (constBeta n (project n d t) d)

theorem rowAt (t : TermAt E x (K (domain j))) : Defined E (row j x) := by
  induction j generalizing x with
  | zero => exact fun i => Fin.elim0 i
  | succ j ih =>
    exact prepend (project (nat E) (domainAt E j) t) (ih (uncons t))

omit [WithData] in
theorem under {A B : Obj X} {p : Family X} {u v : Obj X}
    (a : Form E A l) (b : Form E B j) (f : TermAt a.bind p (B ∘ Prod.fst))
    (m : TermAt E u A) (n : TermAt E v A) (e : EqAt E u v A) :
    EqAt E (fill p u) (fill p v) B :=
  (Script.beta a (b.wk a.drop) f m).rev.thenEq
    ((arrowEq a b (funLam a b f).same m e).thenEq (Script.beta a (b.wk a.drop) f n))

end Annotated.Layered.NamesModel

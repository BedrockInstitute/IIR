module

public import IIR.ReflectionData.RelativeTruth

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
/-! Express pointwise implication and monotonicity by judgements of the object
calculus so the outer field can check them. -/
def motionTest (M : Room X) (H : Place.Row X) : Question X :=
  Question.eachPair M.pt M.pt fun z u v => M.rel z u v ⟶ H z u ⟶ H z v

omit [Recipes] [WithTrees] in
theorem sayMoves (u : Site E i M) (l : Place.Fits E M i H) :
    Say E i (fun L m => Travels L (M.to m) (H ∘ m)) := by
  have v : Say E i (motionTest M H) := by
    apply Say.pairAt u.points u.points
    intro Y L m x y e h k
    exact (funSpace (u.passage e h k) (funSpace (l e h) (l e k))).level (by simp)
  refine v.congr ?_
  intro Y L m r
  constructor
  · intro s Z K n x y t x₀ y₀
    let p := r.comp t
    exact (Question.sayTwo (u.passage p x₀ y₀) (l p x₀) (l p y₀)).mp (s t x₀ y₀) (.refl K)
  · intro s Z K n x y t x₀ y₀
    let p := r.comp t
    refine (Question.sayTwo (u.passage p x₀ y₀) (l p x₀) (l p y₀)).mpr ?_
    intro W J h a
    exact s (t.comp a) (x₀.pull a) (y₀.pull a)

variable {P₀ Q₀ : Place.Row X}
def reflectsAt (N : Room X) (P Q : Place.Row X) : Question X :=
  fun L m => Reflects L (N.to m) (P ∘ m) (Q ∘ m)

omit [Recipes] [WithTrees] in
theorem sayReflects (s : Site E i N) (h : Place.Fits E N i P₀) (k : Place.Fits E N i Q₀) :
    Say E i (reflectsAt N P₀ Q₀) := by
  let j := s.points
  let l := Say.arrow (Say.embody (h j.drop j.var)) (Say.embody (k j.drop j.var))
  refine (Say.each j l (.refl)).congr ?_
  intro Y L m r
  constructor
  · intro c Z K n v b v₀
    exact c b v₀ (.refl K)
  · intro c Z K n v b v₀ U J u e
    exact c (b.comp e) (v₀.pull e)

theorem sayAtNames [Deep i] (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Say E i (fun L m => Reflects L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) (N.to m) (π ∘ m) (y ∘ m))) := by
  let r := Guard.along s
  let c := sayReflects (P₀:=meaning i M N π x) (Q₀:=meaning i M N π y)
    s.target (fixed r x₀).typed (fixed r y₀).typed
  refine c.congr ?_
  intro Y L m v
  unfold reflectsAt
  rw [meaningMove,meaningMove]

end

section
/-! Interpret small conditions on the outer field pointwise. Check persistence under
advance and implication at the anchor in the object calculus. -/
def Conditions (E : Base X) (i : Nat) (a d : Field X) (x y t : Obj X) :=
  Travels E d.room (AddressClosure.unary i d.room t) ∧ Reflects E d.room (AddressClosure.unary i d.room t)
    (Place.raw (via a d x) (Place.right a.room.rel y))

omit [Recipes] [WithTrees] in
theorem asFits [Layered.Fits i] (v : Site E i N) (h : TermAt E f (line N.pt (hold (U i)))) :
    Place.Fits E N i (AddressClosure.unary i N f) := by
  intro Y L m w r w₀
  exact use (v.points.wk r) (univ L i) (h.pull r) w₀

omit [Recipes] [WithTrees] in
theorem check [Layered.Fits i] (h : Link E i a d x) (y₀ : Here E a.room y)
    (b : TermAt E f (line d.room.pt (hold (U i)))) :
    Say E i (fun L m => Conditions L i (a.to m) (d.to m) (x ∘ m) (y ∘ m) (f ∘ m)) := by
  let t := h.obeys.dst.site
  have l : Place.Fits E d.room i (AddressClosure.unary i d.room f) := asFits t b
  have g : Place.Fits E d.room i (Place.raw (via a d x) (Place.right a.room.rel y)) := by
    intro Y L m w r w₀
    exact h.obeys.src.site.passage r (y₀.pull r) (h.obeys.view.maps r w₀)
  refine ((sayMoves t l).pair (sayReflects t l g)).congr ?_
  intro Y L m r
  exact Iff.rfl

def Quoted (E : Base X) (i : Nat) (p : World X) :=
  ∃ f, TermAt E f (line p.field.room.pt (hold (U i))) ∧ p.test = AddressClosure.unary i p.field.room f

end

section
/-! Package the given data as a position one level higher, taking the anchor from the
original field. -/
structure Positions (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (L : Base Y) (m : Y → X) (q : World Y) : Prop where
  code : Parcel.Code E (i+1) L m
  point : Valid L i (M.to m) (a.to m) (π ∘ m) q
  quoted : Quoted L i q
  full : ∀ {Z : Type} {K : Base Z} {n : Z → X} {p : World Z},
    Arrow K E n → Valid K i (M.to n) (a.to n) (π ∘ n) p → Quoted K i p →
    ∃ l, Arrow K L l ∧ m ∘ l = n ∧ q.to l = p

set_option maxHeartbeats 800000 in
theorem positions [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a) :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (q : World Y), Positions E i M a π L m q := by
  obtain ⟨Y,L,m,d,x,r⟩ := permit a₀
  let b := a₀.site.points.wk r.path
  let f := (funSpace (r.here.site.points.wk b.drop) (univ b.bind i)).level
    (Nat.max_eq_right (Nat.le_succ _))
  let j := b.drop.comp f.drop
  let h := r.path.comp j
  obtain ⟨_,l⟩ := check (r.projects.pull j) (b.var.pull f.drop) f.var
  let z := (l.read l.form.drop).mp ⟨_,l.form.var⟩
  let g := queryType (s.source.pull (h.comp l.form.drop))
  let u := l.form.drop.comp g.drop
  let v := j.comp u
  let o := h.comp u
  let w : World ((((Y × Word) × Word) × Word) × Word) :=
    ⟨d.to (Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst),
      x ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst,
      Prod.snd ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst,
      AddressClosure.unary i (d.room.to (Prod.fst ∘ Prod.fst ∘ Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst ∘ Prod.fst),Prod.snd⟩
  let c := r.code.comp ((Parcel.sealedAt b).ascend.comp
    (Parcel.Code.join f ((Parcel.sealedAt l.form).ascend.comp (Parcel.sealedAt g))))
  refine ⟨_,g.bind,_,w,c,⟨s.pull o,r.here.pull v,r.projects.pull v,
    b.var.pull (f.drop.comp u),asFits (r.here.site.pull v) (f.var.pull u),
    Travels.pull z.1 g.drop,fun j' => z.2 (g.drop.comp j'),g.var⟩,
    ⟨_,f.var.pull u,rfl⟩,?_⟩
  intro Z K n p j₀ p₀ t
  obtain ⟨y,y₀,h₀⟩ := t
  obtain ⟨k,k₀,rfl,h₁,h₂⟩ := r.present j₀ p₀.localSite p₀.connect
  let r₁ := Mahlo.along k₀ b p₀.root
  have y₁ : TermAt K y (line (d.to k).room.pt (hold (U i))) := by rw [h₁]; exact y₀
  let r₂ := Mahlo.along r₁ f y₁
  have y₂ : Conditions K i (a.to (m ∘ k)) (d.to k) (x ∘ k) p.anchor y := by
    rw [h₁,h₂]
    unfold Conditions
    rw [← h₀]
    exact ⟨p₀.rising,p₀.above⟩
  obtain ⟨_,t₀⟩ := (l.read r₂).mpr y₂
  let r₃ := Mahlo.along r₂ l.form t₀
  let r₄ := Mahlo.along r₃ g p₀.prompt
  refine ⟨_,r₄,rfl,?_⟩
  change World.mk (d.to k) (x ∘ k) p.anchor (AddressClosure.unary i (d.to k).room y) p.prior = p
  rw [h₁,h₂,← h₀]

end

section
/-! Quantify over all successor fields at the original level and valid projections to
the given field. Compile this assertion one level higher. -/
abbrev Demand (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Place.Row Y → Prop

def inspectAt (R : Demand X) (m : Y → X) (d : Field Y) (σ : Place.Row Y) : Question Y :=
  fun K n => R K (m ∘ n) (d.to n) (σ ∘ n)

def channels (i : Nat) (a : Field X) (R : Demand X) : Question X :=
  fun L m => ∀ {Z : Type} {K : Base Z} {n : Z → _} {d : Field Z} {σ : Place.Row Z},
    Arrow K L n → Ground K i d → Projection K i (a.to (m ∘ n)) d σ → R K (m ∘ n) d σ

omit [Recipes] [WithTrees] in
theorem scan [Deep i] (a₀ : InOrder E i a) (R : Demand X)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
      Say L (i+1) (inspectAt R m d σ))
    (g : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {σ : Place.Row Y},
      Arrow L E m → Ground L i d → Projection L i (a.to m) d σ →
      R L m d (via (a.to m) d (graph (a.room.to m) d.room σ)) → R L m d σ) :
    Say E (i+1) (channels i a R) := by
  obtain ⟨Y,L,m,d,x,b⟩ := permit a₀
  refine (b.code.ask (h b.path b.here b.projects.obeys)).congr ?_
  intro Z K n r
  constructor
  · intro p U J o e τ t e₀ q
    apply g (r.comp t) e₀ q
    obtain ⟨l,j,z,δ,η⟩ := b.present (r.comp t) e₀ q.asLink
    have a₁ := p t j z
    change R J (m ∘ l) (d.to l) (via (a.to (m ∘ l)) (d.to l) (x ∘ l)) at a₁
    rwa [z,δ,η] at a₁
  · intro p U J o l t j z
    have k := b.projects.obeys.pull j
    change Projection J i (a.to (m ∘ l)) (d.to l) (via (a.to m) d x ∘ l) at k
    change R J (m ∘ l) (d.to l) (via (a.to m) d x ∘ l)
    rw [z] at k ⊢
    exact p t (b.here.pull j) k

end

section
/-! Compare two previous requests by pointwise implication for every argument along
every successor projection. -/
def ForInputs (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (f g I : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (I ∘ m) → Reflects L (N.to m)
      (meaning i (M.to m) (N.to m) (π ∘ m) (call (I ∘ m) (localNames i M ∘ m) (f ∘ m) x))
      (meaning i (M.to m) (N.to m) (π ∘ m) (call (I ∘ m) (localNames i M ∘ m) (g ∘ m) x))

def Supports (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X) (f g : Obj X) :=
  ForInputs E i M N π f g (candidates i M)

theorem appliedAt [Deep i] (s : View E i i M N π) (f₀ : TermAt E f (queries i M))
    (x₀ : TermAt E x (candidates i M)) : TermAt E (call (candidates i M) (localNames i M) f x) (localNames i M) :=
  use (read s).namesTy (read s).syntaxTy f₀ x₀

theorem byInput [Deep i] (s : View E i i M N π) (b : Form E I (i+1))
    (f₀ : TermAt E f (line I (localNames i M))) (g₀ : TermAt E g (line I (localNames i M))) :
    Say E (i+1) (fun L m => ForInputs L i (M.to m) (N.to m) (π ∘ m)
        (f ∘ m) (g ∘ m) (I ∘ m)) := by
  let v := s.pull b.drop
  let r := sayAtNames v (use (b.wk b.drop) (read v).syntaxTy (f₀.pull b.drop) b.var)
    (use (b.wk b.drop) (read v).syntaxTy (g₀.pull b.drop) b.var)
  refine (Say.each b r.ascend (.refl)).congr ?_
  intro Y L m _
  exact Iff.rfl

theorem diagnose [Deep i] (s : View E i i M N π)
    (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M)) :
    Say E (i+1) (fun L m => Supports L i (M.to m) (N.to m) (π ∘ m) (f ∘ m) (g ∘ m)) := by
  exact byInput s (I:=candidates i M) (read s).namesTy f₀ g₀

theorem Supports.swap [Deep i] (s : View E i i M N π) (t : View E i i M N σ)
    (r : Parallel E M N π σ) (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M))
    (h : Supports E i M N π f g) : Supports E i M N σ f g := by
  intro Y L m x j x₀ Z K n w o w₀
  let v := s.pull j
  let u := t.pull j
  let k := r.pull j
  have l := parallelMeaning v u k (appliedAt v (f₀.pull j) x₀) o w₀
  have b := parallelMeaning v u k (appliedAt v (g₀.pull j) x₀) o w₀
  exact fun z => b.mp (h j x₀ o w₀ (l.mpr z))

end

section
/-! Express in the object calculus that one of two previous requests implies the other
along all projections. -/
def compareIn (i : Nat) (M : Room X) (π : Place.Row X) (f g : Obj X) : Demand X :=
  fun L m d σ => Supports L i (M.to m) d.room (Place.raw σ (π ∘ m)) (f ∘ m) (g ∘ m)

omit [WithTrees] in
theorem inspectCompare (M : Room X) (π : Place.Row X) (f g : Obj X) (m : Y → X)
    (d : Field Y) (σ : Place.Row Y) (i : Nat) :
    Eq (α:=Question Y) (inspectAt (compareIn i M π f g) m d σ)
    (fun L n => Supports L i ((M.to m).to n) (d.room.to n)
      (Place.raw σ (π ∘ m) ∘ n) ((f ∘ m) ∘ n) ((g ∘ m) ∘ n)) := rfl

theorem allQueries [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a)
    (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M)) :
    Say E (i+1) (channels i a (compareIn i M π f g)) := by
  apply scan a₀
  · intro Y L m d σ r _ h
    rw [inspectCompare]
    exact diagnose (f:=f ∘ m) (g:=g ∘ m)
      ((s.pull r).compose h.view) (f₀.pull r) (g₀.pull r)
  · intro Y L m d σ r _ h
    let v := s.pull r
    exact Supports.swap (v.compose h.asLink.obeys.view) (v.compose h.view)
      ((matchGraph h).aim v h.asLink.obeys.view.maps h.view.maps) (f₀.pull r) (g₀.pull r)

theorem admitsAt [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a)
    (f₀ : TermAt E f (queries i M)) (g₀ : TermAt E g (queries i M)) :
    Say E (i+1) (fun L m => Admits L i (M.to m) (a.to m) (π ∘ m) (f ∘ m) (g ∘ m)) := by
  refine (allQueries s a₀ f₀ g₀).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n d σ x w j d₀ k x₀ w₀ z
    exact h j d₀ k (.refl _) x₀ (.refl _) w₀ z
  · intro h Z K n d σ j d₀ k U J l x b x₀ V B o w c w₀
    rw [meaningMove,meaningMove]
    exact h ((j.comp b).comp c) (d₀.pull (b.comp c)) (k.pull (b.comp c)) (x₀.pull c) w₀

end

section
/-! Express advance in the outer field by quantifying over projection graphs in the
object calculus. Mutual reachability in the original field relates a graph to the
corresponding function. -/
def Later (E : Base X) (i : Nat) (M : Room X) (a : Field X)
    (π : Place.Row X) (p q : World X) :=
  ∃ σ, Step E i M a π p q σ

omit [WithTrees] in
theorem Step.quote (h : Step E i M a π p q σ) (s : Valid E i M a π p) :
    Step E i M a π p q (via p.field q.field (graph p.field.room q.field.room σ)) := by
  let k := h.ride.projection
  refine ⟨h.ride.actual,h.advance,?_,h.admits⟩
  intro Y L m w r w₀ z
  exact s.rising r (k.view.maps r w₀) (k.asLink.obeys.view.maps r w₀)
    ((matchGraph k).backward r w₀) (h.keeps r w₀ z)

theorem stepAt [Deep i] (s : Valid E i M a π p) (v : Valid E i M a π q)
    (h : MapTo E p.field.room q.field.room σ) :
    Say E (i+1) (fun L m => Step L i (M.to m) (a.to m) (π ∘ m) (p.to m) (q.to m) (σ ∘ m)) := by
  let u := s.origin.target.passage (.refl _) s.root v.root
  have l : Place.Fits E q.field.room i (Place.raw σ p.test) :=
    fun ⦃_ _ _ _⦄ r w => s.small r (h r w)
  let j := ((Ride.ask s.connect v.connect h).pair
    ((Say.embody u).pair (sayReflects v.localSite.site v.small l))).ascend
  refine (j.pair (admitsAt s.origin s.connect.obeys.src s.prompt v.prompt)).congr ?_
  intro Y L m r
  exact ⟨fun z => ⟨z.1.1,z.1.2.1,z.1.2.2,z.2⟩,fun z =>
    ⟨⟨z.ride,z.advance,z.keeps⟩,z.admits⟩⟩

theorem laterAt [Deep i] (s : Valid E i M a π p) (v : Valid E i M a π q) :
    Say E (i+1) (fun L m => Later L i (M.to m) (a.to m) (π ∘ m) (p.to m) (q.to m)) := by
  let a₀ := s.localSite.site.points
  let b := v.localSite.site.points
  let l := (funSpace b a₀).level (Nat.max_self i)
  have h : MapTo l.bind (p.field.room.to Prod.fst) (q.field.room.to Prod.fst)
      (via (p.field.to Prod.fst) (q.field.to Prod.fst) Prod.snd) := by
    intro Y L m w r w₀
    exact use (b.wk (l.drop.comp r)) (a₀.wk (l.drop.comp r)) (l.var.pull r) w₀
  refine (Say.reply l (stepAt (s.pull l.drop) (v.pull l.drop) h) (Nat.le_succ i)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨x,_,k⟩
    exact ⟨_,k⟩
  · rintro ⟨σ,k⟩
    exact ⟨_,k.ride.projection.asLink.term,k.quote (s.pull r)⟩

end

section
/-! Each local fact can be queried in the object calculus. Test its condition along
successor projections and verify the graph interpretation pointwise. -/
def visible (i : Nat) (M : Room X) (π H : Place.Row X) (x : Obj X) : Demand X :=
  fun L m d σ => Reflects L d.room (Place.raw σ (H ∘ m))
    (meaning i (M.to m) d.room (Place.raw σ (π ∘ m)) (x ∘ m))

omit [WithTrees] in
theorem inspectVisible (M : Room X) (π H : Place.Row X) (x : Obj X) (m : Y → X)
    (d : Field Y) (σ : Place.Row Y) (i : Nat) :
    Eq (α:=Question Y) (inspectAt (visible i M π H x) m d σ)
    (fun L n => Reflects L (d.room.to n) (Place.raw σ (H ∘ m) ∘ n)
      (meaning i ((M.to m).to n) (d.room.to n) (Place.raw σ (π ∘ m) ∘ n) ((x ∘ m) ∘ n))) :=
  rfl

theorem look [Deep i] (s : View E i i M a.room π) (a₀ : InOrder E i a)
    (t : Place.Fits E a.room i H) (l : Travels E a.room H)
    (x₀ : TermAt E x (localNames i M)) :
    Say E (i+1) (channels i a (visible i M π H x)) := by
  apply scan a₀
  · intro Y L m d σ r _ h
    rw [inspectVisible]
    let v := (s.pull r).compose h.view
    have z : Place.Fits L d.room i (Place.raw σ (H ∘ m)) :=
      fun ⦃_ _ _ _⦄ j w => t (r.comp j) (h.view.maps j w)
    let b := sayReflects h.dst.site z (original v (x₀.pull r)).row.typed
    refine b.ascend.congr ?_
    intro Z K n _
    unfold reflectsAt
    rw [meaningMove]
  · intro Y L m d σ r _ h b Z K n w j w₀ z
    let v := s.pull r
    let g := matchGraph h
    let k := h.asLink.obeys.view
    have e := parallelMeaning (v.compose k) (v.compose h.view)
      (g.aim v k.maps h.view.maps) (x₀.pull r) j w₀
    exact e.mp (b j w₀ (l (r.comp j) (h.view.maps j w₀) (k.maps j w₀) (g.backward j w₀) z))

theorem liveAt [Deep i] (s : Valid E i M a π p) (x₀ : TermAt E x (localNames i M)) :
    Say E (i+1) (fun L m => Live L i (M.to m) (a.to m) (π ∘ m) (p.to m) (x ∘ m)) := by
  refine (look s.view s.localSite.toInOrder s.small s.rising x₀).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n d σ w j d₀ b w₀ z
    exact h j d₀ b (.refl _) w₀ z
  · intro h Z K n d σ j d₀ b V B o w c w₀
    rw [meaningMove]
    exact h (j.comp c) (d₀.pull c) (b.pull c) w₀

end

section
/-! Replace an entire position in an open context, preserving its projection, anchor,
condition and previous request. -/
open ObjectTrees

theorem admitsEq [Deep i] (s : View E i i M a.room π) (h : TermAt E f (queries i M))
    (k : TermAt E g (queries i M)) (c : EqAt E f g (queries i M)) :
    Admits E i M a π f g := by
  intro Y L m d σ x w r _ z x₀ w₀ p
  let v := (s.pull r).compose z.view
  let A := (read s).namesTy.wk r
  let B := (read s).syntaxTy.wk r
  let ag := arrowEq A B (c.pull r) x₀ x₀.same
  exact p.byEq ((read v).guardEq (use A B (h.pull r) x₀)
    (use A B (k.pull r) x₀) ag w₀)

omit [Recipes] [WithTrees] in
theorem testChange {r l : Y → X} (h : Change L E r l)
    (s : Site E i M) (b : Place.Fits E M i H) {w : Obj Y} (w₀ : Here L (M.to r) w) :
    Same L (atW (H ∘ r) w) (atW (H ∘ l) w) i :=
  (h.more s.points w₀ (w₀.conv (h.atType s.points)) w₀.same).atType
    (b s.points.drop s.points.var)

theorem byChange [Deep i] {r l : Y → X} (h : Change L E r l) (s : Valid E i M a π p)
    (t : Valid L i (M.to r) (a.to r) (π ∘ r) (p.to l)) :
    Step L i (M.to r) (a.to r) (π ∘ r) (p.to r) (p.to l) unitRow := by
  let c := s.pull h.fst
  let u := c.origin.target
  let z := (replacer s.localSite.toInOrder h).down
  let j := h.onValue s.origin.target.points s.root
  let b := (u.stay (.refl L) c.root).byEq (u.sameAt (u.paths c.root) c.root t.root j)
  refine ⟨⟨c.connect,t.connect,z,
    eqPass u (c.connect.obeys.compose z).view.maps t.connect.obeys.view.maps
      (located s.localSite.toInOrder h s.origin.target s.connect.term)⟩,b,?_,
    admitsEq c.origin c.prompt t.prompt (h.onValue (queryType s.origin.source) s.prompt)⟩
  intro Z K n w e w₀ q
  exact q.byEq (testChange (AddressClosure.through h e) s.localSite.site s.small
    (z.view.maps e w₀)).rev

end

end Outer
end Mahlo.VTree.Guard
end Annotated.Layered

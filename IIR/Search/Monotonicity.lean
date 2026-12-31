module

public import IIR.Search.Inheritance

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}
variable {p p₁ p₂ u₁ v₁ r : Desk X}

section
variable {F G : Claim X} {H : Test X}
variable {U₀ : Alphabet X} [WithComputation] [Deep i]

section
variable [Recipes] [WithTrees]

namespace Alphabet
variable (U₀ : Alphabet X)

def name (i : Nat) (I f x : Obj X) := call (Slots i U₀.C I) U₀.A f x

def demand (i : Nat) (I f w : Obj X) : Question X :=
  fun L m => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃a : Obj Z⦄, Arrow K L n →
    TermAt K a (Slots i U₀.C I ∘ m ∘ n) →
    Has K (Mahlo.Place.right (U₀.obs ∘ m ∘ n)
      ((U₀.to (m ∘ n)).name i (I ∘ m ∘ n) (f ∘ m ∘ n) a)) (w ∘ m ∘ n)

def entail (E : Base X) (i : Nat) (u a I f : Obj X) :=
  ∀ ⦃Y : Type⦄ ⦃L : Base Y⦄ ⦃m : Y → X⦄ ⦃v : Obj Y⦄, Arrow L E m →
    Here L (U₀.pt.to m) v → Way L (U₀.pt.to m) (u ∘ m) v →
    (U₀.to m).demand i (I ∘ m) (f ∘ m) v L id → Has L (Mahlo.Place.right (U₀.obs ∘ m) (a ∘ m)) v

def cover (i : Nat) (F : Claim X) : Claim X :=
  ⟨fun L m p => ∃ a, TermAt L a (U₀.A ∘ m) ∧ ∃ I, TermAt L I (Marks i (U₀.C ∘ m)) ∧
    ∃ f, TermAt L f (line (Slots i (U₀.C ∘ m) I) (U₀.A ∘ m)) ∧
    (U₀.to m).entail L i p.pt a I f ∧
    F.run L m (p.added (i+1) (U₀.Formulas i ∘ m) true ((U₀.to m).atom i a)) ∧
    ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃x : Obj Z⦄, Arrow K L n →
      TermAt K x (Slots i (U₀.C ∘ m) I ∘ n) →
      F.run K (m ∘ n) ((p.to n).added (i+1) (U₀.Formulas i ∘ m ∘ n) false
        ((U₀.to (m ∘ n)).atom i ((U₀.to (m ∘ n)).name i (I ∘ n) (f ∘ n) x)))⟩
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
omit [Recipes] [WithTrees] in
theorem script (v₀ : TermAt E I (Marks i U₀.C)) :
    Form E (line (Slots i U₀.C I) U₀.A) (i+1) :=
  (funSpace (slotsAt h.content v₀) h.atoms.size).level (Nat.max_self _)

variable (v₀ : TermAt E I (Marks i U₀.C)) (f₀ : TermAt E f (line (Slots i U₀.C I) U₀.A))
include v₀ f₀
omit [Recipes] [WithTrees] in
theorem cite (x₀ : TermAt E x (Slots i U₀.C I)) :
    TermAt E (U₀.name i I f x) U₀.A := use (slotsAt h.content v₀) h.atoms.size f₀ x₀

omit [Recipes] [WithTrees] in
theorem demand (w₀ : Here E U₀.pt w) : Say E (i+1) (U₀.demand i I f w) :=
  let a := slotsAt h.content v₀
  let k := (h.pull a.drop).cite (v₀.pull a.drop) (f₀.pull a.drop) a.var
  Say.each a (Say.embody ((h.atoms.item a.drop k).typed.use (w₀.pull a.drop))) (Nat.le_refl _)

omit [Recipes] [WithTrees] in
theorem entail (u₀ : Here E U₀.pt u) (a₀ : TermAt E a U₀.A) :
    Say E (i+1) (fun L m => (U₀.to m).entail L i (u ∘ m) (a ∘ m) (I ∘ m) (f ∘ m)) := by
  let d := h.site.points
  let e := Say.embody (h.site.passage d.drop (u₀.pull d.drop) d.var)
  let v := (h.pull d.drop).demand (v₀.pull d.drop) (f₀.pull d.drop) d.var
  let z := Say.embody ((h.atoms.item d.drop (a₀.pull d.drop)).typed.use d.var)
  refine (Say.each d (e.arrow (v.arrow z)) (Nat.le_refl _)).congr ?_
  intro Y L m r
  constructor
  · intro b Z K n x s x₀ t w
    exact b s x₀ (.refl K) t (.refl K) w
  · intro b Z K n x s x₀ L' J l g t R N o w y
    exact b ((s.comp g).comp w) (x₀.pull (g.comp w)) (Able.pull t w) y
end Language

end

namespace Language
variable (h : Language E i U₀)
include h
variable [Recipes] [WithTrees]
variable [BottomRoom]

theorem cover (r₀ : Claim.Real E (i+1) U₀.pt (U₀.Formulas i) F) :
    Claim.Real E (i+1) U₀.pt (U₀.Formulas i) (U₀.cover i F) := by
  intro Y L m p q₁ p₀
  let h₁ := h.pull q₁
  let a := h₁.atoms.size
  let b := marksAt (h₁.content.wk a.drop)
  let c := (h₁.pull (a.drop.comp b.drop)).script b.var
  let y := (a.drop.comp b.drop).comp c.drop
  let e := h₁.pull y
  let x := a.var.pull (b.drop.comp c.drop)
  let k := b.var.pull c.drop
  let l := slotsAt e.content k
  let z := e.entail k c.var (p₀.base.pull y) x
  let d := r₀ (q₁.comp y) (e.board.extend (p₀.pull y) true (e.atom x))
  let e₁ := e.pull l.drop
  let u := e₁.cite (k.pull l.drop) (c.var.pull l.drop) l.var
  let v := r₀ ((q₁.comp y).comp l.drop)
    (e₁.board.extend (p₀.pull (y.comp l.drop)) false (e₁.atom u))
  exact Say.reply a (Say.reply b (Say.reply c
    (z.pair (d.pair (Say.each l v (Nat.le_refl _)))) (Nat.le_refl _)) (Nat.le_refl _))
    (Nat.le_refl _)

omit [BottomRoom] [Recipes] [WithTrees] in
theorem earlier (q₀ : Here E U₀.pt q) (w₀ : Here E U₀.pt w) (e : Way E U₀.pt q w)
    (z : U₀.entail E i q a I f) : U₀.entail E i w a I f := by
  intro Y L m v r v₀ y u
  exact z r v₀ (h.site.chain r (q₀.pull r) (w₀.pull r) v₀ (e.pull r) y) u

end Language

end

section
variable {F G : Claim X}
namespace Claim
variable {R S : Claim X}

def either (F G : Claim X) : Claim X :=
  ⟨fun L m p => alternatives ((F.to m).onDesk p) ((G.to m).onDesk p) L id⟩

variable [Fits j] (h : Real E j M T F) (g₀ : Real E j M T G)
include h g₀
theorem Real.either : Real E j M T (F.either G) := by
  intro Y L m p r p₀
  exact options (h r p₀) (g₀ r p₀)

variable [BottomRoom]
theorem left (e : Opened E M T p) (b : F.here E p) : (F.either G).here E p :=
  onLeft (h.atDesk e) (g₀.atDesk e) b
theorem right (e : Opened E M T p) (b : G.here E p) : (F.either G).here E p :=
  onRight (h.atDesk e) (g₀.atDesk e) b

omit h g₀ [BottomRoom] in
theorem casesOf (v : (F.either G).here E p) (t : Say E j P)
    (l₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      F.run L m (p.to m) → P L m)
    (r₀ : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      G.run L m (p.to m) → P L m) : P E id :=
  byCases (P := F.onDesk p) (Q := G.onDesk p) v t l₀ r₀

theorem mapCases (a : Below E M T R F) (b : Below E M T S G) :
    Below E M T (R.either S) (F.either G) := by
  intro Y L m p e p₀ y
  refine casesOf (F := R.to m) (G := S.to m) (p := p) y (Real.either h g₀ e p₀) ?_ ?_
  · intro Z K n u w
    let f := e.comp u
    exact left (h.pull f) (g₀.pull f) (p₀.pull u) (a f (p₀.pull u) w)
  · intro Z K n u w
    let f := e.comp u
    exact right (h.pull f) (g₀.pull f) (p₀.pull u) (b f (p₀.pull u) w)

end Claim

end

section
variable {F G : Claim X} {H : Test X}

section
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]

section
namespace Alphabet
variable (U₀ : Alphabet X)
/-- Four alternatives. A cover only queries old atoms and positive
premises. There is no cut or weakening in this rule. -/
def action (i : Nat) (F : Claim X) :=
  ((U₀.terminal i).either (U₀.up i F)).either ((U₀.down i F).either (U₀.cover i F))
def rules (i : Nat) : Inference X where
  act m F := (U₀.to m).action i F
  natural _ _ _ := rfl
end Alphabet
namespace Language
variable (h : Language E i U₀)
include h
variable (e : Claim.Below E U₀.pt (U₀.Formulas i) F G)
include e

theorem upMono : Claim.Below E U₀.pt (U₀.Formulas i) (U₀.up i F) (U₀.up i G) := by
  intro Y L m p r p₀ z
  obtain ⟨t,t₀,u,b,v⟩ := z
  refine ⟨t,t₀,u,b,?_⟩
  intro Z K n x s x₀
  let d := h.pull (r.comp s)
  exact e (r.comp s) (d.board.extend (p₀.pull s) false (d.child (t₀.pull s) x₀)) (v s x₀)

theorem downMono : Claim.Below E U₀.pt (U₀.Formulas i) (U₀.down i F) (U₀.down i G) := by
  intro Y L m p r p₀ z
  obtain ⟨t,t₀,u,b,a,a₀,v⟩ := z
  let d := h.pull r
  exact ⟨t,t₀,u,b,a,a₀,e r (d.board.extend p₀ true (d.child t₀ a₀)) v⟩

theorem coverMono [BottomRoom] :
    Claim.Below E U₀.pt (U₀.Formulas i) (U₀.cover i F) (U₀.cover i G) := by
  intro Y L m p r p₀ z
  obtain ⟨a,a₀,I,k,f,y,h₀,u,v⟩ := z
  let d := h.pull r
  refine ⟨a,a₀,I,k,f,y,h₀,e r (d.board.extend p₀ true (d.atom a₀)) u,?_⟩
  intro Z K n x s x₀
  let t := d.pull s
  let c := t.cite (k.pull s) (y.pull s) x₀
  exact e (r.comp s) (t.board.extend (p₀.pull s) false (t.atom c)) (v s x₀)

omit e in
theorem regular [BottomRoom] :
    Inference.Regular E (i+1) U₀.pt (U₀.Formulas i) (U₀.rules i) := by
  constructor
  · intro Y L m F r p Z K n p₁ g₁ t₁
    let d := h.pull r
    exact Claim.Real.either (Claim.Real.either d.terminal (d.up p))
      (Claim.Real.either (d.down p) (d.cover p)) g₁ t₁
  · intro Y L m F G r a b v Z K n p₁ g₁ t₁ w₁
    let d := h.pull r
    exact Claim.mapCases (Claim.Real.either d.terminal (d.up b))
      (Claim.Real.either (d.down b) (d.cover b))
      (Claim.mapCases d.terminal (d.up b) (fun _ _ x => x) (d.upMono v))
      (Claim.mapCases (d.down b) (d.cover b) (d.downMono v) (d.coverMono v)) g₁ t₁ w₁

end Language

end

section
namespace Alphabet
variable (U₀ : Alphabet X)
abbrev live (i : Nat) (E : Base X) (p : Desk X) := Opened E U₀.pt (U₀.Formulas i) p
abbrev active (i : Nat) (E : Base X) (x : Obj X) := TermAt E x (U₀.Formulas i)
abbrev extendsTo (i : Nat) (E : Base X) (p r : Desk X) := Ext E (i+1) U₀.pt (U₀.Formulas i) p r
abbrev represent (i : Nat) (E : Base X) (F : Claim X) := Claim.Real E (i+1) U₀.pt (U₀.Formulas i) F
abbrev add (i : Nat) (p : Desk X) (k : Bool) (x : Obj X) := p.added (i+1) (U₀.Formulas i) k x
abbrev mem (i : Nat) (E : Base X) (p : Desk X) (k : Bool) (x : Obj X) :=
  p.mentions E (i+1) (U₀.Formulas i) k x
def closes (i : Nat) (H : Test X) := Claim.unpack (i+1) U₀.pt (U₀.Formulas i) H
abbrev done (i : Nat) (E : Base X) (H : Test X) (p : Desk X) :=
  Derives E i U₀.pt (U₀.Formulas i) H p
end Alphabet

structure Certified (E : Base X) (i : Nat) (U₀ : Alphabet X) (H : Test X) [Deep i] : Prop where
  lang : Language E i U₀
  core : System E i U₀.C U₀.pt (U₀.Formulas i) (U₀.rules i) H

theorem realize [BottomRoom] (h : Language E i U₀) : ∃ H, Certified E i U₀ H := by
  obtain ⟨_,q⟩ := complete h.board h.widths h.regular
  exact ⟨_,h,q⟩

namespace Certified
omit [WithTrees]
variable (h : Certified E i U₀ H)
include h

theorem pull (r : Arrow L E m) : Certified L i (U₀.to m) (H.to m) :=
  ⟨h.lang.pull r,h.core.pull r⟩

theorem real : U₀.represent i E (U₀.closes i H) :=
  fun r p => h.core.real r p
theorem atDesk (e : U₀.live i E p) : Say E (i+1) ((U₀.closes i H).onDesk p) :=
  h.real (.refl E) e
theorem further (e : U₀.live i E p) (v₀ : U₀.done i E H p) (r : Arrow L E m) :
    (U₀.to m).done i L (H.to m) (p.to m) :=
  h.core.further e v₀ r

theorem inspect (p₀ : U₀.live i E p) (z : U₀.done i E H p) :
    (U₀.action i (U₀.closes i H)).here E p := h.core.reduce p₀ z

theorem induction (g₀ : U₀.represent i E G)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
      (U₀.to m).live i L r → (U₀.to m).done i L (H.to m) r →
      ((U₀.to m).action i (((U₀.closes i H).meet G).to m)).here L r → G.run L m r)
    (p₀ : U₀.live i E p) (v₀ : U₀.done i E H p) : G.here E p :=
  h.core.induction g₀ step p₀ v₀
end Certified

end

end

section
variable {U₀ : Alphabet X} [Recipes]

theorem parts [Fits j] (s : (U₀.action i F).here E p) (h : Say E j P)
    (leaf : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).terminal i).here L (p.to m) → P L m)
    (top : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).up i (F.to m)).here L (p.to m) → P L m)
    (bot : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).down i (F.to m)).here L (p.to m) → P L m)
    (old : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      ((U₀.to m).cover i (F.to m)).here L (p.to m) → P L m) :
    P E id := by
  refine Claim.casesOf s h ?_ ?_
  · intro Y L m r v
    refine Claim.casesOf (F := (U₀.to m).terminal i) (G := (U₀.to m).up i (F.to m))
      (p := p.to m) v (repPull h r) ?_ ?_
    · exact fun f => leaf (r.comp f)
    · exact fun f => top (r.comp f)
  · intro Y L m r v
    refine Claim.casesOf (F := (U₀.to m).down i (F.to m)) (G := (U₀.to m).cover i (F.to m))
      (p := p.to m) v (repPull h r) ?_ ?_
    · exact fun f => bot (r.comp f)
    · exact fun f => old (r.comp f)

end

section
variable {U₀ : Alphabet X} [WithComputation] [Deep i]
variable [Recipes] [WithTrees]

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

section
variable (p₀ : U₀.live i E p)
include p₀

theorem leaf (t : (U₀.terminal i).here E p) : U₀.done i E H p := by
  refine h.core.noPremise p₀ ?_
  intro G d
  let a := h.lang
  exact Claim.left (Claim.Real.either a.terminal (a.up d))
    (Claim.Real.either (a.down d) (a.cover d)) p₀ (Claim.left a.terminal (a.up d) p₀ t)

theorem positive (t₀ : U₀.active i E t) (u₀ : U₀.mem i E p true t) (e : U₀.tag i t false E)
    (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (U₀.interval i t ∘ m) →
      (U₀.to m).done i L (H.to m) ((U₀.to m).add i (p.to m) false ((U₀.to m).kid i (t ∘ m) x))) :
    U₀.done i E H p := by
  let a := h.lang
  let v := a.index t₀
  let k := a.interval t₀
  let y := a.pull k.drop
  let b := y.child (t₀.pull k.drop) k.var
  let w := y.board.extend (p₀.pull k.drop) false b
  refine h.core.eachPremise p₀ v w (z k.drop k.var) ?_
  intro G d l
  refine Claim.left (Claim.Real.either a.terminal (a.up d))
    (Claim.Real.either (a.down d) (a.cover d)) p₀
    (Claim.right a.terminal (a.up d) p₀ ⟨_,t₀,u₀,e,?_⟩)
  intro Y L m x r x₀
  exact Claim.Real.further (Claim.Real.pull d k.drop) w l (insertOver r k x₀)

theorem negative (t₀ : U₀.active i E t) (u₀ : U₀.mem i E p false t) (e : U₀.tag i t false E)
    (x₀ : TermAt E x (U₀.interval i t))
    (z : U₀.done i E H (U₀.add i p true (U₀.kid i t x))) :
    U₀.done i E H p := by
  let a := h.lang
  refine h.core.onePremise p₀ (a.board.extend p₀ true (a.child t₀ x₀)) z ?_
  intro G d l
  exact Claim.right (Claim.Real.either a.terminal (a.up d))
    (Claim.Real.either (a.down d) (a.cover d)) p₀
    (Claim.left (a.down d) (a.cover d) p₀ ⟨_,t₀,u₀,e,_,x₀,l⟩)

end

section
theorem archived (p₀ : U₀.live i E p)
    (a₀ : TermAt E a U₀.A) (v₀ : TermAt E I (Marks i U₀.C))
    (f₀ : TermAt E f (line (Slots i U₀.C I) U₀.A)) (e : U₀.entail E i p.pt a I f)
    (t : U₀.done i E H (U₀.add i p true (U₀.atom i a)))
    (z : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (Slots i U₀.C I ∘ m) →
      (U₀.to m).done i L (H.to m) ((U₀.to m).add i (p.to m) false ((U₀.to m).atom i
        ((U₀.to m).name i (I ∘ m) (f ∘ m) x)))) :
    U₀.done i E H p := by
  let o := h.lang
  let b := o.board
  let k := slotsAt o.content v₀
  let y := o.pull k.drop
  let u := y.cite (v₀.pull k.drop) (f₀.pull k.drop) k.var
  let w := y.board.extend (p₀.pull k.drop) false (y.atom u)
  refine h.core.plusPremise p₀ (b.extend p₀ true (o.atom a₀)) t v₀ w (z k.drop k.var) ?_
  intro G d l l'
  refine Claim.right (Claim.Real.either o.terminal (o.up d))
    (Claim.Real.either (o.down d) (o.cover d)) p₀
    (Claim.right (o.down d) (o.cover d) p₀ ⟨_,a₀,_,v₀,_,f₀,e,l,?_⟩)
  intro Y L m x r x₀
  exact Claim.Real.further (Claim.Real.pull d k.drop) w l' (insertOver r k x₀)

end

end Certified

section
namespace Alphabet
variable (U₀ : Alphabet X)

def forward (i : Nat) (p : Desk X) (H : Test X) : Claim X :=
  ⟨fun L m r => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄, Arrow K L n →
    (U₀.to (m ∘ n)).extendsTo i K (p.to (m ∘ n)) (r.to n) →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) (r.to n)⟩

def weakening (i : Nat) (H : Test X) : Claim X :=
  ⟨fun L m p => ∀ ⦃Z : Type⦄ ⦃K : Base Z⦄ ⦃n : Z → _⦄ ⦃r : Desk Z⦄, Arrow K L n →
    (U₀.to (m ∘ n)).live i K r → (U₀.to (m ∘ n)).extendsTo i K (p.to n) r →
    (U₀.to (m ∘ n)).done i K (H.to (m ∘ n)) r⟩
end Alphabet
namespace Certified
variable (h : Certified E i U₀ H)
include h

theorem weakenAt :
    U₀.represent i E (U₀.weakening i H) := by
  intro Y L m p f p₀
  let a := h.pull f
  let b := a.lang.board
  have g₀ : (U₀.to m).represent i L ((U₀.to m).forward i p (H.to m)) := by
    intro Z K n r e r₀
    exact ((b.pull e).passage (p₀.pull e) r₀).arrow (a.real e r₀)
  refine (total b g₀).congr ?_
  intro Z J n e
  constructor
  · intro v W K o q u q₀ y
    exact v u q₀ (.refl _) y
  · intro v W K o q u q₀ T I z l y
    exact v (u.comp l) (q₀.pull l) y

theorem lead [BottomRoom] (e : (U₀.terminal i).here E p) (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (v : U₀.extendsTo i E p r) : U₀.done i E H r := by
  refine h.leaf r₀ ?_
  intro Y J m w s w₀ d b
  let j₀ := h.lang.site.chain s (p₀.base.pull s) (r₀.base.pull s) w₀ (v.point.pull s) d
  exact e s w₀ j₀ (Language.weakenPair (U₀ := U₀.to m) (v.pull s) b)
end Certified

end

namespace Certified
variable (h : Certified E i U₀ H)
include h
variable [BottomRoom]

theorem widen (p₀ : U₀.live i E p) (r₀ : U₀.live i E r)
    (z : ((U₀.action i ((U₀.closes i H).meet (U₀.weakening i H)))).here E p)
    (e : U₀.extendsTo i E p r) : U₀.done i E H r := by
  refine parts z (h.atDesk r₀) ?_ ?_ ?_ ?_
  · intro Y L m f w
    exact (h.pull f).lead w (p₀.pull f) (r₀.pull f) (e.pull f)
  · intro Y L m f w
    obtain ⟨t,t₀,u,d,v⟩ := w
    let k := h.pull f
    refine k.positive (r₀.pull f) t₀ (e.left f t₀ u) d ?_
    intro Z J n x g x₀
    let d₀ := k.lang.pull g
    let x₁ := d₀.child (t₀.pull g) x₀
    let s := f.comp g
    let r₁ := r₀.pull s
    exact (v g x₀).2 (.refl J) (d₀.board.extend r₁ false x₁)
      (d₀.board.keep (p₀.pull s) r₁ (e.pull s) false x₁)
  · intro Y L m f w
    obtain ⟨t,t₀,u,d,x,x₀,v⟩ := w
    let k := h.pull f
    let b₁ := k.lang.board
    let r₁ := r₀.pull f
    let y := k.lang.child t₀ x₀
    exact k.negative r₁ t₀ (e.right f t₀ u) d x₀
      (v.2 (.refl L) (b₁.extend r₁ true y) (b₁.keep (p₀.pull f) r₁ (e.pull f) true y))
  · intro Y L m f w
    obtain ⟨a,a₀,I,v,q,q₀,l,u,z'⟩ := w
    let k := h.pull f
    let b₁ := k.lang.board
    let p₁ := p₀.pull f
    let r₁ := r₀.pull f
    let y := k.lang.atom a₀
    refine k.archived r₁ a₀ v q₀ (k.lang.earlier p₁.base r₁.base (e.point.pull f) l)
      (u.2 (.refl L) (b₁.extend r₁ true y) (b₁.keep p₁ r₁ (e.pull f) true y)) ?_
    intro Z J n x g x₀
    let d := k.lang.pull g
    let t := d.atom (d.cite (v.pull g) (q₀.pull g) x₀)
    let r₂ := r₁.pull g
    exact (z' g x₀).2 (.refl J) (d.board.extend r₂ false t)
      (d.board.keep (p₁.pull g) r₂ (e.pull (f.comp g)) false t)

end Certified

end

end

end Annotated.Layered.Tableau

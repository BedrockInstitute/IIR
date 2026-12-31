module

public import IIR.Sites.Restriction

@[expose] public section

set_option autoImplicit false

section
/-! From a given small field, quantify over all successors reached by a projection.
Construct the request on a successor only after verifying the field and the
preservation laws for its projection. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure

variable {a d : Field X}

abbrev Report (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Place.Row Y → Prop

def via (a d : Field X) (f : Obj X) : Place.Row X := eval a.room d.room f

structure Link (E : Base X) (i : Nat) (a d : Field X) (f : Obj X) : Prop where
  term : TermAt E f (line d.room.pt a.room.pt)
  obeys : Projection E i a d (via a d f)

theorem Link.pull (q : Link E i a d f) (r : Arrow L E m) :
    Link L i (a.to m) (d.to m) (f ∘ m) :=
  ⟨q.term.pull r,q.obeys.pull r⟩

def ever (i : Nat) (a : Field X) (R : Report X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {d : Field Z} {f : Obj Z}, Arrow K L n →
    Ground K i d → Link K i (a.to (m ∘ n)) d f → R K (m ∘ n) d (via (a.to (m ∘ n)) d f)

def later (i : Nat) (a : Field X) (R : Report X) : Topic X := fun L m d =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {f : Obj Z}, Arrow K L n →
    Link K i (a.to (m ∘ n)) (d.to n) f → R K (m ∘ n) (d.to n) (via (a.to (m ∘ n)) (d.to n) f)

def atLink (R : Report X) (m : Y → X) (d : Field Y) (f : Place.Row Y) : Question Y :=
  fun K n => R K (m ∘ n) (d.to n) (f ∘ n)

def Tries (E : Base X) (i : Nat) (a : Field X) (R : Report X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {f : Obj Y},
    Arrow L E m → Ground L i d → Link L i (a.to m) d f → Say L (i+1) (atLink R m d (via (a.to m) d f))

variable {R : Report X}

theorem onLarger [Layered.Fits i] (s : InOrder E i a) (q : Tries E i a R) :
    Tests E i (later i a R) := by
  intro Y L m d r t
  let c := (s.pull r).site
  let p := (funSpace t.site.points c.points).level (Nat.max_self _)
  let u := t.toInOrder.pull p.drop
  let e := r.comp p.drop
  let b := Projection.ask (s.pull e) u (byLine (s.pull e).site u.site p.var)
  have k : Say p.bind (i+1) (Question.send (Projection.valid i (a.to (m ∘ Prod.fst))
      (d.to Prod.fst) (via (a.to (m ∘ Prod.fst)) (d.to Prod.fst) Prod.snd)) (atLink R (m ∘ Prod.fst) (d.to Prod.fst)
        (via (a.to (m ∘ Prod.fst)) (d.to Prod.fst) Prod.snd))) := by
    apply Say.assuming b (Nat.le_succ i)
    intro Z K n j h
    exact q (e.comp j) (t.pull (p.drop.comp j)) ⟨p.var.pull j,h⟩
  refine (Say.each p k (Nat.le_succ i)).congr ?_
  intro Z K n j
  constructor
  · intro h V U o f v g
    exact h v g.term (.refl _) g.obeys
  · intro h V U o f v g T D b l w
    exact h (v.comp l) ⟨g.pull l,w⟩

theorem allLinks [Layered.Fits i] (s : InOrder E i a) (q : Tries E i a R) :
    Say E (i+1) (ever i a R) := by
  refine (allFields (onLarger s q)).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n d f e t v
    exact h e t (.refl _) v
  · intro h Z K n d e t T D o f l w
    exact h (e.comp l) (t.pull l) w

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Supply the reply only after receiving the extension and functions in both
directions. Decoding the existential retains the reply itself, beyond its double
denial. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a d : Field X} {R : Report X}

structure Extend (E : Base X) (i : Nat) (a d : Field X) (f g : Obj X) : Prop where
  out : TermAt E f (line d.room.pt a.room.pt)
  enter : TermAt E g (line a.room.pt d.room.pt)
  back : Enlarges E i a d (via a d f) (via d a g)

theorem Extend.link (e : Extend E i a d f g) : Link E i a d f :=
  ⟨e.out,e.back.down⟩
theorem Extend.pull (e : Extend E i a d f g) (r : Arrow L E m) :
    Extend L i (a.to m) (d.to m) (f ∘ m) (g ∘ m) :=
  ⟨e.out.pull r,e.enter.pull r,e.back.pull r⟩

def gain (i : Nat) (a : Field X) (R : Report X) : Topic X := fun L m d =>
  ∃ f g, Extend L i (a.to m) d f g ∧ R L m d (via (a.to m) d f)
def hire (i : Nat) (a : Field X) (R : Report X) : Question X := particular i (gain i a R)

def Replies (E : Base X) (i : Nat) (a : Field X) (R : Report X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {f g : Obj Y},
    Arrow L E m → Ground L i d → Extend L i (a.to m) d f g → Say L (i+1) (atLink R m d (via (a.to m) d f))

theorem onExtension [Deep i] (s : InOrder E i a) (q : Replies E i a R) :
    Tests E i (gain i a R) := by
  intro Y L m d r t
  let c := (s.pull r).site
  let p := (funSpace t.site.points c.points).level (Nat.max_self _)
  let v := ((funSpace c.points t.site.points).level (Nat.max_self _)).wk p.drop
  let o := p.drop.comp v.drop
  let u := t.toInOrder.pull o
  let e := r.comp o
  let b := Enlarges.ask (s.pull e) u (byLine (s.pull e).site u.site (p.var.pull v.drop))
    (byLine u.site (s.pull e).site v.var)
  have k := Say.together (Q:=atLink R (m ∘ Prod.fst ∘ Prod.fst)
      (d.to (Prod.fst ∘ Prod.fst))
      (via (a.to (m ∘ Prod.fst ∘ Prod.fst)) (d.to (Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst))) b (Nat.le_succ i)
    (fun j h => q (e.comp j) (t.pull (o.comp j))
      ⟨p.var.pull (v.drop.comp j),v.var.pull j,h⟩)
  refine (Say.reply p (Say.reply v k (Nat.le_succ i)) (Nat.le_succ i)).congr ?_
  intro Z K n j
  constructor
  · rintro ⟨f,p₀,g,v₀,z,w⟩
    exact ⟨f,g,⟨p₀,v₀,z⟩,w⟩
  · rintro ⟨f,g,z,w⟩
    exact ⟨f,z.out,g,z.enter,z.back,w⟩

theorem someExtension [Deep i] (s : InOrder E i a) (q : Replies E i a R) :
    Say E (i+1) (hire i a R) := oneField (onExtension s q)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

/-! Represent projections by object functions. For composites, pointwise judgemental β
transports mutual reachability and cover hits without function η. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure

def graph (M N : Room X) (π : Place.Row X) := funOf N.pt M.pt (fun y => π y.1 y.2)
def EqualMap (E : Base X) (M N : Room X) (π σ : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (N.to m) u → EqAt L (atW (π ∘ m) u) (atW (σ ∘ m) u) (M.pt ∘ m)

theorem EqualMap.pull (h : EqualMap E M N π σ) (r : Arrow L E m) :
    EqualMap L (M.to m) (N.to m) (π ∘ m) (σ ∘ m) := fun e => h (r.comp e)

theorem EqualMap.rev (h : EqualMap E M N π σ) : EqualMap E M N σ π :=
  fun r a => (h r a).rev

variable (s : Site E i M) (t : Site E i N) (p : MapTo E M N π)
include s t p

theorem typedGraph : TermAt E (graph M N π) (line N.pt M.pt) :=
  lambda t.points (s.points.wk t.points.drop) (p t.points.drop t.points.var)

theorem expandGraph : EqualMap E M N (eval M N (graph M N π)) π := by
  intro Y L m u r u₀
  let a := t.points.wk r
  exact beta a (s.points.wk (r.comp a.drop)) (p (r.comp a.drop) a.var) u₀

theorem graphTo : MapTo E M N (eval M N (graph M N π)) :=
  byLine s t (typedGraph s t p)

omit p t in
theorem eqPass (q : MapTo E M N π) (h : MapTo E M N σ)
    (e : EqualMap E M N π σ) : Parallel E M N π σ := by
  constructor
  · intro Y L m u r u₀
    let b := s.pull r
    exact (b.stay (.refl _) (q r u₀)).byEq (b.sameAt (b.paths (q r u₀))
      (q r u₀) (h r u₀) (e r u₀))
  · intro Y L m u r u₀
    let b := s.pull r
    exact (b.stay (.refl _) (h r u₀)).byEq (b.sameAt (b.paths (h r u₀))
      (h r u₀) (q r u₀) (e r u₀).rev)

omit p s t in
theorem otherView (h : View E i i M N π) (q : MapTo E M N σ)
    (g : Parallel E M N π σ) : View E i i M N σ := by
  refine ⟨h.source,h.target,q,?_,?_⟩
  · intro Y L m u v r a b l
    have c := h.source.pull r
    exact c.chain (.refl _) (q r a) (h.maps r a) (q r b) (g.backward r a)
      (c.chain (.refl _) (h.maps r a) (h.maps r b) (q r b)
        (h.future r a b l) (g.forward r b))
  · intro Y L m u r a l
    exact h.finish r a (h.source.pass r (q r a) (h.maps r a) (g.backward r a) l)
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Supply function terms when a semantic projection or conservative extension enters
a request. This applies to composites of projections and to the identity projection on
the small field. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a d e : Field X}

theorem Projection.asLink (p : Projection E i a d π) : Link E i a d (graph a.room d.room π) := by
  let r := p.src.site
  let s := p.dst.site
  let v : MapTo E a.room d.room (via a d (graph a.room d.room π)) := graphTo r s p.view.maps
  let e : EqualMap E a.room d.room π (via a d (graph a.room d.room π)) := EqualMap.rev (expandGraph r s p.view.maps)
  let u := otherView p.view v (eqPass r p.view.maps v e)
  refine ⟨typedGraph r s p.view.maps,⟨p.src,p.dst,u,?_⟩⟩
  intro Y L m x h k
  obtain ⟨y,b,t⟩ := p.passage h k
  refine ⟨y,b,?_⟩
  intro Z K n w j a₀ t₀
  let l := h.comp j
  let f := (p.src.quoted.pull l).fits (k.pull j)
  exact (t j a₀ t₀).byEq ((r.pull l).sameAt f (p.view.maps l a₀) (v l a₀) (e l a₀))

theorem Link.unit (s : InOrder E i a) :
    Link E i a a (graph a.room a.room (fun _ x => x)) := (Projection.unit s).asLink

theorem Enlarges.asExtend (p : Enlarges E i a d π σ) :
    Extend E i a d (graph a.room d.room π) (graph d.room a.room σ) := by
  let b := p.down.asLink
  let r := p.down.src.site
  let s := p.down.dst.site
  let u := p.down.view
  let m : MapTo E d.room a.room (via d a (graph d.room a.room σ)) := graphTo s r p.start.maps
  let k := eqPass s p.start.maps m (EqualMap.rev (expandGraph s r p.start.maps))
  let v := otherView p.start m k
  let t := eqPass r u.maps b.obeys.view.maps (EqualMap.rev (expandGraph r s u.maps))
  refine ⟨b.term,typedGraph s r p.start.maps,⟨b.obeys,v,⟨?_,?_⟩⟩⟩
  · intro Y L n z h z₀
    let c := p.start.maps h z₀
    let d := m h z₀
    exact r.chain h (b.obeys.view.maps h d) (u.maps h d) z₀ (t.backward h d)
      (r.chain h (u.maps h d) (u.maps h c) z₀
        (u.future h d c (k.backward h z₀)) (p.back.forward h z₀))
  · intro Y L n z h z₀
    let c := p.start.maps h z₀
    let d := m h z₀
    exact r.chain h z₀ (u.maps h d) (b.obeys.view.maps h d)
      (r.chain h z₀ (u.maps h c) (u.maps h d) (p.back.backward h z₀)
        (u.future h c d (k.forward h z₀))) (t.forward h d)

theorem Extend.refl (s : InOrder E i a) :
    Extend E i a a (graph a.room a.room (fun _ x => x)) (graph a.room a.room (fun _ x => x)) :=
  (Enlarges.refl s).asExtend

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! The refusal test quantifies in order over every projection, some conservative
extension, some list and every further projection. The list width remains at the
original small level. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X}
abbrev Review (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Place.Row Y → Obj Y → Prop

def readReview (R : Review X) (m : Y → X) (a : Field Y)
    (π : Place.Row Y) (x : Obj Y) : Question Y :=
  fun K n => R K (m ∘ n) (a.to n) (π ∘ n) (x ∘ n)
def Checked (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Place.Row Y} {x : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π →
      Ready L i (A ∘ m) x → Say L (i+1) (readReview R m d π x)

def future (R : Review X) (π : Place.Row X) (x : Obj X) : Report X :=
  fun K n a f => R K n a (Place.raw f (π ∘ n)) (x ∘ n)
def bought (i : Nat) (d : Field X) (R : Review X) (π : Place.Row X)
    (x : Obj X) : Question X := ever i d (future R π x)
def after (R : Review X) (m : Y → X) : Review Y := fun L n => R L (m ∘ n)
def bring (i : Nat) (A : Obj X) (R : Review X) (π : Place.Row X) : Report X :=
  fun K n a f => ∃ x, Ready K i (A ∘ n) x ∧
    bought i a (after R n) (Place.raw f (π ∘ n)) x K id
def challenge (i : Nat) (A : Obj X) (R : Review X) : Report X :=
  fun K n a f => hire i a (bring i (A ∘ n) (after R n) f) K id
def due (i : Nat) (a : Field X) (A : Obj X) (R : Review X) : Question X :=
  ever i a (challenge i A R)

variable {R : Review X}

theorem Checked.pull (q : Checked E i a A R) (r : Arrow L E m) :
    Checked L i (a.to m) (A ∘ m) (after R m) := fun j => q (r.comp j)

theorem boughtAt [Layered.Fits i] (q : Checked E i a A R) (p : Projection E i a d π)
    (x₀ : Ready E i A x) : Say E (i+1) (bought i d R π x) := by
  apply allLinks p.dst
  intro Y L m e f r t k
  exact q r t ((p.pull r).compose k.obeys) (x₀.pull r)

theorem bringAt [Deep i] (a₀ : Form E A (i+1)) (q : Checked E i a A R)
    (p : Projection E i a d π) : Replies E i d (bring i A R π) := by
  intro Y L m e f g r t k
  let b := (tags (a₀.wk r)).total
  let h := (p.pull r).compose k.back.down
  have s := boughtAt (Checked.pull q (r.comp b.drop)) (h.pull b.drop) b.var
  exact Say.reply b s (.refl)

theorem queryAt [Deep i] (a₀ : Form E A (i+1)) (q : Checked E i a A R) :
    Tries E i a (challenge i A R) := by
  intro Y L m d f r t h
  exact someExtension t.toInOrder (bringAt (a₀.wk r) (Checked.pull q r) h.obeys)

theorem dueAt [Deep i] (a₁ : InOrder E i a) (a₀ : Form E A (i+1))
    (q : Checked E i a A R) : Say E (i+1) (due i a A R) :=
  allLinks a₁ (queryAt a₀ q)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Test the condition of the current field at the final position, optionally with
refusals reinterpreted at each target point. Pairing and first projection suffice to
move between the small code level and the outer request level. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

theorem Say.ascend [Deep i] (h : Say E i P) : Say E (i+1) P := by
  obtain ⟨A,t⟩ := h
  refine ⟨Registry.pad i (i+1) A,
    (timesForm t.form (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ i)),?_⟩
  intro Y L m r
  exact (Registry.packProof (j:=i+1) (t.form.wk r)).trans (t.read r)

namespace AddressClosure
open VTree Menu
variable {a d : Field X}
abbrev Refusals X := ∀ {Y : Type}, (Y → X) → Field Y → Place.Row Y → Obj Y → Place.Row Y

def denial (d : Field X) (π : Place.Row X) (H B : Place.Row X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {v : Obj Z},
    Arrow K L n → Here K (d.room.to (m ∘ n)) v →
    Has K (H ∘ m ∘ n) (atW (π ∘ m ∘ n) v) →
    Has K (B ∘ m ∘ n) v → Halt K (d.room.to (m ∘ n)) v

theorem denialAt {B : Place.Row X} (t : InOrder E i d) (q : Projection E i a d π)
    (h : Fits E a.room i H) (k : Fits E d.room i B) :
    Say E i (denial d π H B) := by
  let x := t.site.points
  let u := h x.drop (q.view.maps x.drop x.var)
  let v := k x.drop x.var
  let w := t.site.bottom x.drop x.var
  let g := Say.each x (Say.embody ((funSpace u (funSpace v w)).level (by simp))) (.refl)
  refine g.congr ?_
  intro Y L m r
  constructor
  · intro z Z K n y e y₀
    let b := r.comp e
    exact (Question.sayTwo (h b (q.view.maps b y₀)) (k b y₀)
      (t.site.bottom b y₀)).mp (z e y₀) (.refl _)
  · intro z Z K n y e y₀
    let b := r.comp e
    apply (Question.sayTwo (h b (q.view.maps b y₀)) (k b y₀) (t.site.bottom b y₀)).mpr
    intro T D o j
    exact z (e.comp j) (y₀.pull j)

def resolve (H : Place.Row X) (B : Refusals X) : Review X :=
  fun K n d π x => denial d π (H ∘ n) (B n d π x) K id

structure Handles (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (B : Refusals X) :
    Prop where
  available : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Place.Row Y} {x : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π →
      Ready L i (A ∘ m) x → Fits L d.room i (B m d π x)
  compatible : ∀ {Y Z : Type} {m : Y → X} {d : Field Y} {π : Place.Row Y} {x : Obj Y} (n : Z → Y),
    B (m ∘ n) (d.to n) (π ∘ n) (x ∘ n) = B m d π x ∘ n

theorem Checks [Deep i] {B : Refusals X} (h : Fits E a.room i H)
    (k : Handles E i a A B) : Checked E i a A (resolve H B) := by
  intro Y L m d π x r t e x₀
  have g := denialAt t.toInOrder e (Fits.pull h r) (k.available r t e x₀)
  refine g.ascend.congr ?_
  intro Z K n j
  dsimp only [readReview,resolve]
  rw [k.compatible n]
  exact Iff.rfl

theorem canResolve [Deep i] {B : Refusals X} (s : InOrder E i a) (b : Form E A (i+1))
    (h : Fits E a.room i H) (k : Handles E i a A B) :
    Say E (i+1) (due i a A (resolve H B)) :=
  dueAt s b (Checks h k)

end AddressClosure
end Place

end Annotated.Layered.Mahlo

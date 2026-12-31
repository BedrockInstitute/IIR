module

public import IIR.MahloStep.Quantification

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

section
/-! Launch the initial cone with a vacant note and retain both directions of travel. -/
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}

omit [Recipes] [WithTrees] in
theorem Evaluates.pull (u : Evaluates E i s N H f) (r : Arrow L E m) :
    Evaluates L i (s.to m) (N.to m) (H ∘ m) (f ∘ m) :=
  ⟨u.program.pull r,fun j => u.gives (r.comp j)⟩

def onset (s : Booklet X) (y g f x t : Obj X) := placed y g (atW (via s.origin (component s.ground id y) g) x) t f

def Opening (E : Base X) (i : Nat) (s : Booklet X) (y g f x : Obj X) (z : Slip X) :=
  ∃ t, Evaluates E i s (component s.ground id y).room (initialCone s y x) t ∧
    EqAt E (atW (via s.origin (component s.ground id y) g) x) z.anchor s.origin.room.pt ∧
    Proceed E i s (onset s y g f x t) z ∧ Proceed E i s z (onset s y g f x t)

omit [WithTrees] in
theorem Opening.pull (h : Opening E i s y g f x z₀) (r : Arrow L E m) :
    Opening L i (s.to m) (y ∘ m) (g ∘ m) (f ∘ m) (x ∘ m) (z₀.to m) := by
  obtain ⟨t,u,e,j,l⟩ := h
  exact ⟨_,u.pull r,e.pull r,j.pull r,l.pull r⟩

theorem Initial.launch [Deep i] (a : Initial E i s y g) (b : Counting E i s c)
    (v : Vacant E i s f) (x₀ : Here E s.origin.room x) :
    ∃ u, Here E (c.room i) u ∧ Opening E i s y g f x (c.entry u) := by
  let k := b.table.known
  let p := a.form k v.typed x₀
  obtain ⟨t,h⟩ := p.active.compile k a.site.obeys.dst.site
  obtain ⟨u,u₀,e,j,l⟩ := b.registerAt (p.compile h)
  exact ⟨_,u₀,_,h,e.anchor,j,l⟩

end LocalFields
end AddressClosure
end Place

end

section
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}

section
/-! Stopping at a representative position entails stopping at the root. The opening
does not require a table of answers to all future questions. -/
theorem Opening.close [Deep i] (h : Opening E i s y g f x z₀)
    (k : Built E i s) (a : Initial E i s y g) (v : Vacant E i s f)
    (x₀ : Here E s.origin.room x)
    (p : Warrant E i s z₀) (e : Ends E i s z₀) : Halt E s.origin.room x := by
  obtain ⟨t,j,_,_,l⟩ := h
  let r := (a.form k v.typed x₀).compile j
  let u := a.keep.old x₀
  have q := (a.keep.source.stay (.refl E) u).byEq (j.gives (.refl E) u).rev
  exact a.keep.finish (.refl E) x₀
    (r.unpaid k v u q (Proceed.pay k p r l e))

omit [WithTrees] in
theorem Opening.home (h : Opening E i s y g f x z₀)
    (a : Initial E i s y g) (x₀ : Here E s.origin.room x) :
    EqAt E z₀.anchor x s.origin.room.pt := by
  obtain ⟨_,_,e,_⟩ := h
  exact e.rev.thenEq (a.back (.refl E) x₀)

end

section
/-! Compare any two representatives using the original order. Their internally
obtained conditions need not coincide. -/
omit [WithTrees] in
theorem Initial.advance (a : Initial E i s y g)
    (x₀ : Here E s.origin.room x) (w₀ : Here E s.origin.room w)
    (e : Way E s.origin.room x w)
    (j : Evaluates E i s (component s.ground id y).room (initialCone s y x) t)
    (l : Evaluates E i s (component s.ground id y).room (initialCone s y w) u) :
    Proceed E i s (onset s y g f x t) (onset s y g f w u) := by
  let b := a.keep.source
  let d := a.keep.future (.refl E) x₀ w₀ e
  let h := a.keep.old x₀
  let k := a.keep.old w₀
  refine ⟨a.site.obeys.view.future (.refl E) h k d,Expands.stay,_,Ride.unit a.site,?_⟩
  intro Y L m z r z' p
  exact (b.chain r (h.pull r) (k.pull r) z' (d.pull r) (p.byEq (l.gives r z'))).byEq
    (j.gives r z').rev

omit [WithTrees] in
theorem Opening.rise [Deep i] (h : Opening E i s y g f x z₀) (d : Opening E i s y g f w z₁)
    (k : Built E i s) (a : Initial E i s y g) (v : Vacant E i s f)
    (x₀ : Here E s.origin.room x) (w₀ : Here E s.origin.room w)
    (p : Warrant E i s z₀) (q : Warrant E i s z₁)
    (e : Way E s.origin.room x w) : Proceed E i s z₀ z₁ := by
  obtain ⟨t,j,_,_,l⟩ := h
  obtain ⟨b,r,_,o,_⟩ := d
  let m := (a.form k v.typed x₀).compile j
  let n := (a.form k v.typed w₀).compile r
  exact Proceed.chain p m q l (Proceed.chain m n q (a.advance x₀ w₀ e j r) o)

end

section
/-! Choose a representative once at the generic position. Open substitutions then give
a section at every position. -/
def Starts (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (y g f : Obj X) (σ : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    Here L (s.origin.room.to m) x →
    Here L ((c.room i).to m) (atW (σ ∘ m) x) ∧
    Opening L i (s.to m) (y ∘ m) (g ∘ m) (f ∘ m) x
      ((c.to m).entry (atW (σ ∘ m) x))

theorem Initial.sectionAt [Deep i] (a : Initial E i s y g) (b : Counting E i s c) (v : Vacant E i s f) :
    ∃ σ, Starts E i s c y g f σ := by
  let h := b.table.known.book.home.site.points
  obtain ⟨u,u₀,j⟩ := (a.pull h.drop).launch (b.pull h.drop) (v.pull h.drop) h.var
  refine ⟨fun q t => u (q,t),?_⟩
  intro Y L m x r x₀
  let k := Mahlo.along r h x₀
  exact ⟨u₀.pull k,j.pull k⟩

theorem Starts.view [Deep i] (h : Starts E i s c y g f σ)
    (a : Initial E i s y g) (b : Counting E i s c) (v : Vacant E i s f) :
    View E i i (c.room i) s.origin.room σ := by
  let k := b.table.known
  refine ⟨b.site,k.book.home.site,fun r x₀ => (h r x₀).1,?_,?_⟩
  · intro Y L m x t r x₀ t₀ e
    obtain ⟨z,j⟩ := h r x₀
    obtain ⟨w,q⟩ := h r t₀
    let p := b.pull r
    exact (p.direction z w).mpr
      (j.rise q (k.pull r) (a.pull r) (v.pull r) x₀ t₀ (p.actual z) (p.actual w) e)
  · intro Y L m x r x₀ j
    obtain ⟨z,e⟩ := h r x₀
    let p := b.pull r
    exact e.close (k.pull r) (a.pull r) (v.pull r) x₀ (p.actual z) ((p.finished z).mp j)

omit [WithTrees] in
theorem Starts.equation (h : Starts E i s c y g f σ)
    (a : Initial E i s y g) :
    EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  intro Y L m x r x₀
  exact (h r x₀).2.home (a.pull r) x₀

end

section
/-! The inner field conservatively extends the original base of registration. The
section uses only the empty refusal and makes no advance choice of successful lists
for future questions. -/
theorem Counting.extension [Deep i] (b : Counting E i s c) (v : Vacant E i s f) :
    ∃ d σ, Ground E i (Field.mk (c.room i) d) ∧ Enlarges E i s.origin ⟨(c.room i),d⟩ c.home σ ∧
      EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  let k := b.table.known
  obtain ⟨y,g,h⟩ := k.firstAge
  obtain ⟨σ,w⟩ := h.sectionAt b v
  obtain ⟨d,j,p⟩ := b.projection
  let l := Starts.view w h b v
  have e : EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := Starts.equation w h
  refine ⟨_,_,j,⟨p,l,?_⟩,e⟩
  exact eqPass k.book.home.site (p.view.compose l).maps
    (Projection.unit k.book.home.toInOrder).view.maps e

theorem Built.extension [Deep i] (k : Built E i s) (h : Clause E i s x)
    (b : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {w : Obj Y},
      Arrow L E m → View L i i (s.base.to m) N π → Here L N w →
      Has L (meaning i (s.base.to m) N π (x ∘ m)) w → Halt L N w) :
    ∃ c d σ, Counting E i s c ∧ Ground E i (Field.mk (c.room i) d) ∧
      Enlarges E i s.origin ⟨(c.room i),d⟩ c.home σ ∧
      EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  obtain ⟨f,j⟩ := h.vacant k b
  obtain ⟨p,u⟩ := k.counter
  obtain ⟨d,σ,v⟩ := u.extension j
  exact ⟨_,_,_,u,v⟩

end

section
/-! A single table supplies both the conservative inner field and a usable constantly
true guard. -/
theorem Built.chamber [Charged 0] [Deep i] (j : Built E i s) (h : Hull.Has E (localNames i s.base)
    s.width s.text (sunrise i s.base))
    (t : ∃ u, Alternatives E i s u) (l : Lamps E i s.base s.width s.text) :
    ∃ c d σ, LitRoom E i s c (tableValues i s c) (sunrise i s.base) ∧
      Ground E i (Field.mk (c.room i) d) ∧
      Enlarges E i s.origin ⟨(c.room i),d⟩ c.home σ ∧
      EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow := by
  have w : Clause E i s (sunrise i s.base) := ⟨Annotated.Layered.Mahlo.VTree.Guard.vacantAt (famTy j.book.original.source.points),h⟩
  suffices hz : ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {v : Obj Y},
      Arrow L E m → View L i i (s.base.to m) N π → Here L N v →
      Has L (meaning i (s.base.to m) N π (reverseOf i s (sunrise i s.base) ∘ m)) v →
      Halt L N v by
    obtain ⟨c,d,σ,a,r⟩ := j.extension (w.opposite j) hz
    have u : Foyer E i s c := ⟨a,t,l⟩
    exact ⟨_,_,_,u.illuminate h,r⟩
  intro Y L m N π v r b u h'
  unfold reverseOf at h'
  rw [Guard.negateMove] at h'
  have x₀ := ((w.pull r).negated b u).mp h'
  refine b.target.against (Guard.fixed (Guard.along b) (w.typed.pull r)).typed u x₀ ?_
  rw [sunriseMove]
  exact Guard.trueAt (Guard.along b) u

end

section
/-! Interpret every parameter instance and all future inputs in the same inner field. -/
variable {I q : Obj X} {o₀ y₀ : Obj X}
variable {d₀ : Cases X} {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def ColInside (E : Base X) (i : Nat) (s : Booklet X) (N : Room X)
    (D : Grid X) (o : Obj X) (P : Bounded.Code (k+2)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Bounded.Env L i (localNames i (s.base.to m)) ρ →
    AtCode L (citizen i (s.to m)) (s.width ∘ m) (s.names ∘ m) ρ →
    LocalCollection L i i (localNames i (s.base.to m)) (N.to m) (D ∘ m)
      (Bounded.binary i i (localNames i (s.base.to m)) (N.to m) (D ∘ m) P ρ)
      (roster i (s.to m) (o ∘ m))

def SoundChoice (E : Base X) (i : Nat) (M : Room X) (u : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {N : Room Y} {π : Place.Row Y} {x y : Obj Y},
    Arrow L E m → View L i i (M.to m) N π →
    TermAt L x (localNames i (M.to m)) →
    TermAt L y (localNames i (M.to m)) →
    Represents L i (family i (M.to m).pt) N (forwards N π (words i (M.to m)))
      (call (localNames i (M.to m)) (localNames i (M.to m))
        (call (localNames i (M.to m)) (question i (M.to m) (localNames i (M.to m))) (u ∘ m) x) y)
      (choiceRow i N (meaning i (M.to m) N π x) (meaning i (M.to m) N π y))

structure Assembled (E : Base X) (i : Nat) [Deep i] (s : Booklet X) (c : Counter X)
    (d : Cases X) (σ : Place.Row X) : Prop where
  lamp : LitRoom E i s c (tableValues i s c) (sunrise i s.base)
  ground : Ground E i (Field.mk (c.room i) d)
  enlarged : Enlarges E i s.origin ⟨(c.room i),d⟩ c.home σ
  exactBack : EqualMap E s.origin.room s.origin.room (raw σ c.home) unitRow

def clerk (M : Room X) (a : Field X) (π : Place.Row X) (R : Rate X)
    (T : Obj X) (b : Field (X × Term)) (o : Family X) (W B A C D : Obj X) :
    Booklet X := ⟨M,a,π,T,b,o,W,B,A,C,D,R⟩

theorem Built.mounted [Charged 0] [Deep i] (b : Built E i s) (h : Loaded E i s.base s.width s.names s.text f g u y)
    (t : SoundChoice E i s.base u) (l : Lamps E i s.base s.width s.text)
    (v : Hull.Has E (localNames i s.base) s.width s.text (sunrise i s.base)) :
    ∃ c d σ, Assembled E i s c d σ := by
  have q : Alternatives E i s u := ⟨h.join,@t⟩
  obtain ⟨c,d,σ,d₁,a₁,a₂,a₃⟩ := b.chamber v ⟨_,q⟩ l
  exact ⟨c,d,σ,d₁,a₁,a₂,a₃⟩

end

end Place.AddressClosure.LocalFields

end

section
/-! The position in the conservative extension supports the full collection test for
arbitrary parameters. -/
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}
namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}
variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}
namespace LocalFields
open ObjectTrees
variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}
variable {c : Counter X}
variable {a₀ a₁ : Obj X}
variable {P₀ Q₀ : Place.Row X}
variable {y₀ : Obj X}
variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}
variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}
open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}
namespace LocalTruth
open Bounded (val semantics)
variable {P Q : Bounded.Code k} {C₀ : Bounded.Code (k+1)} {d : Fin k}

def rosterName (i : Nat) (s : Booklet X) := roster i s (sunrise i s.base)
def message (i : Nat) (s : Booklet X) (P : Bounded.Code (k+2)) :=
  insight i s.base (rosterName i s) (certificate P)

omit [WithComputation] in
theorem entryTyped [Deep i] (a : Assembled E i s c d₀ σ) (P : Bounded.Code (k+2)) :
    TermAt E (message i s P) (localNames i s.base) :=
  insightTyped a.lamp.ready.reader.source a.lamp.all.code (certificate P)

end LocalTruth
end LocalFields
end AddressClosure
end Place

end

section
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}
variable {I q : Obj X} {o₀ y₀ : Obj X}

section
/-! Each child and guard of a name in the inner domain has a small address. -/
structure Resident (E : Base X) (i : Nat) (s : Booklet X) (x : Obj X) : Prop where
  typed : TermAt E x (citizen i s)
  code : Hull.Has E (citizen i s) s.width s.names x

def folio (i : Nat) (s : Booklet X) (x : Obj X) :=
  Ix i (localNames i s.base) x

def offspring (i : Nat) (s : Booklet X) (x t : Obj X) :=
  below i (localNames i s.base) x t

def condition (i : Nat) (s : Booklet X) (x t : Obj X) :=
  call (folio i s x) (localNames i s.base) (gate i (localNames i s.base) x) t

omit [WithTrees] in
theorem Resident.pull (u : Resident E i s x) (r : Arrow L E m) :
    Resident L i (s.to m) (x ∘ m) := by
  obtain ⟨_,b,h⟩ := u.code
  exact ⟨u.typed.pull r,_,b.pull r,h.pull r⟩

theorem Built.resident [Deep i] (a : Built E i s) (t₀ : TermAt E t s.width) :
    Resident E i s (call s.width (citizen i s) s.names t) := by
  let b := a.book.names.toBranches
  let x₀ := use b.base.small (names b.form) b.names t₀
  exact ⟨x₀,_,t₀,x₀.same⟩

theorem Resident.folio [Deep i] (u : Resident E i s x) (a : Built E i s) :
    Form E (LocalFields.folio i s x) i ∧ Internal E i s.width s.kinds (LocalFields.folio i s x) :=
  ⟨VTree.size a.book.names.form u.typed,a.book.names.arities (.refl E) u.typed u.code⟩

theorem Resident.unpack [Deep i] (u : Resident E i s x) (a : Built E i s)
    (t₀ : TermAt E t (LocalFields.folio i s x)) :
    Resident E i s (offspring i s x t) ∧ Clause E i s (condition i s x t) := by
  let b := a.book.names.form
  let k := a.book.names.parts (.refl E) u.typed u.code t₀
  let f := (u.folio a).1
  exact ⟨⟨use f (names b) (children b u.typed) t₀,k.1⟩,
    ⟨use f b (gates b u.typed) t₀,k.2⟩⟩

end

section
/-! Decode the given records to recover each input covered by the list. -/
def itemsIn (i : Nat) (s : Booklet X) (q : Obj X) := classOf i (deck i s.width) q

def allRead (i : Nat) (s : Booklet X) (c : Counter X) (I : Obj X) (H : Place.Row X) (q : Obj X) :=
  signAt i s c (tallied i s I H q)

omit [WithTrees] in
theorem Listed.card [Deep i] (h : Listed E i s q) (a : Built E i s)
    (t₀ : TermAt E t (itemsIn i s q)) : TermAt E (cardAt i s q t) s.width :=
  project a.baseOK.small (one E (i+1)) (itemAt a.baseOK.menuType.data
    (show Recorded _ _ _ _ _ _ _ from h).typed t₀)

omit [WithTrees] in
theorem allReadMove (i : Nat) (s : Booklet X) (c : Counter X) (I : Obj X)
    (H : Place.Row X) (q : Obj X) (m : Y → X) :
    allRead i s c I H q ∘ m = allRead i (s.to m) (c.to m) (I ∘ m) (H ∘ m) (q ∘ m) :=
  Guard.meaningMove _ _ _ _ _ _

omit [WithTrees] in
theorem heardMove (i : Nat) (s : Booklet X) (c : Counter X) (g t : Obj X) (m : Y → X) :
    heardAt i s c g t ∘ m = heardAt i (s.to m) (c.to m) (g ∘ m) (t ∘ m) :=
  Guard.meaningMove _ _ _ _ _ _

theorem Listed.settled [Deep i] (h : Listed E i s q) (a : Foyer E i s c)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H) :
    Fixed E (c.room i) i (allRead i s c I H q) :=
  Guard.fixed (Guard.along a.reader)
    ((h.bound a.booklet b l g).aggregate a.booklet).typed

theorem Listed.onePaid [Deep i] (h : Listed E i s q) (a : Foyer E i s c)
    (b : Form E I i) (l : Internal E i s.width s.kinds I) (g : TypedRows E s I H)
    (t₀ : TermAt E t I) (w₀ : Here E (c.room i) w) (z : Has E (allRead i s c I H q) w) :
    Has E (Place.no (c.room i) (exclude i s (c.room i) (anchorPath s c) (atW H t) q)) w := by
  let d := h.bound a.booklet b l g
  exact (h.readBack a.booklet b l g t₀ a.reader w₀).mp
    ((d.read a.reader w₀).mp z (.refl E) t₀)

end

end Place.AddressClosure.LocalFields

end

end Annotated.Layered.Mahlo

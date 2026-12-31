module

public import IIR.MahloStep.Order
public import IIR.MahloStep.Witnesses

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)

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
variable {a d e : Field X} {τ : Place.Row X} {d₀ : Cases X}

namespace Banner

section
/-! Read the reply to the initial question at a point as a guard on the list of
positive replies in the original field. -/
def approval (i : Nat) (s : Booklet X) (f x : Obj X) :=
  Guard.accepted i s.base (citizen i s) (call (citizen i s) (question i s.base (citizen i s)) f x) (sheet i s)

theorem Tasks.affirm [Charged 0] [Deep i] (a : Foyer E i s c) (b : Tasks E i s H f)
    (x₀ : Resident E i s x) (w₀ : Here E (c.room i) w)
    (h : Has E H (atW c.home w)) :
    Has E (signAt i s c (approval i s f x)) w := by
  let k := a.booklet
  let j := b.onResident k x₀
  apply (acceptedTruth a.reader (data k) j.1 (sheetAt k) w₀).mpr
  refine a.reader.target.dismiss (Registering.valid a.reader (data k) j.1 (sheetAt k)).typed w₀ ?_
  intro Y L m y r y₀ l n
  rw [moveReject] at n
  let z := a.pull r
  let s := z.booklet
  let t := b.pull r
  let u := x₀.pull r
  have h' := b.rises r (a.count.view.maps r (w₀.pull r)) (a.count.view.maps r y₀)
    (a.count.view.future r (w₀.pull r) y₀ l) (h.pull r)
  exact point z (t.onResident s u) t.guard t.rises (t.request s u) y₀ h' n

end

section
/-! Combine the questions at all registered addresses into one guard. -/
def entriesOf (i : Nat) (s : Booklet X) (f : Obj X) :=
  funOf s.width (localNames i s.base)
    (approval i (s.to Prod.fst) (next f) (call (next s.width) (next (citizen i s)) (next s.names) Prod.snd))

def announcement (i : Nat) (s : Booklet X) (f : Obj X) :=
  Guard.universal i (family i s.base.pt) (bright i s.base) s.width (entriesOf i s f)

theorem Tasks.part [Deep i] (p : Tasks E i s H f) (k : Built E i s) :
    TermAt k.baseOK.small.bind
      (approval i (s.to Prod.fst) (next f) (call (next s.width) (next (citizen i s)) (next s.names) Prod.snd))
      (next (localNames i s.base)) := by
  let b := k.baseOK.small
  let a := k.pull b.drop
  exact acceptedTyped a.book.original.source (data a)
    ((p.pull b.drop).onResident a (a.resident b.var)).1 (sheetAt a)

theorem Tasks.indexed [Deep i] (p : Tasks E i s H f) (k : Built E i s) :
    TermAt E (entriesOf i s f) (line s.width (localNames i s.base)) :=
  funLam k.baseOK.small (localWords k.book.original.source).namesTy (p.part k)

theorem Tasks.unfoldAt [Deep i] (p : Tasks E i s H f) (k : Built E i s) (t₀ : TermAt E t s.width) :
    EqAt E (call s.width (localNames i s.base) (entriesOf i s f) t)
      (approval i s f (call s.width (citizen i s) s.names t)) (localNames i s.base) :=
  Script.beta k.baseOK.small ((localWords k.book.original.source).namesTy.wk k.baseOK.small.drop)
    (p.part k) t₀

theorem Tasks.typedAt [Deep i] (p : Tasks E i s H f) (k : Built E i s) :
    TermAt E (announcement i s f) (localNames i s.base) :=
  universalAt (localWords k.book.original.source).syntaxTy
    (alwaysOn k.book.original.source).typed k.baseOK.small (p.indexed k)

end

section
/-! Combine the evidence for all initial questions in a single inner field. -/
theorem Tasks.equalAt [Deep i] (p : Tasks E i s H f) (k : Built E i s)
    (u : View E i i s.base N π) (t₀ : TermAt E t s.width) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (call s.width (localNames i s.base) (entriesOf i s f) t)) w ↔
    Has E (meaning i s.base N π (approval i s f (call s.width (citizen i s) s.names t))) w := by
  let h := p.onResident k (k.resident t₀)
  let a := use k.baseOK.small (localWords k.book.original.source).namesTy (p.indexed k) t₀
  let b := acceptedTyped k.book.original.source (data k) h.1 (sheetAt k)
  let e := (Guard.read u).guardEq a b (p.unfoldAt k t₀) w₀
  exact ⟨fun z => z.byEq e,fun z => z.byEq e.rev⟩

theorem Tasks.paid [Charged 0] [Deep i] (a : Foyer E i s c) (p : Tasks E i s H f)
    (w₀ : Here E (c.room i) w) (h : Has E H (atW c.home w)) :
    Has E (signAt i s c (announcement i s f)) w := by
  let k := a.booklet
  let v := a.reader
  let b := k.baseOK.small
  apply (Guard.every (Guard.along v) (litAlong v) b (p.indexed k) w₀).mpr
  apply ((Guard.read v).guards b (p.indexed k)).bring w₀
  intro Y L m x r x₀
  let k' := k.pull r
  let p' := p.pull r
  exact (p'.equalAt k' (v.pull r) x₀ (w₀.pull r)).mpr
    (Tasks.affirm (a.pull r) p' (k'.resident x₀) (w₀.pull r) (h.pull r))

end

section
/-! Register a conjunction once and recover each individual denial by address after
any change of domain. -/
def PaidIf (E : Base X) (i : Nat) (M : Room X) (d : Field X)
    (π H : Place.Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Field Y} {σ : Place.Row Y} {v : Obj Y},
    Arrow L E m → Ground L i a → Projection L i (d.to m) a σ →
    Here L a.room v → Has L (H ∘ m) (atW σ v) →
    Has L (meaning i (M.to m) a.room (raw σ (π ∘ m)) (x ∘ m)) v

omit [WithTrees] in
theorem announcementMove (i : Nat) (s : Booklet X) (f : Obj X) (m : Y → X) :
    announcement i s f ∘ m = announcement i (s.to m) (f ∘ m) := by
  rfl

theorem reserve [Charged 0] [Deep i] (a : Foyer E i s c) (p : Tasks E i s H f)
    (w₀ : Projection E i ⟨(c.room i),d₀⟩ d unitRow)
    (v : Understood E i s.base ⟨(c.room i),d₀⟩ d (anchorPath s c) (announcement i s f)) :
    PaidIf E i s.base d (anchorPath s c) (raw c.home H) (announcement i s f) := by
  intro Y L m b σ u r g t u₀ h
  let y := ((w₀.pull r).compose t).view
  apply (v r g t).liftAt y u₀
  rw [announcementMove]
  exact Tasks.paid (a.pull r) (p.pull r) (y.maps (.refl _) u₀) h

theorem atSlot [Deep i] (a : Built E i s) (p : Tasks E i s H f)
    (l : View E i i s.base N π) (w₀ : Here E N w)
    (h : Has E (meaning i s.base N π (announcement i s f)) w) (x₀ : TermAt E x s.width)
    (z : Has E (reject i s.base N π (citizen i s)
      (call (citizen i s) (question i s.base (citizen i s)) f (call s.width (citizen i s) s.names x))
      (sheet i s)) w) :
    Halt E N w := by
  let b := a.baseOK.small
  let v := p.indexed a
  let m := ((Guard.read l).guards b v).apply w₀
    ((Guard.every (Guard.along l) (litAlong l) b v w₀).mp h) x₀
  let k := (p.equalAt a l x₀ w₀).mp m
  let j := p.onResident a (a.resident x₀)
  exact l.target.against (Registering.valid l (data a) j.1 (sheetAt a)).typed
    w₀ ((acceptedTruth l (data a) j.1 (sheetAt a) w₀).mp k) z

end

section
/-! Supply the replies required in the main field at every address and every
successor. -/
def Stands (E : Base X) (i : Nat) (s : Booklet X) (d : Field X)
    (π H : Place.Row X) (f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (s.width ∘ m) →
  ∀ {Z : Type} {K : Base Z} {n : Z → Y} {a : Field Z} {σ : Place.Row Z} {w : Obj Z},
    Arrow K L n → Ground K i a → Projection K i ((d.to m).to n) a σ →
    Here K a.room w → Has K (H ∘ m ∘ n) (atW σ w) →
    Has K (reject i ((s.base.to m).to n) a.room (raw σ (π ∘ m ∘ n))
      (citizen i s ∘ m ∘ n)
      (call (citizen i s ∘ m) (question i s.base (citizen i s) ∘ m) (f ∘ m)
        (call (s.width ∘ m) (citizen i s ∘ m) (s.names ∘ m) x) ∘ n)
      (sheet i s ∘ m ∘ n)) w → Halt K a.room w

theorem stand [Deep i] (a : Built E i s) (p : Tasks E i s H f)
    (v : View E i i s.base d.room π)
    (h : PaidIf E i s.base d π τ (announcement i s f)) :
    Stands E i s d π τ f := by
  intro Y L m x r x₀ Z K n b σ w z g u w₀ j t
  let y := r.comp z
  let l := (v.pull y).compose u.view
  have v₁ := h y g u w₀ j
  rw [announcementMove] at v₁
  exact atSlot (a.pull y) (p.pull y) l w₀ v₁ (x₀.pull z) t

end

end Banner

section
/-! One extension preserves internal collection and all initial questions. A common
list of replies can be chosen later. -/
variable {k : Nat} {b₁ : Bounded.Code (k+2)}
namespace Banner

theorem sameRoom [Deep i] (u : View E i i M d.room π) (t : Ground E i d)
    (x₀ : TermAt E x (localNames i M)) :
    ∃ v, Ground E i ⟨d.room,v⟩ ∧ Enlarges E i d ⟨d.room,v⟩ unitRow unitRow ∧
      Understood E i M d ⟨d.room,v⟩ π x := by
  obtain ⟨c,l,q,f⟩ := Guard.register u x₀
  let b : Bank E i d.room d.cases := ⟨t.site,t.quoted,t.dense⟩
  obtain ⟨v,g,b₁,j,h,_⟩ := b.three ⟨t.site,l,q⟩ b
  let s := Enlarges.refl t.toInOrder
  refine ⟨v,⟨g.order,t.name,b₁⟩,⟨⟨t.toInOrder,g.order,s.down.view,j⟩,s.start,s.back⟩,?_⟩
  intro Y L m d' σ r z k
  exact f r z k.view (Carry.seq (Refines.under h r) k.passage k.view.maps)

theorem joint [Charged 0] [Deep i] (a : Assembled E i s c d₀ σ)
    (h : EveryInstance E i i (localNames i s.base) (c.room i) (tableValues i s c) b₁
      (LocalTruth.rosterName i s)) (p : Tasks E i s H f) :
    ∃ e, Ground E i e ∧ Enlarges E i s.origin e c.home σ ∧
      LocalTruth.Secured E i s.base e (anchorPath s c) (LocalTruth.message i s b₁) ∧
      Stands E i s e (anchorPath s c) (raw c.home H) f := by
  let b := a.lamp.ready
  let k := b.booklet
  obtain ⟨d,g,j,h'⟩ := sameRoom b.reader a.ground (p.typedAt k)
  let v := b.reader.compose j.down.view
  let l := LocalTruth.entryTyped a b₁
  obtain ⟨e,y,t,r⟩ := rememberSeed v g l
  let z := j.down.compose t.down
  let a₀ := a.enlarged
  let u := b.reader.compose z.view
  have g₀ : LocalTruth.completeAt E i s.base (c.room i) (anchorPath s c) (LocalTruth.message i s b₁) :=
    (LocalTruth.completeAt.equivalent b.reader a.lamp.all.code (LocalTruth.certificate b₁)).mpr
      ((LocalTruth.exactTest (Guard.read b.reader) a.lamp.all.code b₁).mpr h)
  refine ⟨e,y,Duplex.stack a₀ (Duplex.stack j t),?_,?_⟩
  · exact LocalTruth.completeAt.keepAll g₀ r t.down
  · exact stand k p u (reserve b p z (Understood.relay h' t.down))

end Banner

end

end Place.AddressClosure.LocalFields

end

section
/-! Use the same conservative extension for the initial list of replies and any one
registered name whose guard holds everywhere. -/
variable [Book] [Recipes] [WithTrees]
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
open Banner

theorem jointAny [Charged 0] [Deep i] (a : Assembled E i b c₁ D₁ σ)
    (t : TermAt E x (localNames i b.base))
    (u : LocalTruth.completeAt E i b.base (c₁.room i) (anchorPath b c₁) x)
    (p : Tasks E i b H f) :
    ∃ e, Ground E i e ∧ Enlarges E i b.origin e c₁.home σ ∧
      LocalTruth.Secured E i b.base e (anchorPath b c₁) x ∧
      Stands E i b e (anchorPath b c₁) (Place.raw c₁.home H) f := by
  let r := a.lamp.ready
  let k := r.booklet
  obtain ⟨d,g,j,h⟩ := sameRoom r.reader a.ground (p.typedAt k)
  let v := r.reader.compose j.down.view
  obtain ⟨e,y,t₁,q⟩ := rememberSeed v g t
  let z := j.down.compose t₁.down
  let y₀ := r.reader.compose z.view
  refine ⟨e,y,Duplex.stack a.enlarged (Duplex.stack j t₁),?_,?_⟩
  · exact LocalTruth.completeAt.keepAll u q t₁.down
  · exact stand k p y₀ (reserve r p z (Understood.relay h t₁.down))

def receiptOf (i : Nat) (M : Room X) (W A : Obj X) (S : Data) :=
  LocalTruth.insight i M (Outer.domain i M W A) (stamp S)

def bill (i : Nat) (M : Room X) (W A f y : Obj X) (S : Data) :=
  meetName i M (serves i M W A f y) (receiptOf i M W A S)

theorem available [Charged 0] [Deep i] (s : View E i i M N π)
    (b : Branches E i W V A C (localNames i M)) (S : Data) :
    TermAt E (receiptOf i M W A S) (localNames i M) :=
  LocalTruth.insightTyped s.source
    (make (localWords s.source).namesTy b.base.small
      (ignoreAt b.base.small (localWords s.source).namesTy (Annotated.Layered.Mahlo.VTree.Guard.vacantAt (localWords s.source).syntaxTy))
      b.names)
    (stamp S)

omit [WithTrees] in
theorem billMove (i : Nat) (M : Room X) (W A f y : Obj X) (S : Data) (m : Y → X) :
    bill i M W A f y S ∘ m = bill i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) S := by
  unfold bill receiptOf
  rw [meetMove,servesMove,LocalTruth.insightMove,domainMove]

end Folio
end VTree.Guard.Outer

end

section
/-! The full table forms a list externally. Internally each use requires only the
small family presented at that point. -/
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
namespace Banner

theorem sheetSlots [Deep i] (k : Built E i s) {x : Obj Y} (r : Arrow L E m)
    (x₀ : TermAt L x (classOf i (citizen i s) (sheet i s) ∘ m)) :
    Hull.Has L (citizen i s ∘ m) (s.width ∘ m) (s.names ∘ m)
      (item i (citizen i s ∘ m) (sheet i s ∘ m) x) := by
  let a := k.pull r
  let b := a.baseOK.small
  let u := a.book.names.names
  let t := x₀.conv (tagBeta (data a) b u)
  exact ⟨_,t,(tagged (data a) b u t).rev⟩

end Banner
end Place.AddressClosure.LocalFields

end

section
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)

/-! Express the extended task by quantifying over a list. -/
namespace Coexist
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def recordBook (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X) (p : World X) (f T : Obj X)
    (b₀ : Field (X × Word)) (o : Family X) (W V A C D : Obj X) :=
  clerk M p.field (p.route a π) (asked i M a π p (candidates i M) f) T b₀ o W V A C D

theorem scope [Deep i] (s : View E i i M N π)
    (h : AddressClosure.LocalFields.Inputs E i M g f (Outer.join i M) t)
    (r : Loaded E i M W A C g f (Outer.join i M) t) :
    ScopedPair E i M W A A C (candidates i M) (candidates i M) (extended i M (candidates i M) f g) := by
  intro Y L m x j x₀ x₁ Z K n y l y₀ y₁
  let k := j.comp l
  have h₁ := h.pull k
  have r₁ := r.pull k
  have c : Outer.join i M ∘ (m ∘ n) = Outer.join i (M.to (m ∘ n)) := rfl
  rw [c] at h₁ r₁
  obtain ⟨u,u₀,e⟩ := x₁
  rw [actMove,
    show (extended i M (candidates i M) f g ∘ m) ∘ n = extended i M (candidates i M) f g ∘ (m ∘ n) from rfl, extendMove]
  exact scopedAt (s.pull k) h₁ r₁ (x₀.pull l) ⟨_,u₀.pull l,e.pull l⟩ y₀ y₁

theorem plan [Deep i] (s : Valid E i M a π p)
    (h : AddressClosure.LocalFields.Inputs E i M p.prior f (Outer.join i M) t)
    (r : Loaded E i M W A C p.prior f (Outer.join i M) t) :
    Banner.Tasks E i (recordBook i M a π p f T b₀ o W V A C D₀) p.test
      (extended i M (candidates i M) f p.prior) := by
  refine ⟨extendedAt s.view (read s.view).namesTy h.ask s.prompt,?_,s.small,s.rising,rfl⟩
  exact scope s.view h r

theorem allSlots [Deep i] (h : Built E i b) :
    AddressClosure.LocalFields.Entries E i b.width b.names (candidates i b.base) (Banner.sheet i b) :=
  ⟨Banner.sheetAt h,fun j => Banner.sheetSlots h j⟩

omit [WithTrees] in
theorem owe (g : Banner.Stands E i b d π H (extended i b.base (candidates i b.base) f y)) :
    Owed E i b.base d π H b.width b.names f y (Banner.sheet i b) := by
  intro Y L m x r x₀ Z K n a σ w j a₀ q w₀ h e
  exact g r x₀ j a₀ q w₀ h e

end Coexist

/-! A single reply in the current field handles the initial question together with all
the accompanying internal collection requirements. -/
namespace Folio
open Coexist Imprint
open LocalTruth (Meant unitEnv unitAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def Due (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Place.Row X)
    (p : World X) (W A f : Obj X) (B : Data) :=
  ∃ e σ τ y, Ground E i e ∧ Enlarges E i p.field e σ τ ∧
    AddressClosure.LocalFields.Entries E i W A (candidates i M) y ∧
    Condition E i M e (Place.raw σ (p.route a π)) (Place.raw σ p.test)
      p.prior y (bill i M W A f y B)

variable {B : Data}
theorem ask [Charged 0] [Deep i] (s : Valid E i M a π p)
    (h : AddressClosure.LocalFields.Inputs E i M p.prior f (Outer.join i M) t)
    (j : Loaded E i M W A C p.prior f (Outer.join i M) t)
    (v : Assembled E i (recordBook i M a π p f T b₀ o W V A C D₀) c₁ D₁ σ)
    (u : OnFile E i M W A C (pad :: B)) :
    Due E i M a π p W A f B := by
  let b := recordBook i M a π p f T b₀ o W V A C D₀
  let k := v.lamp.ready.booklet
  let r := k.book.names.toBranches
  let w := r.base.small
  let z := allSlots k
  obtain ⟨e,d,q,t,u₀⟩ := jointAny v (available s.view r B) (covers v B u) (plan s h j)
  let g := q.down
  let x := s.view.compose g.view
  have l : Owed E i M e (Place.raw c₁.home (p.route a π)) (Place.raw c₁.home p.test)
      W A f p.prior (Banner.sheet i b) := owe (b:=b) (f:=f) (y:=p.prior) u₀
  refine ⟨e,c₁.home,_,_,d,q,z,?_⟩
  exact Coexist.together x (servesAt x w r.names h.ask z.typed) (available x r B)
    (Owed.full l x w r.names h.ask h.old z.typed (rawGrows g.view s.rising)) t

end Folio

end VTree.Guard.Outer

end

end Annotated.Layered.Mahlo

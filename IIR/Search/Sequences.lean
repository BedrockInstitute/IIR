module

public import IIR.Search.Eliminators

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3400
set_option maxHeartbeats 540000
namespace Annotated.Layered.Tableau
open Annotated.Write hiding U
open Annotated.Layered.Script hiding Row
open Annotated.Layered.Mahlo (Able line meet)
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a b x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Counting
variable {r s u v w k x₁ y₁ : Obj X} {F : Test X}

section
/-! A context has two streams of formulas. Occurrence has a witnessed
index and a path; no formula equality test occurs. -/
def Occurs (E : Base X) (j : Nat) (A r x : Obj X) :=
  ∃ n : Obj X, Num E n ∧ Coin E j A (time A r n) x

def listed (j : Nat) (A r : Obj X) : Test X :=
  ⟨fun L m x => Occurs L j (A ∘ m) (r ∘ m) x⟩

theorem Occurs.pull (e : Occurs E j A r x) (f : Arrow L E m) :
    Occurs L j (A ∘ m) (r ∘ m) (x ∘ m) := by
  obtain ⟨_,n₀,p⟩ := e
  exact ⟨_,n₀.pull f,p.pull f⟩

variable [Fits j] (d : Form E A j) (R : TermAt E r (Seq A))
include d R

theorem realListed : Test.Real E j A (listed j A r) := by
  intro Y L m x f x₀
  let b := nat L
  let t := d.wk (f.comp b.drop)
  exact Say.reply b (sayCoin t (readAt t (R.pull (f.comp b.drop)) b.var) (x₀.pull b.drop)) (Nat.zero_le _)

theorem Occurs.head (t₀ : TermAt E t A) : Occurs E j A (push j A t r) t :=
  let e := headEq d t₀ R
  ⟨_,start E,Coin.ofEq d e.first e⟩

theorem Occurs.entry (n₀ : Num E k) : Occurs E j A r (time A r k) :=
  ⟨_,n₀,Coin.refl d (readAt d R n₀)⟩

theorem Occurs.after (b : Occurs E j A r x) (t₀ : TermAt E t A) (x₀ : TermAt E x A) :
    Occurs E j A (push j A t r) x := by
  obtain ⟨n,n₀,a⟩ := b
  let e := restEq d t₀ R n₀
  exact ⟨_,increment n₀,(Coin.ofEq d e.first e).trans a d e.first e.second x₀⟩

theorem Occurs.atEnd (e : Occurs E j A r x) (x₀ : TermAt E x A) (y₀ : TermAt E y A)
    (h : Coin E j A x y) : Occurs E j A r y := by
  obtain ⟨n,n₀,p⟩ := e
  exact ⟨_,n₀,p.trans h d (readAt d R n₀) x₀ y₀⟩

end

section
variable [Fits j] (d : Form E A j) (R : TermAt E r (Seq A))
include d R

theorem Occurs.split (t₀ : TermAt E t A) (x₀ : TermAt E x A)
    (p : Occurs E j A (push j A t r) x) [Fits l] (h : Say E l P)
    (first : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Coin L j (A ∘ m) (t ∘ m) (x ∘ m) → P L m)
    (later : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Occurs L j (A ∘ m) (r ∘ m) (x ∘ m) → P L m) :
    P E id := by
  obtain ⟨n,n₀,e⟩ := p
  let a := nat E
  let b := pushAt d t₀ R
  let u := d.wk a.drop
  haveI : Fits (max j l) := by
    rcases Nat.le_total j l with v|v
    · rw [Nat.max_eq_right v]
      infer_instance
    · rw [Nat.max_eq_left v]
      infer_instance
  let m₀ := (sayCoin u (readAt u (b.pull a.drop) a.var) (x₀.pull a.drop)).send (repPull h a.drop)
  refine twoCases m₀ ?_ ?_ n₀ (.refl E) e
  · intro Y L m g q
    let k := (headEq d t₀ R).pull g
    exact first g ((Coin.ofEq (d.wk g) k.second k.rev).trans q (d.wk g) k.second k.first (x₀.pull g))
  · intro Y L m g q
    let z₁ := a.drop.comp g
    let k := restEq (u.wk g) (t₀.pull z₁) (R.pull z₁) (a.var.pull g)
    exact later z₁ ⟨_,a.var.pull g,
      (Coin.ofEq (u.wk g) k.second k.rev).trans q (u.wk g) k.second k.first (x₀.pull z₁)⟩

theorem Occurs.toEvery (x₀ : TermAt E x A) (p : Occurs E j A r x)
    (g : Test.Real E j A F)
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X} {k : Obj Y}, Arrow L E m → Num L k →
      F.run L m (time (A ∘ m) (r ∘ m) k)) : F.here E x := by
  obtain ⟨n,n₀,w⟩ := p
  exact g.transport d (readAt d R n₀) x₀ w (v (.refl E) n₀)

end

section
def Sub (E : Base X) (j : Nat) (A r s : Obj X) :=
  Test.Below E A (listed j A r) (listed j A s)

theorem Sub.idem : Sub E j A r r := fun _ _ x => x
theorem Sub.pull (h : Sub E j A r s) (f : Arrow L E m) :
    Sub L j (A ∘ m) (r ∘ m) (s ∘ m) := fun e => h (f.comp e)
theorem Sub.use (h : Sub E j A r s) (e : TermAt E x A) (a : Occurs E j A r x) :
    Occurs E j A s x := h (.refl E) e a
theorem Sub.comp (h : Sub E j A r s) (g : Sub E j A s t) : Sub E j A r t :=
  fun r p x => g r p (h r p x)

variable [Fits j] (d : Form E A j) (R : TermAt E r (Seq A))
include d R
theorem Sub.includeAfter (t₀ : TermAt E t A) : Sub E j A r (push j A t r) := by
  intro Y L m a f a₀ h
  exact Occurs.after (d.wk f) (R.pull f) h (t₀.pull f) a₀

variable (S : TermAt E s (Seq A))
include S

theorem Sub.say : Say E j (fun L m => Sub L j (A ∘ m) (r ∘ m) (s ∘ m)) := by
  let v := (realListed d R d.drop d.var).arrow (realListed d S d.drop d.var)
  refine (Say.each d v (Nat.le_refl _)).congr ?_
  intro Y L m z
  constructor
  · intro b Z J n x g x₀ p
    exact b g x₀ (.refl J) p
  · intro b Z J n x g x₀ W U u e h
    exact b (g.comp e) (x₀.pull e) h

theorem Sub.prepend (t₀ : TermAt E t A) (a : Occurs E j A s t)
    (e : Sub E j A r s) : Sub E j A (push j A t r) s := by
  intro Y L m x f x₀ p
  let k := d.wk f
  let z := S.pull f
  refine Occurs.split k (R.pull f) (t₀.pull f) x₀ p
    (Test.Real.atTerm (realListed k z) x₀) ?_ ?_
  · intro Z J n g u
    exact Occurs.atEnd (k.wk g) (z.pull g) (a.pull (f.comp g)) (t₀.pull (f.comp g)) (x₀.pull g) u
  · intro Z J n g u
    exact e (f.comp g) (x₀.pull g) u

theorem Sub.pushBoth (t₀ : TermAt E t A) (e : Sub E j A r s) :
    Sub E j A (push j A t r) (push j A t s) :=
  Sub.prepend d R (pushAt d t₀ S) t₀ (Occurs.head d S t₀)
    (e.comp (Sub.includeAfter d S t₀))

end

end

section
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K₁ : Base Z} {m : Y → X} {n : Z → Y}
  {j i l : Nat} {A B a x y z t : Obj X}
open Annotated.Layered.Mahlo.Place (Question Say States)
open Annotated.Layered.Script.Arithmetic hiding K
variable {P Q : Question X} {V : Question (X × Word)}
open Annotated.Layered.Mahlo.Place (Room Here Way Site Halt Has atW Batch Grid Fixed)
open Annotated.Layered.StableTest.Width (Marks Slots slotsAt marksAt)
variable {C T I J f g u v w q : Obj X} {M : Room X} {D : Grid X}

section
structure Desk (X : Type) where
  pt : Obj X
  pos : Obj X
  neg : Obj X

namespace Desk
variable (w₀ : Desk X)
def to (m : Y → X) : Desk Y := ⟨w₀.pt ∘ m,w₀.pos ∘ m,w₀.neg ∘ m⟩
def added (j : Nat) (T : Obj X) (k : Bool) (x : Obj X) : Desk X :=
  if k then ⟨w₀.pt,push j T x w₀.pos,w₀.neg⟩ else ⟨w₀.pt,w₀.pos,push j T x w₀.neg⟩
def col (k : Bool) : Obj X := if k then w₀.pos else w₀.neg
def mentions (E : Base X) (j : Nat) (T : Obj X) (k : Bool) (x : Obj X) :=
  Occurs E j T (w₀.col k) x

def files (j : Nat) (T : Obj X) := Couple.pairType j j (Seq T) (Seq T)
def Space (j : Nat) (M : Room X) (T : Obj X) := Couple.pairType j j M.pt (files j T)

def code (j : Nat) (M : Room X) (T : Obj X) :=
  Couple.pair j j M.pt (files j T) w₀.pt (Couple.pair j j (Seq T) (Seq T) w₀.pos w₀.neg)

def read (j : Nat) (M : Room X) (T z : Obj X) : Desk X :=
  let xy := Couple.right j j M.pt (files j T) z
  ⟨Couple.left j j M.pt (files j T) z,
    Couple.left j j (Seq T) (Seq T) xy,Couple.right j j (Seq T) (Seq T) xy⟩
end Desk

structure Opened (E : Base X) (M : Room X) (T : Obj X) (w : Desk X) : Prop where
  base : Here E M w.pt
  yes : TermAt E w.pos (Seq T)
  no : TermAt E w.neg (Seq T)

structure Board (E : Base X) (j : Nat) (M : Room X) (T : Obj X) : Prop where
  site : Site E j M
  form : Form E T j

variable {p u₁ v₁ r : Desk X}
theorem Opened.pull (h : Opened E M T p) (f : Arrow L E m) :
    Opened L (M.to m) (T ∘ m) (p.to m) :=
  ⟨h.base.pull f,h.yes.pull f,h.no.pull f⟩

theorem Board.pull (h : Board E j M T) (f : Arrow L E m) :
    Board L j (M.to m) (T ∘ m) :=
  ⟨h.site.pull f,h.form.wk f⟩
namespace Board
variable [Fits j] (b : Board E j M T)
include b

theorem files : Form E (Desk.files j T) j :=
  (Couple.form (sequences b.form) (sequences b.form)).level (Nat.max_self _)
theorem space : Form E (Desk.Space j M T) j :=
  (Couple.form b.site.points b.files).level (Nat.max_self _)

theorem write (h : Opened E M T p) : TermAt E (p.code j M T) (Desk.Space j M T) :=
  let s := sequences b.form
  Couple.pack b.site.points b.files h.base (Couple.pack s s h.yes h.no)

theorem read (h : TermAt E t (Desk.Space j M T)) : Opened E M T (Desk.read j M T t) :=
  let s := sequences b.form
  let z := Couple.outside b.site.points b.files h
  ⟨Couple.inside b.site.points b.files h,Couple.inside s s z,Couple.outside s s z⟩

theorem recover (h : TermAt E t (Desk.Space j M T)) :
    EqAt E ((Desk.read j M T t).code j M T) t (Desk.Space j M T) := by
  let s := sequences b.form
  let a := Couple.format b.site.points b.files
  let f := Couple.format s s
  let r := f.rebuild (a.after h)
  exact (a.pairEq (a.before h) (a.before h) r.first r.second (a.before h).same r).thenEq (a.rebuild h)

theorem extend (h : Opened E M T p) (k : Bool) (x₀ : TermAt E x T) :
    Opened E M T (p.added j T k x) := by
  cases k
  · exact ⟨h.base,h.yes,pushAt b.form x₀ h.no⟩
  · exact ⟨h.base,pushAt b.form x₀ h.yes,h.no⟩
end Board

end

section
variable {p p₁ p₂ u₁ v₁ r : Desk X}

section
/-- A sequent predicate, with point and both sides still separate. -/
structure Claim (X : Type) [Book] where
  run : ∀ {Y : Type}, Base Y → (Y → X) → Desk Y → Prop

namespace Claim
def to (F : Claim X) (m : Y → X) : Claim Y := ⟨fun L n => F.run L (m ∘ n)⟩
def here (F : Claim X) (E : Base X) (r : Desk X) := F.run E id r
def onDesk (F : Claim X) (r : Desk X) : Question X := fun L m => F.run L m (r.to m)
def stores (F : Claim X) (j : Nat) (M : Room X) (T : Obj X) : Test X :=
  ⟨fun L m x => F.run L m (Desk.read j (M.to m) (T ∘ m) x)⟩
def unpack (j : Nat) (M : Room X) (T : Obj X) (F : Test X) : Claim X :=
  ⟨fun L m r => F.run L m (r.code j (M.to m) (T ∘ m))⟩
def meet (F G : Claim X) : Claim X := ⟨fun L m w => F.run L m w ∧ G.run L m w⟩

def Real (E : Base X) (j : Nat) (M : Room X) (T : Obj X) (F : Claim X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {p : Desk Y}, Arrow L E m →
    Opened L (M.to m) (T ∘ m) p → Say L j ((F.to m).onDesk p)
def Below (E : Base X) (M : Room X) (T : Obj X) (F G : Claim X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {p : Desk Y}, Arrow L E m →
    Opened L (M.to m) (T ∘ m) p → F.run L m p → G.run L m p

variable {F G : Claim X}
theorem Real.pull (h : Real E j M T F) (r : Arrow L E m) :
    Real L j (M.to m) (T ∘ m) (F.to m) := fun s => h (r.comp s)

theorem Real.atDesk (h : Real E j M T F) (r : Opened E M T p) :
    Say E j (F.onDesk p) := h (.refl E) r

theorem Real.meet [Fits j] (h : Real E j M T F) (g : Real E j M T G) : Real E j M T (F.meet G) :=
  fun r p => (h r p).pair (g r p)

theorem Real.further (h : Real E j M T F) (p₀ : Opened E M T p) (v : F.here E p)
    (f : Arrow L E m) : F.run L m (p.to m) := persist (P := F.onDesk p) (h.atDesk p₀) f v

theorem Below.pull (h : Below E M T F G) (r : Arrow L E m) :
    Below L (M.to m) (T ∘ m) (F.to m) (G.to m) := fun s => h (r.comp s)

variable [Fits j] (b : Board E j M T)
include b
theorem represent (h : Real E j M T F) : Test.Real E j (Desk.Space j M T) (F.stores j M T) :=
  fun r t => h r ((b.pull r).read t)

theorem observe {H : Test X} (h : Test.Real E j (Desk.Space j M T) H) :
    Real E j M T (unpack j M T H) := fun r p => h r ((b.pull r).write p)
end Claim

end

section
variable {F G : Claim X}

section
structure DeskEq (E : Base X) (M : Room X) (T : Obj X) (p r : Desk X) : Prop where
  w : EqAt E p.pt r.pt M.pt
  l : EqAt E p.pos r.pos (Seq T)
  r : EqAt E p.neg r.neg (Seq T)

theorem DeskEq.rev (e : DeskEq E M T p r) : DeskEq E M T r p :=
  ⟨e.w.rev,e.l.rev,e.r.rev⟩

namespace Board
variable [Fits j] (b : Board E j M T)
include b

theorem unpack (h : Opened E M T p) :
    DeskEq E M T (Desk.read j M T (p.code j M T)) p :=
  let a := sequences b.form
  let v := Couple.pack a a h.yes h.no
  let s := Couple.last b.site.points b.files h.base v
  ⟨Couple.first b.site.points b.files h.base v,
    (Couple.leftEq a a s).thenEq (Couple.first a a h.yes h.no),
    (Couple.rightEq a a s).thenEq (Couple.last a a h.yes h.no)⟩

theorem change (g : Claim.Real E j M T F) (e : DeskEq E M T p r)
    (u₀ : F.here E p) : F.here E r := by
  let d := b.site.points
  let z := sequences b.form
  let a := g (p := ⟨Prod.snd,p.pos ∘ Prod.fst,p.neg ∘ Prod.fst⟩) d.drop
    ⟨d.var,e.l.first.pull d.drop,e.r.first.pull d.drop⟩
  have u₁ : F.here E ⟨r.pt,p.pos,p.neg⟩ :=
    (Coin.ofEq d e.w.first e.w).subst d e.w.first e.w.second a u₀
  let a₁ := g (p := ⟨r.pt ∘ Prod.fst,Prod.snd,p.neg ∘ Prod.fst⟩) z.drop
    ⟨e.w.second.pull z.drop,z.var,e.r.first.pull z.drop⟩
  have u₂ : F.here E ⟨r.pt,r.pos,p.neg⟩ :=
    (Coin.ofEq z e.l.first e.l).subst z e.l.first e.l.second a₁ u₁
  let a₂ := g (p := ⟨r.pt ∘ Prod.fst,r.pos ∘ Prod.fst,Prod.snd⟩) z.drop
    ⟨e.w.second.pull z.drop,e.l.second.pull z.drop,z.var⟩
  exact (Coin.ofEq z e.r.first e.r).subst z e.r.first e.r.second a₂ u₂

theorem agree (g : Claim.Real E j M T F) (h : Opened E M T p) :
    ((F.stores j M T).here E (p.code j M T) ↔ F.here E p) :=
  ⟨b.change g (b.unpack h),b.change g (b.unpack h).rev⟩
end Board

end

section
structure Inference (X : Type) [Book] where
  act : ∀ {Y : Type}, (Y → X) → Claim Y → Claim Y
  natural : ∀ {Y Z : Type} (m : Y → X) (n : Z → Y) (P : Claim Y),
    (act m P).to n = act (m ∘ n) (P.to n)

def Inference.to (s : Inference X) (m : Y → X) : Inference Y :=
  ⟨fun n => s.act (m ∘ n),fun n f => s.natural (m ∘ n) f⟩

/-- The rule is positive only on represented predicates. In particular
we do not require an object universe closed under taking all subobjects. -/
structure Inference.Regular (E : Base X) (j : Nat) (M : Room X) (A : Obj X) (s : Inference X) : Prop where
  real : ∀ {Y : Type} {L : Base Y} {m : Y → X} {F : Claim Y}, Arrow L E m →
    Claim.Real L j (M.to m) (A ∘ m) F → Claim.Real L j (M.to m) (A ∘ m) (s.act m F)
  mono : ∀ {Y : Type} {L : Base Y} {m : Y → X} {F G : Claim Y}, Arrow L E m →
    Claim.Real L j (M.to m) (A ∘ m) F → Claim.Real L j (M.to m) (A ∘ m) G →
    Claim.Below L (M.to m) (A ∘ m) F G → Claim.Below L (M.to m) (A ∘ m) (s.act m F) (s.act m G)

variable {s : Inference X}

theorem Inference.Regular.pull (p : Inference.Regular E j M A s) (r : Arrow L E m) :
    Inference.Regular L j (M.to m) (A ∘ m) (s.to m) :=
  ⟨fun a => p.real (r.comp a),fun a => p.mono (r.comp a)⟩

namespace Inference
def rule (s : Inference X) (j : Nat) (M : Room X) (T : Obj X) : Rule X where
  act := fun m h => (s.act m (Claim.unpack j (M.to m) (T ∘ m) h)).stores j (M.to m) (T ∘ m)
  natural := by
    intro Y Z m n h
    change ((s.act m (Claim.unpack j (M.to m) (T ∘ m) h)).to n).stores j (M.to (m ∘ n)) (T ∘ (m ∘ n)) = _
    rw [s.natural]
    rfl

theorem positive [Fits j] (b : Board E j M T) (p₀ : Regular E j M T s) :
    Positive E j (Desk.Space j M T) (s.rule j M T) := by
  constructor
  · intro Y L m H r e Z K n x a v
    let b₁ := b.pull r
    exact Claim.represent b₁ (p₀.real r (Claim.observe b₁ e)) a v
  · intro Y L m H K r a e v Z J n x f x₀ w
    let b₁ := b.pull r
    exact p₀.mono r (Claim.observe b₁ a) (Claim.observe b₁ e)
      (fun u z => v u ((b₁.pull u).write z)) f ((b₁.pull f).read x₀) w
end Inference

end

section
variable {s : Inference X} {H : Test X} [WithComputation] [Deep i]

section
structure System (E : Base X) (i : Nat) (C : Obj X) (M : Room X) (T : Obj X)
    (s : Inference X) (H : Test X) [Deep i] : Prop where
  board : Board E (i+1) M T
  source : BaseWidth E i C
  regular : s.Regular E (i+1) M T
  hull : Hull E i C (Desk.Space (i+1) M T) (s.rule (i+1) M T) H

theorem complete [Recipes] [WithTrees] [BottomRoom] (b : Board E (i+1) M T)
    (src : BaseWidth E i C) (v₀ : s.Regular E (i+1) M T) :
    ∃ H, System E i C M T s H := by
  obtain ⟨H,k₀⟩ := saturate src.carrier b.space (Inference.positive b v₀)
  exact ⟨H,b,src,v₀,k₀⟩

def Derives (E : Base X) (i : Nat) (M : Room X) (T : Obj X) (H : Test X) (p : Desk X) :=
  (Claim.unpack (i+1) M T H).here E p

namespace System
variable (h : System E i C M T s H)
include h

theorem pull (f : Arrow L E m) : System L i (C ∘ m) (M.to m) (T ∘ m) (s.to m) (H.to m) :=
  ⟨h.board.pull f,h.source.pull f,h.regular.pull f,h.hull.pull f⟩

theorem real : Claim.Real E (i+1) M T (Claim.unpack (i+1) M T H) :=
  fun f e => h.hull.real f ((h.board.pull f).write e)

theorem further (p₀ : Opened E M T p) (a₀ : Derives E i M T H p) (r : Arrow L E m) :
    Derives L i (M.to m) (T ∘ m) (H.to m) (p.to m) :=
  Claim.Real.further h.real p₀ a₀ r

theorem reduce (p₀ : Opened E M T p) (a₀ : Derives E i M T H p) :
    (s.act id (Claim.unpack (i+1) M T H)).here E p :=
  (h.board.agree (h.regular.real (.refl E) h.real) p₀).mp
    (h.hull.reduce (.refl E) (h.board.write p₀) a₀)
end System

end

namespace System
variable (h : System E i C M T s H)
include h

theorem induction
    (g₀ : Claim.Real E (i+1) M T G)
    (step : ∀ {Y : Type} {L : Base Y} {m : Y → X} {r : Desk Y}, Arrow L E m →
      Opened L (M.to m) (T ∘ m) r →
      Derives L i (M.to m) (T ∘ m) (H.to m) r →
      (s.act m (((Claim.unpack (i+1) M T H).meet G).to m)).here L r → G.run L m r)
    (p₀ : Opened E M T p) (v₀ : Derives E i M T H p) : G.here E p := by
  let b := h.board
  let j := i+1
  let D := Desk.Space (i+1) M T
  let V := G.stores j M T
  have g₁ : Test.Real E (i+1) D V := Claim.represent b g₀
  refine (b.agree g₀ p₀).mp (h.hull.induction (.refl E) g₁ ?_ (b.write p₀) v₀)
  intro Y L m x f x₀ u z
  let b₁ := b.pull f
  let r := Desk.read j (M.to m) (T ∘ m) x
  let r₀ := b₁.read x₀
  let t := b₁.recover x₀
  have u₁ := Test.Real.transport (Test.Real.pull h.hull.real f)
    b₁.space t.second t.first (Coin.ofEq b₁.space t.second t.rev) u
  refine step f r₀ u₁ ?_
  have a₀ : Claim.Real L j (M.to m) (T ∘ m) ((Claim.unpack j M T H).to m) :=
    Claim.Real.pull h.real f
  refine h.regular.mono f
    (Claim.observe b₁ (Test.Real.pull (Test.Real.join h.hull.real g₁) f))
    (a₀.meet (g₀.pull f)) ?_ (.refl L) r₀ z
  intro Z K n y e y₀ v
  exact ⟨v.1,((b₁.pull e).agree (g₀.pull (f.comp e)) y₀).mp v.2⟩

end System

end

end

end

end

end Annotated.Layered.Tableau

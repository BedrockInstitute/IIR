module

public import IIR.Sites.Projection

@[expose] public section

set_option autoImplicit false

/-! For the empty registration, compare the identity with its graph and follow the
return through the initial extension. This gives the advance used to recover old
stopping at any point after substitution. The empty list alone witnesses readiness,
leaving stopping to be proved. -/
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
variable {a d : Field X}

theorem unitWay (s : InOrder E i a) :
    Parallel E a.room a.room (fun _ x => x) (via a a (graph a.room a.room (fun _ x => x))) := by
  have r : MapTo E a.room a.room (fun _ x => x) := fun _ h => h
  exact eqPass s.site r (Link.unit s).obeys.view.maps
    (EqualMap.rev (expandGraph s.site s.site r))

theorem begins (t : Extend E i a d f g) (x₀ : Here E a.room x) :
    Way E a.room x
      (atW (via a a (graph a.room a.room (fun _ x => x)))
        (atW (via a d f) (atW (via d d (graph d.room d.room (fun _ x => x))) (atW (via d a g) x)))) := by
  let u := t.back
  let s := u.down.src
  let k := u.down.dst
  let m := GeneralIIR.Tight.Section.Arrow.refl E
  let y := u.start.maps m x₀
  let z := (Link.unit k).obeys.view.maps m y
  let v := u.down.view.maps m z
  exact s.site.chain m x₀ v ((Link.unit s).obeys.view.maps m v)
    (s.site.chain m x₀ (u.down.view.maps m y) v (u.back.backward m x₀)
      (u.down.view.future m y z ((unitWay k).forward m y))) ((unitWay s).forward m v)

theorem emptyReply [Deep (i + 1)] [Deep i] (a₀ : Form E A (i+1)) :
    ∃ p, Ready E i A p :=
  ⟨_,tagAt a₀ (voidType E i) (trivializeAt i a₀)⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Encode a dependent tuple of open arguments by a single object type. After
abstraction and reapplication, each field must agree judgementally with the
substituted field. No comparison of function codes is needed. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Parcel
open ObjectTrees

variable {T : Obj X} {D : Family X} {s : Y → X} {z : Obj Y} {d : X × Word → Y}

/-- One code supplies the entire target context. The β equations give judgemental
equality at every field. -/
structure Block (E : Base X) (i : Nat) (L : Base Y) (s : Y → X)
    (T : Obj X) (z : Obj Y) (d : X × Word → Y) : Prop where
  head : Form E T i
  back : Arrow L E s
  join : TermAt L z (T ∘ s)
  inspect : Arrow head.bind L d
  tail : ∀ p : X × Word, s (d p) = p.1
  beta : ∀ {Z : Type} {K : Base Z} {u : Z → Y} {n : Z → X} {w : Obj Z},
    Arrow K L u → Change K E (s ∘ u) n → TermAt K w (T ∘ n) →
    EqAt K (z ∘ u) w (T ∘ s ∘ u) → Change K L u (fun v => d (n v,w v))

theorem final (h : Form E A i) : Block E i h.bind Prod.fst A Prod.snd id :=
  ⟨h,h.drop,h.var,.refl _,fun _ => rfl,
    fun a c f g => c.more h (h.var.pull a) f g⟩

namespace Block
variable (p : Block E i L s T z d)
include p

theorem take {m : Z → X} (r : Arrow K E m) {w : Obj Z} (w₀ : TermAt K w (T ∘ m)) :
    Arrow K L (fun v => d (m v,w v)) :=
  p.inspect.comp (along r p.head w₀)

theorem taken {o : Z → Y} (r : Arrow K L o) {w : Obj Z}
    (w₀ : TermAt K w (T ∘ s ∘ o))
    (e : EqAt K (z ∘ o) w (T ∘ s ∘ o)) :
    Change K L o (fun v => d (s (o v),w v)) :=
  p.beta r (reflChange (p.back.comp r)) w₀ e

theorem run : Change L L id (fun v => d (s v,z v)) :=
  p.taken (.refl _) p.join p.join.same
end Block
end Parcel
end Place

end Annotated.Layered.Mahlo

/-! Prepend a field at the same level, allowing the rest of the tuple to depend on it.
Compare the two extensions and compute projections to obtain judgemental equality of
the full substitutions. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Parcel
open ObjectTrees

def packed (i : Nat) (A : Obj X) (D : Family X) := sumOf i A (funOf A (hold (U i)) D)
def glue (i : Nat) (A : Obj X) (D : Family X) (s : Y → X × Word) (z : Obj Y) : Obj Y :=
  link i (A ∘ Prod.fst ∘ s) (relabel D (Prod.fst ∘ s)) (Prod.snd ∘ s) z

variable {D : Family X} {s : Y → X × Word} {z : Obj Y} {d : (X × Word) × Word → Y}

theorem pairing [Layered.Fits i] (h : Form E A i) (a : Form h.bind D i) :
    Pairing E i (packed i A D) A D := by
  let t := (sumForm h (chooseType h a)).level (Nat.max_self _)
  exact ⟨t,h,a,t.same⟩

theorem thin {W : Type} {J : Base W} {o : X → W} {u v : Y → X}
    (t : Change L E u v) (a : Arrow E J o) : Change L J (o ∘ u) (o ∘ v) :=
  ⟨a.comp t.fst,a.comp t.snd,fun ⦃_ _⦄ h => a.link (t.same h)⟩

variable (h : Form E A i) (r : Arrow L h.bind s) (t : Form h.bind D i)
    (u₀ : TermAt L z (D ∘ s))
include h r t u₀

theorem pairingHere [Layered.Fits i] :
    TermAt L (glue i A D s z) (packed i A D ∘ Prod.fst ∘ s) :=
  ((pairing h t).pull (h.drop.comp r)).join (h.var.pull r) u₀

theorem compared [Layered.Fits i] {n : Y → X} {v : Obj Y} (c : Change L E (Prod.fst ∘ s) n)
    (b₀ : TermAt L v (packed i A D ∘ n))
    (e : EqAt L (glue i A D s z) v (packed i A D ∘ Prod.fst ∘ s)) :
    Change L t.bind (fun y => (s y,z y)) (fun y => unpacked i A D (n y,v y)) := by
  let p := pairing h t
  let g := c.more p.total (pairingHere h r t u₀) b₀ e
  let u := p.pull (h.drop.comp r)
  let w := h.var.pull r
  let f := (u.beta₁ w u₀)
  let j₁ := p.tail.drop.comp p.unpacking
  let m₀ := h.var.pull j₁
  let h₀ := h.wk p.total.drop
  let k := g.onValue h₀ m₀
  let l := c.more h w (m₀.pull g.snd) (f.rev.thenEq k)
  let y₀ := t.var.pull p.unpacking
  let j₂ := g.onValue (t.wk j₁) y₀
  let a₁ := c.fst
  let h₁ := m₀.pull g.fst
  let j₃ := (reflChange a₁).more h h₁ w f
  let j₄ := j₂.conv (j₃.atType t)
  exact l.more t u₀ (y₀.pull g.snd) ((u.beta₂ w u₀).rev.thenEq j₄)

omit r t u₀ in
theorem prepend [Layered.Fits i] (p : Block h.bind i L s D z d) :
    Block E i L (Prod.fst ∘ s) (packed i A D) (glue i A D s z) (d ∘ unpacked i A D) := by
  let u := pairing h p.head
  refine ⟨u.total,h.drop.comp p.back,pairingHere h p.back p.head p.join,
    p.inspect.comp u.unpacking,?_,?_⟩
  · intro q
    have w := congrArg Prod.fst (p.tail (unpacked i A D q))
    exact w
  · intro Z K l n w r c b e
    let a := compared h (p.back.comp r) p.head (p.join.pull r) c b e
    exact p.beta r (thin a p.head.drop) (p.head.var.pull a.snd)
      (a.onValue (p.head.wk p.head.drop) p.head.var)

end Parcel
end Place

end Annotated.Layered.Mahlo

/-! An extra unit component lets a small record be packaged with a record one level
higher. Compare the resulting arguments back in their original context. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace Parcel
open ObjectTrees Place.Registry

variable {T : Obj X} {s : Y → X} {z : Obj Y} {d : X × Word → Y}

theorem Block.ascend [Deep i] (p : Block E i L s T z d) :
    Block E (i+1) L s (pad i (i+1) T) (up i (i+1) (T ∘ s) z)
      (fun q => d (q.1,down i (i+1) T q.1 q.2)) := by
  let t := (timesForm p.head (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ i))
  let f := p.head.wk t.drop
  let l := project f (one t.bind (i+1)) t.var
  refine ⟨t,p.back,Place.Registry.plus (p.head.wk p.back) p.join,p.take t.drop l,
    fun q => p.tail (q.1,down i (i+1) T q.1 q.2),?_⟩
  intro Z K a n w r c b e
  let q := Place.Registry.plus (j:=i+1) (p.head.wk (p.back.comp r)) (p.join.pull r)
  let g := c.more t q b e
  have e₀ := g.onValue f l
  have e₁ := retract (j:=i+1) (p.head.wk (p.back.comp r)) (p.join.pull r)
  exact p.beta r c (l.pull g.snd) (e₁.rev.thenEq e₀)

/-- Fix the dependencies among the fields and the context into which they decode. The
type of the record may be chosen later. -/
def Code (E : Base X) (i : Nat) (L : Base Y) (s : Y → X) :=
  ∃ T z d, Block E i L s T z d

theorem sealedAt (h : Form E A i) : Code E i h.bind Prod.fst :=
  ⟨_,_,_,final h⟩
theorem Code.join [Layered.Fits i] (h : Form E A i) {o : Y → X × Word}
    (p : Code h.bind i L o) : Code E i L (Prod.fst ∘ o) := by
  obtain ⟨_,_,_,k⟩ := p
  exact ⟨_,_,_,prepend h k⟩
theorem Code.ascend [Deep i] (p : Code E i L s) : Code E (i+1) L s := by
  obtain ⟨_,_,_,k⟩ := p
  exact ⟨_,_,_,k.ascend⟩
end Parcel
end Place

end Annotated.Layered.Mahlo

/-! A successor has three basic field components, two cover components and a
projection function. A single test at this level checks the projection after any
substitution. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Parcel
variable {a d : Field X}

structure Template (E : Base X) (i : Nat) (d : Field X) : Prop where
  shape : MarkedRoom E i d.room
  specs : MarkedCases E i d.room d.cases

theorem Template.pull (q : Template E i d) (r : Arrow L E m) :
    Template L i (d.to m) := ⟨q.shape.pull r,q.specs.pull r⟩

theorem Template.chart [Layered.Fits i] (q : Template E i d) : Chart E i d.room := by
  obtain ⟨_,_,_,h,p⟩ := q.shape
  exact p.symm ▸ h.unpack

theorem Template.registry [Layered.Fits i] (q : Template E i d) (s : Site E i d.room) :
    Registry E i d.room d.cases := by
  obtain ⟨_,_,h,k,e⟩ := q.specs
  exact e.symm ▸ recorded s h k

def canLink (i : Nat) (a d : Field X) (f : Obj X) : Question X :=
  fun L m => Ground L i (d.to m) ∧ Link L i (a.to m) (d.to m) (f ∘ m)

theorem inspectLink [Layered.Fits i] (s : InOrder E i a) (q : Template E i d)
    (t : TermAt E f (line d.room.pt a.room.pt)) : Say E i (canLink i a d f) := by
  let P : Question X := fun L m => AddressClosure.Founded L (d.room.to m) (d.cases.to m)
  have h : Say E i (Question.join (Chart.valid i d.room) P) := by
    apply Say.together q.chart.askValid (.refl)
    intro Y L m r e
    exact askCover e ((q.pull r).registry e)
  let U : Question X := fun L m => Ground L i (d.to m)
  have u : Say E i U := by
    refine h.congr ?_
    intro Y L m r
    let d := q.pull r
    exact ⟨fun g => ⟨⟨g.1,d.registry g.1,g.2⟩,d.shape,d.specs⟩,
      fun g => ⟨g.site,g.dense⟩⟩

  let V : Question X := Projection.valid i a d (via a d f)
  have e : Say E i (Question.join U V) := by
    apply Say.together u (.refl)
    intro Y L m r v
    exact Projection.ask (s.pull r) v.toInOrder (byLine (s.site.pull r) v.site (t.pull r))
  refine e.congr ?_
  intro Y L m r
  exact ⟨fun b => ⟨b.1,⟨t.pull r,b.2⟩⟩,fun b => ⟨b.1,b.2.obeys⟩⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Form the tuple of possible successor coordinates before imposing one validity
test. Formation of the tuple uses no evidence of density or of validity of the
projection. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Parcel

def Heading (E : Base X) (i : Nat) (L : Base Y) (m : Y → X) :=
  ∀ {Z : Type} {K : Base Z} {n : Z → Y}, Code L i K n → Code E i K (m ∘ n)

structure Panels (E : Base X) (i : Nat) (L : Base Y) (m : Y → X) (d : Field Y) : Prop where
  shape : Template L i d
  path : Arrow L E m
  code : Heading E (i+1) L m
  exactAt : ∀ {Z : Type} {K : Base Z} {n : Z → X} {b : Field Z},
    Arrow K E n → Template K i b →
    ∃ z, Arrow K L z ∧ m ∘ z = n ∧ d.to z = b

theorem panels (E : Base X) (i : Nat) [Deep i] :
    ∃ (Y : Type) (L : Base Y) (m : Y → X) (d : Field Y), Panels E i L m d := by
  let t₁ := univ E i
  let t₂ := Terrain.routed t₁.var
  let t₃ := famTy (t₁.var.pull t₂.drop)
  let h : Terrain.Fields t₃.bind i (Prod.snd ∘ Prod.fst ∘ Prod.fst)
      (Prod.snd ∘ Prod.fst) Prod.snd :=
    ⟨t₁.var.pull (t₂.drop.comp t₃.drop),t₂.var.pull t₃.drop,t₃.var⟩
  let t₄ := univ t₃.bind i
  let t₅ := (funSpace t₄.var (famTy (h.domain.wk t₄.drop))).level (Nat.max_eq_right (Nat.le_succ _))

  let g := h.pull (t₄.drop.comp t₅.drop)
  let M : Room (((((X × Word) × Word) × Word) × Word) × Word) :=
    Terrain.build i (fun q => q.1.1.1.1.2) (fun q => q.1.1.1.2) (fun q => q.1.1.2)
  let C := cases i M (fun q : (((((X × Word) × Word) × Word) × Word) × Word) => q.1.2) Prod.snd
  let m := t₁.drop.comp (t₂.drop.comp (t₃.drop.comp (t₄.drop.comp t₅.drop)))
  refine ⟨_,t₅.bind,_,⟨M,C⟩,⟨⟨⟨_,_,_,g,rfl⟩,⟨_,_,t₄.var.pull t₅.drop,t₅.var,rfl⟩⟩,m,?_,?_⟩⟩
  · intro Z K n p
    exact Code.join t₁ (Code.join t₂ (Code.join t₃ (Code.join t₄ (Code.join t₅ p))))
  · intro Z K n b r v
    obtain ⟨N,c⟩ := b
    obtain ⟨A,f,y,u,e₀⟩ := v.shape
    dsimp only at e₀
    subst N
    obtain ⟨I,F,a₀,b₀,e₁⟩ := v.specs
    dsimp only at e₁
    subst c
    let q₁ := along r t₁ u.domain
    let q₂ := along q₁ t₂ u.steps
    let q₃ := along q₂ t₃ u.stops
    let q₄ := along q₃ t₄ a₀
    exact ⟨_,along q₄ t₅ b₀,rfl,rfl⟩
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! A successful check supplies a reachable successor field and its projection.
Conversely any valid input can be substituted without choosing among proofs for the
same input. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Parcel
variable {a : Field X} {d : Field Y}

structure Permit (E : Base X) (i : Nat) (a : Field X)
    (L : Base Y) (m : Y → X) (d : Field Y) (v : Obj Y) : Prop where
  parent : InOrder E i a
  path : Arrow L E m
  here : Ground L i d
  projects : Link L i (a.to m) d v
  code : Code E (i+1) L m
  present : ∀ {Z : Type} {K : Base Z} {n : Z → X} {b : Field Z} {g : Obj Z},
    Arrow K E n → Ground K i b → Link K i (a.to n) b g →
    ∃ z, Arrow K L z ∧ m ∘ z = n ∧ d.to z = b ∧ v ∘ z = g

theorem fromPanels [Deep i] (s : InOrder E i a) (p : Panels E i L m d) :
    ∃ (Z : Type) (J : Base Z) (l : Z → X) (e : Field Z) (g : Obj Z),
      Permit E i a J l e g := by
  let t := (funSpace p.shape.chart.points (s.site.points.wk p.path)).level (Nat.max_self i)
  let r := p.path.comp t.drop
  obtain ⟨B,u⟩ := inspectLink (s.pull r) (p.shape.pull t.drop) t.var
  have c := (u.read u.form.drop).mp ⟨_,u.form.var⟩
  let e := t.drop.comp u.form.drop
  have q := Code.join t (sealedAt u.form)
  refine ⟨_,u.form.bind,_,d.to (Prod.fst ∘ Prod.fst),Prod.snd ∘ Prod.fst,
    ⟨s,p.path.comp e,c.1,c.2,p.code q.ascend,?_⟩⟩

  intro Z K n b g j v l
  obtain ⟨z,h,rfl,rfl⟩ := p.exactAt j (b:=b) ⟨v.name,v.legends⟩
  let w := along h t l.term
  obtain ⟨_,y₀⟩ := (u.read w).mpr ⟨v,l⟩
  exact ⟨_,along w u.form y₀,rfl,rfl,rfl⟩

theorem permit [Deep i] (s : InOrder E i a) :
    ∃ (Z : Type) (J : Base Z) (l : Z → X) (e : Field Z) (g : Obj Z),
      Permit E i a J l e g := by
  obtain ⟨_,_,_,_,p⟩ := panels E i
  exact fromPanels s p

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Covers and small positions obtained by judgementally equal substitutions are
interchangeable. The projection along the path is the identity row on the original
positions. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open ObjectTrees
variable {a : Field X} {d : Field Y} {m' : Y → X}

def unitRow : Place.Row X := fun _ x => x

theorem through {s t : Y → X} {o : Z → Y} (h : Change L E s t) (p : Arrow K L o) :
    Change K E (s ∘ o) (t ∘ o) :=
  ⟨h.fst.comp p,h.snd.comp p,fun ⦃_ _⦄ k => h.same (p.pt k)⟩

variable (s : InOrder E i a) (h : Change L E m m')
include h s

theorem anchors : MapTo L (a.room.to m') (a.room.to m) unitRow :=
  fun e z => TermAt.conv z ((h.atType s.site.points).pull e)

theorem atFirst {x : Obj Y} (p : Here L (a.room.to m) x) :
    Change L s.site.points.bind (fun y => (m y,x y)) (fun y => (m' y,x y)) :=
  h.more s.site.points p (p.conv (h.atType s.site.points)) p.same

theorem reword {x y : Obj Y} (p : Here L (a.room.to m) x) (q : Here L (a.room.to m) y) :
    Same L (cell (a.room.rel ∘ m) x y) (cell (a.room.rel ∘ m') x y) i := by
  let t := s.site.points
  let v := t.wk t.drop
  let l := (atFirst s h p).more v q (q.conv (h.atType t)) q.same
  exact l.atType (s.site.passage (t.drop.comp v.drop) (t.var.pull v.drop) v.var)

theorem stopAt {x : Obj Y} (p : Here L (a.room.to m) x) :
    Same L (atW (a.room.stop ∘ m) x) (atW (a.room.stop ∘ m') x) i :=
  (atFirst s h p).atType (s.site.bottom s.site.points.drop s.site.points.var)

theorem markedAt {x k : Obj Y} (p : Here L (a.room.to m) x)
    (q : TermAt L k (a.cases.ix ∘ m')) :
    Same L (cell (a.cases.hits ∘ m) k x) (cell (a.cases.hits ∘ m') k x) i := by
  let t := s.quoted.bearing
  let v := s.site.points.wk t.drop
  let b := q.conv (h.atType t).rev
  let l := (h.more t b q b.same).more v p (p.conv (h.atType s.site.points)) p.same
  exact l.atType (s.quoted.prices (t.drop.comp v.drop) (t.var.pull v.drop) v.var)

theorem rephrased : Projection L i (a.to m') (a.to m) unitRow := by
  refine ⟨s.pull h.snd,s.pull h.fst,⟨s.site.pull h.snd,s.site.pull h.fst,
    anchors s h,?_,?_⟩,?_⟩
  · intro Z K n x y r u v b
    exact b.byEq (reword s (through h r) u v)
  · intro Z K n x r u b
    exact b.byEq (stopAt s (through h r) u).rev
  · intro Z K n k r u
    refine ⟨k,u.conv ((h.atType s.quoted.bearing).pull r).rev,?_⟩
    intro T D o v t v₀ k₀
    exact k₀.byEq (markedAt s (through h (r.comp t)) v₀ (u.pull t))

theorem switched : View L i i (a.room.to m) (a.room.to m') unitRow := by
  refine ⟨s.site.pull h.fst,s.site.pull h.snd,?_,?_,?_⟩
  · intro Z K n x r p
    exact p.conv ((h.atType s.site.points).pull r).rev
  · intro Z K n x y r u v b
    let c := ((h.atType s.site.points).pull r).rev
    exact b.byEq (reword s (through h r) (u.conv c) (v.conv c)).rev
  · intro Z K n x r p b
    exact b.byEq (stopAt s (through h r) (p.conv ((h.atType s.site.points).pull r).rev))

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Comparing coordinates allows the target of a conservative extension to be replaced
by the given code. The projection back to the fixed source retains pointwise
judgemental equality. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open ObjectTrees
variable {a : Field X} {d : Field Y} {m' : Y → X}

variable (s : InOrder E i a) (h : Change L E m m')
include h s

theorem renamed : Projection L i (a.to m) (a.to m') unitRow := by
  refine ⟨s.pull h.fst,s.pull h.snd,switched s h,?_⟩
  intro Z K n k r u
  let t := u.conv ((h.atType s.quoted.bearing).pull r)
  refine ⟨k,t,?_⟩
  intro T D o v l v₀ k₀
  let z := r.comp l
  let v₁ := v₀.conv ((h.atType s.site.points).pull z).rev
  exact k₀.byEq (markedAt s (through h z) v₁ (t.pull l)).rev

theorem replacer : Enlarges L i (a.to m) (a.to m') unitRow unitRow :=
  ⟨renamed s h,(rephrased s h).view,
    ⟨(s.site.pull h.fst).stay,(s.site.pull h.fst).stay⟩⟩

theorem located {F : Room X} (b : Site E i F)
    (r : TermAt E f (line a.room.pt F.pt)) :
    EqualMap L (F.to m) (a.room.to m') (eval (F.to m) (a.room.to m) (f ∘ m))
      (eval (F.to m) (a.room.to m') (f ∘ m')) := by
  intro Z K n w e u
  let g := (h.atType s.site.points).pull e
  let v := u.conv g.rev
  let c := h.onValue (funSpace s.site.points b.points) r
  exact arrowAlong g (b.points.wk (h.fst.comp e)).same (c.pull e) v.same

end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Encode all successors of a fixed field by one object type at the next level.
Fieldwise comparison preserves conservativity under decoding and allows computation
with the original projection. -/
namespace Annotated.Layered.Mahlo
variable [Book]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Parcel ObjectTrees

variable {a : Field X} {b c : Field Y} {o z : Obj Y} {T : Obj X}

structure Copy (E : Base X) (i : Nat) (a b c : Field X) (f g : Obj X) : Prop where
  promote : Enlarges E i b c unitRow unitRow
  points : Same E b.room.pt c.room.pt i
  same : EqualMap E a.room c.room (via a b f) (via a c g)

theorem Copy.pull {a b c : Field X} (u : Copy E i a b c f g) (r : Arrow L E m) :
    Copy L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) :=
  ⟨u.promote.pull r,u.points.pull r,EqualMap.pull u.same r⟩

def component (d : Field (X × Word)) (m : Y → X) (x : Obj Y) : Field Y :=
  d.to (fun y => (m y,x y))
def index (l : Obj (X × Word)) (m : Y → X) (x : Obj Y) : Obj Y :=
  l ∘ fun y => (m y,x y)
structure Display (E : Base X) (i : Nat) (a : Field X)
    (T : Obj X) (d : Field (X × Word)) (l : Obj (X × Word)) : Prop where
  form : Form E T (i+1)
  read : Ground form.bind i d
  over : Link form.bind i (a.to Prod.fst) d l
  embed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {b : Field Y} {o : Obj Y},
    Arrow L E m → Ground L i b → Link L i (a.to m) b o →
    ∃ x, TermAt L x (T ∘ m) ∧
      ∀ {Z : Type} {K : Base Z} {n : Z → Y} {y : Obj Z}, Arrow K L n →
        TermAt K y (T ∘ m ∘ n) → EqAt K (x ∘ n) y (T ∘ m ∘ n) →
        Copy K i (a.to (m ∘ n)) (b.to n) (component d (m ∘ n) y)
          (o ∘ n) (index l (m ∘ n) y)

theorem makeDisplay {η : X × Word → Y} (p : Permit E i a L m b o)
    (h : Block E (i+1) L m T z η) :
    Display E i a T (b.to η) (o ∘ η) := by
  have e : m ∘ η = Prod.fst := funext h.tail
  have k := p.projects.pull h.inspect
  have kk : (a.to m).to η = a.to Prod.fst := congrArg a.to e
  rw [kk] at k
  refine ⟨h.head,p.here.pull h.inspect,k,?_⟩
  intro Z K n c w r t u
  obtain ⟨s,v,rfl,rfl,rfl⟩ := p.present r t u
  refine ⟨_,h.join.pull v,?_⟩
  intro R J l y q y₀ e₀
  let g := h.taken (v.comp q) y₀ e₀
  exact ⟨replacer p.here.toInOrder g,g.atType p.here.site.points,located p.here.toInOrder g
    (p.parent.site.pull p.path) p.projects.term⟩

theorem display [Deep i] (s : InOrder E i a) :
    ∃ T d l, Display E i a T d l := by
  obtain ⟨_,_,_,_,_,p⟩ := permit s
  obtain ⟨_,_,_,h⟩ := p.code
  exact ⟨_,_,_,makeDisplay p h⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

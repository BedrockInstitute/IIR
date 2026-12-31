module

public import IIR.Ordinary.Disjunction

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 440000
set_option maxRecDepth 3700
namespace Annotated.Layered.Mahlo.VTree.Inner
open Annotated.Write hiding U
open Annotated.Layered.Script Place Place.AddressClosure
open ObjectTrees (FamilyOf)
open ObjectTrees.Free
variable [Book] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
  {m : Y → X} {n : Z → Y} {i : Nat}
  {P Q : Place.Row X} {x y u v w l t r a f g J : Obj X}
variable {d : Data X} {p q z : Point X}

section
variable {c : Table X} [Deep i] (s : SiteData E i d) (k : Valid E d p)
variable (b : Insertion E d p f g)
include s k b

theorem Insertion.together (l₀ : TermAt E l (d.lists i)) (v₀ : Here E d.room v)
    (h : Has E (d.blocked i p l) v) (a : Has E (d.blocked i (p.change f) l) v) :
    Has E (d.blocked i (p.change g) l) v := by
  refine blockedOf s (k.change b.result) l₀ v₀ ?_
  intro Y L m x r x₀
  let j := s.pull r
  let z := k.pull r
  let t := l₀.pull r
  let w := v₀.pull r
  exact (b.read r w (j.item t x₀)).mpr
    ⟨blockedItem j z t w (h.pull r) x₀,blockedItem j (z.change (b.given.pull r)) t w (a.pull r) x₀⟩

theorem Insertion.rebound (l₀ : TermAt E l (d.lists i))
    (u : Covers E i d (p.change g) l d.room.stop) :
    Grant E i d p (Place.no d.room (d.blocked i (p.change f) l)) := by
  refine ⟨l,l₀,coverBy s k l₀ ?_⟩
  intro Y L m y t y₀ δ a h
  let j := s.pull t
  let z := k.pull t
  let b₀ := blockedAt s (k.change b.given) l₀
  refine j.site.dismiss (b₀.typed.pull t) y₀ ?_
  intro Z K n v r v₀ e p₀
  let q := t.comp r
  let o := s.pull q
  let m₀ := k.pull q
  let u₀ := l₀.pull q
  let z₀ := o.site.chain (.refl _) m₀.here (y₀.pull r) v₀ (δ.pull r) e
  exact coverAt o (m₀.change (b.result.pull q)) u₀ (Future.pull u q) v₀ z₀
    ((j.rows.part z.test).move r (y₀.pull r) v₀ e (a.pull r))
    (Insertion.together o m₀ (b.pull q) u₀ v₀
      ((blockedAt j z (l₀.pull t)).move r (y₀.pull r) v₀ e (h.pull r)) p₀)

end

section
variable {c : Table X} [Deep i] (h : Built E i d c)
include h

def AtEvery (E : Base X) (i : Nat) (d : Data X) (c : Table X) (v f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L ((c.room i d).to m) w → Way L ((c.room i d).to m) (v ∘ m) w →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y} {x : Obj Z}, Arrow K L n →
      TermAt K x (d.W ∘ m ∘ n) →
      Grant K i (d.to (m ∘ n)) ((d.to (m ∘ n)).opened i (w ∘ n))
        ((d.to (m ∘ n)).refusal (f ∘ m ∘ n) x)) →
    Halt L ((c.room i d).to m) w

theorem Built.findList (v₀ : Here E (c.room i d) v)
    (b : Insertion E d (d.opened i v) f g) (a : AtEvery E i d c v f) :
    ∃ l, TermAt E l (d.lists i) ∧
      Grant E i d (d.opened i v) (Place.no d.room (d.blocked i ((d.opened i v).change f) l)) := by
  let s := h.source
  let k := h.tested v₀
  let z := k.change b.result
  let r := Valid.round s z
  let u := Valid.pack s z
  let w := s.named u
  let j := (Insertion.advance s k b).chain r.1 s k z w
  have t := a (.refl E) u ((h.progress v₀ u).mpr j) (by
    intro Y L m x y x₀
    exact Grant.move (s.pull y) (z.pull y) (w.pull y) (r.1.pull y)
      (Insertion.denies (s.pull y) (k.pull y) (b.pull y) x₀))
  obtain ⟨l,l₀,e⟩ := Grant.move s w z r.2 ((h.halt u).mp t)
  exact ⟨l,l₀,Insertion.rebound s k b l₀ e⟩

end

section
def BoundedBy (E : Base X) (i : Nat) (d : Data X) (c : Table X) (v f l : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L ((c.room i d).to m) w → Way L ((c.room i d).to m) (v ∘ m) w →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y} {x : Obj Z}, Arrow K L n →
      TermAt K x (d.slots i l ∘ m ∘ n) →
      Grant K i (d.to (m ∘ n)) ((d.to (m ∘ n)).opened i (w ∘ n))
        ((d.to (m ∘ n)).refusal (f ∘ m ∘ n)
          ((d.to (m ∘ n)).atSlot i (l ∘ m ∘ n) x))) →
    Halt L ((c.room i d).to m) w

variable {c : Table X} [Deep i] (h : Built E i d c)
include h

theorem Built.limit (v₀ : Here E (c.room i d) v)
    (b : Insertion E d (d.opened i v) f g) (a : AtEvery E i d c v f) :
    ∃ l, TermAt E l (d.lists i) ∧ BoundedBy E i d c v f l := by
  obtain ⟨l,l₀,e⟩ := h.findList v₀ b a
  refine ⟨l,l₀,?_⟩
  intro Y L m w r w₀ δ u
  let z := h.pull r
  let s := z.source
  let k := z.tested w₀
  let j := h.tested v₀
  let p := j.change b.given
  let q := p.pull r
  let t := l₀.pull r
  have a₀ := (questionRows s q t).stops s.site
  rw [Nat.max_self] at a₀
  let g := Width.Shows.atIndex s.widths (ObjectTrees.Free.Menu.codeAt s.widths s.options t)
  have y := Grant.collect s k a₀ g u
  exact (z.halt w₀).mpr
    (Grant.deny h.source j (blockedAt h.source p l₀) e r k
      ((z.progress (v₀.pull r) w₀).mp δ) y)

end

section
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable [WithTrees] [Deep i]
  (b : Press.Program E i M V A T R o) (v₀ : View E i i M N π)
include b v₀

theorem insert (s : SiteData E i (arena i M N π V A W T R))
    (k : Valid E (arena i M N π V A W T R) p)
    (u : TermAt E f (line W T)) :
    ∃ g, Insertion E (arena i M N π V A W T R) p f g := by
  let h : Form E W i := s.options
  let l := b h.drop (v₀.pull h.drop)
  let x := use (h.wk h.drop) l.small (k.ask.pull h.drop) h.var
  let y := use (h.wk h.drop) l.small (u.pull h.drop) h.var
  let q := l.either x y
  let d := l.toSyntax.plusAt x y
  refine ⟨_,u,funLam h s.rows.size d,?_⟩
  intro Y L m w v r a w₀
  let z := h.wk r
  let t := along r h w₀
  let j := s.pull r
  let g := Script.beta z (j.rows.size.wk z.drop) (d.pull (r.pair h)) w₀
  refine (j.site.exchange (j.rows.part g.first).typed (q.row.pull t).typed a ?_).trans ?_
  · intro Z K n v e v₁
    let u := (j.pull e).truthEq v₁ (g.pull e)
    exact Iff.trans ⟨fun h => h.byEq u,fun h => h.byEq u.rev⟩ (q.reads (t.comp e) v₁)
  · exact Guard.notOptions j.site ((l.evaluated x).row.pull t) ((l.evaluated y).row.pull t) a

end

section
variable {G : Grid X} {c : Table X}

section
def Negatives (E : Base X) (i : Nat) (d : Data X) (c : Table X) (f : Obj X) (G : Grid X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (d.W ∘ m) →
    Agrees L i (d.to m) (c.to m) ((d.to m).refusal (f ∘ m) x)
      (Place.no ((c.room i d).to m) (Place.right (G ∘ m) x))

def Possible (E : Base X) (M : Room X) (v W : Obj X) (G : Grid X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (M.to m) w → Way L (M.to m) (v ∘ m) w →
    (∀ {Z : Type} {K : Base Z} {n : Z → Y} {x : Obj Z}, Arrow K L n →
      TermAt K x (W ∘ m ∘ n) →
      Has K (Place.no (M.to (m ∘ n)) (Place.right (G ∘ m ∘ n) x)) (w ∘ n)) →
    Halt L (M.to m) w

def Data.part (d : Data X) (i : Nat) (l : Obj X) (G : Grid X) : Grid X :=
  fun r x => G r (d.atSlot i l (hold x) r)

theorem Negatives.ask (t : Negatives E i d c f G)
    (a : Possible E (c.room i d) v d.W G) :
    AtEvery E i d c v f := by
  intro Y L m w r w₀ δ g
  refine a r w₀ δ ?_
  intro Z K n x b x₀
  exact (t (r.comp b) x₀ (.refl K) (w₀.pull b)).mpr (g b x₀)

end

section
theorem Negatives.bounded [Deep i] (t : Negatives E i d c f G)
    (h : Built E i d c) (v₀ : Here E (c.room i d) v)
    (b : Insertion E d (d.opened i v) f g) (a : Possible E (c.room i d) v d.W G) :
    ∃ l, TermAt E l (d.lists i) ∧
      Possible E (c.room i d) v (d.slots i l) (d.part i l G) := by
  obtain ⟨l,l₀,e⟩ := h.limit v₀ b (t.ask a)
  refine ⟨l,l₀,?_⟩
  intro Y L m w r w₀ δ q
  refine e r w₀ δ ?_
  intro Z K n x y x₀
  let z := r.comp y
  let u := (h.source.pull z).item (l₀.pull z) x₀
  exact (t z u (.refl K) (w₀.pull y)).mp (q y x₀)

end

end

section
open Canopy (Recipes WithTrees)
open Annotated.Layered.Tableau
variable [Recipes] {V A W T R B S F : Obj X} {M N : Room X} {π : Place.Row X}
  {j : Cases X} {o : Press.Ops X} {c : Table X}
variable {U₀ : Obj X} {δ : Press.Settings X}
variable [WithTrees] [Deep i] [WithW] [Annotated.Layered.Zero.Up i] [BottomRoom]
variable (e : Company E i M N π W U₀ V A J B δ c)
include e

section
theorem Company.negatives (f₀ : TermAt E f (line W (Press.small i V A J))) :
    Negatives E i (court i M N π W V A J B) c f
      (hi (companyTrack i M N π W V A J B c) W (Press.small i V A J) f) := by
  intro Y L m x r x₀
  change Agrees L i _ _ _
    (Place.no ((c.room i (court i M N π W V A J B)).to m)
      (Place.right (companyTrack i M N π W V A J B c ∘ m)
        (Script.call (W ∘ m) (Press.small i V A J ∘ m) (f ∘ m) x)))
  rw [courtMove,companyMove]
  let z := e.pull r
  let h := z.library
  let d := z.built
  let a := use d.source.options d.source.rows.size (f₀.pull r) x₀
  let p := h.active z.view
  let q := h.active z.composite
  have g : Agrees L i _ _ _ _ := Agrees.not d (p.eval a) (q.eval a) (z.agrees a)
    (testable h.program z.view _ a (p.logic.evaluated a))
  rw [← courtMove,← companyMove]
  rw [← courtMove] at g
  exact @g

end

section
theorem Company.answers (f₀ : TermAt E f (line W (Press.small i V A J))) :
    let d := court i M N π W V A J B
    let G := hi (companyTrack i M N π W V A J B c) W (Press.small i V A J) f
    Here E (c.room i d) v → Possible E (c.room i d) v W G →
    ∃ l, TermAt E l (d.lists i) ∧
      Possible E (c.room i d) v (d.slots i l) (d.part i l G) := by
  intro d G v₀ u
  obtain ⟨_,s⟩ := insert e.library.program e.view e.built.source (e.built.tested v₀) f₀
  exact Negatives.bounded (e.negatives f₀) e.built v₀ s u

end

end

section
variable {D : Room X} {G H : Grid X} {W I : Obj X} {c : Table X}

section
theorem Possible.pull (h : Possible E D v W G) (r : Arrow L E m) :
    Possible L (D.to m) (v ∘ m) (W ∘ m) (G ∘ m) := by
  intro Z K n y u
  exact h (r.comp u)

variable [Deep i] (s : SiteData E i d) (h : Site E i D) (t₀ : Batch E D i i d.W G)
include s h t₀

theorem Possible.weaken (b : TermAt E l (d.lists i)) (e : TermAt E f (d.lists i))
    (j : ObjectTrees.Free.Menu.Includes E i d.V d.A d.W l f)
    (u : Possible E D v (d.slots i l) (d.part i l G)) :
    Possible E D v (d.slots i f) (d.part i f G) := by
  intro Y L m y r y₀ δ z
  refine u r y₀ δ ?_
  intro Z K n x a x₀
  let q := r.comp a
  let w := s.pull q
  let g := w.options
  let p := q.comp g.drop
  let k := (h.pull p).fitsNo (t₀.item p g.var).typed
  let v := k.use (y₀.pull (a.comp g.drop))
  refine ObjectTrees.Free.Menu.Includes.consume w.widths w.options (b.pull q) (e.pull q)
    (j.pull q) (Say.embody (v.level (Nat.max_self i))) ?_ x₀
  intro t₁ h₁
  exact z a h₁

end

section
theorem Possible.group [Deep i] {C : Grid (X × Word)} (s : SiteData E i d)
    (h : Site E i D) (j : Form E I i) (z : Width.Shows E i d.V d.A I)
    (k : Batch j.bind (D.to Prod.fst) i i (next d.W) C)
    {b : Family X} (b₀ : TermAt j.bind b (next (d.lists i)))
    (u : Possible j.bind (D.to Prod.fst) (next v)
      ((d.to Prod.fst).slots i b) ((d.to Prod.fst).part i b C)) :
    ∃ l, TermAt E l (d.lists i) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (I ∘ m) → Possible L (D.to m) (v ∘ m)
        (d.slots i l ∘ m) ((d.to m).part i (l ∘ m) (C ∘ fun y => (m y,x y))) := by
  obtain ⟨r,r₀,f⟩ := ObjectTrees.Free.Menu.merge s.widths s.options s.closed j z b₀
  refine ⟨r,r₀,?_⟩
  intro Y L m x t x₀
  let a := along t j x₀
  have b : Possible L _ _ _ _ := Possible.weaken (s.pull t) (h.pull t) (k.pull a) (b₀.pull a) (r₀.pull t)
    (f.pull a) (Possible.pull u a)
  exact @b

end

end

end Annotated.Layered.Mahlo.VTree.Inner

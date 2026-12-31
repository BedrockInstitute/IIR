module

public import IIR.Ordinary.Preservation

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
def Data.anchor (d : Data X) (i : Nat) : Place.Row X :=
  fun r t => (d.opened i (hold t)).base r

variable {c : Table X} [Deep i] (h : Built E i d c)
include h

theorem Built.tested (x₀ : Here E (c.room i d) x) :
    Valid E d (d.opened i x) := h.source.named x₀

omit [Deep i] in
theorem Built.progress (x₀ : Here E (c.room i d) x) (y₀ : Here E (c.room i d) y) :
    Way E (c.room i d) x y ↔ Advance E d (d.opened i x) (d.opened i y) :=
  h.way.read (.refl _) x₀ y₀

omit [Deep i] in
theorem Built.halt (x₀ : Here E (c.room i d) x) :
    Halt E (c.room i d) x ↔ Grant E i d (d.opened i x) d.room.stop :=
  h.last.read (.refl _) x₀

theorem Built.view : View E i i d.room (c.room i d) (d.anchor i) := by
  refine ⟨h.source.site,h.site,?_,?_,?_⟩
  · intro Y L m u r u₀
    exact ((h.pull r).tested u₀).here
  · intro Y L m u v r u₀ v₀ e
    exact (((h.pull r).progress u₀ v₀).mp e).way
  · intro Y L m u r u₀ b
    let t := h.pull r
    exact (t.halt u₀).mpr (Grant.ofHere t.source (t.tested u₀) t.source.site.stopped b)

end

section
structure Initial (E : Base X) (d : Data X) (t f : Obj X) : Prop where
  test : TermAt E t d.T
  ask : TermAt E f d.args
  on : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L (d.room.to m) v → Has L (d.truth t ∘ m) v
  off : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v x : Obj Y}, Arrow L E m →
    Here L (d.room.to m) v → TermAt L x (d.W ∘ m) →
    Has L ((d.to m).truth ((d.to m).query (f ∘ m) x)) v → Halt L (d.room.to m) v

theorem Initial.pull (j : Initial E d t f) (r : Arrow L E m) :
    Initial L (d.to m) (t ∘ m) (f ∘ m) :=
  ⟨j.test.pull r,j.ask.pull r,fun a => j.on (r.comp a),fun a => j.off (r.comp a)⟩

def start (x t f : Obj X) : Point X := ⟨x,t,f⟩

variable (j : Initial E d t f)
include j

theorem Initial.valid (u₀ : Here E d.room u) : Valid E d (start u t f) :=
  ⟨u₀,j.test,j.ask⟩

omit j in
theorem startStep (e : Way E d.room u v) : Advance E d (start u t f) (start v t f) := by
  refine ⟨e,fun _ _ _ y => y,?_⟩
  intro Y L m x r x₀ Z K n v h v₀ w y
  exact y

theorem Initial.back [Deep i] (s : SiteData E i d) (u₀ : Here E d.room u)
    (e : Grant E i d (start u t f) P) : Has E P u := by
  obtain ⟨l,b,h⟩ := e
  let a := j.valid u₀
  refine coverAt s a b h u₀ (s.site.stay (.refl _) u₀) (j.on (.refl _) u₀) ?_
  apply blockedOf s a b u₀
  intro Y L m x r x₀
  let v := (s.pull r).item (b.pull r) x₀
  let z := (s.pull r).askAt (a.pull r) v
  refine (s.site.pull r).dismiss z.typed (u₀.pull r) ?_
  intro Z K n w y w₀ _
  exact j.off (r.comp y) w₀ (v.pull y)

end

section
def Data.begin (d : Data X) (i : Nat) (t f : Obj X) : Place.Row X :=
  fun r x => d.join i (start (hold x) t f) r

variable [Deep i] (s : SiteData E i d)
include s

theorem Valid.round (k : Valid E d p) :
    Advance E d p (d.opened i (d.join i p)) ∧ Advance E d (d.opened i (d.join i p)) p :=
  ⟨SamePoint.advance s (Valid.recover s k).rev,SamePoint.advance s (Valid.recover s k)⟩

theorem Advance.pack (a : Valid E d p) (b : Valid E d q) (e : Advance E d p q) :
    Advance E d (d.opened i (d.join i p)) (d.opened i (d.join i q)) := by
  let u := s.named (Valid.pack s a)
  let v := s.named (Valid.pack s b)
  exact ((Valid.round s a).2.chain e s u a b).chain (Valid.round s b).1 s u b v

theorem Initial.parallel (j : Initial E d t f) :
    Parallel E d.room d.room (Place.raw (d.begin i t f) (d.anchor i)) (fun _ x => x) := by
  constructor
  · intro Y L m u r u₀
    exact (Valid.round (s.pull r) ((j.pull r).valid u₀)).2.way
  · intro Y L m u r u₀
    exact (Valid.round (s.pull r) ((j.pull r).valid u₀)).1.way

omit s in
theorem Built.starting {c : Table X} (h : Built E i d c) (j : Initial E d t f) :
    View E i i (c.room i d) d.room (d.begin i t f) := by
  refine ⟨h.site,h.source.site,?_,?_,?_⟩
  · intro Y L m u r u₀
    exact Valid.pack (h.source.pull r) ((j.pull r).valid u₀)
  · intro Y L m u v r u₀ v₀ e
    let s := h.source.pull r
    let a := (j.pull r).valid u₀
    let b := (j.pull r).valid v₀
    exact ((h.pull r).progress (Valid.pack s a) (Valid.pack s b)).mpr
      (Advance.pack s a b (startStep e))
  · intro Y L m u r u₀ b
    let s := h.source.pull r
    let a := (j.pull r).valid u₀
    let g := Valid.pack s a
    exact (j.pull r).back s u₀
      (Grant.move s (s.named g) a (Valid.round s a).2 (((h.pull r).halt g).mp b))

end

section
def Denial (E : Base X) (i : Nat) (d : Data X) (p : Point X) (P : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : Point Y}, Arrow L E m →
    Valid L (d.to m) q → Advance L (d.to m) (p.to m) q →
    Grant L i (d.to m) q (P ∘ m) → Grant L i (d.to m) q (d.room.stop ∘ m)

def Supports (E : Base X) (d : Data X) (p : Point X) (P : Place.Row X) :=
  ∃ t, TermAt E t d.T ∧
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m → Here L (d.room.to m) v →
      (Has L (d.truth t ∘ m) v ↔ Has L (d.truth p.test ∘ m) v ∧ Has L (P ∘ m) v)

variable [Deep i] (s : SiteData E i d) (k : Valid E d p)
include s k

theorem Grant.exclude (b : Fixed E d.room i P)
    (u : Grant E i d p (Place.no d.room P)) (v : Grant E i d p P) :
    Grant E i d p d.room.stop := by
  obtain ⟨l,l₀,e,h⟩ := commonList s k u v
  refine ⟨l,l₀,?_⟩
  intro Y L m w r w₀ j a
  exact (s.site.pull r).against (b.typed.pull r) w₀ (e r w₀ j a) (h r w₀ j a)

theorem Grant.deny (b : Fixed E d.room i P) (u : Grant E i d p (Place.no d.room P)) :
    Denial E i d p P := by
  intro Y L m q r a e t
  exact Grant.exclude (s.pull r) a (b.pull r)
    (Grant.move (s.pull r) (k.pull r) a e (u.pull r)) t

theorem Grant.negative (b : Fixed E d.room i P)
    (a : Supports E d p P) (u : Denial E i d p P) :
    Grant E i d p (Place.no d.room P) := by
  obtain ⟨t,t₀,h⟩ := a
  let q : Point X := ⟨p.base,t,p.ask⟩
  have q₀ : Valid E d q := ⟨k.here,t₀,k.ask⟩
  have e : Advance E d p q := by
    refine ⟨s.site.stay (.refl _) k.here,fun r v₀ _ g => ((h r v₀).mp g).1,?_⟩
    intro Y L m x r x₀ Z K n v f v₀ j y
    exact y
  have c : Grant E i d q P := Grant.ofTest s q₀ (fun r v₀ _ g => ((h r v₀).mp g).2)
  obtain ⟨l,l₀,g⟩ := u (.refl _) q₀ e c
  refine ⟨l,l₀,coverBy s k l₀ ?_⟩
  intro Y L m v r v₀ j y z
  refine (s.site.pull r).dismiss (b.typed.pull r) v₀ ?_
  intro Z K n w f w₀ δ o
  let ψ := r.comp f
  refine coverAt (s.pull ψ) (q₀.pull ψ) (l₀.pull ψ) (Future.pull g ψ) w₀
    (s.site.chain ψ (k.here.pull ψ) (v₀.pull f) w₀ (j.pull f) δ)
    ((h ψ w₀).mpr ⟨(s.rows.part k.test).move ψ (v₀.pull f) w₀ δ (y.pull f),o⟩) ?_
  exact (blockedAt s k l₀).move ψ (v₀.pull f) w₀ δ (z.pull f)

end

section
variable {c : Table X}

def Agrees (E : Base X) (i : Nat) (d : Data X) (c : Table X) (P Q : Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y}, Arrow L E m →
    Here L ((c.room i d).to m) v →
    (Has L (Q ∘ m) v ↔ Grant L i (d.to m) ((d.to m).opened i v) (P ∘ m))

theorem Agrees.pull (u : Agrees E i d c P Q) (r : Arrow L E m) :
    Agrees L i (d.to m) (c.to m) (P ∘ m) (Q ∘ m) :=
  fun f => u (r.comp f)

theorem Agrees.here (u : Agrees E i d c P Q) (v₀ : Here E (c.room i d) v) :
    Has E Q v ↔ Grant E i d (d.opened i v) P := u (.refl E) v₀

variable [Deep i] (h : Built E i d c)
include h

theorem sayAgrees (a : Place.Fits E d.room i P) (b : Place.Fits E (c.room i d) i Q) :
    Say E i (fun L m => Agrees L i (d.to m) (c.to m) (P ∘ m) (Q ∘ m)) := by
  let s := h.site.points
  let e := s.drop
  let f := Say.embody (b e s.var)
  let g := sayGrant (h.source.pull e) ((h.pull e).tested s.var) (a.pull e)
  refine (Say.each s ((f.arrow g).pair (g.arrow f)) (Nat.le_refl _)).congr ?_
  intro Y L m r
  constructor
  · intro u Z K n v j v₀
    exact ⟨(u j v₀).1 (.refl K),(u j v₀).2 (.refl K)⟩
  · intro u Z K n v j v₀
    constructor
    · intro U B l f₀
      exact (u (j.comp f₀) (v₀.pull f₀)).mp
    · intro U B l f₀
      exact (u (j.comp f₀) (v₀.pull f₀)).mpr

theorem Built.readDenial (b : Fixed E (c.room i d) i Q) (u : Agrees E i d c P Q)
    (v₀ : Here E (c.room i d) v) (e : Has E (Place.no (c.room i d) Q) v) :
    Denial E i d (d.opened i v) P := by
  intro Y L m q r q₀ j t
  let k := h.pull r
  let s := k.source
  let a := Valid.pack s q₀
  let g := k.tested a
  let x := k.tested (v₀.pull r)
  let l := (k.progress (v₀.pull r) a).mpr (j.chain (Valid.round s q₀).1 s x q₀ g)
  let w := (u r a).mpr (Grant.move s q₀ g (Valid.round s q₀).1 t)
  exact Grant.move s g q₀ (Valid.round s q₀).2
    ((k.halt a).mp (k.site.refute (b.typed.pull r) (v₀.pull r) (e.pull r) a l w))

end

section
variable {c : Table X} {P₁ Q₁ : Place.Row X}

def Testable (E : Base X) (d : Data X) (P : Place.Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {p : Point Y}, Arrow L E m →
    Valid L (d.to m) p → Supports L (d.to m) p (P ∘ m)

variable [Deep i] (h : Built E i d c)
include h

theorem Agrees.not (a : Fixed E d.room i P) (b : Fixed E (c.room i d) i Q)
    (u : Agrees E i d c P Q) (t : Testable E d P) :
    Agrees E i d c (Place.no d.room P) (Place.no (c.room i d) Q) := by
  intro Y L m v r v₀
  let j := h.pull r
  let s := j.source
  let k := j.tested v₀
  constructor
  · intro g
    exact Grant.negative s k (a.pull r) (t r k)
      (j.readDenial (b.pull r) (Agrees.pull u r) v₀ g)
  · intro g
    apply j.site.dismiss (b.typed.pull r) v₀
    intro Z K n w f w₀ δ y
    let l := j.pull f
    exact (l.halt w₀).mpr
      (Grant.deny s k (a.pull r) g f (l.tested w₀)
        ((l.progress (v₀.pull f) w₀).mp δ) ((u (r.comp f) w₀).mp y))

theorem Agrees.and (a : Fixed E d.room i P) (b : Fixed E (c.room i d) i Q)
    (a₁ : Fixed E d.room i P₁) (b₁ : Fixed E (c.room i d) i Q₁)
    (u : Agrees E i d c P Q) (l : Agrees E i d c P₁ Q₁) :
    Agrees E i d c (Place.both i P P₁) (Place.both i Q Q₁) := by
  intro Y L m v r v₀
  let j := h.pull r
  let k := j.tested v₀
  refine (paired (b.pull r) (b₁.pull r) v₀).trans
    ((and_congr (u r v₀) (l r v₀)).trans ?_)
  constructor
  · exact fun w => Grant.joined j.source k (a.pull r) (a₁.pull r) w.1 w.2
  · rintro ⟨t,t₀,g⟩
    constructor
    · refine ⟨_,t₀,?_⟩
      intro Z K n w f w₀ e x
      let z := r.comp f
      exact ((paired (a.pull z) (a₁.pull z) w₀).mp (g f w₀ e x)).1
    · refine ⟨_,t₀,?_⟩
      intro Z K n w f w₀ e x
      let z := r.comp f
      exact ((paired (a.pull z) (a₁.pull z) w₀).mp (g f w₀ e x)).2

end

section
variable {c : Table X} {G H : Grid X}

theorem Agrees.every [Deep i] (h : Built E i d c) (a : Batch E d.room i i J G)
    (b : Batch E (c.room i d) i i J H) (z : Width.Shows E i d.V d.A J)
    (u : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
      TermAt L x (J ∘ m) → Agrees L i (d.to m) (c.to m)
        (Place.right (G ∘ m) x) (Place.right (H ∘ m) x)) :
    Agrees E i d c (gather J G) (gather J H) := by
  intro Y L m v r v₀
  let j := h.pull r
  let k := j.tested v₀
  constructor
  · intro y
    refine Grant.collect j.source k (a.pull r) (z.pull r) ?_
    intro Z K n x f x₀
    let l := r.comp f
    exact (Agrees.here (u l x₀) (v₀.pull f)).mp ((b.pull l).apply (v₀.pull f) (y.pull f) x₀)
  · rintro ⟨l,l₀,f⟩
    apply (b.pull r).bring v₀
    intro Z K n x t x₀
    let δ := r.comp t
    refine (Agrees.here (u δ x₀) (v₀.pull t)).mpr ⟨_,l₀.pull t,?_⟩
    intro U B o w e w₀ g y
    exact (a.pull (δ.comp e)).apply w₀ (f (t.comp e) w₀ g y) (x₀.pull e)

end

section
def Point.atBase (p : Point X) (x : Obj X) : Point X := ⟨x,p.test,p.ask⟩

theorem Valid.withBase (k : Valid E d p) (v₀ : Here E d.room v) :
    Valid E d (p.atBase v) := ⟨v₀,k.test,k.ask⟩

theorem nextBase (e : Way E d.room p.base v) : Advance E d p (p.atBase v) :=
  startStep e

structure Registered (E : Base X) (i : Nat) (d : Data X) (P : Place.Row X) : Prop where
  points : Width.Shows E i d.V d.A d.room.pt
  steps : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u v : Obj Y},
    Arrow L E m → Here L (d.room.to m) u → Here L (d.room.to m) v →
      Width.Shows L i (d.V ∘ m) (d.A ∘ m) (cell (d.room.rel ∘ m) u v)
  hits : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y},
    Arrow L E m → Here L (d.room.to m) u →
      Width.Shows L i (d.V ∘ m) (d.A ∘ m) (atW (P ∘ m) u)

theorem Registered.pull (a : Registered E i d P) (r : Arrow L E m) :
    Registered L i (d.to m) (P ∘ m) :=
  ⟨a.points.pull r,fun g => a.steps (r.comp g),fun g => a.hits (r.comp g)⟩

def Missed (E : Base X) (i : Nat) (d : Data X) (p : Point X) (P : Place.Row X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
    Arrow L E m → Here L (d.room.to m) v → Way L (d.room.to m) (p.base ∘ m) v →
    Has L (P ∘ m) v → Grant L i (d.to m) ((p.to m).atBase v) (d.room.stop ∘ m)

theorem oneHit [Deep i] (s : SiteData E i d) (k : Valid E d p)
    (u : Registered E i d P) (b : Place.Fits E d.room i P) (e : Missed E i d p P) :
    ∃ l, TermAt E l (d.lists i) ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
        Arrow L E m → Here L (d.room.to m) v → Way L (d.room.to m) (p.base ∘ m) v →
        Has L (P ∘ m) v → Has L (d.truth p.test ∘ m) v → Has L (d.blocked i p l ∘ m) v →
        Halt L (d.room.to m) v := by
  let g := s.site.points
  let h := s.site.passage g.drop (k.here.pull g.drop) g.var
  let n := g.drop.comp h.drop
  let z := b n (g.var.pull h.drop)
  let r := n.comp z.drop
  let v := g.var.pull (h.drop.comp z.drop)
  obtain ⟨l,l₀,a⟩ := e r v ⟨_,h.var.pull z.drop⟩ ⟨_,z.var⟩
  obtain ⟨x,x₀,b₁⟩ := ObjectTrees.Free.Menu.merge (s.widths.pull n) (s.options.wk n)
    (s.closed.pull n) z (u.hits n (g.var.pull h.drop)) l₀
  obtain ⟨y,y₀,b₂⟩ := ObjectTrees.Free.Menu.merge (s.widths.pull g.drop) (s.options.wk g.drop)
    (s.closed.pull g.drop) h (u.steps g.drop (k.here.pull g.drop) g.var) x₀
  obtain ⟨w,w₀,b₃⟩ := ObjectTrees.Free.Menu.merge s.widths s.options s.closed g u.points y₀
  refine ⟨w,w₀,?_⟩
  intro Y L m j δ j₀ e₀ t₀ t u₀
  obtain ⟨b,h₀⟩ := e₀
  obtain ⟨c,c₀⟩ := t₀
  let i₁ := along δ g j₀
  let i₂ := along i₁ h h₀
  let i₃ := along i₂ z c₀
  let s₀ := s.pull δ
  let k₀ := k.pull δ
  have g₁ := thinRejection s₀ k₀ (y₀.pull i₁) (w₀.pull δ) (b₃.pull i₁) j₀ u₀
  have g₂ := thinRejection s₀ k₀ (x₀.pull i₂) (y₀.pull i₁) (b₂.pull i₂) j₀ g₁
  have g₃ := thinRejection s₀ k₀ (l₀.pull i₃) (x₀.pull i₂) (b₁.pull i₃) j₀ g₂
  exact coverAt s₀ (k₀.withBase j₀) (l₀.pull i₃) (Future.pull a i₃) j₀
    (s.site.stay δ j₀) t g₃

end

section
variable [Deep i] (s : SiteData E i d) (k : Valid E d p)

include s k in
theorem Missed.expel (u : Registered E i d P)
    (b : Place.Fits E d.room i P) (e : Missed E i d p P) :
    Grant E i d p (Place.no d.room P) := by
  obtain ⟨l,l₀,t⟩ := oneHit s k u b e
  refine ⟨l,l₀,coverBy s k l₀ ?_⟩
  intro Y L m v r v₀ δ a g
  refine (s.site.pull r).dismiss (b.pull r) v₀ ?_
  intro Z K n w f w₀ h y
  let j := r.comp f
  exact t j w₀ (s.site.chain j (k.here.pull j) (v₀.pull f) w₀ (δ.pull f) h) y
    ((s.rows.part k.test).move j (v₀.pull f) w₀ h (a.pull f))
    ((blockedAt s k l₀).move j (v₀.pull f) w₀ h (g.pull f))

variable {c : Table X} (h : Built E i d c)
include h

theorem Built.miss (a : Place.Fits E d.room i P) (v₀ : Here E (c.room i d) v)
    (l : Has E (Place.no (c.room i d) (Place.raw (d.anchor i) P)) v) :
    Missed E i d (d.opened i v) P := by
  intro Y L m x r x₀ e t
  let j := h.pull r
  let s := j.source
  let k := j.tested (v₀.pull r)
  let q := k.withBase x₀
  let b := Valid.pack s q
  let g := s.named b
  let w := ((j.progress (v₀.pull r) b).mpr
    (Advance.chain (nextBase (p:=(d.to m).opened i (v ∘ m)) e) (Valid.round s q).1 s k q g))
  let typeEq := s.site.sameAt (a.pull r) x₀ g.here (Valid.recover s q).base.rev
  exact Grant.move s g q (Valid.round s q).2
    ((j.halt b).mp (j.site.refute ((h.view.form a).pull r)
      (v₀.pull r) (l.pull r) b w (t.byEq typeEq)))

theorem Built.refuted (a : Place.Fits E d.room i P) (u : Registered E i d P)
    (v₀ : Here E (c.room i d) v)
    (l : Has E (Place.no (c.room i d) (Place.raw (d.anchor i) P)) v) :
    Grant E i d (d.opened i v) (Place.no d.room P) :=
  Missed.expel h.source (h.tested v₀) u a (h.miss a v₀ l)

end

section
variable {c : Table X} [Deep i] (h : Built E i d c)
include h

theorem Built.leave (a : Fixed E d.room i P) (v₀ : Here E (c.room i d) v)
    (u : Registered E i d P) (t : Grant E i d (d.opened i v) P) :
    Has E (reading (c.room i d) (d.anchor i) P) v := by
  refine h.site.dismiss (h.site.fitsNo (h.view.form a.typed)) v₀ ?_
  intro Y L m w r w₀ e l
  let j := h.pull r
  let k := j.tested w₀
  have b := j.refuted (a.typed.pull r) (u.pull r) w₀ l
  refine (j.halt w₀).mpr (Grant.exclude j.source k (a.pull r) b ?_)
  exact Grant.move j.source (j.tested (v₀.pull r)) k
    ((j.progress (v₀.pull r) w₀).mp e) (t.pull r)

theorem Built.clash (a : Fixed E d.room i P) (v₀ : Here E (c.room i d) v)
    (t : Has E (reading (c.room i d) (d.anchor i) P) v)
    (z₀ : Grant E i d (d.opened i v) (Place.no d.room P)) :
    Halt E (c.room i d) v := by
  refine h.view.run a.typed v₀ t ?_
  intro Y L m w r w₀ e l
  let j := h.pull r
  let k := j.tested w₀
  have b := Grant.move j.source (j.tested (v₀.pull r)) k
    ((j.progress (v₀.pull r) w₀).mp e) (z₀.pull r)
  exact (j.halt w₀).mpr (Grant.exclude j.source k (a.pull r) b
    (Grant.ofHere j.source k (a.pull r) l))

theorem Built.arrive (a : Fixed E d.room i P) (v₀ : Here E (c.room i d) v)
    (f : Testable E d (Place.no d.room P))
    (t : Has E (reading (c.room i d) (d.anchor i) P) v) :
    Grant E i d (d.opened i v) P := by
  let s := h.source
  let k := h.tested v₀
  have j : Denial E i d (d.opened i v) (Place.no d.room P) := by
    intro Y L m q r q₀ e y
    let g := h.pull r
    let l := s.pull r
    let u := Valid.pack l q₀
    let b := g.tested u
    let w := (g.progress (v₀.pull r) u).mpr
      (e.chain (Valid.round l q₀).1 l (k.pull r) q₀ b)
    have e₀ := (h.view.result a.typed).move r (v₀.pull r) u w (t.pull r)
    have y' := Grant.move l q₀ b (Valid.round l q₀).1 y
    exact Grant.move l b q₀ (Valid.round l q₀).2
      ((g.halt u).mp (g.clash (a.pull r) u e₀ y'))
  obtain ⟨l,l₀,b⟩ := Grant.negative s k (a.flip s.site) (f (.refl _) k) j
  refine ⟨l,l₀,?_⟩
  intro Y L m w r w₀ e u
  exact a.back r w₀ (b r w₀ e u)

end

end Annotated.Layered.Mahlo.VTree.Inner

module

public import IIR.Ordinary.Domains

@[expose] public section

set_option autoImplicit false

set_option maxHeartbeats 520000
set_option maxRecDepth 3200
namespace Annotated.Layered.Mahlo.ObjectTrees.Free.Width
open Annotated.Write hiding U
open Annotated.Layered.Script
open Annotated.Layered.Tableau
open Canopy (Recipes WithTrees)
open Place (side sideAt chooseSide)
variable [Book] {X Y Z : Type} {E : Base X} {F : Base Y} {G : Base Z}
    {m : Y → X} {i j l : Nat} {V W L A B a b u v f g t x y z P Q : Obj X}

section
variable [Deep i] [WithW] [Recipes] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem decodeStep (x₀ : TermAt E x L) (r : Bool)
    (f₀ : TermAt E f (branch i (label i L) (arity i L A) (named i L x (side r)))) :
    Same E (value i L A (sup i (label i L) (arity i L A) (named i L x (side r)) f))
      (invoke i (see i L A x) (side r)
        (familyAt i L A (see i (label i L) (arity i L A) (named i L x (side r))) f)) i := by
  let a₀ := namedAt h x₀ (sideAt E r)
  let s := Annotated.Layered.Zero.iteratesBeta (plan h) (univ E i) (stepAt h) a₀ f₀
  let k := (plan h).field a₀
  let t := (over h k f₀).conv (funEq k (widthEq h a₀) (univ E i).same)
  let l := imageSame h.base h.fibers (letterAt h a₀) (Couple.first h.base (bit E) x₀ (sideAt E r))
  let b := Couple.last h.base (bit E) x₀ (sideAt E r)
  exact s.thenEq (invokeAlong l b t)

theorem atomEq (x₀ : TermAt E x L) : Same E (value i L A (atom i L A x)) (see i L A x) i := by
  let k := (plan h).field (namedAt h x₀ (falseBit E))
  let t := (over h k (barren h x₀)).conv (funEq k (diff h x₀ (falseBit E)) (univ E i).same)
  exact (decodeStep h x₀ false (barren h x₀)).thenEq (atFirst (h.field x₀) t)

theorem sumEq (x₀ : TermAt E x L) (g₀ : TermAt E g (line (see i L A x) (codes i L A))) :
    Same E (value i L A (sum i L A x g)) (total i L A (see i L A x) g) i := by
  let a := h.field x₀
  let u := univ E i
  let b := filled h x₀ g₀
  let k := (plan h).field (namedAt h x₀ (trueBit E))
  let t := (over h k b).conv (funEq k (diff h x₀ (trueBit E)) u.same)
  let d := (decodeStep h x₀ true b).thenEq (atSecond a t)
  let e := (switchAt h (sumArity h x₀) b).conv (funEq k (sumArity h x₀) u.same)
  let v := funSpace a u
  exact d.thenEq (sameBody v (u.wk v.drop) (sumWell (a.wk v.drop) v.var)
    e.first e.second e)

end

section
open Place (Question Say)
variable {C D R S T I J e r s : Obj X} {d p q : Family X}

section
/-- Surjectivity witnessed at every substitution, with object paths. -/
def Onto (E : Base X) (i : Nat) (A B f : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow F E m → TermAt F y (B ∘ m) →
    ∃ x, TermAt F x (A ∘ m) ∧ Coin F i (B ∘ m) (Script.call (A ∘ m) (B ∘ m) (f ∘ m) x) y

/-- A small display mapping onto the requested type. -/
def Covers (E : Base X) (i : Nat) (C D T : Obj X) : Prop :=
  ∃ e, TermAt E e C ∧ ∃ t, TermAt E t (line (see i C D e) T) ∧ Onto E i (see i C D e) T t

theorem Onto.pull (w : Onto E i A B f) (r : Arrow F E m) : Onto F i (A ∘ m) (B ∘ m) (f ∘ m) :=
  by intro Z G n y h; exact w (r.comp h)

theorem Covers.pull (w : Covers E i C D T) (r : Arrow F E m) : Covers F i (C ∘ m) (D ∘ m) (T ∘ m) := by
  obtain ⟨_,a₀,_,t₀,z⟩ := w
  exact ⟨_,a₀.pull r,_,t₀.pull r,z.pull r⟩

variable [Deep i]

theorem mapped (a₀ : Form E A i) (b₀ : Form E B i)
    (f₀ : TermAt E f (line A B)) (x₀ : TermAt E x A) (y₀ : TermAt E y A) (p₀ : Coin E i A x y) :
    Coin E i B (Script.call A B f x) (Script.call A B f y) := by
  let j := a₀.drop
  let z := use a₀ b₀ f₀ x₀
  exact p₀.lift a₀ x₀ y₀ (idForm (b₀.wk j) (z.pull j)
    (use (a₀.wk j) (b₀.wk j) (f₀.pull j) a₀.var)) (Coin.refl b₀ z)

theorem Onto.chain (a₀ : Form E A i) (b₀ : Form E B i) (c₀ : Form E T i)
    (g₀ : TermAt E g (line B T)) (f₀ : TermAt E f (line A B))
    (q₀ : Onto E i B T g) (p₀ : Onto E i A B f) :
    Onto E i A T (ObjectTrees.chain A B T g f) := by
  intro Y F m z h z₀
  obtain ⟨y,y₀,v⟩ := q₀ h z₀
  obtain ⟨x,x₀,u⟩ := p₀ h y₀
  let a₁ := a₀.wk h
  let b₁ := b₀.wk h
  let c₁ := c₀.wk h
  let k := g₀.pull h
  let l := f₀.pull h
  let e := chainBeta a₁ b₁ c₁ k l x₀
  let s := mapped b₁ c₁ k (use a₁ b₁ l x₀) y₀ u
  exact ⟨x,x₀,(Coin.ofEq c₁ e.first e).trans (s.trans v c₁ e.second (use b₁ c₁ k y₀) z₀)
    c₁ e.first e.second z₀⟩

theorem Covers.mappedTo (h : FamilyOf E i C D) (a₀ : Form E A i) (b₀ : Form E B i)
    (g₀ : TermAt E g (line A B)) (p : Onto E i A B g) (w : Covers E i C D A) :
    Covers E i C D B := by
  obtain ⟨e,e₀,_,f₀,u⟩ := w
  exact ⟨e,e₀,_,chainAt (h.field e₀) a₀ b₀ g₀ f₀,Onto.chain (h.field e₀) a₀ b₀ g₀ f₀ p u⟩

end

section
def Through (E : Base X) (i : Nat) (A B : Obj X) (d : Family X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow F E m → TermAt F y (B ∘ m) →
    ∃ x, TermAt F x (A ∘ m) ∧ Coin F i (B ∘ m) (fill (relabel d m) x) y

variable [Deep i]

theorem Through.onto (a₀ : Form E A i) (b₀ : Form E B i) (g : TermAt a₀.bind d (next B))
    (s : Through E i A B d) :
    Onto E i A B (funOf A B d) := by
  intro Y F m z h z₀
  obtain ⟨x,x₀,p⟩ := s h z₀
  let a₁ := a₀.wk h
  let b₁ := b₀.wk h
  let c := beta a₁ (b₁.wk a₁.drop) (g.pull (h.pair a₀)) x₀
  exact ⟨x,x₀,(Coin.ofEq b₁ c.first c).trans p b₁ c.first c.second z₀⟩

theorem Covers.openMap (h : FamilyOf E i C D) (a₀ : Form E A i) (b₀ : Form E B i)
    (g : TermAt a₀.bind d (next B)) (p₀ : Through E i A B d) (w : Covers E i C D A) :
    Covers E i C D B :=
  w.mappedTo h a₀ b₀ (funLam a₀ b₀ g) (p₀.onto a₀ b₀ g)

theorem Covers.ofDisplay (h : FamilyOf E i C D) (t : Form E T i)
    (a₀ : TermAt E a C) (e₀ : Same E (see i C D a) T i) : Covers E i C D T := by
  let s := h.field a₀
  let u := s.var.conv (e₀.pull s.drop)
  refine ⟨a,a₀,_,funLam s t u,Through.onto s t u ?_⟩
  intro Y F m y r y₀
  exact ⟨y,y₀.conv (e₀.pull r).rev,Coin.refl (t.wk r) y₀⟩

theorem Covers.ofEq (h : FamilyOf E i C D) (e₀ : Same E A B i) (w : Covers E i C D A) :
    Covers E i C D B := by
  have a₀ : Form E A i := e₀.first
  have b₀ : Form E B i := e₀.second
  refine w.openMap h a₀ b₀ (a₀.var.conv (e₀.pull a₀.drop)) ?_
  intro Y F m y r y₀
  exact ⟨y,y₀.conv (e₀.pull r).rev,Coin.refl (b₀.wk r) y₀⟩

theorem Covers.idle (h : FamilyOf E i C D) (e₀ : TermAt E e C) :
    Covers E i C D (see i C D e) :=
  ofDisplay h (h.field e₀) e₀ (h.field e₀).same

end

section
def fibreOf (i : Nat) (C D : Obj X) (d : Family X) :=
  see i (next C) (next D) d

def Closing (E : Base X) (i : Nat) (C D B : Obj X) (b₀ : Form E B i) : Prop :=
  ∀ {d : Family X}, TermAt b₀.bind d (next C) →
    ∃ r, TermAt E r C ∧ Pairing E i (see i C D r) B (fibreOf i C D d)

variable [Deep i]

theorem packedAt (a₀ : Form E B i) (v₀ : Form a₀.bind d i) :
    Form E (Place.Parcel.packed i B d) i := (Place.Parcel.pairing a₀ v₀).total

theorem totalEq (a₀ : Form E B i) (v₀ : Form a₀.bind d i) (v₁ : Form a₀.bind p i)
    (e : Same a₀.bind d p i) : Same E (Place.Parcel.packed i B d) (Place.Parcel.packed i B p) i := by
  let u := univ E i
  let k := funSpace a₀ u
  let t := lambdaAlong a₀.same (u.wk a₀.drop).same e
  exact sameBody k (u.wk k.drop) (sumWell (a₀.wk k.drop) k.var)
    (chooseType a₀ v₀) (chooseType a₀ v₁) t

theorem overOpen (h : FamilyOf E i C D) (b₀ : Form E B i)
    (f₀ : TermAt b₀.bind d (next C)) :
    Same E (sumOf i B (ObjectTrees.chain B C (hold (U i)) D (funOf B C d)))
      (Place.Parcel.packed i B (fibreOf i C D d)) i := by
  let u := univ E i
  let r := b₀.drop
  let k := funSpace b₀ u
  let v := h.pull r
  let q := beta (D := relabel d Prod.fst) (b₀.wk r) (v.base.wk (b₀.wk r).drop) (f₀.pull (r.pair b₀)) b₀.var
  let e := imageSame v.base v.fibers q.first q
  let a := lambdaAlong b₀.same (u.wk r).same e
  exact sameBody k (u.wk k.drop) (sumWell (b₀.wk k.drop) k.var) a.first a.second a

variable [WithW] [Recipes] [WithTrees] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem closed (x₀ : TermAt E x L) :
    Closing E i (codes i L A) (decodes i L A) (see i L A x) (h.field x₀) := by
  intro d f₀
  let k := h.field x₀
  let v := values h
  let t := funLam k v.base f₀
  let r := sumAt h x₀ t
  exact ⟨_,r,getAt h r,k,(v.pull k.drop).field f₀,(sumEq h x₀ t).thenEq (overOpen v k f₀)⟩

end

section
variable [Deep i]
variable {U₀ : Family (X × Word)}

def spreadMap (d : Family (X × Word)) (m : Y → X) : Family (Y × Word) :=
  relabel d (fun y => (m y.1,y.2))

theorem flatOnto (s : Pairing E i W A d) (k : Form E T i)
    (v : TermAt s.tail.bind U₀ (again T))
    (covers : ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃y : Obj Y⦄, Arrow F E m → TermAt F y (T ∘ m) →
      ∃ x, TermAt F x (A ∘ m) ∧ ∃ z, TermAt F z (fill (relabel d m) x) ∧
        Coin F i (T ∘ m) (insertTwo (spreadMap U₀ m) x z) y) :
    Onto E i W T (flatten i W T A d U₀) := by
  intro Y F m y r y₀
  obtain ⟨x,x₀,z,z₀,c⟩ := covers r y₀
  let j := s.pull r
  let k' := k.wk r
  have v' : TermAt j.tail.bind (spreadMap U₀ m) (again (T ∘ m)) :=
    v.pull ((r.pair s.first).pair s.tail)
  let e := j.flatBeta k' v' x₀ z₀
  exact ⟨_,j.join x₀ z₀,(Coin.ofEq k' e.first e).trans c k' e.first e.second y₀⟩

theorem fibreCoin (s : Pairing E i W A d) (z₀ : TermAt E z W)
    (b₀ : TermAt E b (fill d (ObjectTrees.fst i A d z)))
    (e : Coin E i (fill d (ObjectTrees.fst i A d z)) b (ObjectTrees.snd i A d z)) :
    Coin E i W (link i A d (ObjectTrees.fst i A d z) b) z := by
  let a := s.left z₀
  let t := s.right z₀
  let k := s.tail.wk (a.insert s.first)
  let u := (s.pull k.drop).join (a.pull k.drop) k.var
  let orig := s.join a b₀
  let p := e.lift k b₀ t (idForm (s.total.wk k.drop) (orig.pull k.drop) u)
    (Coin.refl s.total orig)
  let j := s.restore z₀
  exact Coin.trans p (Coin.ofEq s.total j.first j) s.total orig j.first z₀

end

section
def narrow (i : Nat) (A : Obj X) (d : Family X) (v : Y → X × Word) (y : Obj Y) :=
  link i (A ∘ Prod.fst ∘ v) (relabel d (Prod.fst ∘ v)) (Prod.snd ∘ v) y

def leftAction (i : Nat) (A : Obj X) (d p f : Family X) : Family (X × Word) :=
  narrow i A p Prod.fst (Script.call (next d) (next p) (next f) Prod.snd)

variable [Deep i]

theorem fibreMap (s : Pairing E i W A d) (k : Pairing E i T A p)
    (t₀ : TermAt k.first.bind q (line d p)) :
    TermAt s.tail.bind (leftAction i A d p q) (again T) := by
  let r := s.tail.drop
  exact (k.pull (s.first.drop.comp r)).join (s.first.var.pull r)
    (use (s.tail.wk r) (k.tail.wk r) (t₀.pull r) s.tail.var)

theorem fibreOnto (s : Pairing E i W A d) (k : Pairing E i T A p)
    (t₀ : TermAt k.first.bind q (line d p)) (o : Onto k.first.bind i d p q) :
    Onto E i W T (flatten i W T A d (leftAction i A d p q)) := by
  refine flatOnto s k.total (fibreMap s k t₀) ?_
  intro Y F m y r y₀
  let j := k.pull r
  let x := j.left y₀
  let h := along r k.first x
  obtain ⟨z,z₀,l⟩ := o h (j.right y₀)
  exact ⟨_,x,z,z₀,fibreCoin j y₀ (use (s.tail.wk h) (k.tail.wk h) (t₀.pull h) z₀) l⟩

theorem Covers.gather (b₀ : Form E A i)
    (s : Closing E i C D A b₀) (t : Form b₀.bind p i)
    (w : Covers b₀.bind i (next C) (next D) p) :
    Covers E i C D (Place.Parcel.packed i A p) := by
  obtain ⟨e,e₀,f,f₀,v⟩ := w
  obtain ⟨r,r₀,j⟩ := s e₀
  let k := Place.Parcel.pairing b₀ t
  exact ⟨r,r₀,_,j.flatAt k.total (fibreMap j k f₀),fibreOnto j k f₀ v⟩

end

section
def regroup (i : Nat) (A : Obj X) (d : Family X) (v : (X × Word) × Word) : X × Word :=
  (v.1.1, narrow i A d Prod.fst Prod.snd v)

def nest (i : Nat) (A : Obj X) (d p : Family X) :=
  Place.Parcel.packed i d (p ∘ regroup i A d)

def fused (i : Nat) (A W : Obj X) (d p : Family X) : Family (X × Word) :=
  let y := ObjectTrees.fst i (next d) (relabel (p ∘ regroup i A d) Prod.fst) Prod.snd
  let z := ObjectTrees.snd i (next d) (relabel (p ∘ regroup i A d) Prod.fst) Prod.snd
  let x := narrow i A d Prod.fst y
  link i (again W) (relabel p (Prod.fst ∘ Prod.fst)) x z

variable [Deep i]
variable (s₀ : Pairing E i W A d) (k : Pairing E i T W p)
include s₀

theorem bundle : Arrow s₀.tail.bind s₀.total.bind (regroup i A d) :=
  let r := s₀.first.drop.comp s₀.tail.drop
  along r s₀.total ((s₀.pull r).join (s₀.first.var.pull s₀.tail.drop) s₀.tail.var)

include k

theorem nestPairs :
    Pairing s₀.first.bind i (nest i A d p) d (p ∘ regroup i A d) :=
  Place.Parcel.pairing s₀.tail (k.tail.wk (bundle s₀))

theorem nestForm : Form s₀.first.bind (nest i A d p) i := (nestPairs s₀ k).total

theorem nested : Pairing E i (Place.Parcel.packed i A (nest i A d p)) A (nest i A d p) :=
  Place.Parcel.pairing s₀.first (nestForm s₀ k)

theorem fusedAt :
    TermAt (nestForm s₀ k).bind (fused i A W d p) (again T) := by
  let n := nestPairs s₀ k
  let r := s₀.first.drop.comp n.total.drop
  let j := n.pull n.total.drop
  let y := j.left n.total.var
  let v := (s₀.pull r).join (s₀.first.var.pull n.total.drop) y
  exact (k.pull r).join v (j.right n.total.var)

end

section
variable [Deep i]

theorem binds (k : Pairing E i T W p) (h : EqAt E a b W)
    (u₀ : TermAt E u (fill p a)) (v₀ : TermAt E v (fill p b))
    (d₀ : EqAt E u v (fill p b)) :
    EqAt E (link i W p a u) (link i W p b v) T := by
  let q₀ := (reflChange (GeneralIIR.Tight.Section.Arrow.refl E)).more k.first h.second h.first h.rev
  let q₁ := q₀.more k.tail v₀ u₀ d₀.rev
  let r := k.first.drop.comp k.tail.drop
  let u₁ := (k.pull r).join (k.first.var.pull k.tail.drop) k.tail.var
  exact (q₁.onValue (k.total.wk r) u₁).rev

variable (s₀ : Pairing E i W A d) (k : Pairing E i T W p)
include s₀ k

theorem fusedPoint (z₀ : TermAt E z T) :
    ∃ x, TermAt E x A ∧ ∃ y, TermAt E y (fill (nest i A d p) x) ∧
      Coin E i T (ObjectTrees.insertTwo (fused i A W d p) x y) z := by
  let w₀ := k.left z₀
  let x₀ := s₀.left w₀
  let y₀ := s₀.right w₀
  let uk := k.right z₀
  let j := s₀.restore w₀
  let l := (nestPairs s₀ k).pull (x₀.insert s₀.first)
  let sk := sameFill k.first k.tail j.first j.second j
  let tk := uk.conv sk.rev
  let p₀ := l.join y₀ tk
  let q₀ := (s₀.vary x₀ (l.left p₀) y₀ (l.beta₁ y₀ tk)).thenEq j
  let d₀ := (l.beta₂ y₀ tk).conv sk
  let e := (binds k q₀ (l.right p₀) uk d₀).thenEq (k.restore z₀)
  exact ⟨_,x₀,_,p₀,Coin.ofEq k.total e.first e⟩

theorem associate (h : FamilyOf E i C D)
    (v : Covers E i C D (Place.Parcel.packed i A (nest i A d p))) :
    Covers E i C D T := by
  let b := nested s₀ k
  let t := fusedAt s₀ k
  refine v.mappedTo h b.total k.total (b.flatAt k.total t) (flatOnto b k.total t ?_)
  intro Y F m y r y₀
  exact fusedPoint (s₀.pull r) (k.pull r) y₀

end

section
/-- Every open family of codes above W can be displayed jointly.
The output carries a map and a pointwise path over every substitution. -/
def Wide (E : Base X) (i : Nat) (C D W : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄, Arrow F E m →
    ∀ (w₀ : Form F (W ∘ m) i) ⦃d : Family Y⦄, TermAt w₀.bind d (next (C ∘ m)) →
      Covers F i (C ∘ m) (D ∘ m)
        (Place.Parcel.packed i (W ∘ m) (fibreOf i (C ∘ m) (D ∘ m) d))

def First (E : Base X) (i : Nat) (C D A : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄, Arrow F E m →
    ∀ (a₀ : Form F (A ∘ m) i), Closing F i (C ∘ m) (D ∘ m) (A ∘ m) a₀

theorem Wide.pull (s : Wide E i C D W) (r : Arrow F E m) :
    Wide F i (C ∘ m) (D ∘ m) (W ∘ m) := by
  intro Z G n t
  exact s (r.comp t)

variable [Deep i]

theorem First.wide (h : FamilyOf E i C D) (s : First E i C D A) : Wide E i C D A := by
  intro Y F m k a₀ d t
  obtain ⟨r,r₀,j⟩ := s k a₀ t
  exact Covers.ofDisplay (h.pull k) (packedAt a₀ j.tail) r₀ j.convert

theorem First.extend (h : FamilyOf E i C D) (s : First E i C D A) (a₀ : Pairing E i W A d)
    (w : Wide a₀.first.bind i (next C) (next D) d) : Wide E i C D W := by
  intro Y F m k b₀ t t₀
  let j := a₀.pull k
  let v := h.pull k
  let u := Place.Parcel.pairing b₀ ((v.pull b₀.drop).field t₀)
  let vv := t₀.pull (bundle j)
  have q := w (k.pair a₀.first) j.tail (d := t ∘ regroup i (A ∘ m) (relabel d m)) vv
  exact associate j u v (Covers.gather j.first (s k j.first) (nestForm j u) q)

variable [Recipes] [WithTrees] [WithW] [Annotated.Layered.Zero.Up i] (h : FamilyOf E i L A)
include h

theorem first (x₀ : TermAt E x L) :
    First E i (codes i L A) (decodes i L A) (see i L A x) := by
  intro Y F m r _
  exact closed (h.pull r) (x₀.pull r)

end

section
def Shows (E : Base X) (i : Nat) (V A Z : Obj X) :=
  ∃ v, TermAt E v V ∧ Same E (see i V A v) Z i

def Closed (E : Base X) (i : Nat) (V A : Obj X) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃F : Base Y⦄ ⦃m : Y → X⦄ ⦃D : Obj Y⦄, Arrow F E m →
    Form F D i → Shows F i (V ∘ m) (A ∘ m) D → Wide F i (V ∘ m) (A ∘ m) D

theorem Shows.pull (s : Shows E i V A D) (r : Arrow F E m) :
    Shows F i (V ∘ m) (A ∘ m) (D ∘ m) := by
  obtain ⟨_,h,k⟩ := s
  exact ⟨_,h.pull r,k.pull r⟩

theorem Shows.ofEq (a₀ : Same E B D i) (s : Shows E i V A B) :
    Shows E i V A D := by
  obtain ⟨_,h,k⟩ := s
  exact ⟨_,h,k.thenEq a₀⟩

theorem Closed.pull (s : Closed E i V A) (r : Arrow F E m) :
    Closed F i (V ∘ m) (A ∘ m) := by
  intro Z G n b k
  exact s (r.comp k)

theorem Closed.use (s : Closed E i V A) (d₀ : Form E D i) (v : Shows E i V A D)
    (w : TermAt d₀.bind p (next V)) :
    Covers E i V A (Place.Parcel.packed i D (fibreOf i V A p)) :=
  s (.refl E) d₀ v (.refl E) d₀ w

theorem Shows.atIndex [Deep i] (h : FamilyOf E i V A)
    (v₀ : TermAt E v V) : Shows E i V A (see i V A v) := ⟨v,v₀,(h.field v₀).same⟩

end

end

end Annotated.Layered.Mahlo.ObjectTrees.Free.Width

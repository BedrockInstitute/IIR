module

public import IIR.MahloStep.Invariance

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.StableTest.Rise
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (F Matrix ren cons ball bex)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
variable {x y z r : M.D w} {k n : Nat} {ρ : M.Env k w}

section
/-! Transfer each sentence from the old field into a single transitive domain at the
new position. For infinity, absoluteness removes the extra domain constraint
introduced by relativisation. This requires no self-membership of the domain. -/
open SetLogic (restrict embed infinite infAx)

def Listed (d : Diagram M) {w} (z : M.D w) (L : SetLogic.Fragment) :=
  ∀ a ∈ L, Local d z Fin.elim0 a.val

theorem Local.recover (a : Local d z Fin.elim0 infAx) (u : ClosedUnder d z) :
    d.Holds (cons z Fin.elim0) (bex 0 (infinite 0)) := by
  let j : Fin 0 → Fin 1 := Fin.succ
  let ρ := cons z (Fin.elim0 : Fin 0 → M.D w)
  let C : F 2 := restrict (Fin.succ 0) (ren (SetLogic.up j) (infinite 0))
  have h := (someIn d ρ 0 C).mp a
  apply (someIn _ _ _ _).mpr
  intro v f y
  refine h f ?_
  intro t g x l e
  apply y g x l
  have o : ClosedUnder d (M.send g (M.send f z)) := (u.next f).next g
  have r : Columns d (cons x (M.move g (M.move f ρ))) (Fin.succ 0) (SetLogic.up j) :=
    ⟨o,fun i => Fin.cases l (fun a => Fin.elim0 a) i⟩
  have m := (absolute (SetLogic.matrix_infinite 0) r).mp e
  have p : cons x (M.move g (M.move f ρ)) ∘ SetLogic.up j = cons x (M.move g (M.move f ρ)) ∘
      (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext i
    exact Fin.cases rfl (fun a => Fin.elim0 a) i
  rw [p] at m
  exact (show d.Holds _ (ren (fun _ : Fin 1 => (0 : Fin 2)) (infinite 0)) from by
    unfold Diagram.Holds
    rw [renamed]
    exact m)

theorem Listed.inside {L : SetLogic.Fragment} (l : Listed d z L)
    (a : Local d z Fin.elim0 infAx) (u : ClosedUnder d z) :
    d.Holds (cons z Fin.elim0) (SetLogic.inside 0 L) := by
  induction L with
  | nil =>
    exact ⟨(boundedSet d (cons z Fin.elim0) 0).mpr u,a.recover u⟩
  | cons c L g =>
    refine ⟨?_,g (fun x h => l x (.tail _ h))⟩
    have p : (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ := funext fun i => Fin.elim0 i
    unfold embed
    rw [p]
    exact l c (.head _)

end

section
/-! List the finite set of sentences passed to the old domain. Recover transitivity
from the origin of each member. Keep the order of the formation clauses, including the
different conventions in Tails.tower and Mixed.column. -/
open IIR.RecursiveMahlo (KPM insidePart fixedPart)

abbrev ListOf {T : SetLogic.AxSet} (L : Sheet T) := L.map Subtype.val

abbrev Here (d : Diagram M) {w} (z : M.D w) (A : F 1) :=
  d.Holds (cons z Fin.elim0) A

structure Names (L : List (F 0)) (A : F 1) : Prop where
  run : ∀ {M : Frame} {d : Diagram M} {w} {z : M.D w},
    ClosedUnder d z → Local d z Fin.elim0 SetLogic.infAx →
    (∀ B ∈ L, Local d z Fin.elim0 B) → Here d z A

theorem Local.clause {B : F 0} (a : Local d z Fin.elim0 B) :
    Here d z (SetLogic.restrict 0 (SetLogic.embed B)) := by
  have p : (Fin.elim0 : Fin 0 → Fin 1) = Fin.succ := funext fun i => Fin.elim0 i
  unfold Here SetLogic.embed
  rw [p]
  exact a

theorem Names.finite (L : SetLogic.Fragment) : Names (ListOf L) (SetLogic.inside 0 L) := by
  constructor
  intro M d w z h a t
  exact Listed.inside (L:=L) (fun x e => t x.val (List.mem_map_of_mem (f:=Subtype.val) e)) a h

theorem Names.ordinary : Names (ListOf SetLogic.Seven.table) StableTest.ordinary := Names.finite _

theorem Names.plus {A : F 1} {L : List (F 0)} (p : Names L A) (B : F 0) :
    Names (B :: L) (.and A (SetLogic.restrict 0 (SetLogic.embed B))) := by
  constructor
  intro M d w z h t r
  exact ⟨p.run h t (fun C a => r C (.tail _ a)),(r B (.head _)).clause⟩

theorem Names.table (L : Sheet KPM) :
    Names (ListOf L) (insidePart 0 L) := by
  induction L with
  | nil =>
    constructor
    intro M d w z h t _
    exact Listed.inside (L:=[]) (fun _ e => False.elim (List.not_mem_nil e)) t h
  | cons c L g =>
    constructor
    intro M d w z h t r
    exact ⟨(r c.val (.head _)).clause,g.run h t (fun C a => r C (.tail _ a))⟩

theorem Names.full : Names (ListOf fixedPart) (MahloDomains.Tails.tower 0 0) := Names.table fixedPart

def columnList (b : Nat) := UniverseLevels.mahloRequest b :: IIR.Thin.ax 1 :: ListOf SetLogic.Seven.table

theorem Names.column (b : Nat) : Names (columnList b) (UniverseLevels.column b 0) :=
  (Names.ordinary.plus (IIR.Thin.ax 1)).plus (UniverseLevels.mahloRequest b)

end

section
/-! The first step uses a finite list of sentences on the old field and a single
question with parameters. It requires no old name for the whole old domain. -/
variable {P Q : Class} {p q : Scene} {B : F k} {A : F 1} {L : List (F 0)}

def Current (p : Scene) (L : List (F 0)) :=
  ∀ C ∈ SetLogic.infAx :: L, Present p.graph p.pos C

structure Passage (p q : Scene) (L : List (F 0)) (B : F k) (e : p.env k) where
  z : q.D
  ext : Extends q.graph q.pos
  packed : Packed q.graph z
  image : q.env k
  old : ∀ j, packed.old q.space.stay (image j)
  table : ∀ C ∈ SetLogic.infAx :: L, Present p.graph p.pos C → Local q.graph z Fin.elim0 C
  ask : p.sees e B → Local q.graph z image B

variable {e : p.env k}

theorem Passage.members (u : Passage p q L B e) (j : Fin k) : q.graph.Has (u.image j) u.z := by
  have h := u.packed.lands _ _ (u.old j)
  rwa [q.space.here] at h

theorem Passage.retain (r : Passage p q L B e) (a : Names L A) (o : Current p L)
    (b : Matrix B) (t : p.sees e B) :
    q.read r.z A ∧ q.allIn r.image r.z ∧ q.sees r.image B := by
  have h := r.packed.under r.ext
  refine ⟨a.run h (r.table _ (.head _) (o _ (.head _)))
    (fun c g => r.table _ (.tail _ g) (o _ (.tail _ g))),?_,
    (readBack b h r.members).mp (r.ask t)⟩
  intro j
  exact (lookup _ 0 (Fin.succ 0)).mpr (r.members j)

def Lift (P Q : Class) (L : List (F 0)) :=
  ∀ p, P p → ∀ {k} (B : F k), Matrix B → ∀ e : p.env k,
    (∀ q, Q q → Passage p q L B e → q.last) → p.last

theorem Lift.roll (h : Lift P Q L) (c : ∀ p, P p → Current p L) (a : Names L A) :
    Roll P Q A := by
  intro p u _ B b e t r
  refine h p u B b e ?_
  intro q f x
  obtain ⟨m,g,l⟩ := x.retain a (c p u) b t
  exact r q f x.z m x.image g l

end

section
/-! For a given instance of set induction it suffices to apply the motive at one open
child. The member in the conclusion may come from any future position. -/
open SetLogic (imp)
variable {A : F (k+1)}

theorem Same.prepend {σ : M.Env k w} (h : Same d ρ σ) (a : Equal d x y) :
    Same d (cons x ρ) (cons y σ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact a
  | succ i => exact h i

def Seen (d : Diagram M) (A : F (k+1)) (ρ : M.Env k w) (x : M.D w) :=
  d.Holds (cons x ρ) A

theorem Seen.next (c : Seen d A ρ x) (e : M.Map w v) :
    Seen d A (M.move e ρ) (M.send e x) := by
  have t := stronger (d:=d) (A:=A) (ρ:=cons x ρ) e c
  rwa [insert] at t

def Slot.Children (s : Slot d x) (A : F (k+1)) (ρ : M.Env k w) :=
  ∀ ⦃v⦄ (f : M.Map s.fresh v), s.active f →
    Seen d A (M.move f (M.move s.line ρ)) (M.send f s.item)

theorem Slot.below (s : Slot d x) (c : SetLogic.Pure A) (u : Extends d w)
    (h : s.Children A ρ) (f : M.Map w v) (z : M.D v) (a : d.Has z (M.send f x)) :
    Seen d A (M.move f ρ) z := by
  apply (d.val A).stable (w:=v) (ρ:=cons z (M.move f ρ))
  intro t g fail
  have y := ship g a
  rw [← M.path] at y
  refine s.cover (M.comp f g) _ y ?_
  intro l r b e q z₀
  have m : Same d (M.move b (M.move s.line ρ)) (M.move r (M.move g (M.move f ρ))) := by
    intro i
    have row := e (ρ i)
    rw [M.path] at row
    change Equal d (M.send b (M.send s.line (ρ i))) (M.send r (M.send g (M.send f (ρ i))))
    rw [row]
    exact Equal.refl _ _
  apply fail r
  rw [insert,insert]
  exact ((m.prepend q).invariant (u.next (M.comp (M.comp f g) r)) c).mp (h b z₀)

abbrev before (A : F (k+1)) := ball 0 (ren (SetLogic.up Fin.succ) A)

theorem Slot.inductive (s : Slot d x) (c : SetLogic.Pure A) (u : Extends d w)
    (h : s.Children A ρ) : d.Holds (cons x ρ) (before A) := by
  apply Diagram.bounded
  intro v f z e
  rw [insert]
  have p := s.below c u h f z e
  have q : cons z (cons (M.send f x) (M.move f ρ)) ∘ SetLogic.up Fin.succ = cons z (M.move f ρ) := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold Diagram.Holds
  rw [renamed]
  exact (show (d.val A).atW _ from q.symm ▸ p)

def Branches (d : Diagram M) (w : M.World) (A : F (k+1)) :=
  ∀ ⦃v⦄ (_f : M.Map w v) (ρ : M.Env k v),
  (∀ ⦃u⦄ (g : M.Map v u) (x : M.D u), (∀ s : Slot d x,
    s.Children A (M.move g ρ) → Seen d A (M.move g ρ) x)) →
  ∀ ⦃u⦄ (g : M.Map v u) (x : M.D u), Seen d A (M.move g ρ) x

theorem founded (c : SetLogic.Pure A) (e : Extends d w) (b : Branches d w A) :
    Present d w (SetLogic.close (SetLogic.found A)) := by
  apply withParams
  intro v f ρ
  apply Diagram.imply (A:=.all (imp (before A) A)) (B:=.all A)
  intro u g h
  intro u₁ l₁ x₁
  refine b (M.comp f g) (M.move g ρ) ?_ l₁ x₁
  intro a l x s t
  exact applyAt (d:=d) (ρ:=cons x (M.move l (M.move g ρ)))
    (A:=before A) (B:=A) (h l x) (s.inductive c (e.next (M.comp (M.comp f g) l)) t)

end

section
/-! Extensionality, pairing and union require no induction on formulas. For pairing
and union the one-way inclusions in the axioms suffice. -/
theorem Extends.fulfills (u : Extends d w) : Present d w SetLogic.ext := by
  intro a f x b g y c l z
  apply Diagram.imply
  intro t r h
  apply Diagram.imply
  intro v j e
  have p := (boundedEqual _ _ _ _).mp h
  exact (lookup _ _ _).mpr
    (u (M.comp f (M.comp g (M.comp l (M.comp r j)))) _ _ _ (p.next j)
      ((lookup _ _ _).mp e))

def Pairs (d : Diagram M) (w : M.World) :=
  ∀ ⦃v⦄ (_f : M.Map w v) (x y : M.D v), ∃ z : M.D v, d.Has x z ∧ d.Has y z

theorem Pairs.fulfills (h : Pairs d w) : Present d w SetLogic.pair := by
  intro a f x v g y
  obtain ⟨z,p,q⟩ := h (M.comp f g) (M.send g x) y
  apply IIR.Beth.Frame.Truth.pack _ z
  exact ⟨(lookup _ _ _).mpr p,(lookup _ _ _).mpr q⟩

def Unions (d : Diagram M) (w : M.World) :=
  ∀ ⦃v⦄ (_f : M.Map w v) (x : M.D v), ∃ z : M.D v, ∀ ⦃t⦄ (g : M.Map v t) (y : M.D t),
    d.Has y (M.send g x) → Part d y (M.send g z)

theorem Unions.fulfills (h : Unions d w) : Present d w SetLogic.unionAx := by
  intro a f x
  obtain ⟨z,r⟩ := h f x
  apply IIR.Beth.Frame.Truth.pack _ z
  apply Diagram.bounded
  intro t g y e
  apply Diagram.bounded
  intro v b i k
  exact (lookup _ _ _).mpr (r g y e b i k)

def Filter (d : Diagram M) (w : M.World) (A : F (k+1)) :=
  ∀ ⦃v⦄ (_f : M.Map w v) (ρ : M.Env k v) (x : M.D v), ∃ z : M.D v,
    ∀ ⦃t⦄ (g : M.Map v t) (y : M.D t), d.Has y (M.send g z) ↔
      d.Has y (M.send g x) ∧ Seen d A (M.move g ρ) y

variable {A : F (k+1)}

theorem filterRead (x z y : M.D w) (A : F (k+1)) (ρ : M.Env k w) :
    d.Holds (cons y (cons z (cons x ρ))) (ren (SetLogic.up SetLogic.shift₂) A) ↔ Seen d A ρ y := by
  have e : cons y (cons z (cons x ρ)) ∘ SetLogic.up SetLogic.shift₂ = cons y ρ := by
    funext i
    cases i using Fin.cases <;> rfl
  unfold Diagram.Holds Seen
  rw [renamed]
  change d.Holds (cons y (cons z (cons x ρ)) ∘ SetLogic.up SetLogic.shift₂) A ↔ _
  rw [e]

theorem Filter.fulfills (h : Filter d w A) :
    Present d w (SetLogic.close (SetLogic.separate A)) := by
  apply withParams
  intro v f ρ t g x
  obtain ⟨z,r⟩ := h (M.comp f g) (M.move g ρ) x
  apply IIR.Beth.Frame.Truth.pack _ z
  constructor
  · apply Diagram.bounded
    intro l p y a
    rw [insert,insert]
    have e := (r p y).mp a
    exact ⟨(lookup _ _ _).mpr e.1,(filterRead ..).mpr e.2⟩
  · apply Diagram.bounded
    intro l p y a
    apply Diagram.imply
    intro n b e
    rw [insert,← past,insert,insert] at e ⊢
    have c := ship b a
    change d.Has _ (M.send b (M.send p x)) at c
    rw [← M.path] at c
    exact (lookup _ _ _).mpr ((r (M.comp p b) _).mpr ⟨c,(filterRead ..).mp e⟩)

end

section
/-! List the instances used by the given KP proof. Set induction asks for its
particular formula and collection for its bounded matrix. Both retain the given
substitution and all successor positions. -/
open SetLogic (KP)
variable {L : Sheet KP} {B : F 0} {p : Scene}

inductive Ticket (d : Diagram M) (w : M.World) : F 0 → Prop where
 | ext : Ticket d w SetLogic.ext
 | pair : Pairs d w → Ticket d w SetLogic.pair
 | union : Unions d w → Ticket d w SetLogic.unionAx
 | inf : Present d w SetLogic.infAx → Ticket d w SetLogic.infAx
 | ind {k : Nat} {A : F (k+1)} : SetLogic.Pure A → Branches d w A → Ticket d w (SetLogic.close (SetLogic.found A))
 | sep {k : Nat} {A : F (k+1)} : Matrix A → Filter d w A → Ticket d w (SetLogic.close (SetLogic.separate A))
 | col {k : Nat} {C : F (k+2)} : Matrix C → Payments d w C → Ticket d w (SetLogic.close (SetLogic.collect C))

theorem ticket (e : Extends d w) (t : Ticket d w B) : Present d w B := by
  cases t with
  | ext => exact e.fulfills
  | pair h => exact Pairs.fulfills h
  | union h => exact Unions.fulfills h
  | inf h => exact h
  | ind a h => exact founded a e h
  | sep _ h => exact Filter.fulfills h
  | col c h => exact collected c e h

structure Supply (p : Scene) (L : Sheet KP) : Prop where
  ext : Extends p.graph p.pos
  read : ∀ a ∈ L, Ticket p.graph p.pos a.val

theorem Supply.scope (s : Supply p L) : Scoped L p.graph p.pos :=
  fun a h => ticket s.ext (s.read a h)

def extra : Sheet KP := ⟨SetLogic.infAx,KP.inf⟩ :: SetLogic.Seven.table

theorem Supply.proper (s : Supply p extra) : Current p (ListOf SetLogic.Seven.table) := by
  intro c g
  rcases List.mem_cons.mp g with rfl|h
  · exact s.scope _ (.head _)
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    exact s.scope _ (.tail _ m)

end

section
/-! At each change of domain retain the formula just requested and the old member
carried into the larger domain. The next position and list may be chosen after the
next question arrives. -/
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open SetLogic (KP)
open UniverseLevels.Mixed (layers)
variable {L : List (F 0)} {J : Sheet KP} {P Q : Class} {A : F 1} {B : F k}

def Through (Q : Class) (L : List (F 0)) (p : Scene) :=
  Current p L ∧
  ∀ {k} (C : F k), Matrix C → ∀ e : p.env k, p.sees e C →
    (∀ q, Q q → Passage p q L C e → q.last) → p.last

theorem leap (a : Names L A) : Roll (Through Q L) Q A := by
  intro p c _ C h e t f
  refine c.2 C h e t ?_
  intro q r x
  obtain ⟨g,l,u⟩ := x.retain a c.1 h t
  exact f q r x.z g x.image l u

def Road (J : Sheet KP) : Nat → Class
  | 0 => fun p => Supply p J
  | n+1 => Through (Road J n) (ListOf SetLogic.Seven.table)

theorem Road.verify (b : Matrix B) (a : Matrix A)
    (h : Closed B J (layers A n)) : EndAt (Road J n) B A := by
  induction n generalizing A with
  | zero =>
    exact Paid.endAt (J:=J) (P:=Road J 0) (fun p s => Supply.scope s) h
  | succ n ih =>
    apply (leap (Q:=Road J n) Names.ordinary).back b a
    apply ih (A:=wrap ordinary A) (.both (SetLogic.matrix_inside ..) (.some (a.rename _)))
    have e : ∀ n, layers (wrap ordinary A) n = layers A (n+1) := by
      intro i
      induction i with
      | zero => rfl
      | succ i g =>
        change wrap ordinary (layers (wrap ordinary A) i) = wrap ordinary (layers A (i+1))
        rw [g]
    rw [e]
    exact @h

def FirstRoad (J : Sheet KP) (n : Nat) (L : List (F 0)) := Through (Road J n) L

theorem direct (b : Matrix B) (a : Matrix A) (l : Names L A) (h : Closed B J (layers A n)) :
    Clear (FirstRoad J n L) B :=
  (leap l).opening b (Road.verify b a h)

variable [Book] [Recipes] [WithTrees]

theorem travel (b : Matrix B) (a : Matrix A) (l : Names L A)
    (h : ∀ J n, Axis (FirstRoad J n L) B) : Stage B A :=
  fun J n f => h J n (direct b a l f)

theorem initial (b : Matrix B)
    (h : ∀ J n, Axis (FirstRoad J n (ListOf IIR.RecursiveMahlo.fixedPart)) B) :
    Stage B (MahloDomains.Tails.tower 0 0) :=
  travel b (MahloDomains.Tails.matrix _ _) Names.full h

end

section
/-! Infinity relativised to the specified old domain suffices for infinity in the new
one. Only the instances on the final list are required. -/
open SetLogic (KP)
variable {L : Sheet KP} {p q : Scene}

theorem Local.inf (a : Local d z Fin.elim0 SetLogic.infAx) (h : ClosedUnder d z) :
    Present d w SetLogic.infAx := by
  intro v f n
  refine (someIn d (cons z Fin.elim0) 0 (SetLogic.infinite 0)).mp (a.recover h) f ?_
  intro t b x _ c
  let A : F 1 := SetLogic.infinite 0
  let g : Fin 1 → Fin 2 := fun _ => 0
  let σ : M.Env 2 t := cons x (M.move b (M.move f (cons z Fin.elim0)))
  have y : σ ∘ g = cons x (M.move b (M.move f Fin.elim0)) := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  have e : d.Holds σ (ren g A) := c
  unfold Diagram.Holds at e
  rw [renamed] at e
  change d.Holds (σ ∘ g) A at e
  rw [y] at e
  exact IIR.Beth.Frame.Truth.clash (P:=d.val A) (n b x) e

structure Jobs (p : Scene) (L : Sheet KP) : Prop where
  pair : Pairs p.graph p.pos
  union : Unions p.graph p.pos
  found : ∀ {n} (A : F (n+1)), SetLogic.Pure A → Marks L (SetLogic.close (SetLogic.found A)) →
    Branches p.graph p.pos A
  sub : ∀ {n} (A : F (n+1)), Matrix A → Marks L (SetLogic.close (SetLogic.separate A)) →
    Filter p.graph p.pos A
  pay : ∀ {n} (A : F (n+2)), Matrix A → Marks L (SetLogic.close (SetLogic.collect A)) →
    Payments p.graph p.pos A

theorem Jobs.make (h : Jobs p L) (e : Extends p.graph p.pos)
    (i : Present p.graph p.pos SetLogic.infAx) : Supply p L := by
  refine ⟨e,?_⟩
  suffices ∀ C, KP C → Marks L C → Ticket p.graph p.pos C from
    fun a r => this a.val a.property ⟨a,r,rfl⟩
  intro C c m
  cases c with
  | extAx => exact .ext
  | pairAx => exact .pair h.pair
  | union => exact .union h.union
  | inf => exact .inf i
  | ind A g => exact .ind g (h.found A g m)
  | sep A g => exact .sep g (h.sub A g m)
  | col A g => exact .col g (h.pay A g m)

theorem Passage.finish {R : List (F 0)} {C : F k} {e : p.env k} (u : Passage p q R C e)
    (t : Current p R) (j : Jobs q L) : Supply q L :=
  j.make u.ext (Local.inf (d:=q.graph) (z:=u.z) (u.table _ (.head _) (t _ (.head _))) (u.packed.under u.ext))

end

end Annotated.Layered.StableTest.Rise

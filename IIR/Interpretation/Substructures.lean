module

public import IIR.Programs.Evaluation

@[expose] public section

set_option autoImplicit false

namespace GeneralIIR.Subgraph.Open
open SetLogic (PR F cons ball bex subeq eqv tran Ren)
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic.PR.Arith (count counts roots skip front block v₁ v₂ up₂ At Together Tuple Empty Next rest Table)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
  {l j k : Nat} {e : M.Env l w} {x y r s t : M.D w} {b c m n : Fin l} {A B : F l}

section
/-! Arithmetic branches on the actual arguments. A predecessor may be obtained at a
successor site. Open numbers need no isomorphism with the external natural numbers. -/
structure Engine (d : Diagram M) where
  N : M.World → Type
  num : ∀ {w}, N w → M.D w
  omega : ∀ w, M.D w
  omegaMove : ∀ {w v} (a : M.Map w v), M.send a (omega w) = omega v
  inside : ∀ {w} (i : N w), d.Has (num i) (omega w)
  nature : ∀ {n w} {e : M.Env n w} {u}, e u = omega w → d.Holds e (PR.Arith.NatSet u)
  zero : ∀ w, N w
  next : ∀ {w}, N w → N w
  empty : ∀ {n w} {e : M.Env n w} {u}, e u = num (zero w) → d.Holds e (Empty u)
  follows : ∀ {n w} (i : N w) {e : M.Env n w} {u v},
    e u = num i → e v = num (next i) → d.Holds e (Next u v)
  run : ∀ {w k}, PR k → (Fin k → N w) → N w
  c0 : ∀ {w k} (x : Fin k → N w), run .null x = zero w
  c1 : ∀ {w} (x : Fin 1 → N w), run .next x = next (x 0)
  pick : ∀ {w k} (x : Fin k → N w) (i), run (.var i) x = x i
  comp : ∀ {w k j} (x : Fin k → N w) (p : PR j) (g : Fin j → PR k),
    run (.comp p g) x = run p (fun i => run (g i) x)
  split : ∀ {w u k} (s : M.Map w u) (x : Fin (k+1) → N w) (p : PR k) (g : PR (k+2)),
    (∀ {v} (a : M.Map u v) (t : Fin k → N v), (∀ i, M.send (M.comp s a) (num (x i.succ)) = num (t i)) →
      Change d (num (zero v)) (M.send (M.comp s a) (num (x 0))) →
      Change d (num (run p t)) (M.send (M.comp s a) (num (run (.prec p g) x))) → M.stop v) →
    (∀ {v} (a : M.Map u v) (t : Fin k → N v), (∀ i, M.send (M.comp s a) (num (x i.succ)) = num (t i)) →
      ∀ i, Change d (num (next i)) (M.send (M.comp s a) (num (x 0))) →
      Change d (num (run g (cons i (cons (run (.prec p g) (cons i t)) t))))
        (M.send (M.comp s a) (num (run (.prec p g) x))) → M.stop v) →
    M.stop u

namespace Engine
variable (c : Engine d)

theorem likeZero (h : Change d (c.num (c.zero w)) (e m)) : d.Holds e (Empty m) :=
  changeBack (C := Empty 0) h (c.empty (e := cons (c.num (c.zero w)) e) (u := 0) rfl)

theorem likeNext (i : c.N w) (g : e b = c.num i)
    (h : Change d (c.num (c.next i)) (e m)) : d.Holds e (Next b m) :=
  changeBack (C := Next b.succ 0) h (c.follows i g rfl)

end Engine

end

section
variable {K : Engine d} {P : Pairs d}

section
/-! Use one image for each program. A member needs some preimage at a successor site,
with no inverse function or uniqueness requirement. -/
def label (K : Engine d) (P : Pairs d) (p : PR k) (x : Fin k → K.N w) : M.D w :=
  P.pack (K.num ∘ x) (K.num (K.run p x))

structure Image (K : Engine d) (P : Pairs d) (p : PR k) (g : M.D w) : Prop where
  add : ∀ {v} (a : M.Map w v) (x : Fin k → K.N v),
    d.Has (label K P p x) (M.send a g)
  expose : ∀ {v} (a : M.Map w v) (t : M.D v),
    d.Has t (M.send a g) →
    (∀ {u} (b : M.Map v u) (x : Fin k → K.N u),
      Change d (label K P p x) (M.send b t) → M.stop u) → M.stop v

def Catalogue (K : Engine d) (P : Pairs d) (w : M.World) : Prop :=
  ∀ {k} (p : PR k), ∃ g : M.D w, Image K P p g

namespace Image
variable {p : PR k} {g : M.D w}
theorem move (h : Image K P p g) (a : M.Map w v) : Image K P p (M.send a g) := by
  constructor
  · intro u b x
    rw [← M.path]
    exact h.add _ x
  · intro u b t e f
    rw [← M.path] at e
    exact h.expose (M.comp a b) t e f

theorem atValue (h : Image K P p (e b)) (x : Fin k → K.N w) (xs : PR.Arith.Args k l)
    (t : ∀ i, e (xs i) = K.num (x i)) (y : Change d (K.num (K.run p x)) (e c)) :
    d.Holds e (At b xs c) := by
  apply P.assert xs _ _ y
  have f := h.add M.stay x
  rw [M.here] at f
  rw [show e ∘ xs = K.num ∘ x from funext t]
  exact f

theorem atRoot (h : Image K P p (e b)) (x : Fin k → K.N w) (xs : PR.Arith.Args k l)
    (t : ∀ i, e (xs i) = K.num (x i)) (y : e c = K.num (K.run p x)) :
    d.Holds e (At b xs c) :=
  h.atValue (c := c) x xs t (by rw [y]; exact same _ _)
end Image

end

section
/-! Introduce bounded existential quantifiers one by one using the actual entries of
the intermediate vectors. -/
open SetLogic.PR.Arith (push push_skip push_front)
variable {xs : PR.Arith.Args j l} {gs ys : PR.Arith.Args k l}

theorem vector (x : Fin j → K.N w) {C : F (l+j)} (o : e m = K.omega w)
    (h : d.Holds (push (K.num ∘ x) e) C) : d.Holds e (someRows j m C) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [someRows]
    apply ih (fun i => x i.succ)
    apply put (K.num (x 0))
    · rw [push_skip,o]
      exact K.inside _
    · exact h

theorem siblingsAt (p : Fin k → PR j) (x : Fin j → K.N w)
    (a : ∀ i, Image K P (p i) (e (gs i))) (h : ∀ i, e (xs i) = K.num (x i))
    (z : ∀ i, e (ys i) = K.num (K.run (p i) x)) :
    d.Holds e (Together m gs xs ys) := by
  induction k with
  | zero => exact diagonal (e := e) (b := m) (c := m) rfl
  | succ k ih =>
    rw [Together]
    constructor
    · exact (a 0).atRoot x xs h (z 0)
    · exact ih (gs := fun i => gs i.succ) (ys := fun i => ys i.succ)
        (fun i => p i.succ) (fun i => a i.succ) (fun i => z i.succ)

theorem combined (p : PR k) (r : Fin k → PR j) (x : Fin j → K.N w)
    (o : e m = K.omega w) (g : Image K P p (e b)) (a : ∀ i, Image K P (r i) (e (gs i)))
    (h : ∀ i, e (xs i) = K.num (x i))
    (y : e c = K.num (K.run (.comp p r) x)) :
    d.Holds e (combine m b gs xs c) := by
  let v := fun i => K.run (r i) x
  unfold combine
  apply vector v o
  constructor
  · apply siblingsAt (P := P) r x
    · intro i
      rw [push_skip]
      exact a i
    · exact fun i => (push_skip _ _ _).trans (h i)
    · exact fun i => push_front _ _ i
  · apply Image.atRoot (P := P) (p := p) (x := v)
    · rw [push_skip]
      exact g
    · exact fun i => push_front _ _ i
    · rw [push_skip,y,K.comp]

end

section
/-! At recursion the branch needs only the forward interpretation of the actual tail
vector, the first entry and the current result. -/
theorem again {p : PR j} {g : PR (j+2)} {a : Fin l} {xs : PR.Arith.Args (j+1) l}
    (x : Fin (j+1) → K.N w) (o : e m = K.omega w)
    (r : Image K P (.prec p g) (e b)) (h : Image K P p (e c)) (s : Image K P g (e n))
    (inputs : ∀ i, e (xs i) = K.num (x i))
    (output : e a = K.num (K.run (.prec p g) x)) :
    d.Holds e (recurse m b c n (xs 0) (fun i => xs i.succ) a) := by
  apply focus
  intro v i u
  apply K.split i x p g
  · intro W z t eq h₀ y
    let f := M.comp i z
    apply u z
    unfold recurse
    apply left
    constructor
    · apply K.likeZero
      change Change d _ (M.send f (e (xs 0)))
      rw [inputs]
      exact h₀
    · apply Image.atValue (p := p) (P := P) (x := t)
      · exact h.move f
      · exact fun j => (congrArg (M.send f) (inputs j.succ)).trans (eq j)
      · change Change d _ (M.send f (e a))
        rw [output]
        exact y
  · intro W z t eq n₀ edge y
    let f := M.comp i z
    let value := K.run (.prec p g) (cons n₀ t)
    have m₀ : M.send f (e m) = K.omega W := (congrArg _ o).trans (K.omegaMove f)
    apply u z
    unfold recurse
    apply right
    apply put (K.num n₀)
    · change d.Has _ (M.send f (e m))
      rw [m₀]
      exact K.inside _
    apply put (K.num value)
    · change d.Has _ (M.send f (e m))
      rw [m₀]
      exact K.inside _
    refine ⟨?_,?_,?_⟩
    · apply K.likeNext n₀ rfl
      change Change d _ (M.send f (e (xs 0)))
      rw [inputs]
      exact edge
    · apply Image.atRoot (P := P) (p := .prec p g) (x := cons n₀ t)
      · exact r.move f
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ k => exact (congrArg (M.send f) (inputs k.succ)).trans (eq k)
      · rfl
    · apply Image.atValue (P := P) (p := g) (x := cons n₀ (cons value t))
      · exact s.move f
      · intro i
        cases i using Fin.cases with
        | zero => rfl
        | succ k =>
          cases k using Fin.cases with
          | zero => rfl
          | succ l => exact (congrArg (M.send f) (inputs l.succ)).trans (eq l)
      · change Change d _ (M.send f (e a))
        rw [output]
        exact y

end

end

end GeneralIIR.Subgraph.Open

/-! Read the existential input block and the predecessor records in an arbitrary frame. -/
namespace GeneralIIR.Subgraph
open SetLogic SetLogic.PR SetLogic.PR.Arith
variable {D : Type} {M : Model D} {w : D} {k l n : Nat}
variable (f : Frame M w) {ρ : Fin n → D} {u : Fin n}

include f in
theorem satRows (hw : ρ u = w) (A : F (n+k)) :
    Sat M ρ (someRows k u A) ↔ ∃ x : Fin k → Digits M w, Sat M (push (values x) ρ) A := by
  induction k with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩, fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [someRows, ih]
    simp only [sat_bex,push_skip,hw,someDigits f]
    constructor
    · rintro ⟨x,v,h⟩
      exact ⟨cons v x,by rw [values_cons]; exact h⟩
    · rintro ⟨x,h⟩
      exact ⟨fun i => x i.succ, x 0, h⟩

def Evidence {n : Nat} (ρ : Fin n → D) :
    {k : Nat} → (q : PR k) → Table q n → (Fin k → Digits M w) → Digits M w → Prop
  | _, .null, _, _, y => Seven.Graph.empty M.mem y.val
  | _, .next, _, x, y => Follows M (x 0).val y.val
  | _, .var i, _, x, y => y.val = (x i).val
  | _, .comp p gs, G, x, y =>
    ∃ z, (∀ i, f.At (ρ (roots gs (rest (count p+1) (fun j => G j.succ)) i)) x (z i))
      ∧ f.At (ρ (G v₁)) z y
  | k+1, .prec z _, G, x, y =>
    let tail := fun (i : Fin k) => x i.succ
    (Seven.Graph.empty M.mem (x 0).val ∧ f.At (ρ (G v₁)) tail y) ∨
    ∃ i v : Digits M w, Follows M i.val (x 0).val ∧
       f.At (ρ (G 0)) (cons i tail) v ∧
       f.At (ρ (rest (count z+1) (fun j => G j.succ) 0)) (cons i (cons v tail)) y

theorem roots_read (gs : Fin l → PR k) {m : Nat} {τ : Fin m → D}
    (r : Ren (counts gs) m) (t : Ren (counts gs) n)
    (e : ∀ i, τ (r i) = ρ (t i)) :
    ∀ i, τ (roots gs r i) = ρ (roots gs t i) := by
  induction l with
  | zero => exact fun i => Fin.elim0 i
  | succ l ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact e (front (count (gs 0)+1) (counts (fun j => gs j.succ)) 0)
    | succ j =>
      exact ih (fun j => gs j.succ) (rest _ r) (rest _ t) (fun i => e _) j

theorem satStep (q : PR k) (G : Table q n) {m : Nat} {τ : Fin m → D}
    {s : Fin m} {r : Table q m} {xs : Args k m} {a : Fin m}
    (x : Fin k → Digits M w) (y : Digits M w)
    (hs : τ s = w) (hr : ∀ i, τ (r i) = ρ (G i))
    (hx : ∀ i, τ (xs i) = (x i).val) (ha : τ a = y.val) :
    Sat M τ (step q s r xs a) ↔ Evidence f ρ q G x y := by
  cases q with
  | null => simp only [step,satEmpty,ha,Evidence]
  | next => simp only [step,satNext f.ext,hx,ha,Evidence]
  | var i => simp only [step,satEq f.ext,hx,ha,Evidence]
  | comp p gs =>
    rw [step, combine, satRows f hs, Evidence]
    apply exists_congr
    intro z
    simp only [Sat,satTogether f,satAt f,push_skip,push_front,ha,hx]
    rw [hr v₁]
    exact and_congr (forall_congr' (fun i => by
      change f.read (τ (roots gs (rest (count p+1) (fun j => r j.succ)) i)) _ _ ↔ _
      rw [show τ (roots gs (rest (count p+1) (fun j => r j.succ)) i) =
            ρ (roots gs (rest (count p+1) (fun j => G j.succ)) i) from
        roots_read gs _ _ (fun j => hr (skip (count p+1) j).succ) i]
      exact Iff.rfl)) Iff.rfl
  | prec z h =>
    simp only [step,recurse,Sat,sat_bex,satAt f,satEmpty,satNext f.ext,map_cons,
      up₂,v₁,cons_zero,cons_succ,hs,ha,hx,hr,someDigits f,Evidence,rest]
    rw [hr v₁,hr (skip (count z+1) (0 : Fin (count h+1))).succ]
    simp only [at_read,values_cons]
    rfl

end GeneralIIR.Subgraph

namespace GeneralIIR.Subgraph.Open
open SetLogic (PR F cons ball bex subeq eqv tran Ren)
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic.PR.Arith (count counts roots skip front block v₁ v₂ up₂ At Together Tuple Empty Next rest Table)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
  {l j k : Nat} {e : M.Env l w} {x y r s t : M.D w} {b c m n : Fin l} {A B : F l}
variable {K : Engine d} {P : Pairs d}

section
/-! Read just the immediate subprograms needed in this row. At a successor site use
the images of the same table entries. -/
def Children (K : Engine d) (P : Pairs d) (e : M.Env l w) :
    {j : Nat} → (p : PR j) → Table p l → Prop
  | _, .comp p gs, G =>
    Image K P p (e (G v₁)) ∧ ∀ i,
      Image K P (gs i) (e (roots gs (rest (count p+1) (fun j => G j.succ)) i))
  | _, .prec z h, G =>
    Image K P z (e (G v₁)) ∧
    Image K P h (e (rest (count z+1) (fun i => G i.succ) 0))
  | _, _, _ => True

theorem see {p : PR j} {G : Table p l} (s : Children K P e p G)
    (a : M.Map w v) {τ : M.Env k v} {R : Table p k}
    (h : ∀ i, τ (R i) = M.send a (e (G i))) : Children K P τ p R := by
  cases p with
  | null | next | var => trivial
  | comp p gs =>
    rw [Children] at s ⊢
    constructor
    · erw [h]
      exact s.1.move a
    · intro i
      have z := roots_read (ρ := M.send a ∘ e) (τ := τ) gs
        (rest (count p+1) (fun n => R n.succ))
        (rest (count p+1) (fun n => G n.succ))
        (fun n => h (skip (count p+1) n).succ) i
      rw [z]
      exact (s.2 i).move a
  | prec z g =>
    rw [Children] at s ⊢
    simp only [rest]
    erw [h,h]
    exact ⟨s.1.move a,s.2.move a⟩

theorem stepAt (p : PR j) (G : Table p l) (xs : PR.Arith.Args j l) (x : Fin j → K.N w)
    (o : e m = K.omega w) (r : Image K P p (e (G 0))) (s : Children K P e p G)
    (t : ∀ i, e (xs i) = K.num (x i)) (y : e c = K.num (K.run p x)) :
    d.Holds e (step p m G xs c) := by
  cases p with
  | null =>
    rw [step]
    apply K.empty
    rw [y,K.c0]
  | next =>
    rw [step]
    apply K.follows (x 0) (t 0)
    rw [y,K.c1]
  | var i =>
    rw [step]
    apply diagonal
    rw [y,t,K.pick]
  | comp p gs =>
    rw [step]
    rw [Children] at s
    exact combined p gs x o s.1 s.2 t y
  | prec z h =>
    rw [step]
    rw [Children] at s
    exact again x o r s.1 s.2 t y

end

section
/-! Insert the actual arguments and certify the new entry. The preimage step needs
only a forward substitution from this entry to an old member at a successor site. -/
open SetLogic.PR.Arith (push push_skip push_front)

def bodyAt (p : PR j) (m : Fin l) (G : Table p l) : F (l+1) :=
  let re : Fin l → Fin (l+1+j+1) := fun i => (skip j i.succ).succ
  let xs : PR.Arith.Args j (l+1+j+1) := fun i => (front j (l+1) i).succ
  someRows j m.succ (bex (skip j m.succ)
    (.and (Tuple xs 0 (skip j (0 : Fin (l+1))).succ)
      (step p (re m) (re ∘ G) xs 0)))

theorem literal (p : PR j) (G : Table p l) (x : Fin j → K.N w)
    (o : e m = K.omega w) (r : Image K P p (e (G 0))) (s : Children K P e p G) :
    d.Holds (cons (label K P p x) e) (bodyAt p m G) := by
  unfold bodyAt
  apply vector x (show cons (label K P p x) e m.succ = K.omega w from o)
  apply put (K.num (K.run p x))
  · rw [push_skip]
    change d.Has _ (e m)
    rw [o]
    exact K.inside _
  constructor
  · apply P.assemble
    change push (K.num ∘ x) (cons (label K P p x) e) (skip j 0) =
      P.pack (fun i => push (K.num ∘ x) (cons (label K P p x) e) (front j (l+1) i)) _
    simp only [push_skip,push_front]
    rfl
  · apply stepAt (P := P) p _ _ x
    · exact (push_skip _ _ m.succ).trans o
    · change Image K P p (push (K.num ∘ x) (cons (label K P p x) e) (skip j (G 0).succ))
      rw [push_skip]
      exact r
    · apply see s M.stay
      exact fun i => (push_skip _ _ (G i).succ).trans (M.here _).symm
    · exact fun i => push_front _ _ i
    · rfl

theorem certified (p : PR j) (G : Table p l)
    (o : e m = K.omega w) (r : Image K P p (e (G 0))) (s : Children K P e p G) :
    d.Holds e (row p m G) := by
  apply bounded (B := bodyAt p m G)
  intro v a t h
  apply focus
  intro u b k
  have n := ship b h
  rw [← M.path] at n
  apply r.expose (M.comp a b) _ n
  intro z c x h'
  let f := M.comp a (M.comp b c)
  have t₀ : e m = K.omega w := o
  apply k c
  rw [Frame.insert,← Frame.past,Frame.path]
  apply h' (M.move f e) (bodyAt p m G)
  apply literal p G x
  · exact (congrArg (M.send f) t₀).trans (K.omegaMove f)
  · exact r.move f
  · exact see s f (fun _ => rfl)

end

section
/-! Take an image table for each component and assemble them into one environment. -/
open SetLogic.PR.Arith (push first siblings takeHead takeTail)

def Prepared (K : Engine d) (P : Pairs d) (w : M.World) (p : PR k) :=
  ∃ V : Fin (count p+1) → M.D w, ∀ {n} (ρ : Fin n → M.D w) (u : Fin n) (r : Table p n),
    ρ u = K.omega w → (∀ i, ρ (r i) = V i) →
      Image K P p (ρ (r 0)) ∧ d.Holds ρ (lines p u r)

theorem mergeRows (gs : Fin l → PR k) (ih : ∀ i, Prepared K P w (gs i)) :
    ∃ W : Fin (counts gs) → M.D w, ∀ {n} (ρ : Fin n → M.D w) (u : Fin n) (r : Ren (counts gs) n),
      ρ u = K.omega w → (∀ i, ρ (r i) = W i) →
      (∀ i, Image K P (gs i) (ρ (roots gs r i))) ∧
      d.Holds ρ (siblings gs (fun i => lines (gs i) u) u r) := by
  induction l with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    intro n ρ u r _ _
    exact ⟨fun i => Fin.elim0 i,diagonal (e := ρ) (b := u) (c := u) rfl⟩
  | succ l rec =>
    obtain ⟨V,head⟩ := ih 0
    obtain ⟨W,tail⟩ := rec (fun i => gs i.succ) (fun i => ih i.succ)
    refine ⟨push V W,?_⟩
    intro n ρ u r o h
    obtain ⟨x,b⟩ := head ρ u (first (count (gs 0)+1) r) o (takeHead h)
    obtain ⟨y,c⟩ := tail ρ u (rest (count (gs 0)+1) r) o (takeTail h)
    refine ⟨?_,b,c⟩
    intro i
    cases i using Fin.cases with
    | zero => exact x
    | succ i => exact y i

theorem atom (ha : Catalogue K P w) (p : PR k)
    (e : ∀ {n} (u : Fin n) (r : Table p n), lines p u r = row p u r)
    (z : ∀ {n} (ρ : Fin n → M.D w) (r : Table p n), Children K P ρ p r) : Prepared K P w p := by
  obtain ⟨g,b₀⟩ := ha p
  refine ⟨fun _ => g, ?_⟩
  intro n ρ u r hw h
  have t : ρ (r 0) = g := h 0
  rw [← t] at b₀
  rw [e]
  exact ⟨b₀,certified _ r hw b₀ (z _ _)⟩

theorem ready (ha : Catalogue K P w) (q : PR k) : Prepared K P w q := by
  induction q with
  | null | next | var _ =>
    exact atom ha _ (fun _ _ => rfl) (fun _ _ => trivial)
  | comp p gs hp hgs =>
    obtain ⟨V,head⟩ := hp
    obtain ⟨W,tail⟩ := mergeRows gs hgs
    obtain ⟨g,b₀⟩ := ha (.comp p gs)
    refine ⟨cons g (push V W),?_⟩
    intro n ρ u r hw h
    let s : Ren (count (.comp p gs)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    have e : ρ (r 0) = g := h 0
    rw [← e] at b₀
    obtain ⟨x,b⟩ := head ρ u (first (count p+1) s) hw (takeHead t)
    obtain ⟨y,c⟩ := tail ρ u (rest (count p+1) s) hw (takeTail t)
    exact ⟨b₀,certified _ r hw b₀ ⟨x,y⟩,b,c⟩
  | prec z s hz hs =>
    obtain ⟨V,head⟩ := hz
    obtain ⟨W,tail⟩ := hs
    obtain ⟨g,b₀⟩ := ha (.prec z s)
    refine ⟨cons g (push V W),?_⟩
    intro n ρ u r hw h
    let v : Ren (count (.prec z s)) n := fun i => r i.succ
    have t : ∀ i, ρ (v i) = push V W i := fun i => h i.succ
    have e : ρ (r 0) = g := h 0
    rw [← e] at b₀
    obtain ⟨x,b⟩ := head ρ u (first (count z+1) v) hw (takeHead t)
    obtain ⟨y,c⟩ := tail ρ u (rest (count z+1) v) hw (takeTail t)
    exact ⟨b₀,certified _ r hw b₀ ⟨x,y⟩,b,c⟩

end

section
/-! Choose the table at the initial site. Arbitrary readings at successor sites
project from the same environment. -/
theorem installed (ha : Catalogue K P w) (q : PR 2) :
    ∃ ρ : M.Env (count q+2) w, ρ 0 = K.omega w ∧ Image K P q (ρ v₁) ∧
      ∀ {v} (a : M.Map w v), d.Holds (M.move a ρ) (Test q) := by
  obtain ⟨V,h⟩ := ready ha q
  let ρ := cons (K.omega w) V
  obtain ⟨r,g⟩ := h ρ 0 Fin.succ rfl (fun _ => rfl)
  refine ⟨ρ,rfl,r,?_⟩
  intro v a
  exact (d.val (Test q)).push a ⟨K.nature (e := ρ) (u := 0) rfl,g⟩

theorem reads {i j : Fin l} (q : PR 2) (y x : K.N w) (o : e m = K.omega w)
    (g : Image K P q (e n)) (a : e i = K.num y) (b : e j = K.num x)
    (t : Change d (K.num (K.run q (PR.args y x))) (K.num (K.zero w))) :
    d.Holds e (PR.Arith.Holds m n i j) := by
  apply put (K.num (K.zero w))
  · rw [o]
    exact K.inside _
  constructor
  · apply K.empty
    rfl
  · apply Image.atValue (P := P) (p := q) (x := PR.args y x)
    · exact g
    · intro k
      cases k using Fin.cases with
      | zero => exact a
      | succ r =>
        cases r using Fin.cases with
        | zero => exact b
        | succ r => exact Fin.elim0 r
    · exact t

theorem actualEdge (q : PR 2) (v : M.World) (a : M.Map w v)
    (x y : K.N v) (t : Change d (K.num (K.run q (PR.args y x))) (K.num (K.zero v)))
    (o : e m = K.omega w) (g : Image K P q (e n)) :
    d.Holds (cons (K.num y) (cons (K.num x) (M.move a e)))
      (PR.Arith.Holds (up₂ m) (up₂ n) 0 v₁) := by
  apply reads (P := P) q y x _ _ rfl rfl t
  · exact (congrArg (M.send a) o).trans (K.omegaMove a)
  · exact g.move a

end

end GeneralIIR.Subgraph.Open

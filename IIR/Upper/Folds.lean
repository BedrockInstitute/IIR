module

public import IIR.Upper.AccessibleSets

@[expose] public section

set_option autoImplicit false

/-! For the actual λ on the right, assert only pointwise agreement. On an arbitrary
machine the codes need not be interchangeable when the closure is passed to an untyped
algebra. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

open Write

variable {m} (h : m.Exact) (e : A)
include h

theorem unclose (u : Expr) (v x : A) :
    m.ap (m.curry ((language m).compile u) v) x = (language m).eval u (m.pair v x) :=
  h.curried ..

end IIR.Realize

/-! The λ in the original values expression. In the indexed version, replacing the
decoding λ at e by a program that omits the index requires idx e to be defined. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

open Write

def actValue (p : Shape) (v j f e : A) :=
  match p with
  | .plain => m.call (some v) (m.ap f e)
  | .indexed _ => m.call ((m.ap j e).bind (m.ap v)) (m.ap f e)

def objectValues (p : Params) (v idx f : Term) (n : Nat) (r : A) :=
  let t := p.atIndex v (idx ⬝ bound n) ⬝ (f ⬝ bound n)
  m.curry ((language m).compile (t (n+1))) r

theorem objectValues_at (p : Params) (v idx f : Term) (n : Nat) (r : A) :
    (language m).eval (p.values v idx f n) r = some (objectValues m p v idx f n r) :=
  Language.abs ..

def NextValue (n : Nat) (r e : A) (v : Term) (x : A) :=
  (language m).eval (v (n+1)) (m.pair r e) = some x

def NextIndex (p : Shape) (n : Nat) (r e : A) (idx : Term) (x : A) :=
  match p with
  | .plain => True
  | .indexed _ => NextValue m n r e idx x

variable {m} (h : m.Exact) {v idx f : Term} {n : Nat} {r e x j y : A}
include h

theorem objectValues_run {p : Params}
    (a : NextValue m n r e v x) (b : NextIndex m p.r.shape n r e idx j)
    (c : NextValue m n r e f y) :
    m.ap (objectValues m p v idx f n r) e = actValue m p.r.shape x j y e := by
  have q : bound n (n+1) = .q := by
    unfold bound
    rw [Nat.add_sub_cancel_left]
    rfl
  unfold NextValue at a c
  rcases p with ⟨⟨_ | k,l,t⟩,i,o⟩
  · simp only [objectValues,unclose h,Params.atIndex,Write.app,q,eval_q,
      eval_app h,a,c,call_first,actValue]
  · change (language m).eval (idx (n+1)) (m.pair r e) = some j at b
    simp only [objectValues,unclose h,Params.atIndex,Write.app,q,eval_q,
      eval_app h,a,b,c,call_first,actValue]
    rfl

def decoder (m : Machine A) (q : Shape) (S : A) := match q with
  | .plain => D m S
  | .indexed _ => m.k₁ (D m S)

def eliminator (m : Machine A) (q : Shape) (S H : A) := match q with
  | .plain => G₁ m S H m.zero
  | .indexed _ => G m S H

def HasIndex (m : Machine A) (p : Shape) (j e : A) : Prop := match p with
  | .plain => True
  | .indexed _ => ∃ z, m.ap j e = some z

theorem decode_value {q : Shape} (S : A) (a : HasIndex m q j e) (x : A) :
    actValue m q (decoder m q S) j x e = m.ap (V m S x) e := by
  rw [V_run h]
  cases q with
  | plain => rfl
  | indexed k =>
    obtain ⟨z,t⟩ := a
    rw [actValue,decoder,t,Option.bind_some,m.kxy]
    rfl

theorem values_decode {p : Params} {S : A}
    (a : NextValue m n r e v (decoder m p.r.shape S))
    (b : NextIndex m p.r.shape n r e idx j)
    (c : NextValue m n r e f y)
    (u : HasIndex m p.r.shape j e) :
    m.ap (objectValues m p v idx f n r) e = m.ap (V m S y) e :=
  (objectValues_run h a b c).trans (decode_value h S u _)

end IIR.Realize

/-! Read fold values according to the actual calling convention. Ordinary signatures
omit the index argument. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

def fetch (m : Machine A) (sh : Shape) (F s z : A) :=
  match sh with
  | .plain => m.ap F s
  | .indexed _ => give m (m.ap F s) z

def runAt (m : Machine A) (sh : Shape) (F s z x : A) :=
  give m (fetch m sh F s z) x

def Labelled (m : Machine A) (sh : Shape) (p : Key A) :=
  match sh with
  | .plain => p.flag = m.zero ∧ p.index = pt m
  | .indexed _ => p.flag = m.succ m.zero

def Version (m : Machine A) (r j x g : A) :=
  ∀ u i, m.ap j u = some i → m.ap g u = m.ap (V m r x) u

def ResultMap (m : Machine A) (j x P d : A) :=
  ∀ u i h, m.ap j u = some i → m.ap x u = some h →
    m.ap d u = give m (m.ap P i) h

def DoneType (m : Machine A) (sh : Shape) (p : Key A) (i z : A) (l : Option A) :=
  match sh with
  | .plain => l = some (pt m)
  | .indexed _ => ∃ v, l = some (sum m (path m p.index i z) v) ∧
      ∀ u, m.ap v u = some (pt m)

end Table

end IIR

/-! Computation conditions for the four object folds. In the fold for dependent
hypotheses, compute the continuation signature only after obtaining the branch proof. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

structure ExtCode (m : Machine A) (sh : Shape) (p : Key A) (E : A) : Prop where
  stop : ∀ i o z, DoneType m sh p i z (fetch m sh E (stopAt m i o) z)
  arg : ∀ a b z, ∃ u, fetch m sh E (argAt m a b) z = some (sum m a u) ∧
    ∀ x t, m.ap b x = some t → m.ap u x = fetch m sh E t z
  recField : ∀ a j b z, ∃ d u,
    fetch m sh E (recAt m a j b) z = some (sum m (arrow m a d) u) ∧
    (∀ x i, m.ap j x = some i → m.ap d x = some (p.type m (indexOf m sh i))) ∧
    ∀ g, ∃ v, Version m p.root j g v ∧
      ∀ t, m.ap b v = some t → m.ap u g = fetch m sh E t z

structure HypCode (m : Machine A) (sh : Shape) (p : Key A) (P H : A) : Prop where
  stop : ∀ i o z x, runAt m sh H (stopAt m i o) z x = some (pt m)
  arg : ∀ a b z x y t, m.ap b x = some t →
    runAt m sh H (argAt m a b) z (m.pair x y) = runAt m sh H t z y
  recField : ∀ a j b z g y, ∃ d u,
    runAt m sh H (recAt m a j b) z (m.pair g y) = some (sum m (arrow m a d) u) ∧
    ResultMap m j g P d ∧
    ∀ h, ∃ v, Version m p.root j g v ∧
      ∀ t, m.ap b v = some t → m.ap u h = runAt m sh H t z y

structure OutCode (m : Machine A) (sh : Shape) (p : Key A) (F : A) : Prop where
  stop : ∀ i o z x, Last m p x x → runAt m sh F (stopAt m i o) z x = some o
  arg : ∀ a b z x y t, m.ap b x = some t →
    runAt m sh F (argAt m a b) z (m.pair x y) = runAt m sh F t z y
  recField : ∀ a j b z g y, ∃ v, Version m p.root j g v ∧
    ∀ t, m.ap b v = some t → runAt m sh F (recAt m a j b) z (m.pair g y) =
      runAt m sh F t z y

structure MapCode (m : Machine A) (sh : Shape) (p : Key A) (g W : A) : Prop where
  stop : ∀ i o z x, runAt m sh W (stopAt m i o) z x = some m.zero
  arg : ∀ a b z x y t, m.ap b x = some t →
    runAt m sh W (argAt m a b) z (m.pair x y) = runAt m sh W t z y
  recField : ∀ a j b z f y, ∃ u v, ResultMap m j f g u ∧ Version m p.root j f v ∧
    ∀ t, m.ap b v = some t → runAt m sh W (recAt m a j b) z (m.pair f y) =
      (runAt m sh W t z y).map (m.pair u)

end Table

end IIR

/-! The three branches of dependent signature elimination. The recursive argument must
yield a value in the specified motive for every pair of related inputs. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

open Realize
variable {P h l i' s' d' s b' : A} {shape : Shape}

variable (m T c P) {d : A}

def FoldRel (f g x y : A) :=
  LiftRel (Fiber m T P x) (m.ap f x) (m.ap g y)

def Section (R : Relation A) (b h k : A) :=
  ∀ x y, R x y → ∃ u, m.ap b x = some u ∧ LiftRel (Fiber m T P u) (m.ap h x) (m.ap k y)

structure Branches (shape : Shape) (i s d i' s' d' : A) : Prop where
  stop : ∀ z o z' o', Ended m T c z o z' o' →
    LiftRel (Fiber m T P (stopAt m z o))
      (send m i (atIx shape z [o])) (send m i' (atIx shape z' [o']))
  arg : ∀ a b a' b' h k, Q m T c.small a a' → Calls m (Q m T a) (Sig m T c) b b' →
    Section m T P (Q m T a) b h k →
    LiftRel (Fiber m T P (argAt m a b)) (send m s [a,b,h]) (send m s' [a',b',k])
  recField : ∀ a j b a' j' b' h k, Q m T c.small a a' → Pairs m T c a j j' →
    Calls m (Vals m T c a j) (Sig m T c) b b' →
    Section m T P (Vals m T c a j) b h k →
    LiftRel (Fiber m T P (recAt m a j b))
      (send m d (a :: atIx shape j [b,h])) (send m d' (a' :: atIx shape j' [b',k]))

variable {m T c P}

theorem delayed (e : m.Exact)
    (h : Calls m R (fun x y => Sig m T c x y ∧ FoldRel m T P f g x y) b b') :
    Section m T P R b (delay m f b) (delay m g b') := by
  intro x y r
  obtain ⟨u,v,j,l,z⟩ := h _ _ r
  rw [delay_at e, delay_at e,j,l]
  exact ⟨u,rfl,z.2⟩

theorem foldStep (e : m.Exact) (l : Branches m T c P shape i s d i' s' d')
    (h : Roll m T c (fun x y => Sig m T c x y ∧ FoldRel m T P
       (foldAt m shape i s d) (foldAt m shape i' s' d') x y) x y) :
    FoldRel m T P (foldAt m shape i s d) (foldAt m shape i' s' d') x y := by
  unfold FoldRel
  rcases h with ⟨z,o,w,u,rfl,rfl,t⟩|⟨a,b,v,k,rfl,rfl,t,p⟩|
    ⟨a,j,b,v,l',k,rfl,rfl,t,r,p⟩
  · cases shape with
    | plain =>
      rw [fold_plain_stop e,fold_plain_stop e]
      exact l.stop _ _ _ _ t
    | indexed n =>
      rw [fold_indexed_stop e,fold_indexed_stop e]
      exact l.stop _ _ _ _ t
  · rw [fold_arg e,fold_arg e]
    exact l.arg _ _ _ _ _ _ t (p.map fun _ _ => And.left) (delayed e p)
  have q := l.recField _ _ _ _ _ _ _ _ t r (p.map fun _ _ => And.left) (delayed e p)
  cases shape with
  | plain =>
    rw [fold_plain_rec e,fold_plain_rec e]
    exact q
  | indexed n =>
    rw [fold_indexed_rec e,fold_indexed_rec e]
    exact q

end Table

end IIR

/-! The elimination motive reads the full signature table and the dependent return
type without presupposing termination of every fold. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

variable {k : X → A} {c : X → Params A} {F G : X → Relation A}

theorem Seen.fold (q : Seen v s R) (h : Seen v s a) (r : Seen v s b)
    (g : Seen v s d) (l : Seen v s x) (t : Seen v s y) :
    Seen v s (fun u => FoldRel m (R u) (a u) (b u) (d u) (x u) (y u)) := by
  unfold FoldRel LiftRel
  repeat' first | apply Seen.fiber | arithmetic_fact

theorem Basic.folding {T : Predicate A} (q : Basic v T)
    (c : Params A) (P f g : A) :
    Basic v (fun x y => Sig m T c x y ∧ FoldRel m T P f g x y) := by
  apply Seen.lam
  intro X s π _ x h
  apply Seen.lam
  intro Y t τ e y r
  exact ((q.any t).sig (.packet ..) (h.map e) r).and
    ((q.any t).fold (.fixed ..) (.fixed ..) (.fixed ..) (h.map e) r)

end
end Arithmetic

end IIR

/-! On any given sequence of levels, the signature fold returns related values for
related signatures and two algebras satisfying the dependent branch laws. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

open Arithmetic Numeric
variable {f : Frame M w}
variable {P : Predicate (Digits M w)}

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

open Realize

include series law in
theorem foldSig {shape : Shape} {P i s d i' s' d' : Digits M w}
    (b : Branches (machine f) T u P shape i s d i' s' d') (q : Sig (machine f) T u x y) :
    FoldRel (machine f) T P (foldAt (machine f) shape i s d)
      (foldAt (machine f) shape i' s' d') x y := by
  refine (deriveSig series law (series.basic.folding u P
    (foldAt (machine f) shape i s d) (foldAt (machine f) shape i' s' d')) ?_ q).2
  intro x y h t
  exact ⟨(completeSig series law h).2 _ _ (t.map fun _ _ => And.left),
    foldStep (exactMachine f) b t⟩

end
end Table

end IIR

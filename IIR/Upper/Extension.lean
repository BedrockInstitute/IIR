module

public import IIR.Upper.RecursiveFields

@[expose] public section

set_option autoImplicit false

/-! An ordinary terminal field gives unit. An indexed terminal field gives the
dependent sum of a path and unit. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

theorem zeroLast (k : p.flag = m.zero) : Last m p x y ↔ Apart m.zero x y := by
  unfold Last
  simp [k,Ne.symm (m.nonzero m.zero)]

theorem pairLast (k : p.flag = m.succ m.zero) :
    Last m p x y ↔ Apart (m.pair m.zero m.zero) x y := by
  simp [Last,k,m.nonzero m.zero]

theorem pairTag :
    Paired m (Identity m T p.index i z) (fun _ => Apart m.zero) =
      fun x y => Q m T p.index i z ∧ Apart (m.pair m.zero m.zero) x y := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,⟨e,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨e,rfl,rfl⟩
  rintro ⟨e,rfl,rfl⟩
  exact ⟨_,_,_,_,rfl,rfl,⟨e,rfl,rfl⟩,rfl,rfl⟩

include h r₀
theorem Bridge.endTag {u v : Option A} (q₀ : Q m T c.index z z') (e : Ended m T c i o i' o')
    (l : DoneType m sh p i z u) (r : DoneType m sh q i' z' v) :
    Describes m T u v (Pay m T p (stopAt m i o) z) := by
  rw [r₀.arrangement.stop]
  have flag := r₀.mode
  have iz := r₀.fixed e.1
  have zz := r₀.fixed q₀
  cases sh with
  | plain =>
    have g := h.origin.correct.unit h.closed.unit
    rw [flag.2,g] at iz zz ⊢
    unfold DoneType at l r
    simp only [zeroLast flag.1,l,r,show Apart m.zero i z from ⟨iz.1,zz.1⟩,true_and]
    exact point m h
  | indexed k =>
    obtain ⟨a,rfl,a'⟩ := l
    obtain ⟨b,rfl,b'⟩ := r
    simp only [pairLast flag]
    rw [← pairTag]
    have k := path_eq h r₀.index iz zz
    have d := Describes.known k
    rw [(h.origin.correct.identity _ _ _ k.1).2.2.2] at d
    apply describeSum h d
    intro x y _
    rw [a',b']
    exact point m h

end Table

end IIR

/-! The object λ and the machine decoder need agree only on valid branches to send
both sides to the same continuation signature. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

include r₀
namespace Bridge

theorem versions (ha : Q m T c.small a a') (t : Pairs m T c a j j')
    (n₀ : Many m T (Node m T p) a j x y)
    (l : Version m p.root j x v) (r : Version m q.root j' y w) :
    Vals m T c a j v w := by
  have e := r₀.first
  have k := e.children r₀.decoding (.same ..) (r₀.inPlace ha).1 n₀ e.root r₀.pair.roots
  intro i j h
  obtain ⟨_,_,u,s,_⟩ := t _ _ h
  rw [l _ _ u,r _ _ s]
  exact k i j h

theorem standardV (ha : Q m T c.small a a') (t : Pairs m T c a j j')
    (n₀ : Many m T (Node m T p) a j x y)
    (r : Version m q.root j' y w) :
    Vals m T c a j (V m p.root x) w :=
  r₀.versions ha t n₀ (fun _ _ _ => rfl) r

theorem realTail (ha : Q m T c.small a a') (t : Pairs m T c a j j')
    (n₀ : Many m T (Node m T p) a j x y)
    (r : Version m q.root j' y w)
    (d : Calls m (Vals m T c a j) (Sig m T c) b b')
    (k : m.ap b' w = some t') : ∃ s, m.ap b (V m p.root x) = some s ∧ Sig m T c s t' := by
  obtain ⟨s,u,v,f,g⟩ := d _ _ (r₀.standardV ha t n₀ r)
  obtain rfl := Option.some.inj (k.symm.trans f)
  exact ⟨_,v,g⟩

end Bridge

omit r₀ in
theorem rest_eq {F : A → A} (h : m.ap b (F x) = some t) :
    Rest m T p z b F x = Pay m T p t z := by
  funext u v
  simp [Rest,h]

end Table

end IIR

/-! The dependent sum receives two related object λ-terms. Induction on the signature
identifies the interpreted type with the payload relation. -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

open IIR.Ordinary
variable {n : Nat} {U : Rules A}
variable {a' b' j' x' y' z' u' v' r' t' i' f' g' o' : A}

variable (h : Checks m U n T) (r₀ : Bridge m T c p q sh)

def Opens (m : Machine A) (T : Predicate A) (c : Params A) (p : Key A)
    (sh : Shape) (E F : A) : Relation A :=
  fun s t => Sig m T c s t ∧ ∀ z k, Q m T c.index z k →
    Describes m T (fetch m sh E s z) (fetch m sh F t k) (Pay m T p s z)

include h r₀
theorem Bridge.openStep (l : ExtCode m sh p E) (r : ExtCode m sh q F)
    (w : Roll m T c (Opens m T c p sh E F) s t)
    (q₀ : Q m T c.index z z') :
    Describes m T (fetch m sh E s z) (fetch m sh F t z') (Pay m T p s z) := by
  rcases w with ⟨i,o,i',o',rfl,rfl,g⟩|⟨a,b,a',b',rfl,rfl,e,d⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,e,u,d⟩
  · exact r₀.endTag h q₀ g (l.stop ..) (r.stop ..)
  · obtain ⟨k,i,k₀⟩ := l.arg a b z
    obtain ⟨k',i',k₁⟩ := r.arg a' b' z'
    rw [i,i',r₀.arrangement.argument (r₀.inPlace e).1]
    apply describeSum h (.known (r₀.inPlace e))
    intro x y v
    obtain ⟨s,t,g,w,h₁,h₂⟩ := d _ _ v
    rw [k₀ _ _ g,k₁ _ _ w,rest_eq (F := id) (x := x) g]
    exact h₂ _ _ q₀
  obtain ⟨a₀,k,i,g,k₀⟩ := l.recField a j b z
  obtain ⟨a₁,k',i',g',k₁⟩ := r.recField a' j' b' z'
  rw [i,i',r₀.arrangement.recursion (r₀.inPlace e).1]
  apply describeSum h (r₀.domainList h e u g g')
  intro x y v
  obtain ⟨vl,ui,w⟩ := k₀ x
  obtain ⟨vr,uj,w'⟩ := k₁ y
  obtain ⟨s,t,o,o',h₁,h₂⟩ := d _ _ (r₀.versions e u v ui uj)
  obtain ⟨t₀,i₀,r⟩ := r₀.realTail e u v uj (d.map fun _ _ => And.left) o'
  rw [w _ o,w' _ o',rest_eq (F := V m p.root) (x := x) i₀,
    r₀.equivalent _ _ (r₀.first.signatures.comp r (r₀.first.signatures.rev h₁))]
  exact h₂ _ _ q₀

end Table

end IIR

/-! Definability of a partial value requires only a definable graph of successful
computations. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize IIR.Ordinary
variable {o b₀ : X → Option A} {E F : X → A} {p : X → Key A}
variable {sh : Shape} {D₀ : X → Relation A}

instance results (v : View m M w) : Kind v (Option A) where
  seen {_} s u := Seen v s (fun t a => u t = some a)
  shift h e := h.map e

theorem Seen.yields (h : Seen v s o) (u : Seen v s a) :
    Seen v s (fun t => o t = some (a t)) := h.ok.use u

theorem Seen.perform (h : Seen v s a) (u : Seen v s b) :
    Seen v s (fun t => m.ap (a t) (b t)) := by
  constructor
  apply Seen.lam
  intro Y c π k d w
  exact (h.map k).act (u.map k) w

theorem Seen.given (h : Seen v s o) (l : Seen v s b) :
    Seen v s (fun t => give m (o t) (b t)) := by
  constructor
  apply Seen.lam
  intro Y c π k d w
  have a := h.map k
  have u := l.map k
  simp only [give,Option.bind_eq_some_iff]
  repeat' first | apply Seen.perform | apply Seen.yields | read_fact

theorem Seen.fetch (sh : Shape) (e : Seen v s E) (h : Seen v s x) (u : Seen v s y) :
    Seen v s (fun t => Table.fetch m sh (E t) (x t) (y t)) := by
  cases sh
  · exact e.perform h
  exact (e.perform h).given u

theorem Seen.runAt (sh : Shape) (e : Seen v s E) (h : Seen v s x) (u : Seen v s y)
    (l : Seen v s z) :
    Seen v s (fun t => Table.runAt m sh (E t) (x t) (y t) (z t)) :=
  (e.fetch sh h u).given l
end
end Arithmetic

end IIR

/-! Compare the binary relations in the table pointwise without quantifying over all
relations. -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

open Realize IIR.Ordinary
variable {o b₀ : X → Option A} {E F : X → A} {p : X → Key A}
variable {sh : Shape} {D₀ : X → Relation A}

theorem Seen.sameRel {D₁ : X → Relation A} (e : Seen v s D₀) (h : Seen v s D₁) :
    Seen v s (fun t => D₀ t = D₁ t) := by
  have j : Seen v s (fun t => ∀ x y, D₀ t x y ↔ D₁ t x y) := by
    apply Seen.all
    apply Seen.all
    exact (e.down.down.relation (Seen.new ..).down (Seen.new ..)).iff
      (h.down.down.relation (Seen.new ..).down (Seen.new ..))
  exact ⟨j.atFact.transport fun t => ⟨fun r => funext fun x => funext fun y => propext (r x y),
    fun r x y => by rw [r]⟩⟩

macro "eval_fact" : tactic => `(tactic|
  first
  | assumption
  | apply Seen.types
  | apply Seen.sameRel
  | apply Seen.onCode
  | apply Seen.yields
  | apply Seen.runAt
  | apply Seen.fetch
  | apply Seen.given
  | apply Seen.perform
  | read_fact)

theorem Seen.describe (h : Seen v s R) (e : Seen v s o) (f : Seen v s b₀)
    (g : Seen v s D₀) : Seen v s (fun t => Describes m (R t) (o t) (b₀ t) (D₀ t)) := by
  unfold Describes
  repeat' eval_fact

theorem Seen.payment (h : Seen v s R) (e : Seen v s p) (f : Seen v s x)
    (g : Seen v s y) : Seen v s (fun t => Pay m (R t) (p t) (x t) (y t)) := by
  apply Seen.lam
  intro Y t π k i w
  apply Seen.lam
  intro Z u τ l j r
  have b : s.map u (π ∘ τ) := Scope.chain k l
  exact (h.map b).pay (e.map b) (f.map b) (g.map b) (w.map l) r

theorem Basic.opens {T : Predicate A} (q : Basic v T) (c : Params A) (p : Key A)
    (sh : Shape) (E F : A) : Basic v (Opens m T c p sh E F) := by
  apply seen2
  intro X s a b h l
  have u := q.any s
  unfold Opens
  repeat' first | apply Seen.describe | apply Seen.payment | eval_fact

end
end Arithmetic

end IIR

/-! Interpret the higher-level E by the payload table already constructed. At the root
this is exactly the carrier. -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

open Arithmetic Numeric
variable {T S H : Predicate (Digits M w)} {n : Nat} {p q : Key (Digits M w)}
variable {f : Frame M w} {B : Motive (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)

variable {c : Params (Digits M w)} {j l : Nat}
variable (ctx : Authorized (machine f) T c p)

variable (al : Allied (machine f) T c p q)

open IIR.Ordinary
variable {sh : Shape} {E F x' y' z' t t' u v : Digits M w}
variable (h : Bridge (machine f) T c p q sh)

include s
theorem buildBridge {i : Nat} (left : Labelled (machine f) sh p)
    (right : Labelled (machine f) sh q)
    (small : c.small = tower (machine f) i) (b : i ≤ j) (g : j < n)
    (v : Univ (machine f) T j p.index q.index) (a : Allied (machine f) T c p q) :
    Bridge (machine f) T c p q sh := by
  refine ⟨a,left,right,decode s v,?_,closedCarrier s p,arrangement s p,
    reads s a.first,samePay s a.first⟩
  intro z z' k
  have w := decode s (formCarrier s a small b g v k)
  exact ⟨_,_,rfl,rfl,w,readCarrier s w.1⟩

include h
theorem extensionDescribes (l : ExtCode (machine f) sh p E) (r : ExtCode (machine f) sh q F)
    (d : Sig (machine f) T c x y) (q₀ : Q (machine f) T c.index z z') :
    Describes (machine f) T (fetch (machine f) sh E x z) (fetch (machine f) sh F y z')
      (Pay (machine f) T p x z) := by
  have g := supports (machine f) (payloads (machine f))
  refine (deriveSig s g (s.basic.opens c p sh E F) ?_ d).2 _ _ q₀
  intro x y t e
  exact ⟨(completeSig s g t).2 _ _ (e.map fun _ _ => And.left),
    fun _ _ k => h.openStep s.checks l r e k⟩

theorem inputDescribes (l : ExtCode (machine f) sh p E) (r : ExtCode (machine f) sh q F)
    (q₀ : Q (machine f) T c.index z z') :
    Describes (machine f) T (fetch (machine f) sh E p.root z)
      (fetch (machine f) sh F q.root z') (Node (machine f) T p z) := by
  rw [unpack s h.first]
  exact extensionDescribes s h l r h.pair.roots q₀

end
end Table

end IIR

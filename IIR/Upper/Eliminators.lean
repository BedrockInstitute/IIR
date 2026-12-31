module

public import IIR.Upper.Methods

@[expose] public section

set_option autoImplicit false

/-! The two related algebras and the extra traversal on the right side of the equation
together supply the five programs required by joint induction. -/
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

variable {P P' W W' H₁ H₂ : A}

def programs (m : Machine A) (sh : Shape) (r r' b b' W : A) : Runs A :=
  let g := Realize.G m r b
  let g' := Realize.G m r' b'
  ⟨g,g',wrap m sh r g,wrap m sh r' g',W⟩

def Together (m : Machine A) (T : Predicate A) (c : Params A) (p : Key A)
    (sh : Shape) (P H b b' : A) :=
  let R := Admissible m T c p sh P H
  R b b ∧ R b b' ∧ R b' b ∧ R b' b'

theorem prepare (r₀ : Bridge m T c p q sh) (b₀ : Together m T c p sh P H₁ b b')
    (k : MapCode m sh q (Realize.G m q.root b') W) :
    ValidRuns m T c p sh P H₁ (programs m sh p.root q.root b b' W) := by
  let u := programs m sh p.root q.root b b' W
  have l : Select m T c p sh u u.first p.root b := ⟨rfl,r₀.first.root,.inl rfl⟩
  have r : Select m T c p sh u u.second q.root b' := ⟨rfl,r₀.pair.roots,.inr (.inl rfl)⟩
  constructor
  · rintro g g' (rfl|rfl) (rfl|rfl)
    · exact ⟨_,_,_,_,l,l,b₀.1⟩
    · exact ⟨_,_,_,_,l,r,b₀.2.1⟩
    · exact ⟨_,_,_,_,r,l,b₀.2.2.1⟩
    exact ⟨_,_,_,_,r,r,b₀.2.2.2⟩
  rintro w (rfl|rfl|rfl)
  · exact ⟨_,_,r₀.first.root,.inl rfl,wrap_code r₀.first.exactApp ..⟩
  · exact ⟨_,_,r₀.pair.roots,.inr rfl,wrap_code r₀.first.exactApp ..⟩
  exact ⟨_,_,r₀.pair.roots,.inr rfl,k.stop,k.arg,k.recField⟩

end Table

end IIR

/-! Use a single joint induction for the value law of dependent elimination and the
judgemental equation involving the actual mapIH. -/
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

variable {P P' H₁ H₂ H₀ : Digits M w}

open Realize
variable {b b' W : Digits M w}
variable (e₀ : Respects (machine f) T c p P P')
variable (d₀ : HypCode (machine f) sh p P H₁)
variable (b₀ : Together (machine f) T c p sh P H₁ b b')
include s h e₀ d₀ b₀

theorem sections (k : Q (machine f) T c.index z z')
    (r : Node (machine f) T p z x y) :
    LiftRel (At (machine f) T P z x)
      (image (machine f) (G (machine f) p.root b) z x)
      (image (machine f) (G (machine f) q.root b') z' y) := by
  have extra := wrap_code h.first.exactApp q sh (G (machine f) q.root b')
  have u := elimination s h (h.onLeft e₀) d₀ (prepare h b₀ extra)
  exact u.2.2 _ _ _ r _ _ _ _ (h.positionPer.left k) k (.inl rfl) (.inr rfl)

theorem computation (extra : MapCode (machine f) sh q (G (machine f) q.root b') W)
    (k : Q (machine f) T c.index z z') (r : Node (machine f) T p z x y) :
    LiftRel (At (machine f) T P z x)
      (image (machine f) (G (machine f) p.root b) z x)
      ((machine f).call (image (machine f) b' z' y) (runAt (machine f) sh W q.root z' y)) := by
  have u := elimination s h (h.onLeft e₀) d₀ (prepare h b₀ extra)
  have a := b₀.2.1 _ _ _ _ k r
  rw [unpack s h.first] at r
  have l := u.2.1 _ _ _ _ r _ _ z z' _ _ h.first.root h.pair.roots (.inl rfl)
    (.inr (.inr rfl))
  change LiftRel _ (runAt (machine f) sh (wrap (machine f) sh p.root
    (G (machine f) p.root b)) p.root z x) _ at l
  rw [wrap_run (exactMachine f)] at l
  rw [image,G_at (exactMachine f),give_some,G_run (exactMachine f)]
  exact ReadyRuns.act a l

end
end Table

end IIR

/-! Interpret the motive, algebra and section of dependent elimination as relations in
turn. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open Realize
variable {u u' w w' B B' : A} {D₀ : Term}

def Predicates (m : Machine A) (T : Predicate A) (r : Levels) (l : Nat) (I x : A) :=
  Indexed m T r I fun z => Maps m (Clan m T r I x z) (Univ m T l)

noncomputable def auxHyp (h : m.Exact) (r : Levels) (I x u : A) :=
  Evaluate.canonical h r.shape (key m r I x) u

abbrev inst (m : Machine A) (T : Predicate A) (r : Levels) (u : A) :=
  At m T (handler m r.shape u)

noncomputable def Algebras (h : m.Exact) (T : Predicate A) (r : Levels) (I x u : A) :=
  Indexed m T r I fun z => All m (Clan m T r I x z) fun a _ =>
    Maps m (Hyp m T r.shape (auxHyp h r I x u) x z a) (inst m T r u z a)

def Sections (m : Machine A) (T : Predicate A) (r : Levels) (I x u : A) :=
  Indexed m T r I fun z => All m (Clan m T r I x z) fun a _ => inst m T r u z a

noncomputable def Eliminates (h : m.Exact) (T : Predicate A) (r : Levels) (l : Nat)
    (I O : A) := All m (Codes m T r I O) fun x _ =>
  All m (Predicates m T r l I x) fun u _ =>
    Maps m (Algebras h T r I x u) (Sections m T r I x u)

theorem readIndexed (R : A → A → A → Relation A)
    (k : Q m T I z z') (n : Clan m T r I x z a b)
    (l : r.shape = .plain → z = m.zero)
    (t : Indexed m T r I (fun z => All m (Clan m T r I x z) (R z)) u u') :
    LiftRel (R z a b) (image m (handler m r.shape u) z a)
      (image m (handler m r.shape u') z' b) := by
  cases c : r.shape with
  | plain =>
    simp only [Schema.Indexed,c,handler,image,m.kxy,give_some] at t ⊢
    obtain rfl := l c
    exact t _ _ n
  | indexed i =>
    simp only [Schema.Indexed,c,handler,image] at t ⊢
    obtain ⟨_,_,h,g,d⟩ := t _ _ k
    rw [h,g,give_some,give_some]
    exact d _ _ n

end Carrier

end IIR

/-! Lift the ordinary motive and algebra constantly over the unit index. The indexed
version retains the original codes. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

open Realize
variable {u u' B B' : Digits M w} {D₀ : Term}

variable (t : Basis (machine f) T r I I' O x y)
include s t

theorem plain_zero (k : Q (machine f) T I z z') (g : r.shape = .plain) :
    z = (machine f).zero := by
  have h := (t.indexOf_eq s.checks (z := z) (z' := z') k).1
  rw [g] at h
  exact h.symm

theorem respects (u₀ : Predicates (machine f) T r l I x u u') :
    Respects (machine f) T (packet (machine f) r I O) (key (machine f) r I x)
      (handler (machine f) r.shape u) (handler (machine f) r.shape u') := by
  intro i j a b k v
  have h := readIndexed (r := r) (x := x)
    (fun _ _ _ => Univ (machine f) T l) (z := i) (z' := j) (I := I)
    k v (plain_zero s t k) u₀
  exact (decode_lift s h).imp fun _ g => by
    obtain ⟨_,a,b,c,_⟩ := g
    exact ⟨_,a,b,c⟩

theorem admissible (k : Algebras (exactMachine f) T r I x u B B') :
    Admissible (machine f) T (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') := by
  intro i j a b q v
  exact readIndexed (r := r) (x := x) (z := i) (z' := j) (I := I)
    (fun z a _ => Maps (machine f)
      (Hyp (machine f) T r.shape (auxHyp (exactMachine f) r I x u) x z a)
      (inst (machine f) T r u z a)) q v (plain_zero s t q) k

theorem together (b₀ : Per (Algebras (exactMachine f) T r I x u))
    (k : Algebras (exactMachine f) T r I x u B B') :
    Together (machine f) T (packet (machine f) r I O) (key (machine f) r I x)
      r.shape (handler (machine f) r.shape u) (auxHyp (exactMachine f) r I x u)
      (handler (machine f) r.shape B) (handler (machine f) r.shape B') :=
  ⟨admissible s t (b₀.left k),admissible s t k,admissible s t (b₀.rev k),
    admissible s t (b₀.right k)⟩

end Carrier

end IIR

/-! Retain the actual code of the motive after extending the environment. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open Realize
variable {u u' B B' : A} {D₀ : Term}

variable {r₀ r₁ : A}
structure Focus (m : Machine A) (T : Predicate A) (d : Nat) (e e' : A)
    (p : Write.Params) (I I' O O' : A) (S : Term) (x y : A)
    (l : Nat) (P : Term) (u u' : A) : Prop where
  atRoot : Root m T d e e' p I I' O O' S x y
  left : Present m d e P u
  right : Present m d e' P u'
  pred : Predicates m T p.r l I x u u'

section
variable (t : Focus m T d e e' p I I' O O' S x y l P u u')
include t
theorem Focus.later {j : Nat} (k : Later m d e j r₀) (w : Later m d e' j r₁) :
    Focus m T j r₀ r₁ p I I' O O' S x y l P u u' :=
  ⟨t.atRoot.later k w,t.left.later k,t.right.later w,t.pred⟩

theorem Focus.next (v w : A) :
    Focus m T (d+1) (m.pair e v) (m.pair e' w) p I I' O O' S x y l P u u' :=
  t.later (.more .here _) (.more .here _)
end

theorem focus (h : m.Exact) (t : Root m T d e e' p I I' O O' S x y)
    (w : Predicates m T p.r l I x u u') :
    Focus m T (d+1) (m.pair e u) (m.pair e' u') p I I' O O' S x y l (bound d) u u' :=
  ⟨t.next u u',Present.last h,Present.last h,w⟩

theorem applied (h : m.Exact) (k : Present m d e P u) (l : Present m d e Z z)
    (v : Present m d e X a) :
    Eval m d e (p.atIndex P Z ⬝ X) = image m (handler m p.r.shape u) z a := by
  rw [Ordinary.eval_app h,v.now]
  rcases p with ⟨⟨_ | n,i,j⟩,I,O⟩
  · simp only [Write.Params.atIndex,k.now,handler,image,m.kxy,call_first,give_some]
  rw [Write.Params.atIndex,eval_call h k.now l.now]
  rfl

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

include s
theorem Root.predicate (h : p.r.top < n) (i : l < n)
    (t : Root (machine f) T d e e' p I I' O O' S x y) :
    Form (machine f) T d e e' (p.predType l (p.family S)) (Predicates (machine f) T p.r l I x) := by
  unfold Predicates Write.Params.predType
  apply bind_index s t.data
  intro j u v Z z z' k k' a a' q
  apply Form.prod (exactMachine f) s.checks ((t.later k k').family s h q a a')
  exact fun _ _ _ => Form.level s.checks i

end Carrier

end IIR

/-! Formation and interpretation of the instantiated motive and the original induction
hypotheses. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

open Realize
variable {u u' B B' : Digits M w} {D₀ : Term}

variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')
variable (k : Q (machine f) T I z z')
variable (h : Present (machine f) d e Z z) (h' : Present (machine f) d e' Z z')
variable (q : Present (machine f) d e X a) (q' : Present (machine f) d e' X b)
variable (v₀ : Clan (machine f) T p.r I x z a b)

include s l₀ t k h h' q q' v₀

theorem Focus.result :
    Form (machine f) T d e e' (p.atIndex P Z ⬝ X) (inst (machine f) T p.r u z a) := by
  have w := basis s l₀ t.atRoot.data.args t.atRoot.valid
  apply Form.intro
  rw [applied (exactMachine f) t.left h q,applied (exactMachine f) t.right h' q']
  exact interpreted (respects s w t.pred z z' a b k v₀)

theorem Focus.hypotheses :
    Form (machine f) T d e e' (p.hypotheses l (p.family S) (p.out S) S P Z X)
      (Hyp (machine f) T p.r.shape (auxHyp (exactMachine f) p.r I x u) x z a) := by
  have ex : (machine f).Exact := exactMachine f
  have g := t.atRoot.data
  have w := basis s l₀ g.args t.atRoot.valid
  have e := ready ex g.left (fun r => (g.args.plain r).1) t.atRoot.left
  have e' := ready ex g.right (fun r => (g.args.plain r).2.1) t.atRoot.right
  obtain ⟨_,d₀⟩ := e.input
  obtain ⟨_,d₁⟩ := e'.input
  obtain ⟨H,i,l'⟩ := Evaluate.extractH ex d₀ e.decoder t.left l (p.family S) t.atRoot.left.now
  obtain ⟨H',i',r'⟩ := Evaluate.extractH ex d₁ e'.decoder t.right l (p.family S) t.atRoot.right.now
  apply Form.intro
  unfold Write.Params.hypotheses
  rw [Evaluate.applicationIx ex i (fun _ => h.now) q.now,
    Evaluate.applicationIx ex i' (fun _ => h'.now) q'.now]
  exact hypDescribes s w (respects s w t.pred) l' r'
    (Evaluate.canonical_ok ex ..) (z := z) (z' := z') k v₀

end Carrier

end IIR

/-! The elimination method takes the payload followed by the entire family of
induction hypotheses. Its conclusion applies the original motive to the introduction
term. -/
namespace IIR

namespace Carrier
open Table Write IIR.Ordinary IIR.Schema
variable {A : Type} {m : Machine A} {n d l : Nat}
variable {T : Predicate A} {p : Write.Params} {r : Levels}
variable {I I' O O' e e' x y z z' a b i j v v' : A} {S X Z P : Term}

open SetLogic SetLogic.PR Numeric
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}
variable {T : Predicate (Digits M w)}
variable (s : Series (machine f) (rules (machine f)) n T)
variable {I I' O O' e e' x y z z' a b i j v v' : Digits M w}

open Realize
variable {u u' B B' : Digits M w} {D₀ : Term}

variable (l₀ : p.r.top < n)
variable (t : Focus (machine f) T d e e' p I I' O O' S x y l P u u')

include s l₀ t

theorem Focus.algebra :
    Form (machine f) T d e e' (p.algebra l S P) (Algebras (exactMachine f) T p.r I x u) := by
  unfold Algebras Write.Params.algebra
  apply bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.input s l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  apply Form.prod ex s.checks (c.hypotheses s l₀ h (a.next _) (a'.next _)
    (Present.last ex) (Present.last ex) l)
  intro v v' _
  have q := introduce ex c.atRoot.data.left c.atRoot.left (a.next w) (Present.last ex)
  have q' := introduce ex c.atRoot.data.right c.atRoot.right (a'.next w') (Present.last ex)
  exact (c.next v v').result s l₀ h ((a.next _).next _) ((a'.next _).next _)
    (q.next _) (q'.next _) l

theorem Focus.sectionType :
    Form (machine f) T d e e' (p.sectionType (p.family S) P) (Sections (machine f) T p.r I x u) := by
  unfold Sections Write.Params.sectionType
  apply bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.family s l₀ h a a')
  intro w w' l
  exact (b.next w w').result s l₀ h (a.next _) (a'.next _) (Present.last (exactMachine f))
    (Present.last (exactMachine f)) l

theorem Focus.sectionAtInput :
    Form (machine f) T d e e' (p.bindIx fun z => pi (p.input S z) fun x =>
      p.atIndex P z ⬝ p.intro S z x) (Sections (machine f) T p.r I x u) := by
  unfold Sections
  apply bind_index s t.atRoot.data
  intro j u v Z z z' k k' a a' h
  have b := t.later k k'
  apply Form.prod (exactMachine f) s.checks (b.atRoot.input s l₀ h a a')
  intro w w' l
  have c := b.next w w'
  have ex : (machine f).Exact := exactMachine f
  exact c.result s l₀ h (a.next _) (a'.next _)
    (introduce ex c.atRoot.data.left c.atRoot.left (a.next _) (Present.last ex))
    (introduce ex c.atRoot.data.right c.atRoot.right (a'.next _) (Present.last ex)) l

end Carrier

end IIR

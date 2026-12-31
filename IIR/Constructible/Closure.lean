module

public import IIR.Constructible.Absoluteness

@[expose] public section

set_option autoImplicit false

/-!
# Certificates combine along membership

Rows and supplies may come from different earlier computations. After a
bounded collection, only rows of actual certificates are used. Their
supplies are enlarged together, with no demand that old tables coincide.
-/
namespace MahloDomains.Godel.Processor
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {F : Processor}
  {p q R U R' U' i A B : D}

theorem Source.enlarge (h : Source M R U i A)
    (r : sub M.mem R R') (s : sub M.mem U U') : Source M R' U' i A := by
  constructor
  · intro j m
    obtain ⟨z,l,t,g⟩ := h.1 j m
    exact ⟨z,s _ l,t.up r,g⟩
  · intro x m
    obtain ⟨j,v,z,l,t,g⟩ := h.2 x m
    exact ⟨j,v,z,s _ l,t.up r,g⟩

theorem Record.enlarge (h : F.Record M p q R U) {x : D} (m : M.mem x R)
    (r : sub M.mem R R') (s : sub M.mem U U') :
    ∃ i, M.mem i U' ∧ ∃ B, M.mem B U' ∧ ordered M.mem x i B ∧
    ∃ A, M.mem A U' ∧ Source M R' U' i A ∧ ∃ W, M.mem W U' ∧ F.relates M p q A B W := by
  obtain ⟨j,a,z,b,c,d,g,t,w,u,v⟩ := h _ m
  exact ⟨j,s _ a,z,s _ b,c,d,s _ g,t.enlarge r s,w,s _ u,v⟩

def dElement : Defines .bounded (n := 4) (fun _ N ρ =>
    ∃ j, N.mem j (ρ 1) ∧ ∃ b, N.mem b (ρ 2) ∧ row N.mem (ρ 3) j b ∧ N.mem (ρ 0) b) := by
  repeat' first | apply dRow | formula_step

def dUsable (F : Processor) : Defines .bounded (n := 4)
    (fun _ N ρ => ∃ Z, N.mem Z (ρ 1) ∧ ∃ R, N.mem R Z ∧ ∃ U, N.mem U Z ∧
     F.Record N (ρ 2) (ρ 3) R U ∧ N.mem (ρ 0) R) := by
  repeat' first | apply F.onRecord | formula_step

variable (k : KPRules M) (e : Extensional M)
include k e

theorem assemble (h : ∀ j, M.mem j i → ∃ Z, F.Ready M p q j Z) :
    ∃ R U, F.Record M p q R U ∧ ∀ j, M.mem j i → ∃ B, M.mem B U ∧ row M.mem R j B := by
  obtain ⟨L,l⟩ := F.dReady.col k e (cons p (one q)) i h
  obtain ⟨H,v⟩ := k.union L
  obtain ⟨U,f⟩ := k.union H
  obtain ⟨R,r⟩ := F.dUsable.sep k e (cons L (cons p (one q))) U
  have up {Z T V : D} (m : M.mem Z L) (a : M.mem T Z) (b : M.mem V Z)
      (s : F.Record M p q T V) : sub M.mem T R :=
    fun t u => (r t).mpr ⟨f _ (v _ m _ a) _ u,Z,m,T,a,V,b,s,u⟩
  refine ⟨R,U,?_,?_⟩
  · intro t a
    obtain ⟨_,Z,m,T,n,V,g,s,u⟩ := (r _).mp a
    exact s.enlarge u (up m n g s) (f _ (v _ m _ g))
  · intro j m
    obtain ⟨Z,g,T,n,V,d,s,B,hb,b⟩ := l _ m
    exact ⟨B,f _ (v _ g _ d) _ hb,b.up (up g n d s)⟩

theorem joins (a : ∀ j, M.mem j i → ∃ B, M.mem B U ∧ row M.mem R j B) :
    ∃ A, Source M R U i A := by
  obtain ⟨v,h⟩ := k.union U
  obtain ⟨A,r⟩ := dElement.sep k e (cons i (cons U (one R))) v
  refine ⟨A,?_,fun z m => ((r z).mp m).2⟩
  intro j m
  obtain ⟨B,s,g⟩ := a j m
  exact ⟨B,s,g,fun z t => (r z).mpr ⟨h _ s _ t,j,m,B,s,g,t⟩⟩

theorem extend (r : F.Record M p q R U) (s : Source M R U i A)
    (t : F.Gives M p q A B) : ∃ Z, F.Ready M p q i Z := by
  obtain ⟨W,g⟩ := t
  let H := Horn.modelStock k
  let T := H.mkPair i B
  obtain ⟨S,u,v,f⟩ := Seven.Recode.add (kp_valid k) e R T
  let X := H.finite [i,B,A,W]
  obtain ⟨V,l⟩ := union_two (kp_valid k) e U X
  have inc : sub M.mem U V := fun _ m => (l _).mpr (.inl m)
  have m {x : D} (a : x ∈ [i,B,A,W]) : M.mem x V := (l _).mpr (.inr (H.member a))
  exact ⟨H.finite [S,V],S,(H.two _ _).1,V,(H.two _ _).2.1,
    fun x a => by
      rcases f x a with c | rfl
      · exact r.enlarge c u inc
      exact ⟨i,m (.head _),B,m (.tail _ (.head _)),H.paired _ _,
        A,m (.tail _ (.tail _ (.head _))),s.enlarge u inc,W,m (by simp),g⟩,
    B,m (by simp),T,v,H.paired _ _⟩

theorem total (l : F.Law M p q) : ∀ i, ∃ Z, F.Ready M p q i Z := by
  apply F.dTotal.induction k e (cons p (one q))
  intro i ih
  obtain ⟨R,U,r,h⟩ := assemble k e ih
  obtain ⟨A,s⟩ := joins k e h
  obtain ⟨B,v⟩ := l.total A
  exact extend k e r s v

theorem existsOutput (l : F.Law M p q) (i : D) : ∃ B, F.Output M p q i B := by
  obtain ⟨_,R,_,U,_,r,B,_,b⟩ := total k e l i
  exact ⟨B,R,U,r,b⟩

end MahloDomains.Godel.Processor

/-!
# Determinacy and the recursion equation

The induction quantifies over two arbitrary outputs at a given index.
The inputs in their certificates agree by the induction hypothesis, and
the local operation determines the common output.
-/
namespace MahloDomains.Godel.Processor
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {F : Processor}
  {p q R U i j A B C w z : D}

theorem Input.child (s : F.Input M p q i A) (l : M.mem j i) :
    ∃ B, F.Output M p q j B ∧ sub M.mem B A := by
  obtain ⟨R,U,r,h⟩ := s
  obtain ⟨b,_,t,c⟩ := h.1 _ l
  exact ⟨b,⟨R,U,r,t⟩,c⟩

theorem Input.fromChild (s : F.Input M p q i A) (l : M.mem z A) :
    ∃ j, M.mem j i ∧ ∃ B, F.Output M p q j B ∧ M.mem z B := by
  obtain ⟨R,U,r,h⟩ := s
  obtain ⟨j,v,b,_,t,c⟩ := h.2 _ l
  exact ⟨j,v,b,⟨R,U,r,t⟩,c⟩

variable (e : Extensional M)
include e

theorem Output.source (s : F.Output M p q i B) : ∃ A, F.Input M p q i A ∧ F.Gives M p q A B := by
  obtain ⟨R,U,r,t,l,u⟩ := s
  obtain ⟨j,_,b,_,v,a,_,h,w,_,g⟩ := r _ l
  obtain ⟨rfl,rfl⟩ := unpair e u v
  exact ⟨a,⟨R,U,r,h⟩,w,g⟩

theorem agree (f : ∀ j, M.mem j i → ∀ B C, F.Output M p q j B → F.Output M p q j C → B = C)
    (s : F.Input M p q i A) (t : F.Input M p q i B) : A = B := by
  have sub' {a b} (x : F.Input M p q i a) (y : F.Input M p q i b) : sub M.mem a b := by
    intro z m
    obtain ⟨j,u,c,g,d⟩ := x.fromChild m
    obtain ⟨l,h,w⟩ := y.child u
    exact w _ (f j u _ _ g h ▸ d)
  exact e _ _ fun _ => ⟨sub' s t _,sub' t s _⟩

variable (k : KPRules M) (l : F.Law M p q)
include k l

theorem deterministic : ∀ i B C, F.Output M p q i B → F.Output M p q i C → B = C := by
  apply F.dDeterminate.induction k e (cons p (one q))
  intro i ih b c s t
  obtain ⟨a,a',g⟩ := Output.source e s
  obtain ⟨v,v',h⟩ := Output.source e t
  obtain rfl := agree e ih a' v'
  exact l.unique g h

theorem Input.unique (s : F.Input M p q i A) (t : F.Input M p q i B) : A = B :=
  agree e (fun j _ => deterministic e k l j) s t

theorem existsInput (i : D) : ∃ A, F.Input M p q i A := by
  obtain ⟨B,g⟩ := existsOutput k e l i
  obtain ⟨A,h,_⟩ := g.source e
  exact ⟨A,h⟩

theorem Input.result (s : F.Input M p q i A) (t : F.Output M p q i B) :
    F.Gives M p q A B := by
  obtain ⟨a,g,f⟩ := t.source e
  exact g.unique e k l s ▸ f

theorem Input.equation (s : F.Input M p q i A) (t : F.Gives M p q A B) :
    F.Output M p q i B := by
  obtain ⟨b,h⟩ := existsOutput k e l i
  exact l.unique (s.result e k l h) t ▸ h

theorem Input.below (s : F.Input M p q i A) (g : M.mem j i) (t : F.Output M p q j B) :
    sub M.mem B A := by
  obtain ⟨b,h,u⟩ := s.child g
  exact deterministic e k l _ _ _ h t ▸ u

theorem Input.read (s : F.Input M p q i A) (z : D) :
    M.mem z A ↔ ∃ j, M.mem j i ∧ ∃ B, F.Output M p q j B ∧ M.mem z B :=
  ⟨s.fromChild,by rintro ⟨j,m,b,h,g⟩; exact s.below e k l m h _ g⟩

theorem Input.mono (s : F.Input M p q i A) (t : F.Input M p q j B) (h : sub M.mem i j) :
    sub M.mem A B := by
  intro z m
  obtain ⟨a,u,c,g,d⟩ := s.fromChild m
  exact t.below e k l (h _ u) g _ d

end MahloDomains.Godel.Processor

/-!
# Finite stages and their external induction principle

Closure under one use of a binary operation holds in every model. The
reverse induction on arbitrary external predicates is used only when
the internal integers are externally well-founded.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w : D}

def Standard (M : Model D) (w : D) := ∀ x, M.mem x w → Acc M.mem x

theorem includeStandard (h : WellFounded M.mem) (w : D) : Standard M w :=
  fun _ _ => h.apply _

namespace Processor
variable {F : Processor} {p q R U i j A B C x y z Z : D}

def Certificate (F : Processor) (M : Model D) (p q i A Z : D) :=
  ∃ R, M.mem R Z ∧ ∃ U, M.mem U Z ∧ F.Record M p q R U ∧ Source M R U i A

def dCertificate (F : Processor) : Defines .bounded (n := 5)
    (fun _ M ρ => F.Certificate M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  unfold Certificate
  repeat' first | apply F.onRecord | apply onSource | formula_step

def checked (F : Processor) {a b c d g : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index c) (l : Formula.Index d) (s : Formula.Index g) :
    Defines .bounded (n := n) (fun D N ρ =>
      F.Certificate N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ) (g D N ρ)) :=
  at5 (P := fun _ => F.Certificate) F.dCertificate i j k l s

theorem Certificate.input (r : F.Certificate M p q i A Z) : F.Input M p q i A := by
  obtain ⟨R,_,U,_,a,b⟩ := r
  exact ⟨R,U,a,b⟩

theorem Input.certify (k : KPRules M) (r : F.Input M p q i A) :
    ∃ Z, F.Certificate M p q i A Z := by
  obtain ⟨R,U,a,b⟩ := r
  obtain ⟨Z,u,v⟩ := k.pair R U
  exact ⟨Z,R,u,U,v,a,b⟩

theorem Input.externalInduction (e : Extensional M) (h : Standard M w)
    (r : F.Input M p q w A) {P : D → Prop}
    (step : ∀ a b, F.Gives M p q a b → (∀ x, M.mem x a → P x) → ∀ y, M.mem y b → P y) :
    ∀ z, M.mem z A → P z := by
  have go (j : D) (g : Acc M.mem j) : ∀ b, F.Output M p q j b → ∀ z, M.mem z b → P z := by
    induction g with
    | intro j _ ih =>
      intro b s
      obtain ⟨a,u,v⟩ := s.source e
      apply step a b v
      intro x m
      obtain ⟨i,l,c,r,t⟩ := u.fromChild m
      exact ih i l c r _ t
  intro z m
  obtain ⟨i,l,c,r,t⟩ := r.fromChild m
  exact go i (h _ l) c r _ t

variable (k : KPRules M) (e : Extensional M) (l : F.Law M p q) (o : Origin.Omega M w)
include k e l o

theorem Input.stage (r : F.Input M p q w A) (x y : D) (a : M.mem x A) (b : M.mem y A) :
    ∃ u v, F.Gives M p q u v ∧ M.mem x u ∧ M.mem y u ∧ sub M.mem v A := by
  obtain ⟨i,m,c,f,s⟩ := r.fromChild a
  obtain ⟨j,n,d,g,t⟩ := r.fromChild b
  have big : ∃ z, M.mem z w ∧ M.mem i z ∧ M.mem j z := by
    rcases Origin.compare k e i j (o.1.1.lower m) (o.1.1.lower n) with h|h|h
    · obtain ⟨z,v,p⟩ := o.1.2.2 j n
      exact ⟨z,v,(o.1.1.lower v).1 _ p _ h,p⟩
    · obtain ⟨z,v,p⟩ := o.1.2.2 j n
      exact ⟨z,v,h.symm ▸ p,p⟩
    · obtain ⟨z,v,p⟩ := o.1.2.2 i m
      exact ⟨z,v,p,(o.1.1.lower v).1 _ p _ h⟩
  obtain ⟨z,v,a',b'⟩ := big
  obtain ⟨V,d',w'⟩ := r.child v
  obtain ⟨U,c',g'⟩ := d'.source e
  exact ⟨U,V,g',c'.below e k l a' f _ s,c'.below e k l b' g _ t,w'⟩

omit k l in
theorem Input.seed (r : F.Input M p q w A)
    (t : ∀ u v, F.Gives M p q u v → M.mem z v) : M.mem z A := by
  obtain ⟨x,m⟩ := o.1.2.1
  obtain ⟨V,d',w'⟩ := r.child m
  obtain ⟨U,_,g'⟩ := d'.source e
  exact w' _ (t U V g')

theorem Input.binary (r : F.Input M p q w A) (a : M.mem x A) (b : M.mem y A)
    (t : ∀ u v, F.Gives M p q u v → M.mem x u → M.mem y u → M.mem z v) : M.mem z A := by
  obtain ⟨u,v,g,f,d,h⟩ := r.stage k e l o x y a b
  exact h _ (t u v g f d)

end Processor
end MahloDomains.Godel

/-!
# Exact images for finite lists of binary operations

Two bounded collections give an upper bound for the image of a product.
The final separation retains exactly the generated outputs. We use the
five arguments of a processor here as two parameters, two inputs and an
output, so that the local definition of each binary map stays bounded.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}
    {F : Processor} {p q A B U V x y z : D} {L : List Processor}

structure Binary (F : Processor) (M : Model D) (p q : D) : Prop where
  total : ∀ x y, ∃ z, F.relates M p q x y z
  unique : ∀ {x y z t}, F.relates M p q x y z → F.relates M p q x y t → z = t

def Hit (F : Processor) (M : Model D) (p q A B U : D) :=
  ∀ x, M.mem x A → ∀ y, M.mem y B → ∃ z, M.mem z U ∧ F.relates M p q x y z

def Generated (L : List Processor) (M : Model D) (p q A B z : D) :=
  ∃ F ∈ L, ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ F.relates M p q x y z

def Bound (L : List Processor) (M : Model D) (p q A B U : D) :=
  ∀ F ∈ L, Hit F M p q A B U

def Image (L : List Processor) (M : Model D) (p q A B U : D) :=
  Bound L M p q A B U ∧ ∀ z, M.mem z U → Generated L M p q A B z

def Regular (L : List Processor) (M : Model D) (p q : D) :=
  ∀ F ∈ L, Binary F M p q

def dPartial (F : Processor) : Defines .bounded (n := 5)
    (fun _ M ρ => ∀ y, M.mem y (ρ 2) → ∃ z, M.mem z (ρ 0) ∧
      F.relates M (ρ 3) (ρ 4) (ρ 1) y z) := by
  repeat' first | apply F.check | formula_step

def dPoint (F : Processor) : Defines .bounded (n := 5)
    (fun _ M ρ => F.relates M (ρ 3) (ρ 4) (ρ 2) (ρ 1) (ρ 0)) := by
  repeat' first | apply F.check | formula_step

def dGenerated (L : List Processor) : Defines .bounded (n := 5)
    (fun _ M ρ => Generated L M (ρ 3) (ρ 4) (ρ 1) (ρ 2) (ρ 0)) := by
  cases L with
  | nil =>
    have h : Defines .bounded (n := 5) (fun _ _ ρ => ¬ ρ 0 = ρ 0) := by compile_formula
    exact h.change fun _ _ _ => by simp [Generated]
  | cons f l =>
    have ih := dGenerated l
    have t : Defines .bounded (n := 5)
        (fun _ M ρ => ∃ x, M.mem x (ρ 1) ∧ ∃ y, M.mem y (ρ 2) ∧
          f.relates M (ρ 3) (ρ 4) x y (ρ 0)) := by
      repeat' first | apply f.check | formula_step
    refine (t.disj ih).change ?_
    intro D M _ ρ
    simp only [Generated,List.mem_cons]
    constructor
    · rintro (m|⟨g,l',v⟩)
      · exact ⟨f,.inl rfl,m⟩
      · exact ⟨g,.inr l',v⟩
    rintro ⟨g,(rfl|u),h⟩
    · exact .inl h
    · exact .inr ⟨g,u,h⟩

def onGenerated (L : List Processor) {a b c d g : Val n} (i : Formula.Index a)
    (j : Formula.Index b) (k : Formula.Index c) (l : Formula.Index d) (s : Formula.Index g) :
    Defines .bounded (n := n) (fun D N ρ =>
      Generated L N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ) (g D N ρ)) := by
  let t : Defines .bounded (n := 5)
      (fun _ M ρ => Generated L M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) :=
    (dGenerated L).place (cons 4 (cons 2 (cons 3 (cons 0 (one 1)))))
  exact at5 (P := fun _ => Generated L) t i j k l s

def dBound (L : List Processor) : Defines .bounded (n := 5)
    (fun _ M ρ => Bound L M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  cases L with
  | nil =>
    have h : Defines .bounded (n := 5) (fun _ _ ρ => ρ 0 = ρ 0) := by compile_formula
    exact h.change fun _ _ _ => by simp [Bound]
  | cons f l =>
    have ih := dBound l
    have t : Defines .bounded (n := 5)
        (fun _ M ρ => Hit f M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
      unfold Hit
      repeat' first | apply f.check | formula_step
    exact (t.conj ih).change fun _ _ _ => by simp [Bound]

def dImage (L : List Processor) : Defines .bounded (n := 5)
    (fun _ M ρ => Image L M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  apply Defines.conj (dBound L)
  repeat' first | apply onGenerated L | formula_step

def onImage (L : List Processor) {a b c d g : Val n} (i : Formula.Index a)
    (j : Formula.Index b) (k : Formula.Index c) (l : Formula.Index d) (s : Formula.Index g) :
    Defines .bounded (n := n) (fun D N ρ =>
      Image L N (a D N ρ) (b D N ρ) (c D N ρ) (d D N ρ) (g D N ρ)) :=
  at5 (P := fun _ => Image L) (dImage L) i j k l s

theorem Hit.up (h : Hit F M p q A B U) (v : sub M.mem U V) : Hit F M p q A B V := by
  intro a x b y
  obtain ⟨z,g,r⟩ := h a x b y
  exact ⟨z,v _ g,r⟩

theorem Image.apply (d : Regular L M p q) (h : Image L M p q A B U)
    (f : F ∈ L) (a : M.mem x A) (b : M.mem y B) (c : F.relates M p q x y z) : M.mem z U := by
  obtain ⟨z',l,t⟩ := h.1 F f x a y b
  exact (d F f).unique t c ▸ l

theorem Image.read (d : Regular L M p q) (h : Image L M p q A B U) :
    M.mem z U ↔ Generated L M p q A B z := by
  refine ⟨h.2 z,?_⟩
  rintro ⟨F,f,x,a,y,b,c⟩
  exact h.apply d f a b c

theorem Image.unique (e : Extensional M) (d : Regular L M p q) (h : Image L M p q A B U)
    (g : Image L M p q A B V) : U = V :=
  e _ _ fun _ => (h.read d).trans (g.read d).symm

variable (k : KPRules M) (e : Extensional M)
include k e

theorem Binary.bound (d : Binary F M p q) (A B : D) : ∃ U, Hit F M p q A B U := by
  have t (x : D) (_ : M.mem x A) : ∃ V, ∀ y, M.mem y B →
      ∃ z, M.mem z V ∧ F.relates M p q x y z :=
    (dPoint F).col k e (cons x (cons p (one q))) B (fun y _ => d.total x y)
  obtain ⟨W,g⟩ := (dPartial F).col k e (cons B (cons p (one q))) A t
  obtain ⟨U,v⟩ := k.union W
  refine ⟨U,fun a x b y => ?_⟩
  obtain ⟨V,l,h⟩ := g a x
  obtain ⟨z,r,m⟩ := h _ y
  exact ⟨z,v _ l _ r,m⟩

theorem Regular.bound (d : Regular L M p q) (A B : D) : ∃ U, Bound L M p q A B U := by
  induction L with
  | nil => exact ⟨A,by simp [Bound]⟩
  | cons f l ih =>
    obtain ⟨U,a⟩ := (d f (.head _)).bound k e A B
    obtain ⟨V,b⟩ := ih (fun j m => d j (.tail _ m))
    obtain ⟨Y,y⟩ := union_two (kp_valid k) e U V
    refine ⟨Y,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|h
    · exact a.up fun _ g => (y _).mpr (.inl g)
    exact (b j h).up fun _ g => (y _).mpr (.inr g)

theorem Regular.image (d : Regular L M p q) (A B : D) : ∃ U, Image L M p q A B U := by
  obtain ⟨V,b⟩ := d.bound k e A B
  obtain ⟨U,u⟩ := (dGenerated L).sep k e (cons A (cons B (cons p (one q)))) V
  refine ⟨U,?_,fun _ m => ((u _).mp m).2⟩
  intro f m a x v y
  obtain ⟨z,s,t⟩ := b _ m _ x _ y
  exact ⟨z,(u _).mpr ⟨s,f,m,_,x,_,y,t⟩,t⟩

end MahloDomains.Godel

/-!
# Finite lists over a set

No global set of terms is needed. At the first application of finite
iteration, a pair extends an earlier list, and the empty list is inserted
at each step. The length predicate below is entirely external.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X A B C T x y z t : D}

def Pad (M : Model D) (A B : D) :=
  sub M.mem A B ∧ (∃ z, M.mem z B ∧ empty M.mem z) ∧
    ∀ z, M.mem z B → M.mem z A ∨ empty M.mem z

def dPad : Defines .bounded (n := 2) (fun _ M ρ => Pad M (ρ 0) (ρ 1)) := by
  unfold Pad sub
  repeat' first | apply Seven.Recode.dEmpty | formula_step

def onPad {a b : Val n} (i : Formula.Index a) (j : Formula.Index b) :
    Defines .bounded (n := n) (fun D M ρ => Pad M (a D M ρ) (b D M ρ)) :=
  at2 (P := fun _ => Pad) dPad i j

theorem voidEq (e : Extensional M) (a : empty M.mem x) (b : empty M.mem y) : x = y :=
  rep e (empty_same a b)

theorem Pad.read (e : Extensional M) (h : Pad M A B) :
    M.mem z B ↔ M.mem z A ∨ empty M.mem z := by
  refine ⟨h.2.2 z,Or.rec (h.1 z) ?_⟩
  intro g
  obtain ⟨_,l,s⟩ := h.2.1
  exact voidEq e s g ▸ l

theorem Pad.unique (e : Extensional M) (h : Pad M A B) (g : Pad M A C) : B = C :=
  e _ _ fun _ => (h.read e).trans (g.read e).symm

theorem pad (k : KPRules M) (e : Extensional M) (A : D) : ∃ B, Pad M A B := by
  let S := Horn.modelStock k
  obtain ⟨B,u,v,b⟩ := Seven.Recode.add (kp_valid k) e A (S.finite [])
  exact ⟨B,u,⟨_,v,S.void⟩,fun z m => (b z m).imp_right (by rintro rfl; exact S.void)⟩

def pairing : Processor where
  relates M _ _ x y z := ordered M.mem z x y
  bounded := by repeat' first | apply dOrdered | formula_step

def prependStep : Processor where
  relates M X q A B W := Image [pairing] M X q X A W ∧ Pad M W B
  bounded := by repeat' first | apply onImage [pairing] | apply onPad | formula_step

def Tuples (M : Model D) (w X T : D) := prependStep.Input M X X w T

def Spells (M : Model D) : {n : Nat} → (Fin n → D) → D → Prop
  | 0, _, t => empty M.mem t
  | _+1, ρ, t => ∃ r, Spells M (ρ ∘ Fin.succ) r ∧ ordered M.mem t (ρ 0) r

theorem Spells.push {ρ : Fin n → D} (h : Spells M ρ t)
    (a : ordered M.mem z x t) : Spells M (cons x ρ) z :=
  ⟨t,h,a⟩

theorem existsList (k : KPRules M) (ρ : Fin n → D) : ∃ t, Spells M ρ t := by
  let H := Horn.modelStock k
  induction n with
  | zero => exact ⟨_,H.void⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih (ρ ∘ Fin.succ)
    exact ⟨_,r,h,H.paired _ _⟩

theorem Spells.unique (e : Extensional M) {ρ : Fin n → D} (h : Spells M ρ x)
    (g : Spells M ρ y) : x = y := by
  induction n generalizing x y with
  | zero => exact voidEq e h g
  | succ n ih =>
    obtain ⟨r,u,v⟩ := h
    obtain ⟨s,o,l⟩ := g
    obtain rfl := ih u o
    exact pair_unique e v l

theorem Spells.peel {ρ : Fin n → D} (h : Spells M (cons x ρ) t) :
    ∃ r, Spells M ρ r ∧ ordered M.mem t x r := h

theorem Spells.cons_iff (e : Extensional M) {ρ : Fin n → D}
    (h : Spells M ρ t) : Spells M (cons x ρ) z ↔ ordered M.mem z x t := by
  refine ⟨?_,h.push⟩
  intro p
  obtain ⟨r,l,b⟩ := p.peel
  exact l.unique e h ▸ b

variable (k : KPRules M) (e : Extensional M)
include k e

theorem paired (X q : D) : Regular [pairing] M X q := by
  intro F f
  obtain rfl := List.mem_singleton.mp f
  exact ⟨(kp_valid k).make_ordered,fun h g => pair_unique e h g⟩

theorem validPrefix (X : D) : prependStep.Law M X X := by
  constructor
  · intro A
    obtain ⟨W,h⟩ := (paired k e X X).image k e X A
    obtain ⟨B,p⟩ := pad k e W
    exact ⟨B,W,h,p⟩
  rintro A B C ⟨V,h,p⟩ ⟨W,g,r⟩
  obtain rfl := h.unique e (paired k e X X) g
  exact p.unique e r

theorem tuples (w X : D) : ∃ T, Tuples M w X T :=
  Processor.existsInput e k (validPrefix k e X) w

theorem pieces (h : prependStep.Gives M X X A B) :
    M.mem z B ↔ (∃ x, M.mem x X ∧ ∃ t, M.mem t A ∧ ordered M.mem z x t) ∨ empty M.mem z := by
  obtain ⟨W,p,q⟩ := h
  rw [q.read e,p.read (paired k e X X)]
  simp only [Generated,List.mem_singleton,exists_eq_left]
  rfl

theorem Tuples.decompose (h : Tuples M w X T) (s : Standard M w) (m : M.mem z T) :
    ∃ n, ∃ ρ : Fin n → D, Members M X ρ ∧ Spells M ρ z := by
  refine Processor.Input.externalInduction e s h
    (P := fun z => ∃ n, ∃ ρ : Fin n → D, Members M X ρ ∧ Spells M ρ z) ?_ z m
  intro A B b ih v g
  rcases (pieces k e b).mp g with ⟨a,l,t,u,j⟩|r
  · obtain ⟨n,ρ,d,o⟩ := ih _ u
    exact ⟨n+1,cons a ρ,fun i => Fin.cases l d i,o.push j⟩
  exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,r⟩

variable (o : Origin.Omega M w)
include o

theorem Tuples.nil (h : Tuples M w X T) (a : empty M.mem z) : M.mem z T :=
  Processor.Input.seed e o h fun _ _ u => (pieces k e u).mpr (.inr a)

theorem Tuples.add (h : Tuples M w X T) (s : M.mem x X) (u : M.mem t T)
    (a : ordered M.mem z x t) : M.mem z T :=
  Processor.Input.binary k e (validPrefix k e X) o h u u
    fun _ _ v d _ => (pieces k e v).mpr (.inl ⟨x,s,t,d,a⟩)

theorem Tuples.store (h : Tuples M w X T) {ρ : Fin n → D} (m : Members M X ρ)
    (s : Spells M ρ t) : M.mem t T := by
  induction n generalizing t with
  | zero => exact h.nil k e o s
  | succ n ih =>
    obtain ⟨r,u,j⟩ := s
    exact h.add k e o (m 0) (ih (fun i => m i.succ) u) j

end MahloDomains.Godel

/-!
# Finite generation of truth sets of assignments

Start with the empty predicate and close under a fixed finite list of
bounded tests. Each test generates a subset of the list universe. The
same construction will also cut the final unary subset of the base.
-/
namespace MahloDomains.Godel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {w X T P A B C R S r : D}
  {f : Processor} {L : List Processor}

def Slice (f : Processor) (M : Model D) (X T R S A : D) :=
  (∀ z, M.mem z A → M.mem z T ∧ f.relates M X T R S z) ∧
  ∀ z, M.mem z T → f.relates M X T R S z → M.mem z A

def slice (f : Processor) : Processor where
  relates := Slice f
  bounded := by
    unfold Slice
    repeat' first | apply f.check | formula_step

def operate (L : List Processor) : Processor where
  relates M X T A B W := Pad M A W ∧ Image (L.map slice) M X T W W B
  bounded := by repeat' first | apply onPad | apply onImage (L.map slice) | formula_step

def Predicates (L : List Processor) (M : Model D) (w X T P : D) :=
  (operate L).Input M X T w P

theorem Slice.iff (t : Slice f M X T R S A) :
    M.mem r A ↔ M.mem r T ∧ f.relates M X T R S r :=
  ⟨t.1 r,fun h => t.2 _ h.1 h.2⟩

theorem Slice.test (t : Slice f M X T R S A) (a : M.mem r T) :
    M.mem r A ↔ f.relates M X T R S r :=
  t.iff.trans ⟨And.right,fun b => ⟨a,b⟩⟩

theorem Slice.unique (e : Extensional M) (s : Slice f M X T R S A)
    (t : Slice f M X T R S B) : A = B :=
  e _ _ fun _ => s.iff.trans t.iff.symm

variable (k : KPRules M) (e : Extensional M)
include k e

theorem sliceExists (f : Processor) (X T R S : D) : ∃ A, Slice f M X T R S A := by
  have d : Defines .bounded (n := 5)
      (fun _ N ρ => f.relates N (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0)) := by
    repeat' first | apply f.check | formula_step
  obtain ⟨A,g⟩ := d.sep k e (cons X (cons T (cons R (one S)))) T
  exact ⟨A,fun _ h => (g _).mp h,fun _ h t => (g _).mpr ⟨h,t⟩⟩

theorem sliceRegular (L : List Processor) (X T : D) : Regular (L.map slice) M X T := by
  intro H h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  exact ⟨sliceExists k e f X T,fun a b => Slice.unique e a b⟩

theorem operates (L : List Processor) (X T : D) : (operate L).Law M X T := by
  constructor
  · intro v
    obtain ⟨W,h⟩ := pad k e v
    obtain ⟨Z,g⟩ := (sliceRegular k e L X T).image k e W W
    exact ⟨Z,W,h,g⟩
  rintro Z B C ⟨V,u,g⟩ ⟨W,v,h⟩
  obtain rfl := Pad.unique e u v
  exact Image.unique e (sliceRegular k e L X T) g h

theorem predicates (L : List Processor) (w X T : D) : ∃ P, Predicates L M w X T P :=
  Processor.existsInput e k (operates k e L X T) w

omit k in
theorem Predicates.induct (s : Standard M w) (h : Predicates L M w X T P)
    {Good : D → Prop} (base : ∀ z, empty M.mem z → Good z)
    (step : ∀ f, f ∈ L → ∀ A B, Good A → Good B →
      ∀ C, Slice f M X T A B C → Good C) : ∀ C, M.mem C P → Good C := by
  refine Processor.Input.externalInduction e s h (P := Good) ?_
  rintro U V ⟨Z,g,r⟩ ih C m
  obtain ⟨u,v,A,a,B,b,t⟩ := r.2 C m
  obtain ⟨f,u,rfl⟩ := List.mem_map.mp v
  have q {z} (l : M.mem z Z) := (g.2.2 z l).elim (ih z) (base z)
  exact step f u _ _ (q a) (q b) _ t

variable (o : Origin.Omega M w)
include o

theorem Predicates.initial (h : Predicates L M w X T P) (m : f ∈ L)
    (a : empty M.mem A) (t : Slice f M X T A A C) : M.mem C P := by
  apply Processor.Input.seed e o h
  rintro U V ⟨Z,g,r⟩
  have q := (Pad.read e g).mpr (Or.inr a)
  exact Image.apply (sliceRegular k e L X T) r (List.mem_map_of_mem m) q q t

theorem Predicates.step (h : Predicates L M w X T P) (m : f ∈ L)
    (a : M.mem A P) (b : M.mem B P) (t : Slice f M X T A B C) : M.mem C P := by
  apply Processor.Input.binary k e (operates k e L X T) o h a b
  rintro U V ⟨Z,g,r⟩ a' b'
  exact Image.apply (sliceRegular k e L X T) r (List.mem_map_of_mem m) (g.1 _ a') (g.1 _ b') t

theorem Predicates.build (h : Predicates L M w X T P) (m : f ∈ L)
    (a : M.mem A P) (b : M.mem B P) : ∃ C, M.mem C P ∧ Slice f M X T A B C := by
  obtain ⟨V,r⟩ := sliceExists k e f X T A B
  exact ⟨V,h.step k e o m a b r,r⟩

end MahloDomains.Godel

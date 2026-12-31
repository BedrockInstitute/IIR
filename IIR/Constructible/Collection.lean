module

public import IIR.Constructible.Reflection

@[expose] public section

set_option autoImplicit false

/-!
# The reflecting layer itself bounds the witnesses

We insert the collection input as an extra parameter. The smaller
target need not satisfy any axiom scheme. Its membership in the
original layer provides the witness required by collection there.
-/
namespace MahloDomains.Godel.Basic
open SetLogic Formula IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D} {n : Nat}

def restrictTo (A : F (n+2)) : F (n+3) := .or (.nmem 1 2) (ren (up (up Fin.succ)) A)

theorem read (A : F (n+2)) (ρ : Fin n → D) (a x y : D) :
    Sat M (cons y (cons x (cons a ρ))) (restrictTo A) ↔
      ¬ M.mem x a ∨ Sat M (cons y (cons x ρ)) A := by
  simp only [restrictTo,Sat,sat_ren,cons_up]
  rfl

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem collection (p : Basic M w α X) (l : Layer M w α X)
    (q : F (n+2)) (m : Matrix q) (ρ : Env M X n) :
    CanCollect (onDomain M X) (fun x y => Sat (onDomain M X) (cons y (cons x ρ)) q) := by
  intro a u
  have t := transitive k e o _ _ l
  let σ := Subtype.val ∘ ρ
  have abs (x y : {x // M.mem x X}) : Sat (onDomain M X) (cons y (cons x ρ)) q ↔
      Sat M (cons y.val (cons x.val σ)) q := by
    rw [boundedAt t m,Horn.cons_map,Horn.cons_map]
  have v : Members M X (cons a.val σ) :=
    Members.extend (ρ := σ) (fun j => (ρ j).property) a.property
  have g : Parameters.answers M X (restrictTo q) (cons a.val σ) := by
    intro x hx
    by_cases h : M.mem x a.val
    · obtain ⟨y,b⟩ := u ⟨x,hx⟩ h
      exact ⟨y.val,y.property,(read ..).mpr (.inr ((abs _ _).mp b))⟩
    exact ⟨x,hx,(read ..).mpr (.inl h)⟩
  have d : Matrix (restrictTo q) := .either .negated (m.rename _)
  obtain ⟨β,r,Y,b,f,s⟩ := p.2 _ d _ v g
  have j := l.below k e o b r
  refine ⟨⟨Y,j⟩,fun x hx => ?_⟩
  obtain ⟨y,h,hq⟩ := s x.val (transitive k e o _ _ b (f 0) hx)
  exact ⟨⟨y,t j h⟩,h,(abs x _).mpr (((read ..).mp hq).resolve_left (fun no => no hx))⟩

theorem admissible (p : Basic M w α X) (t : Origin.Ordinal M α)
    (l : Layer M w α X) : Admissible M w α X := by
  have tr := transitive k e o _ _ l
  have em := ext_domain e tr
  have f : Models M Floor.Theory := fun _ a => ((kp_rules M).mpr k) (Floor.included a)
  exact ⟨t,l,tr,(kp_rules _).mpr
    ⟨fun x y _ eq => em x y eq ▸ id,p.pair k e o l,p.unionBound k e o l,
      p.infinity k e o t l,fun B => Floor.inheritAll f tr B,
      fun B => p.separation k e o l B,fun B => p.collection k e o l B⟩⟩

end MahloDomains.Godel.Basic

/-!
# A cofinal sequence of genuine transitions inside a model

At the model's own ω, take the union of the earlier outputs. Every
ordinal of this union is passed by the input and then the output of
one of the transitions, both strictly below the union.
-/
namespace MahloDomains.Godel.Processor
open SetLogic Seven.Graph
variable {D : Type} {M : Model D} {w i j A B p q α : D} {F : Processor}

structure Advances (F : Processor) (M : Model D) (p q : D) : Prop where
  law : F.Law M p q
  ordinal : ∀ {A B}, F.Gives M p q A B → Origin.Ordinal M B
  grows : ∀ {A B}, F.Gives M p q A B → Origin.Ordinal M A → M.mem A B

def Sequence (F : Processor) (M : Model D) (p q α : D) :=
  Origin.Limit M α ∧ ∀ ξ, M.mem ξ α → ∃ i, M.mem i α ∧ M.mem ξ i ∧
    ∃ j, M.mem j α ∧ F.Gives M p q i j

variable (e : Extensional M) (u : F.Advances M p q)
include e u

theorem Output.ordinal (s : F.Output M p q i B) : Origin.Ordinal M B := by
  obtain ⟨_,_,g⟩ := s.source e
  exact u.ordinal g

variable (k : KPRules M)
include k

theorem Input.ordinal (s : F.Input M p q i A) : Origin.Ordinal M A := by
  constructor
  · intro x m y h
    obtain ⟨j,r,B,t,g⟩ := s.fromChild m
    exact s.below e k u.law r t _ ((t.ordinal e u).1 _ g _ h)
  intro x m
  obtain ⟨j,_,B,t,g⟩ := s.fromChild m
  exact (t.ordinal e u).2 _ g

theorem Output.strict (s : F.Output M p q i B) (l : M.mem i j)
    (t : F.Output M p q j A) : M.mem B A := by
  obtain ⟨Y,v,g⟩ := t.source e
  have c := v.ordinal e u k
  have m := u.grows g c
  rcases Origin.compare k e _ _ (s.ordinal e u) c with a|a|a
  · exact (t.ordinal e u).1 _ m _ a
  · exact a.symm ▸ m
  exact (Origin.no_self k e _ (v.below e k u.law l s _ a)).elim

theorem Input.sequence (d : Origin.Limit M i) (s : F.Input M p q i α) :
    F.Sequence M p q α := by
  have step (ξ : D) (h : M.mem ξ α) :
      ∃ j, M.mem j α ∧ M.mem ξ j ∧ ∃ z, M.mem z α ∧ F.Gives M p q j z := by
    obtain ⟨b,g,B,r,t⟩ := s.fromChild h
    obtain ⟨c,v,m⟩ := d.2.2 _ g
    obtain ⟨C,y,l⟩ := s.child v
    obtain ⟨j,o,f⟩ := y.source e
    obtain ⟨a,w,p'⟩ := d.2.2 _ v
    obtain ⟨A,q',a'⟩ := s.child w
    exact ⟨j,l _ (u.grows f (o.ordinal e u k)),o.below e k u.law m r _ t,
      C,a' _ (y.strict e u k p' q'),f⟩
  obtain ⟨b,g⟩ := d.2.1
  obtain ⟨B,r,t⟩ := s.child g
  obtain ⟨Y,v,m⟩ := r.source e
  refine ⟨⟨s.ordinal e u k,⟨Y,t _ (u.grows m (v.ordinal e u k))⟩,?_⟩,step⟩
  intro ξ h
  obtain ⟨j,g,a,_⟩ := step ξ h
  exact ⟨j,g,a⟩

theorem orbit (d : Origin.Limit M i) : ∃ α, F.Sequence M p q α := by
  obtain ⟨α,s⟩ := existsInput e k u.law i
  exact ⟨α,s.sequence e u k d⟩

end MahloDomains.Godel.Processor

/-!
# Measuring one reflected question with true Gödel levels

The least later layer containing p and supplying answers on a given
earlier layer is defined over a model of KP + V=L. Its graph has one
unbounded existential witness and a bounded check.
-/
namespace MahloDomains.Godel.Cost
open SetLogic Formula Seven.Graph Seven.Recode Processor
open Graphs (Meeting onMeeting)
variable {D : Type} {M : Model D} {w p ξ η X Y R U : D} {A : F 3}

def Enough (A : F 3) (M : Model D) (w p ξ η : D) :=
  Origin.Ordinal M η ∧ M.mem ξ η ∧
    ∃ X Y, Layer M w ξ X ∧ Layer M w η Y ∧ Meeting A M p X Y

def First (A : F 3) (M : Model D) (w p ξ η : D) :=
  Enough A M w p ξ η ∧ ∀ γ, M.mem γ η → ¬ Enough A M w p ξ γ

def Packet (A : F 3) (M : Model D) (w p ξ η z : D) :=
  Origin.Ordinal M η ∧ M.mem ξ η ∧
  ∃ R, M.mem R z ∧ ∃ U, M.mem U z ∧ defineStep.Record M w w R U ∧
  ∃ Y, M.mem Y z ∧ Source M R U η Y ∧
  ∃ X, M.mem X U ∧ Source M R U ξ X ∧ Meeting A M p X Y ∧
    ∀ γ, M.mem γ η → M.mem ξ γ →
      ∀ V, M.mem V U → Source M R U γ V → ¬ Meeting A M p X V

def dEnough (f : Matrix A) : Defines .unbounded (n := 4)
    (fun _ M ρ => Enough A M (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Enough
  repeat' first | apply Origin.atOrdinal | apply onLayer |
    (apply Defines.weaken; apply onMeeting f) | formula_step

def dPacket (f : Matrix A) : Defines .bounded (n := 5)
    (fun _ M ρ => Packet A M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  unfold Packet
  repeat' first | apply Origin.atOrdinal | apply defineStep.onRecord | apply onSource |
    apply onMeeting f | formula_step

theorem earlier (e : Extensional M) (r : defineStep.Record M w w R U)
    (t : Source M R U η Y) (m : M.mem ξ η) :
    ∃ X, M.mem X U ∧ Source M R U ξ X := by
  obtain ⟨_,_,⟨b,j,h⟩,_⟩ := t.1 _ m
  obtain ⟨_,_,_,_,g,X,a,b,_⟩ := r _ j
  obtain ⟨rfl,rfl⟩ := unpair e h g
  exact ⟨X,a,b⟩

variable (k : KPRules M) (e : Extensional M)
include k e

theorem unique {ν : D} (s : First A M w p ξ η) (t : First A M w p ξ ν) : η = ν := by
  rcases Origin.compare k e η ν s.1.1 t.1.1 with h|h|h
  · exact (t.2 η h s.1).elim
  · exact h
  · exact (s.2 ν h t.1).elim

theorem certified : (∃ z, Packet A M w p ξ η z) ↔ First A M w p ξ η := by
  constructor
  · rintro ⟨_,o,m,R,_,U,_,r,Y,_,t,X,_,s,l,h⟩
    refine ⟨⟨o,m,X,Y,⟨R,U,r,s⟩,⟨R,U,r,t⟩,l⟩,?_⟩
    rintro γ v ⟨_,u,B,C,p',q',a⟩
    obtain ⟨V,j,b⟩ := earlier e r t v
    obtain rfl := p'.unique k e (show Layer M w ξ X from ⟨R,U,r,s⟩)
    obtain rfl := q'.unique k e (show Layer M w γ V from ⟨R,U,r,b⟩)
    exact h γ v u C j b a
  rintro ⟨⟨o,m,X,Y,s,⟨R,U,r,t⟩,l⟩,h⟩
  obtain ⟨B,j,b⟩ := earlier e r t m
  obtain rfl := Layer.unique k e (show Layer M w ξ B from ⟨R,U,r,b⟩) s
  let H := Horn.modelStock k
  let xs := [R,U,Y]
  refine ⟨H.finite xs,o,m,R,H.member (xs := xs) (.head _),
    U,H.member (xs := xs) (.tail _ (.head _)),r,
    Y,H.member (xs := xs) (.tail _ (.tail _ (.head _))),t,B,j,b,l,?_⟩
  exact fun γ v u V _ c a => h γ v ⟨o.lower v,u,B,V,s,⟨R,U,r,c⟩,a⟩

theorem select (o : Origin.Omega M w) (c : TrueIn M axiomL)
    (f : Matrix A) (t : Move.ForAll A M (one p)) (a : Origin.Ordinal M ξ) :
    ∃ η, First A M w p ξ η := by
  apply Origin.minimal k e (dEnough f) (cons ξ (cons p (one w)))
  obtain ⟨X,h⟩ := layers k e w ξ
  obtain ⟨B,b⟩ := k.col A f (one p) X (fun x _ => t x)
  let H := Horn.modelStock k
  let xs := [X,B,p]
  obtain ⟨η,g,Y,q,u⟩ := ((readL e).mp c (H.finite xs)).index k e o
  have tr := transitive k e o η Y q
  have m : M.mem ξ η :=
    (h.strict k e o q a g).mpr (tr u (H.member (xs := xs) (.head _)))
  refine ⟨η,g,m,X,Y,h,q,tr u (H.member (xs := xs) (.tail _ (.tail _ (.head _)))),?_⟩
  intro x l
  obtain ⟨y,r,t'⟩ := b x l
  exact ⟨y,tr (tr u (H.member (xs := xs) (.tail _ (.head _)))) r,t'⟩

end MahloDomains.Godel.Cost

/-!
# Reflection of ternary bounded tests

In KP + V=L the least-answer operation is total on ordinals. Its
orbit supplies one layer for the parameter and all its answers. No
admissibility assertion about that target is used.
-/
namespace MahloDomains.Godel.Cost
open SetLogic Formula Seven.Graph Seven.Recode Processor
variable {D : Type} {M : Model D} {w p ξ η X : D} {A : F 3}

def dispatch (f : Matrix A) : Processor where
  relates M w p ξ η z := (¬Origin.Ordinal M ξ ∧ η = w) ∨
    (Origin.Ordinal M ξ ∧ Packet A M w p ξ η z)
  bounded := by
    apply Defines.disj
    · repeat' first | apply Origin.atOrdinal | formula_step
    apply Defines.conj
    · apply Origin.atOrdinal
      formula_step
    exact dPacket f

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e

theorem value (f : Matrix A) (a : Origin.Ordinal M ξ) :
    (dispatch f).Gives M w p ξ η ↔ First A M w p ξ η := by
  rw [←certified k e]
  exact exists_congr fun _ =>
    ⟨fun r => (r.resolve_left (fun x => x.1 a)).2,fun r => .inr ⟨a,r⟩⟩

include o
theorem advances (c : TrueIn M axiomL) (f : Matrix A)
    (t : Move.ForAll A M (one p)) : (dispatch f).Advances M w p := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro ξ
    by_cases a : Origin.Ordinal M ξ
    · obtain ⟨η,u⟩ := select k e o c f t a
      exact ⟨η,(value k e f a).mpr u⟩
    exact ⟨w,w,.inl ⟨a,rfl⟩⟩
  · intro ξ η ν r s
    by_cases a : Origin.Ordinal M ξ
    · exact unique k e ((value k e f a).mp r) ((value k e f a).mp s)
    obtain ⟨_,r⟩ := r
    obtain ⟨_,s⟩ := s
    exact (r.resolve_right (fun h => a h.1)).2.trans
      (s.resolve_right (fun h => a h.1)).2.symm
  · rintro ξ η ⟨_,⟨_,rfl⟩|⟨_,u⟩⟩
    · exact o.1.1
    · exact u.1
  exact fun r a => ((value k e f a).mp r).1.2.1

theorem attainable (c : TrueIn M axiomL) (f : Matrix A) (t : Move.ForAll A M (one p)) :
    ∃ β, Origin.Limit M β ∧ ∃ B, Layer M w β B ∧ M.mem p B ∧
      Parameters.answers M B A (one p) := by
  obtain ⟨β,r,s⟩ := Processor.orbit e (advances k e o c f t) k o.1
  obtain ⟨B,b⟩ := layers k e w β
  have trans := transitive k e o _ _ b
  refine ⟨β,r,B,b,?_,?_⟩
  · obtain ⟨u,l⟩ := r.2.1
    obtain ⟨ξ,v,_,η,m,a⟩ := s u l
    obtain ⟨_,_,_,Y,_,g,h,_⟩ := ((value k e f (r.1.lower v)).mp a).1
    exact trans (b.below k e o g m) h
  intro x hx
  obtain ⟨γ,h,V,z,m⟩ := (b.limit k e o r _).mp hx
  obtain ⟨ξ,v,d,η,j,a⟩ := s γ h
  obtain ⟨_,_,X,Y,u,g,_,q⟩ := ((value k e f (r.1.lower v)).mp a).1
  obtain ⟨y,l,ans⟩ := q x (transitive k e o _ _ u (u.below k e o z d) m)
  exact ⟨y,trans (b.below k e o g j) l,ans⟩

end MahloDomains.Godel.Cost

/-!
# Unpacking an arbitrary parameter list in an unqualified target

The answer certificate is checked in the upper structure. The target
only needs to be transitive and contain the certificate. We do not
assume that it can construct its own truth tables.
-/
namespace MahloDomains.Godel.Cost
open SetLogic Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {w p B : D} {n : Nat} {A : F (n+2)} {ρ : Fin n → D}

theorem openPacket (k : KPRules M) (e : Extensional M)
    (t : Transitive M B) (m : M.mem p B) (h : Move.Program A M ρ p)
    (g : Parameters.answers M B Origin.δ (one p)) :
    Members M B ρ ∧ Parameters.answers M B A ρ := by
  obtain ⟨v,_⟩ := h.lower e t m
  obtain ⟨c,l,q,a,u⟩ := h
  refine ⟨v,fun x hx => ?_⟩
  obtain ⟨Y,b,d⟩ := g x hx
  obtain ⟨y,my,r⟩ := ((Origin.projection e u x Y).mp d).reply
  let s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  exact ⟨y,t b my,(s.reply_value e q a x y).mp r⟩

theorem lower (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
    (c : TrueIn M axiomL) (a : Matrix A) (h : Move.ForAll A M ρ) :
    ∃ β, Origin.Limit M β ∧ ∃ Y, Layer M w β Y ∧ Members M Y ρ ∧
      Parameters.answers M Y A ρ := by
  obtain ⟨z,u⟩ := Move.make k a ρ
  have t : Move.ForAll Origin.δ M (one z) := (u.eq k e).mpr h
  obtain ⟨β,r,Y,l,m,g⟩ := attainable k e o c Origin.bounded t
  exact ⟨β,r,Y,l,openPacket k e (transitive k e o _ _ l) m u g⟩

end MahloDomains.Godel.Cost

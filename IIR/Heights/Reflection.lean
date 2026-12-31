module

public import IIR.Heights.Ordinals

@[expose] public section

set_option autoImplicit false

/-!
# Certificates for existential formulas

We use pure syntax in negation normal form. The small structure need
not satisfy Collection in order to verify a supplied certificate.
-/
namespace MahloDomains.Block
open SetLogic

inductive Positive : {n : Nat} → F n → Prop where
  | base {n : Nat} {A : F n} : Matrix A → Positive A
  | meet {n : Nat} {A B : F n} : Positive A → Positive B → Positive (.and A B)
  | join {n : Nat} {A B : F n} : Positive A → Positive B → Positive (.or A B)
  | witness {n : Nat} {A : F (n+1)} : Positive A → Positive (.ex A)
  | bound {n : Nat} {x : Fin n} {A : F (n+1)} : Positive A → Positive (ball x A)

variable {n : Nat} {A B : F n} {i : Fin n}

theorem Positive.bex {A : F (n+1)} (h : Positive A) : Positive (SetLogic.bex i A) :=
  .witness (.meet (.base .pos) h)

theorem Positive.pure (h : Positive A) : Pure A := by
  induction h with
  | base m => exact m.pure
  | meet _ _ a b => exact .both a b
  | join _ _ a b => exact .join a b
  | witness _ a => exact .some a
  | bound _ a => exact .each (.join .negative a)

/-- Forward packing uses KP. Backward reading works in every model. -/
def Packet (A : F n) :=
  ∃ B : F (n+1), Matrix B ∧
    (∀ {D : Type} {M : Model D}, KPRules M → ∀ ρ, Sat M ρ A → ∃ y, Sat M (cons y ρ) B) ∧
    (∀ {D : Type} {M : Model D} (ρ : Fin n → D) (y : D), Sat M (cons y ρ) B → Sat M ρ A)

def inside (U : F (n+1)) : F (n+1) := bex 0 (ren (up Fin.succ) U)

def inside₂ (U : F (n+2)) : F (n+2) := bex 1 (ren (up (up Fin.succ)) U)

theorem checked {U : F (n+1)} (h : Matrix U) : Matrix (inside U) :=
  .some (h.rename _)

theorem checked₂ {U : F (n+2)} (h : Matrix U) : Matrix (inside₂ U) :=
  .some (h.rename _)

variable {D : Type} {M : Model D} {ρ : Fin n → D} {x z : D}

theorem inPacket {U : F (n+1)} :
    Sat M (cons z ρ) (inside U) ↔ ∃ y, M.mem y z ∧ Sat M (cons y ρ) U := by
  simp only [inside,sat_bex,sat_ren,cons_up]
  rfl

theorem inPacket₂ {U : F (n+2)} :
    Sat M (cons x (cons z ρ)) (inside₂ U) ↔ ∃ y, M.mem y z ∧ Sat M (cons y (cons x ρ)) U := by
  simp only [inside₂,sat_bex,sat_ren,cons_up]
  rfl

theorem Packet.ofMatrix (a : Matrix A) : Packet A := by
  refine ⟨wk A,a.rename _,?_,?_⟩
  · intro D M k v h
    obtain ⟨y,_⟩ := k.inf
    exact ⟨y,(sat_wk _ _ _ _).mpr h⟩
  intro D M ρ z h
  exact (sat_wk _ _ _ _).mp h

theorem Packet.meet (a : Packet A) (b : Packet B) : Packet (.and A B) := by
  obtain ⟨U,m,f,g⟩ := a
  obtain ⟨V,q,u,v⟩ := b
  refine ⟨.and (inside U) (inside V),.both (checked m) (checked q),?_,?_⟩
  · intro D M k ρ h
    rw [Sat] at h
    obtain ⟨x,hx⟩ := f k ρ h.1
    obtain ⟨y,hy⟩ := u k ρ h.2
    obtain ⟨z,l,r⟩ := k.pair x y
    exact ⟨z,by rw [Sat]; exact ⟨inPacket.mpr ⟨x,l,hx⟩,inPacket.mpr ⟨y,r,hy⟩⟩⟩
  intro D M ρ z h
  rw [Sat,inPacket,inPacket] at h
  obtain ⟨⟨x,_,l⟩,y,_,r⟩ := h
  rw [Sat]
  exact ⟨g _ x l,v _ y r⟩

theorem Packet.join (a : Packet A) (b : Packet B) : Packet (.or A B) := by
  obtain ⟨U,m,f,g⟩ := a
  obtain ⟨V,q,u,v⟩ := b
  refine ⟨.or U V,.either m q,?_,?_⟩
  · intro D M k ρ h
    rw [Sat] at h
    rcases h with h|h
    · obtain ⟨y,t⟩ := f k ρ h
      exact ⟨y,by rw [Sat]; exact .inl t⟩
    obtain ⟨y,t⟩ := u k ρ h
    exact ⟨y,by rw [Sat]; exact .inr t⟩
  intro D M ρ z h
  rw [Sat] at h ⊢
  exact h.imp (g ρ z) (v ρ z)

theorem Packet.some {A : F (n+1)} (a : Packet A) : Packet (.ex A) := by
  obtain ⟨U,m,f,g⟩ := a
  refine ⟨bex 0 (inside₂ U),.some (checked₂ m),?_,?_⟩
  · intro D M k ρ h
    rw [Sat] at h
    obtain ⟨x,l⟩ := h
    obtain ⟨y,r⟩ := f k _ l
    obtain ⟨z,u,v⟩ := k.pair x y
    exact ⟨z,(sat_bex _ _ _ _).mpr ⟨x,u,inPacket₂.mpr ⟨y,v,r⟩⟩⟩
  intro D M ρ z h
  rw [sat_bex] at h
  obtain ⟨x,_,q⟩ := h
  obtain ⟨y,_,r⟩ := inPacket₂.mp q
  rw [Sat]
  exact ⟨x,g _ y r⟩

theorem Packet.every {A : F (n+1)} (a : Packet A) : Packet (ball i A) := by
  obtain ⟨U,m,f,g⟩ := a
  refine ⟨ball i.succ (inside₂ U),.every (checked₂ m),?_,?_⟩
  · intro D M k ρ h
    rw [sat_ball] at h
    obtain ⟨z,t⟩ := k.col _ m ρ (ρ i) (fun x l => f k _ (h x l))
    exact ⟨z,(sat_ball _ _ _ _).mpr fun x l => inPacket₂.mpr (t x l)⟩
  intro D M ρ z h
  rw [sat_ball] at h ⊢
  intro x l
  obtain ⟨y,_,q⟩ := inPacket₂.mp (h x l)
  exact g _ y q

theorem Positive.packet (h : Positive A) : Packet A := by
  induction h with
  | base m => exact .ofMatrix m
  | meet _ _ a b => exact .meet a b
  | join _ _ a b => exact .join a b
  | witness _ a => exact .some a
  | bound _ a => exact .every a

end MahloDomains.Block

/-!
# Reducing finite universal blocks to a single input

A common input s may cover several independent challenges. This treats
a disjunction of universal statements without choosing a disjunct that
depends on which challenge was posed.
-/
namespace MahloDomains.Block
open SetLogic

inductive Universal : {n : Nat} → F n → Prop where
  | base {n : Nat} {A : F n} : Positive A → Universal A
  | meet {n : Nat} {A B : F n} : Universal A → Universal B → Universal (.and A B)
  | join {n : Nat} {A B : F n} : Universal A → Universal B → Universal (.or A B)
  | bind {n : Nat} {A : F (n+1)} : Universal A → Universal (.all A)

variable {n : Nat} {A B : F n} {i : Fin n}

theorem Universal.ball {A : F (n+1)} (h : Universal A) : Universal (SetLogic.ball i A) :=
  .bind (.join (.base (.base .negated)) h)

theorem Universal.pure (h : Universal A) : Pure A := by
  induction h with
  | base m => exact m.pure
  | meet _ _ a b => exact .both a b
  | join _ _ a b => exact .join a b
  | bind _ a => exact .each a

def Normal (A : F n) :=
  ∃ B : F (n+2), Matrix B ∧
    (∀ {D : Type} {M : Model D}, KPRules M → ∀ ρ, Sat M ρ A → Move.ForAll B M ρ) ∧
    (∀ {D : Type} {M : Model D}, Nonempty D → PairBound M →
      ∀ ρ, Move.ForAll B M ρ → Sat M ρ A)

def bundle (U : F (n+2)) : F (n+2) :=
  SetLogic.ball 1 (bex 1 (ren (up (up (fun i => i.succ.succ))) U))

theorem isMatrix {U : F (n+2)} (m : Matrix U) : Matrix (bundle U) :=
  .every (.some (m.rename _))

variable {D : Type} {M : Model D} {ρ : Fin n → D} {s z : D}

theorem bundled {U : F (n+2)} :
    Sat M (cons z (cons s ρ)) (bundle U) ↔
      ∀ x, M.mem x s → ∃ y, M.mem y z ∧ Sat M (cons y (cons x ρ)) U := by
  simp only [bundle,sat_ball,sat_bex,sat_ren,cons_up]
  rfl

theorem group {U : F (n+2)} (k : KPRules M) (m : Matrix U)
    (h : Move.ForAll U M ρ) (s : D) :
    ∃ z, Sat M (cons z (cons s ρ)) (bundle U) := by
  obtain ⟨z,v⟩ := k.col _ m ρ s (fun x _ => h x)
  exact ⟨z,bundled.mpr v⟩

theorem Normal.ofPositive (t : Positive A) : Normal A := by
  obtain ⟨U,m,f,g⟩ := t.packet
  refine ⟨ren (up Fin.succ) U,m.rename _,?_,?_⟩
  · intro D M k ρ a x
    obtain ⟨y,h⟩ := f k ρ a
    exact ⟨y,by rw [sat_ren,cons_up]; exact h⟩
  intro D M d _ ρ a
  obtain ⟨x⟩ := d
  obtain ⟨y,h⟩ := a x
  rw [sat_ren,cons_up] at h
  exact g _ y h

theorem Normal.meet (a : Normal A) (b : Normal B) : Normal (.and A B) := by
  obtain ⟨U,m,f,g⟩ := a
  obtain ⟨V,j,u,v⟩ := b
  refine ⟨.and (inside U) (inside V),.both (checked m) (checked j),?_,?_⟩
  · intro D M k ρ h x
    rw [Sat] at h
    obtain ⟨z,l⟩ := f k ρ h.1 x
    obtain ⟨t,r⟩ := u k ρ h.2 x
    obtain ⟨y,w,h⟩ := k.pair z t
    exact ⟨y,by rw [Sat]; exact ⟨inPacket.mpr ⟨z,w,l⟩,inPacket.mpr ⟨t,h,r⟩⟩⟩
  intro D M d k ρ h
  rw [Sat]
  constructor
  · apply g d k ρ
    intro x
    obtain ⟨y,r⟩ := h x
    rw [Sat] at r
    obtain ⟨z,_,t⟩ := inPacket.mp r.1
    exact ⟨z,t⟩
  apply v d k ρ
  intro x
  obtain ⟨y,r⟩ := h x
  rw [Sat] at r
  obtain ⟨z,_,t⟩ := inPacket.mp r.2
  exact ⟨z,t⟩

theorem Normal.join (a : Normal A) (b : Normal B) : Normal (.or A B) := by
  obtain ⟨U,m,f,g⟩ := a
  obtain ⟨V,j,u,v⟩ := b
  refine ⟨.or (bundle U) (bundle V),.either (isMatrix m) (isMatrix j),?_,?_⟩
  · intro D M k ρ h s
    rw [Sat] at h
    rcases h with h|h
    · obtain ⟨y,l⟩ := group k m (f k ρ h) s
      exact ⟨y,by rw [Sat]; exact .inl l⟩
    obtain ⟨z,r⟩ := group k j (u k ρ h) s
    exact ⟨z,by rw [Sat]; exact .inr r⟩
  intro D M d k ρ h
  rw [Sat]
  by_cases yes : Move.ForAll U M ρ
  · exact .inl (g d k ρ yes)
  obtain ⟨x,no⟩ := Classical.not_forall.mp yes
  right
  apply v d k ρ
  intro t
  obtain ⟨s,l,r⟩ := k x t
  obtain ⟨z,proof⟩ := h s
  rw [Sat] at proof
  rcases proof with p|p
  · obtain ⟨y,_,q⟩ := bundled.mp p x l
    exact False.elim (no ⟨y,q⟩)
  obtain ⟨y,_,q⟩ := bundled.mp p t r
  exact ⟨y,q⟩

/-- Put the new parameter in front of the original input. -/
def swap (U : F (n+3)) : F (n+3) :=
  ren (up (cons 1 (cons 0 (fun i => i.succ.succ)))) (bundle U)

theorem swapped {U : F (n+3)} {x : D} :
    Sat M (cons z (cons x (cons s ρ))) (swap U) ↔
      Sat M (cons z (cons s (cons x ρ))) (bundle U) := by
  rw [swap,sat_ren,cons_up]
  have e : cons x (cons s ρ) ∘ cons 1 (cons 0 (fun i => i.succ.succ)) =
      cons s (cons x ρ) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [e]

theorem Normal.bind {A : F (n+1)} (a : Normal A) : Normal (.all A) := by
  obtain ⟨U,m,f,g⟩ := a
  have b : Matrix (swap U) := (isMatrix m).rename _
  refine ⟨ball 1 (inside₂ (swap U)),.every (checked₂ b),?_,?_⟩
  · intro D M k ρ h s
    rw [Sat] at h
    obtain ⟨z,t⟩ := k.col _ b (cons s ρ) s (fun x _ => by
      obtain ⟨y,v⟩ := group k m (f k _ (h x)) s
      exact ⟨y,swapped.mpr v⟩)
    exact ⟨z,(sat_ball _ _ _ _).mpr fun x l => inPacket₂.mpr (t x l)⟩
  intro D M d k ρ h
  rw [Sat]
  intro x
  apply g d k _
  intro u
  obtain ⟨s,l,r⟩ := k x u
  obtain ⟨z,t⟩ := h s
  obtain ⟨y,_,w⟩ := inPacket₂.mp ((sat_ball _ _ _ _).mp t x l)
  obtain ⟨b,_,v⟩ := bundled.mp (swapped.mp w) u r
  exact ⟨b,v⟩

theorem Universal.normal (h : Universal A) : Normal A := by
  induction h with
  | base t => exact .ofPositive t
  | meet _ _ a b => exact .meet a b
  | join _ _ a b => exact .join a b
  | bind _ a => exact .bind a

end MahloDomains.Block

/-!
# Finite quantifier blocks in the low-target characterization

At the lower level of a single reflection, a nonzero limit suffices
to unpack every tuple. We do not assume admissibility of this level.
-/
namespace MahloDomains.Block
open SetLogic Godel IIR.RecursiveMahlo

variable {D : Type} {M : Model D} {w α X : D} {n : Nat} {A : F n}

theorem Universal.kp (h : Universal A) :
    ∃ B : F (n+2), Matrix B ∧ Provable KP (close (imp A (ask B))) ∧
      Provable KP (close (imp (ask B) A)) := by
  obtain ⟨B,m,f,g⟩ := h.normal
  have p : Pure (ask B) := .each (.some m.pure)
  refine ⟨B,m,completeKP ((h.pure.imp p).closed) ?_,completeKP ((p.imp h.pure).closed) ?_⟩
  · intro D M e k
    simp only [sat_close,sat_imp]
    exact f k
  intro D M e k
  simp only [sat_close,sat_imp]
  exact g ⟨k.inf.choose⟩ k.pair

def Reflection (P : D → Prop) (M : Model D) (w α X : D) :=
  (∃ ξ, M.mem ξ α) ∧ ∀ {n} (A : F n), Universal A →
    ∀ ρ, ∀ m : Members M X ρ, Sat (onDomain M X) (Slice.down m) A →
      ∃ β, M.mem β α ∧ P β ∧ ∃ Y, Layer M w β Y ∧
        ∃ r : Members M Y ρ, Sat (onDomain M Y) (Slice.down r) A

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem small (i : Origin.Limit M α) (p : Layer M w α X) :
    Nonempty {x // M.mem x X} ∧ PairBound (onDomain M X) := by
  obtain ⟨a,g⟩ := ((p.infinite k e o i.1).mpr i).1
  refine ⟨⟨⟨a,g⟩⟩,fun x y => ?_⟩
  obtain ⟨u,l,U,r,h⟩ := (p.limit k e o i _).mp x.property
  obtain ⟨v,j,V,q,t⟩ := (p.limit k e o i _).mp y.property
  rcases Origin.compare k e u v (i.1.lower l) (i.1.lower j) with lt|rfl|gt
  · exact ⟨⟨V,p.below k e o q j⟩,transitive k e o _ _ q (q.below k e o r lt) h,t⟩
  · obtain rfl := r.unique k e q
    exact ⟨⟨U,p.below k e o r l⟩,h,t⟩
  exact ⟨⟨U,p.below k e o r l⟩,h,transitive k e o _ _ r (r.below k e o q gt) t⟩

theorem specializes {P : D → Prop} (p : Layer M w α X)
    (h : Reflection P M w α X) : DS.Test P M w α X := by
  refine ⟨h.1,?_⟩
  intro n B m ρ v t
  have u : Universal (ask B) := .bind (.base (.witness (.base m)))
  obtain ⟨β,g,d,Y,r,s,a⟩ := h.2 _ u _ v ((Parameters.inner (transitive k e o _ _ p) m v).mpr t)
  exact ⟨β,g,d,Y,r,s,(Parameters.inner (transitive k e o _ _ r) m s).mp a⟩

theorem extend {P : D → Prop} (h : Admissible M w α X)
    (t : DS.Test (fun β => P β ∧ Origin.Limit M β) M w α X) :
    Reflection P M w α X := by
  refine ⟨t.1,?_⟩
  intro n B m ρ v a
  obtain ⟨U,b,f,l⟩ := m.normal
  obtain ⟨β,u,⟨s,i⟩,Y,q,d,c⟩ := t.2 U b _ v
    ((Parameters.inner h.2.2.1 b v).mp (f ((kp_rules _).mp h.2.2.2) _ a))
  obtain ⟨g,y⟩ := small k e o i q
  exact ⟨β,u,s,Y,q,d,l g y _ ((Parameters.inner (transitive k e o _ _ q) b d).mpr c)⟩

theorem characterize (i : Origin.Ordinal M α) (p : Layer M w α X) :
    Reflection (fun _ => True) M w α X ↔ admissible M X := by
  constructor
  · exact fun h => (criterion k e o i p).mp (DS.basic (specializes k e o p h))
  intro a
  have h : Admissible M w α X := ⟨i,p,a⟩
  apply extend k e o h
  refine ⟨(h.basic k e o).1,?_⟩
  intro n B m ρ v t
  obtain ⟨β,g,j,r⟩ := h.withLimit k e o B m ρ v t
  exact ⟨β,g,⟨trivial,j⟩,r⟩

theorem aligned {P : D → Prop} (i : Origin.Ordinal M α) (p : Layer M w α X)
    (a : ∀ β, P β → DS.Regular M w β) :
    Reflection P M w α X ↔ DS.Test P M w α X := by
  refine ⟨specializes k e o p,fun h => ?_⟩
  apply extend k e o ((DS.basic h).admissible k e o i p)
  refine ⟨h.1,?_⟩
  intro n A b ρ v t
  obtain ⟨β,l,d,r⟩ := h.2 A b ρ v t
  obtain ⟨s,_,q,x⟩ := a β d
  exact ⟨β,l,⟨d,x.limit k e o s q⟩,r⟩

end MahloDomains.Block

/-!
# An outer existential block costs no additional reflection

A finite group of witnesses, chosen in the upper level, may join the
original parameters. This is a rule for reflection. It does not
normalize a three-block statement to a two-block statement in KP.
-/
namespace MahloDomains.Block
open SetLogic
variable {n m : Nat} {A : F n}

theorem Positive.rename (a : Positive A) (f : Ren n m) : Positive (ren f A) := by
  induction a generalizing m with
  | base b => exact .base (b.rename _)
  | meet _ _ l r => exact .meet (l _) (r _)
  | join _ _ l r => exact .join (l _) (r _)
  | witness _ h => exact .witness (h _)
  | bound _ h => exact .bound (h _)

theorem Universal.rename (a : Universal A) (f : Ren n m) : Universal (ren f A) := by
  induction a generalizing m with
  | base b => exact .base (b.rename _)
  | meet _ _ l r => exact .meet (l _) (r _)
  | join _ _ l r => exact .join (l _) (r _)
  | bind _ h => exact .bind (h _)

inductive Prefix : {n : Nat} → F n → Prop where
  | base {n : Nat} {A : F n} : Universal A → Prefix A
  | meet {n : Nat} {A B : F n} : Prefix A → Prefix B → Prefix (.and A B)
  | join {n : Nat} {A B : F n} : Prefix A → Prefix B → Prefix (.or A B)
  | witness {n : Nat} {A : F (n+1)} : Prefix A → Prefix (.ex A)

theorem Prefix.bex {i : Fin n} {A : F (n+1)} (h : Prefix A) : Prefix (SetLogic.bex i A) :=
  .witness (.meet (.base (.base (.base .pos))) h)

theorem Prefix.pure (h : Prefix A) : Pure A := by
  induction h with
  | base m => exact m.pure
  | meet _ _ a b => exact .both a b
  | join _ _ a b => exact .join a b
  | witness _ a => exact .some a

variable {D : Type} {M : Model D} {ρ : Fin n → D}

/-- Extra arguments in σ are free parameters for the reflection step. -/
def Select (M : Model D) (X : D) (ρ : Fin n → D) (A : F n) :=
  ∃ m, ∃ σ : Fin m → D, ∃ a : Members M X σ, ∃ B : F m,
    Universal B ∧ Sat (onDomain M X) (Slice.down a) B ∧
      ∀ Y, ∀ r : Members M Y σ, Sat (onDomain M Y) (Slice.down r) B →
        ∃ d : Members M Y ρ, Sat (onDomain M Y) (Slice.down d) A

variable {X : D}

theorem index {U : F n} {σ : Fin m → D} {f : Ren n m} (r : Members M X σ)
    (e : ∀ i, σ (f i) = ρ i) (s : Members M X ρ) :
    Sat (onDomain M X) (Slice.down r) (ren f U) ↔ Sat (onDomain M X) (Slice.down s) U := by
  have h : Slice.down r ∘ f = Slice.down s := funext fun i => Subtype.ext (e i)
  rw [sat_ren,h]

theorem Select.meet {B : F n} (a : Select M X ρ A) (b : Select M X ρ B) :
    Select M X ρ (.and A B) := by
  obtain ⟨i,σ,g,U,h,p,l⟩ := a
  obtain ⟨j,τ,s,V,k,q,r⟩ := b
  let χ : Fin (i+j) → D := Fin.addCases σ τ
  have left : ∀ z, χ (Fin.castAdd j z) = σ z := Fin.addCases_left
  have right : ∀ z, χ (Fin.natAdd i z) = τ z := Fin.addCases_right
  have t : Members M X χ := by
    intro z
    cases z using Fin.addCases with
    | left z => rw [left]; exact g _
    | right z => rw [right]; exact s _
  refine ⟨_,χ,t,.and (ren (Fin.castAdd j) U) (ren (Fin.natAdd i) V),
    .meet (h.rename _) (k.rename _),?_,?_⟩
  · rw [Sat,index t left g,index t right s]
    exact ⟨p,q⟩
  intro Y v w
  have e : Members M Y σ := fun z => (left z) ▸ v (Fin.castAdd j z)
  have d : Members M Y τ := fun z => (right z) ▸ v (Fin.natAdd i z)
  rw [Sat,index v left e,index v right d] at w
  obtain ⟨a,m⟩ := l Y e w.1
  obtain ⟨_,n⟩ := r Y d w.2
  exact ⟨a,by rw [Sat]; exact ⟨m,n⟩⟩

theorem Prefix.select (p : Prefix A) (a : Members M X ρ)
    (h : Sat (onDomain M X) (Slice.down a) A) : Select M X ρ A := by
  induction p with
  | base b => exact ⟨_,ρ,a,_,b,h,fun _ r k => ⟨r,k⟩⟩
  | meet _ _ l r =>
    rw [Sat] at h
    exact .meet (l a h.1) (r a h.2)
  | join _ _ l r =>
    rw [Sat] at h
    rcases h with g|g
    · obtain ⟨m,σ,t,B,b,u,w⟩ := l a g
      refine ⟨m,σ,t,B,b,u,?_⟩
      intro Y z k
      obtain ⟨d,f⟩ := w Y z k
      exact ⟨d,by rw [Sat]; exact .inl f⟩
    obtain ⟨m,σ,t,B,b,u,w⟩ := r a g
    refine ⟨m,σ,t,B,b,u,?_⟩
    intro Y z k
    obtain ⟨d,f⟩ := w Y z k
    exact ⟨d,by rw [Sat]; exact .inr f⟩
  | witness _ z =>
    rw [Sat] at h
    obtain ⟨x,u⟩ := h
    have i : Slice.down (a.extend x.property) = cons x (Slice.down a) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [← i] at u
    obtain ⟨m,σ,t,B,b,p,w⟩ := z (a.extend x.property) u
    refine ⟨m,σ,t,B,b,p,?_⟩
    intro Y v k
    obtain ⟨d,f⟩ := w Y v k
    let y : {z // M.mem z Y} := ⟨x.val,d 0⟩
    have r : Members M Y ρ := fun j => d j.succ
    have q : Slice.down d = cons y (Slice.down r) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [q] at f
    exact ⟨r,by rw [Sat]; exact ⟨y,f⟩⟩

end MahloDomains.Block

/-!
# Calibration with blocks and simultaneous parameters

Reflecting the indicated three-block prefix class costs exactly the
same as reflecting the binary universal-existential matrices. This
equivalence is stated at the same height and for the same levels.
-/
namespace MahloDomains.Block
open SetLogic Godel IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D} {P : D → Prop}

def Request (P : D → Prop) (M : Model D) (w α X : D) :=
  (∃ ξ, M.mem ξ α) ∧ ∀ {n} (A : F n), Prefix A →
    ∀ ρ, ∀ m : Members M X ρ, Sat (onDomain M X) (Slice.down m) A →
      ∃ β, M.mem β α ∧ P β ∧ ∃ Y, Layer M w β Y ∧
        ∃ r : Members M Y ρ, Sat (onDomain M Y) (Slice.down r) A

theorem atSameHeight : Request P M w α X ↔ Reflection P M w α X := by
  constructor
  · exact fun r => ⟨r.1,fun a h => r.2 a (.base h)⟩
  intro h
  refine ⟨h.1,?_⟩
  intro n A a ρ m t
  obtain ⟨j,σ,s,B,b,u,g⟩ := a.select m t
  obtain ⟨β,l,r,Y,p,v,q⟩ := h.2 B b σ s u
  exact ⟨β,l,r,Y,p,g Y v q⟩

def Low (M : Model D) (w α : D) :=
  Origin.Ordinal M α ∧ ∃ X, Layer M w α X ∧ Request (fun _ => True) M w α X

def Limit (M : Model D) (w α : D) :=
  Low M w α ∧ ∀ γ, M.mem γ α → ∃ β, M.mem β α ∧ M.mem γ β ∧ Low M w β

def Second (M : Model D) (w α : D) :=
  Origin.Ordinal M α ∧ ∃ X, Layer M w α X ∧ Request (Low M w) M w α X

def Raised (M : Model D) (w α : D) :=
  Origin.Ordinal M α ∧ ∃ X, Layer M w α X ∧ Request (Limit M w) M w α X

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem low : Low M w = DS.Regular M w := by
  funext i
  apply propext
  unfold Low DS.Regular
  refine and_congr_right fun t => exists_congr fun Y => and_congr_right fun p => ?_
  rw [atSameHeight,characterize k e o t p,criterion k e o t p]

theorem limit : Limit M w = DS.Inaccessible M w := by
  funext i
  unfold Limit DS.Inaccessible
  rw [low k e o]

theorem second : Second M w = Mahlo M w := by
  funext i
  apply propext
  rw [← DS.recursive k e o]
  unfold Second DS.Recursive
  rw [low k e o]
  refine and_congr_right fun t => exists_congr fun Y => and_congr_right fun p => ?_
  rw [atSameHeight,aligned k e o t p (fun _ h => h)]

theorem raised : Raised M w = Second M w := by
  funext i
  apply propext
  rw [second k e o,← DS.recursive k e o,← DS.strong k e o]
  unfold Raised DS.Strong
  rw [limit k e o]
  refine and_congr_right fun t => exists_congr fun Y => and_congr_right fun p => ?_
  rw [atSameHeight,aligned k e o t p (fun _ h => h.1)]

theorem ordinalPoint (α : D) (n : Nat) :
    Sat M (one α) (Stages.domains n) ↔ chain M (Second M w) n α := by
  rw [second k e o,specified k e o]

theorem stageAt (n : Nat) :
    Models M (stage n) ↔ ∃ α, chain M (Second M w) n α := by
  rw [second k e o,row k e o]

theorem allStages :
    Models M external ↔ ∀ n, ∃ α, chain M (Second M w) n α := by
  rw [second k e o,series k e o]

end MahloDomains.Block

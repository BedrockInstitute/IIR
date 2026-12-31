module

public import IIR.Heights.Coding

@[expose] public section

set_option autoImplicit false

/-!
# Finite assembly of ordinal reading tables
-/
namespace MahloDomains.OrdinalCode
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {R S R' S' w p x y Z U t : D}

theorem Good.enlarge (h : Good M w R S) (r : sub M.mem R R') (u : sub M.mem S S')
    (m : M.mem t R) :
    ∃ p, M.mem p S' ∧ ∃ x, M.mem x S' ∧ ordered M.mem t p x ∧ Ticket M w R' S' p x := by
  obtain ⟨p,i,x,j,d,a,v,b,l,⟨z,g,Z⟩,u',s,f⟩ := h _ m
  exact ⟨p,u _ i,x,u _ j,d,a,u _ v,b,u _ l,⟨z,u _ g,Z⟩,u',u _ s,f.up r⟩

theorem Has.up (h : Has M R x) (r : sub M.mem R S) : Has M S x := by
  obtain ⟨a,o,t⟩ := h
  exact ⟨a,o,t.up r⟩

def Named (M : Model D) (w x : D) := ∃ p, Read M w p x

variable (k : KPRules M) (e : Extensional M)
include k e

theorem Good.join (r : Good M w R S) (t : Good M w R' S') :
    ∃ H Z, Good M w H Z ∧ sub M.mem R H ∧ sub M.mem R' H := by
  obtain ⟨H,a⟩ := union_two (kp_valid k) e R R'
  obtain ⟨Z,b⟩ := union_two (kp_valid k) e S S'
  have l : sub M.mem R H := fun _ h => (a _).mpr (.inl h)
  have g : sub M.mem R' H := fun _ h => (a _).mpr (.inr h)
  refine ⟨H,Z,?_,l,g⟩
  intro s m
  rcases (a _).mp m with h|h
  · exact r.enlarge l (fun _ h => (b _).mpr (.inl h)) h
  exact t.enlarge g (fun _ h => (b _).mpr (.inr h)) h

theorem issue (o : Origin.Ordinal M w) {a b : D} (g : Good M w R S)
    (u : Origin.Ordinal M a) (v : Origin.Ordinal M b) (p : Active M w R a b y Z) :
    Named M w y := by
  obtain ⟨i,z,f⟩ := OrdinalCode.pair k e o u v
  obtain ⟨t,m⟩ := (kp_valid k).make_ordered i y
  obtain ⟨H,r,l,d⟩ := Seven.Recode.add (kp_valid k) e R t
  let hs := Horn.modelStock k
  let xs := [i,y,a,b,z,Z]
  obtain ⟨B,c⟩ := union_two (kp_valid k) e S (hs.finite xs)
  have ok {x : D} (q : x ∈ xs) : M.mem x B := (c _).mpr (.inr (hs.member q))
  refine ⟨i,H,B,?_,t,l,m⟩
  intro s h
  rcases d _ h with j|rfl
  · exact g.enlarge r (fun _ h => (c _).mpr (.inl h)) j
  refine ⟨i,ok ?_,y,ok ?_,m,a,ok ?_,b,ok ?_,⟨z,ok ?_,f⟩,Z,ok ?_,p.up r⟩
  all_goals simp [xs]

theorem scalar (o : Origin.Ordinal M w) (g : Origin.Ordinal M x) : Named M w x := by
  let H := Horn.modelStock k
  obtain ⟨a,u,v⟩ := tag k e 0
  have h : Good M w (H.finite []) w := fun _ r => (H.void _ r).elim
  exact issue k e o (Z := w) h u g (.inl ⟨v,rfl⟩)

theorem level (o : Origin.Ordinal M w) (g : Origin.Ordinal M x)
    (p : Stage M w x y) : Named M w y := by
  let H := Horn.modelStock k
  obtain ⟨a,u,v⟩ := tag k e 1
  obtain ⟨Z,s⟩ := p
  have h : Good M w (H.finite []) w := fun _ r => (H.void _ r).elim
  exact issue k e o (Z := Z) h u g (.inr (.inl ⟨v,s⟩))

theorem two (o : Origin.Ordinal M w) (a : Named M w x) (b : Named M w y) :
    ∃ R S, Good M w R S ∧ Has M R x ∧ Has M R y := by
  obtain ⟨p,g⟩ := a
  obtain ⟨q,h⟩ := b
  have l := g.ordinal k e o
  have u := h.ordinal k e o
  obtain ⟨R,S,r,x'⟩ := g
  obtain ⟨R',S',t,y'⟩ := h
  obtain ⟨H,Z,d,i,j⟩ := r.join k e t
  exact ⟨H,Z,d,⟨p,l,x'.up i⟩,q,u,y'.up j⟩

theorem cut {a b u v : D} {c : Cut} (o : Origin.Ordinal M w)
    (allowed : Allowed c) (d : slice c M x a b u v)
    (ha : Named M w a) (hb : Named M w b) (hu : Named M w u) (hv : Named M w v) :
    Named M w x := by
  obtain ⟨R,S,r,a',b'⟩ := two k e o ha hb
  obtain ⟨R',S',t,u',v'⟩ := two k e o hu hv
  obtain ⟨H,T,g,h,j⟩ := r.join k e t
  obtain ⟨p,Z,l,s⟩ := buildCut k e o d (a'.up h) (b'.up h) (u'.up j) (v'.up j)
  rcases allowed with rfl|rfl|rfl|rfl
  · obtain ⟨_,m,f⟩ := tag k e 2
    exact issue k e o (Z := Z) g m l (.inr (.inr (.inl ⟨f,s⟩)))
  · obtain ⟨_,m,f⟩ := tag k e 3
    exact issue k e o (Z := Z) g m l (.inr (.inr (.inr (.inl ⟨f,s⟩))))
  · obtain ⟨_,m,f⟩ := tag k e 4
    exact issue k e o (Z := Z) g m l (.inr (.inr (.inr (.inr (.inl ⟨f,s⟩)))))
  obtain ⟨_,m,f⟩ := tag k e 5
  exact issue k e o (Z := Z) g m l (.inr (.inr (.inr (.inr (.inr ⟨f,s⟩)))))

end MahloDomains.OrdinalCode

/-!
# One ordinal name for every member of the finite-operation hierarchy

The induction runs inside KP. In particular the domain of the theorem
does not have to be well founded from the outside.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {n : Nat} {w x y : D}

def addressed : Defines .unbounded (n := 2) (fun _ M ρ =>
    Origin.Ordinal M (ρ 0) → ∀ A, Stage M (ρ 1) (ρ 0) A →
      ∀ x, M.mem x A → Named M (ρ 1) x) := by
  unfold Named
  repeat' first | apply onStage | apply onRead | apply Origin.atOrdinal | formula_step

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem every : ∀ i, Origin.Ordinal M i → ∀ A, Stage M w i A →
    ∀ x, M.mem x A → Named M w x := by
  apply addressed.induction k e (one w)
  intro i ih t A h x u
  obtain ⟨j,l,B,b,c⟩ := h.origins e u
  have f := ih j l (t.lower l) B b
  have g {q : Cut} (a : Allowed q) (z : CutOf q M B x) : Named M w x := by
    obtain ⟨_,p,_,s,_,m,_,r,d⟩ := z
    exact cut k e o.1.1 a d (f _ r) (f _ m) (f _ s) (f _ p)
  rcases c with v|rfl|v|rfl|v|v|v|v
  · exact f _ v
  · exact level k e o.1.1 (t.lower l) b
  · exact scalar k e o.1.1 (o.1.1.lower v)
  · exact scalar k e o.1.1 o.1.1
  · exact g (.inl rfl) v
  · exact g (.inr (.inl rfl)) v
  · exact g (.inr (.inr (.inl rfl))) v
  exact g (.inr (.inr (.inr rfl))) v

theorem allNamed (c : Graphs.Covered M w) (x : D) :
    ∃ p, Origin.Ordinal M p ∧ Read M w p x := by
  obtain ⟨i,A,⟨t,h⟩,g⟩ := c x
  obtain ⟨p,q⟩ := every k e o i t A h _ g
  exact ⟨p,q.ordinal k e o.1.1,q⟩

theorem constructible (x : D) :
    Godel.Constructible M x → ∃ p, Origin.Ordinal M p ∧ Read M w p x := by
  rw [Godel.sameClass k e]
  intro m
  obtain ⟨a,A,t,h⟩ := Kernel.level k e o m
  obtain ⟨i,r,U,B,q,b,h'⟩ := Stages.bounded k e w a
  obtain rfl := deterministic k e _ _ _ _ t q
  obtain ⟨p,f⟩ := every k e o i r B b _ (h' _ h)
  exact ⟨p,f.ordinal k e o.1.1,f⟩

end MahloDomains.OrdinalCode

/-!
# The exact range of the ordinal-address reader

An arbitrary table may choose any intermediate register. Only its
justified output values matter. The range equals the constructible
class in the given model.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {w x p R U : D}

def dRange : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ x, Read M (ρ 1) (ρ 0) x → Kernel.Made M x) := by
  apply Defines.all
  apply Defines.implies
  · repeat' first | apply onRead | formula_step
  exact Kernel.dMade.place (fun _ => 0)

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem evalMade {c : Cut} (a : Allowed c)
    (h : EvalCut c M w R p x U)
    (ih : ∀ i, M.mem i p → ∀ y, row M.mem R i y → Kernel.Made M y) :
    Kernel.Made M x := by
  obtain ⟨i,_,j,_,⟨_,_,g⟩,s,_,t,_,⟨_,_,l⟩,u,_,v,_,⟨_,_,r⟩,m⟩ := h
  obtain ⟨h',h₁,h₂⟩ := g.bounds k e o.1.1
  have sub {z b d T : D} (y : M.mem z p) (w' : Twins M w R z b d T) :
      Kernel.Made M b ∧ Kernel.Made M d := by
    obtain ⟨_,_,_,_,⟨_,_,f⟩,g',t'⟩ := w'
    obtain ⟨_,g₁,g₂⟩ := f.bounds k e o.1.1
    exact ⟨ih _ (h'.1 _ y _ g₁) _ g',ih _ (h'.1 _ y _ g₂) _ t'⟩
  obtain ⟨s',t'⟩ := sub h₁ l
  obtain ⟨u',v'⟩ := sub h₂ r
  obtain ⟨y,q⟩ := Kernel.cut k e o c a ⟨s,s'⟩ ⟨t,t'⟩ ⟨u,u'⟩ ⟨v,v'⟩
  let ρ := cons y (cons ⟨s,s'⟩ (cons ⟨t,t'⟩ (cons ⟨u,u'⟩ (one ⟨v,v'⟩))))
  have r' : slice c M y.val s t u v := (Kernel.absolute k e (dSlice c) ρ).mp q
  exact Stratification.Hierarchy.unique e r' m ▸ y.property

theorem range : ∀ p x, Read M w p x → Kernel.Made M x := by
  apply dRange.induction k e (one w)
  rintro p ih y ⟨R,U,h,d⟩
  obtain ⟨a,_,b,_,⟨_,_,q⟩,_,_,s⟩ := h.read e d
  obtain ⟨t,_,l⟩ := q.bounds k e o.1.1
  have g : ∀ i, M.mem i b → ∀ z, row M.mem R i z → Kernel.Made M z :=
    fun i u z f => ih _ (t.1 _ l _ u) z ⟨R,U,h,f⟩
  rcases s with ⟨_,v⟩|⟨_,v⟩|⟨_,v⟩|⟨_,v⟩|⟨_,v⟩|⟨_,v⟩
  · change y = b at v
    exact v.symm ▸ Kernel.allOrdinals k e _ (t.lower l)
  · exact Kernel.madeStage k e o (c := b) ⟨_,v⟩
  · exact evalMade k e o (c := cPair) (.inl rfl) v g
  · exact evalMade k e o (c := cUnion) (.inr (.inl rfl)) v g
  · exact evalMade k e o (c := cRow) (.inr (.inr (.inl rfl))) v g
  exact evalMade k e o (c := cPack) (.inr (.inr (.inr rfl))) v g

theorem exactRange (x : D) :
    Godel.Constructible M x ↔ ∃ p, Origin.Ordinal M p ∧ Read M w p x := by
  refine ⟨constructible k e o x,?_⟩
  rintro ⟨p,_,q⟩
  rw [Godel.sameClass k e]
  exact range k e o p x q

end MahloDomains.OrdinalCode

/-!
# A single partial Σ₁ ordinal function with one ordinal parameter

The packet supplies both the address certificate and a certificate for
the universal bounded matrix. No test of totality is part of the graph.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {w p x ξ η ζ : D}

def Result (M : Model D) (p ξ η z : D) :=
  ∃ w, M.mem w z ∧ Origin.Omega M w ∧
    ∃ R, M.mem R z ∧ ∃ U, M.mem U z ∧ Good M w R U ∧
    ∃ x, M.mem x z ∧ row M.mem R p x ∧ ∃ t, M.mem t z ∧ Graphs.Collect M x ξ η t

def dResult : Defines .bounded (n := 4)
    (fun _ M ρ => Result M (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Result Graphs.Collect
  repeat' first | apply onOmega | apply Graphs.onTicket | apply onGood | apply dRow | formula_step

def universal : F 4 := dResult.form

theorem matrix : Matrix universal := dResult.valid

def Total (M : Model D) (p : D) :=
  ∀ ξ, Origin.Ordinal M ξ → ∃ η, Graphs.relation universal M (one p) ξ η

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem relation : Graphs.relation universal M (one p) ξ η ↔
    ∃ x, Read M w p x ∧ Graphs.relation Graphs.generator M (one x) ξ η := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨v,_,g,R,_,U,_,r,x,_,q,t,_,a⟩ :=
      (dResult.spec M e (cons z (cons η (cons ξ (one p))))).mp h
    obtain rfl := Origin.omega_unique k e o g
    exact ⟨x,⟨R,U,r,q⟩,t,(Graphs.dCollect.spec M e (cons t (cons η (cons ξ (one x))))).mpr a⟩
  rintro ⟨x,⟨R,U,r,q⟩,t,a⟩
  let H := Horn.modelStock k
  let xs := [w,R,U,x,t]
  have ok {y : D} (h : y ∈ xs) := H.member h
  refine ⟨H.finite xs,(dResult.spec M e (cons _ (cons η (cons ξ (one p))))).mpr
    ⟨w,ok ?_,o,R,ok ?_,U,ok ?_,r,x,ok ?_,q,t,ok ?_,
    (Graphs.dCollect.spec M e (cons t (cons η (cons ξ (one x))))).mp a⟩⟩
  all_goals simp [xs]

theorem translates (r : Read M w p x) :
    Graphs.relation universal M (one p) ξ η ↔ Graphs.relation Graphs.generator M (one x) ξ η := by
  rw [relation k e o]
  refine ⟨?_,fun f => ⟨x,r,f⟩⟩
  rintro ⟨y,q,f⟩
  obtain rfl := unique k e o.1.1 p x y r q
  exact f

omit o in
theorem partialMap (f : Graphs.relation universal M (one p) ξ η)
    (g : Graphs.relation universal M (one p) ξ ζ) : η = ζ := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨_,r,h⟩ := (relation k e o).mp f
  exact Graphs.partialMap k e h ((translates k e o r).mp g)

theorem total_iff : Total M p ↔ ∃ x, Read M w p x ∧ Graphs.Total M x := by
  constructor
  · intro t
    obtain ⟨_,a⟩ := t w o.1.1
    obtain ⟨x,r,_⟩ := (relation k e o).mp a
    exact ⟨x,r,fun ξ l => (t ξ l).imp fun _ h => (translates k e o r).mp h⟩
  rintro ⟨x,r,t⟩ ξ l
  exact (t ξ l).imp fun _ h => (translates k e o r).mpr h

omit o in
theorem toMap (t : Total M p) : Graphs.Map universal M (one p) := by
  obtain ⟨w,o⟩ := Origin.exists_omega k e
  obtain ⟨x,r,v⟩ := (total_iff k e o).mp t
  intro ξ l
  obtain ⟨η,h,g,u⟩ := Graphs.toMap k e v ξ l
  exact ⟨η,h,(translates k e o r).mpr g,fun z j f => u z j ((translates k e o r).mp f)⟩

end MahloDomains.OrdinalCode

/-!
# Recursive Mahloness via one graph with one ordinal parameter

All tests use the same graph, even across the family of successively
stronger target conditions. No well-foundedness hypothesis is required.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Godel IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w α X : D}

def Single (M : Model D) (w α X : D) (i : Nat) :=
  ∀ p, Origin.Ordinal (onDomain M X) p → Total (onDomain M X) p →
    ∃ β, M.mem β α ∧ Degree M w i β ∧ Graphs.Below universal M X β (one p)

def Each (M : Model D) (w α X : D) (i : Nat) :=
  ∀ (A : F 4), Matrix A → ∀ p, Origin.Ordinal (onDomain M X) p →
    Graphs.Map A (onDomain M X) (one p) →
    ∃ β, M.mem β α ∧ Degree M w i β ∧ Graphs.Below A M X β (one p)

def Point (M : Model D) (w : D) (i : Nat) (α : D) :=
  ∃ X, Admissible M w α X ∧ Single M w α X i

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem equivalent (l : Admissible M w α X) (i : Nat) :
    Single M w α X i ↔ Reflection M w α X := by
  rw [←oneFunction k e o l i]
  obtain ⟨v,q,c⟩ := Graphs.fromMarked k e (Stages.marked k e o ((atAdmissible k e o).mp l))
  let K := (kp_rules _).mp l.2.2.2
  let E := ext_domain e l.2.2.1
  constructor
  · intro t x g
    obtain ⟨p,r,h⟩ := allNamed K E q c x
    obtain ⟨β,b,d,z⟩ := t p r ((total_iff K E q).mpr ⟨x,h,g⟩)
    exact ⟨β,b,d,fun m a n j f => z m a n j ((translates K E q h).mpr f)⟩
  intro t p _ g
  obtain ⟨x,h,u⟩ := (total_iff K E q).mp g
  obtain ⟨β,b,d,z⟩ := t x u
  exact ⟨β,b,d,fun m a n j f => z m a n j ((translates K E q h).mp f)⟩

theorem each (l : Admissible M w α X) (i : Nat) :
    Each M w α X i ↔ Reflection M w α X := by
  constructor
  · intro t
    exact (equivalent k e o l i).mp fun p r h =>
      t universal matrix p r (toMap ((kp_rules _).mp l.2.2.2) (ext_domain e l.2.2.1) h)
  intro t A a p _ g
  exact (functions k e o l i).mpr t A a (one p) g

theorem ordinalVersion (i : Nat) :
    Mahlo M w α ↔ Point M w i α :=
  exists_congr fun _ => and_congr_right fun l => (equivalent k e o l i).symm

theorem series (i : Nat) :
    Models M external ↔ ∀ n, ∃ α, chain M (Point M w i) n α := by
  have t : Mahlo M w = Point M w i := funext fun _ => propext (ordinalVersion k e o i)
  rw [Godel.series k e o,t]

end MahloDomains.OrdinalCode

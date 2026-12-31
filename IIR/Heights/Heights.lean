module

public import IIR.Marked.Iteration

@[expose] public section

set_option autoImplicit false

/-!
# Matching the marked hierarchy at the internal ordinal height

The register hierarchy of Stratification starts from an arbitrary set-index.
At a transitive admissible set, replacing the index by its internal
ordinal height leaves the output unchanged. The argument uses labels in
that very set. It does not assume external well-foundedness.
-/
namespace MahloDomains.Stages
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h x a b α β R : D}

def Height (M : Model D) (h α : D) :=
  sub M.mem α h ∧ Origin.Ordinal M α ∧ ∀ x, M.mem x h → Origin.Ordinal M x → M.mem x α

def dHeight : Defines .bounded (n := 2) (fun _ M ρ => Height M (ρ 1) (ρ 0)) := by
  unfold Height sub
  repeat' first | apply Origin.atOrdinal | formula_step

theorem Height.exact (p : Height M h α) :
    M.mem x α ↔ M.mem x h ∧ Origin.Ordinal M x :=
  ⟨fun v => ⟨p.1 _ v,p.2.1.lower v⟩,fun v => p.2.2 _ v.1 v.2⟩

theorem Height.unique (e : Extensional M) (u : Height M h α) (v : Height M h β) : α = β :=
  e _ _ fun _ => u.exact.trans v.exact.symm

def dMonotone : Defines .unbounded (n := 3) (fun _ M ρ =>
    ∀ α a b, row M.mem (ρ 1) (ρ 0) α → Stage M (ρ 2) (ρ 0) a →
      Stage M (ρ 2) α b → sub M.mem a b) := by
  unfold sub
  repeat' first | apply onStage | (apply Defines.weaken; apply dRow) | formula_step

variable (k : KPRules M) (e : Extensional M)
include k e

theorem existsHeight (t : Transitive M h) : ∃ α, Height M h α := by
  obtain ⟨α,p⟩ := (Origin.dOrdinal .bounded).sep k e Fin.elim0 h
  refine ⟨α,fun y v => ((p y).mp v).1,⟨?_,?_⟩,fun y v a => (p y).mpr ⟨v,a⟩⟩
  · intro y m z g
    obtain ⟨u,v⟩ := (p y).mp m
    exact (p z).mpr ⟨t u g,v.lower g⟩
  · intro y v
    exact ((p y).mp v).2.1

theorem monotone (w : D) (r : Origin.Labelled M R) :
    ∀ x α a b, row M.mem R x α → Stage M w x a → Stage M w α b → sub M.mem a b := by
  apply dMonotone.induction k e (cons R (cons w Fin.elim0))
  intro x ih α a b m p q z u
  obtain ⟨y,t,c,g,l⟩ := p.origins e u
  obtain ⟨β,s,v⟩ := (Rows.elim r e m).2 y t
  obtain ⟨d,j,h⟩ := q.children e s
  rcases compareSub k e g j (ih y t β c d v g j) with rfl|o
  · exact h.elim e l
  · exact h.1 _ (o.elim e l)

theorem bounded (w x : D) :
    ∃ α, Origin.Ordinal M α ∧ ∃ a b, Stage M w x a ∧ Stage M w α b ∧ sub M.mem a b := by
  obtain ⟨R,r,α,m⟩ := Origin.heights k e x
  obtain ⟨a,p⟩ := stages k e w x
  obtain ⟨b,q⟩ := stages k e w α
  exact ⟨α,(Rows.elim r e m).1,a,b,p,q,monotone k e w r x α a b m p q⟩

omit k in
theorem localBound (i : admissible M h) (v : M.mem w h) (t : M.mem x h) :
    ∃ β, M.mem β h ∧ Origin.Ordinal M β ∧
      ∃ a b, Stage M w x a ∧ Stage M w β b ∧ sub M.mem a b := by
  let w' : {u // M.mem u h} := ⟨w,v⟩
  let x' : {u // M.mem u h} := ⟨x,t⟩
  obtain ⟨β,o,a,b,p,q,z⟩ :=
    bounded ((kp_rules _).mp i.2) (ext_domain e i.1) w' x'
  have g := (absolute (Origin.dOrdinal .bounded) e i.1 (cons β Fin.elim0)).mp o
  exact ⟨β.val,β.property,g,a.val,b.val,trace_up e i.1 p,trace_up e i.1 q,
    fun c m => z ⟨c,i.1 a.property m⟩ m⟩

/-- The index h and its internal ordinal height produce exactly the same
output. No uniqueness is required of the individual ordinal labels. -/
theorem atHeight (o : Origin.Omega M w) (i : admissible M h)
    (g : Height M h α) (p : Stage M w h a) : Stage M w α a := by
  obtain ⟨b,q⟩ := stages k e w α
  suffices b = a from this ▸ q
  apply e
  intro z
  constructor
  · intro m
    obtain ⟨β,v,c,r,l⟩ := q.origins e m
    exact (p.below k e r (g.1 _ v)).elim e l
  · intro m
    obtain ⟨y,t,c,r,l⟩ := p.origins e m
    obtain ⟨β,d,f,u,j,s,v,n⟩ := localBound e i (omegaIn k e i o) t
    obtain rfl := deterministic k e _ _ _ _ r s
    have h := q.below k e v (g.2.2 _ d f)
    rcases compareSub k e r v n with rfl|bnd
    · exact h.elim e l
    · exact h.1 _ (bnd.elim e l)

end MahloDomains.Stages

/-!
# An ordinal stage that passes the admissibility test has its stated height

The projection on admissible members is idempotent, preserves their ordinal
height, and is contained in every admissible member of that height.  In
particular it is independent of the admissible representative.  No claim
about an intermediate, nonadmissible Gödel level is made here.
-/
namespace MahloDomains.Stages
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h x a b α β : D}

def Index (M : Model D) (w α a : D) :=
  Origin.Ordinal M α ∧ Stage M w α a

def Level (M : Model D) (w α a : D) :=
  Index M w α a ∧ admissible M a

variable (k : KPRules M) (e : Extensional M)
include k e

theorem Index.unique (p : Index M w α a) (q : Index M w β a) : α = β := by
  rcases Origin.compare k e _ _ p.1 q.1 with h|h|h
  · exact (Origin.no_self k e a (q.2.below k e p.2 h).2.1).elim
  · exact h
  · exact (Origin.no_self k e a (p.2.below k e q.2 h).2.1).elim

theorem Index.less (p : Index M w α a) (q : Index M w β b) :
    M.mem α β ↔ M.mem a b := by
  refine ⟨fun h => (q.2.below k e p.2 h).2.1,fun g => ?_⟩
  rcases Origin.compare k e _ _ p.1 q.1 with h|rfl|h
  · exact h
  · have eq := deterministic k e _ _ _ _ p.2 q.2
    subst b
    exact (Origin.no_self k e a g).elim
  · exact (Origin.no_self k e a ((p.2.below k e q.2 h).1 _ g)).elim

variable (o : Origin.Omega M w)
include o

theorem marked (p : Level M w α a) : Marked M a := by
  obtain ⟨b,q⟩ := stages k e w a
  have u := stretch k e w _ _ _ p.1.2 q
  have v := q.sub k e p.2 o
  have eq := e _ _ fun x => Iff.intro (v x) (u x)
  subst b
  exact q.mark k e p.2 o (p.2.interior _)

theorem levelHeight (p : Level M w α a) : Height M a α := by
  obtain ⟨β,b⟩ := existsHeight k e p.2.1
  have t := atHeight k e o p.2 b ((marked k e o p).fixed k e o)
  exact (p.1.unique k e ⟨b.2.1,t⟩).symm ▸ b

theorem levelOfMarked (p : Marked M a) (g : Height M a α) : Level M w α a := by
  have i := p.admissibleProof k e
  exact ⟨⟨g.2.1,atHeight k e o i g (p.fixed k e o)⟩,i⟩

theorem realizes (i : admissible M h) (g : Height M h α) :
    ∃ a, Level M w α a ∧ sub M.mem a h := by
  obtain ⟨a,v,m⟩ := image k e o i
  exact ⟨a,⟨⟨g.2.1,atHeight k e o i g v.stage⟩,v.admissibleOut⟩,v.subset⟩

theorem minimal (p : Level M w α a) (i : admissible M h) (g : Height M h α) :
    sub M.mem a h := by
  obtain ⟨b,q,r⟩ := realizes k e o i g
  exact deterministic k e w α b a q.1.2 p.1.2 ▸ r

theorem admissibleHeight :
    (∃ a, Level M w α a) ↔ ∃ h, admissible M h ∧ Height M h α := by
  constructor
  · rintro ⟨a,v⟩
    exact ⟨a,v.2,levelHeight k e o v⟩
  · rintro ⟨h,i,g⟩
    obtain ⟨a,p,_⟩ := realizes k e o i g
    exact ⟨a,p⟩

theorem inner (p : Level M w α a) :
    (∃ β, M.mem β α ∧ Level M w β b) ↔ M.mem b a ∧ Marked M b := by
  constructor
  · rintro ⟨β,g,t⟩
    exact ⟨(t.1.less k e p.1).mp g,marked k e o t⟩
  · rintro ⟨m,q⟩
    obtain ⟨β,g⟩ := existsHeight k e q.1.trans
    have t := levelOfMarked k e o q g
    exact ⟨β,(t.1.less k e p.1).mpr m,t⟩

end MahloDomains.Stages

/-!
# Reflection to lower admissible ordinal stages

This predicate quantifies over the same bounded matrices and the same
parameter lists as KP reflection. A successful target has to be a lower
stage at an ordinal index. It cannot be an arbitrary transitive set.
-/
namespace MahloDomains.Stages
open SetLogic Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h a b α β : D}

def Reflects (M : Model D) (w α a : D) :=
  ∀ {n} (A : F (n+2)), Matrix A → ∀ ρ, Move.ForAll A (onDomain M a) ρ →
    ∃ β, M.mem β α ∧ ∃ b : {b // M.mem b a}, Level M w β b.val ∧
      ∃ m : Members (onDomain M a) b ρ,
        Move.ForAll A (onDomain (onDomain M a) b) (Slice.down m)

def Recursive (M : Model D) (w α : D) :=
  ∃ a, Level M w α a ∧ Reflects M w α a

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem reflectMarked (p : Level M w α a) :
    Reflects M w α a ↔ Full (onDomain M a) := by
  constructor
  · intro t n A z ρ v
    obtain ⟨β,m,b,l,j⟩ := t A z ρ v
    exact ⟨b,(marked_iff e p.2.1 b).mpr
      ((inner k e o p).mp ⟨β,m,l⟩).2,j⟩
  intro t n A z ρ v
  obtain ⟨b,l,j⟩ := t A z ρ v
  obtain ⟨β,m,d⟩ := (inner k e o p).mpr ⟨b.property,(marked_iff e p.2.1 b).mp l⟩
  exact ⟨β,m,b,d,j⟩

theorem reflectOrdinary (p : Level M w α a) :
    Reflects M w α a ↔ mahlo M a := by
  rw [reflectMarked k e o p]
  constructor
  · intro t
    exact ⟨p.2.1,t.ordinary ((kp_rules _).mp p.2.2) (ext_domain e p.2.1)⟩
  intro m
  let v : Context M w a a := ⟨k,e,o,p.2,(marked k e o p).fixed k e o⟩
  intro n A f ρ z
  exact v.full m A f ρ z

theorem recursiveHeight :
    Recursive M w α ↔ ∃ h, mahlo M h ∧ Height M h α := by
  constructor
  · rintro ⟨a,p,t⟩
    exact ⟨a,(reflectOrdinary k e o p).mp t,levelHeight k e o p⟩
  rintro ⟨d,m,g⟩
  have i : admissible M d := ⟨m.1,fun _ b => m.2 (.base b)⟩
  obtain ⟨a,t,h,f,_⟩ := mahloImage k e o m
  have p : Level M w α a := ⟨⟨g.2.1,atHeight k e o i g t⟩,h.admissibleProof k e⟩
  exact ⟨a,p,(reflectMarked k e o p).mpr f⟩

theorem canonical (p : Recursive M w α) :
    ∃ a, mahlo M a ∧ Height M a α ∧
      ∀ h, admissible M h → Height M h α → Seven.Graph.sub M.mem a h := by
  obtain ⟨a,g,r⟩ := p
  exact ⟨a,(reflectOrdinary k e o g).mp r,levelHeight k e o g,
    fun _ i h => minimal k e o g i h⟩

end MahloDomains.Stages

/-!
# Reindexing finite chains, preserving the entire list of heights

The height of a member belongs to the height of the enclosing admissible
set. In the reverse direction choose the corresponding ordinal stages.
The members produced in that direction are canonical at their own heights.
-/
namespace MahloDomains.Stages
open SetLogic Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h d a α β : D} {n : Nat}

def Linked (M : Model D) (w : D) : Nat → D → D → Prop
  | 0, α, h => Height M h α ∧ mahlo M h ∧ Recursive M w α
  | i+1, α, h => Height M h α ∧ mahlo M h ∧ Recursive M w α ∧
      ∃ β, M.mem β α ∧ ∃ d, M.mem d h ∧ Linked M w i β d

theorem Linked.members (p : Linked M w n α h) : chain M (mahlo M) n h := by
  induction n generalizing α h with
  | zero => exact p.2.1
  | succ _ ih =>
    obtain ⟨_,t,_,_,_,d,r,u⟩ := p
    exact ⟨t,d,r,ih u⟩

theorem Linked.indices (p : Linked M w n α h) : chain M (Recursive M w) n α := by
  induction n generalizing α h with
  | zero => exact p.2.2
  | succ _ ih =>
    obtain ⟨_,_,t,β,r,_,_,u⟩ := p
    exact ⟨t,β,r,ih u⟩

variable (k : KPRules M) (e : Extensional M)
include e

theorem below (i : admissible M h) (g : Height M h α)
    (m : M.mem d h) (t : Transitive M d) (q : Height M d β) : M.mem β α := by
  let N := onDomain M h
  let p := (kp_rules _).mp i.2
  let d' : {x // M.mem x h} := ⟨d,m⟩
  have u : Transitive N d' := fun {_ _} v z => t v z
  obtain ⟨b,l⟩ := existsHeight p (ext_domain e i.1) u
  have a : Height M d b.val := (Seven.Recode.absolute dHeight e i.1
    (cons b (cons d' Fin.elim0))).mp l
  exact Height.unique e a q ▸ g.2.2 _ b.property a.2.1

variable (o : Origin.Omega M w)
include k o

theorem fromMembers (p : chain M (mahlo M) n h) : ∃ α, Linked M w n α h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨α,g⟩ := existsHeight k e p.1
    exact ⟨α,g,p,(recursiveHeight k e o).mpr ⟨_,p,g⟩⟩
  | succ i ih =>
    obtain ⟨t,d,r,u⟩ := p
    obtain ⟨α,g⟩ := existsHeight k e t.1
    obtain ⟨β,l⟩ := ih u
    have z : Height M d β ∧ mahlo M d := by
      cases i <;> exact ⟨l.1,l.2.1⟩
    have v : admissible M h := ⟨t.1,fun _ b => t.2 (.base b)⟩
    exact ⟨α,g,t,(recursiveHeight k e o).mpr ⟨_,t,g⟩,β,
      below e v g r z.2.1 z.1,d,r,l⟩

theorem fromIndices (p : chain M (Recursive M w) n α) :
    ∃ a, Level M w α a ∧ Linked M w n α a := by
  induction n generalizing α with
  | zero =>
    obtain ⟨a,t,g⟩ := p
    exact ⟨a,t,levelHeight k e o t,(reflectOrdinary k e o t).mp g,a,t,g⟩
  | succ i ih =>
    obtain ⟨⟨a,t,g⟩,β,r,u⟩ := p
    obtain ⟨b,v,z⟩ := ih u
    exact ⟨a,t,levelHeight k e o t,(reflectOrdinary k e o t).mp g,
      ⟨a,t,g⟩,β,r,b,(v.1.less k e t.1).mp r,z⟩

theorem chains (n : Nat) :
    (∃ α, chain M (Recursive M w) n α) ↔ ∃ h, chain M (mahlo M) n h := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨a,_,l⟩ := fromIndices k e o p
    exact ⟨a,l.members⟩
  · rintro ⟨_,p⟩
    obtain ⟨α,l⟩ := fromMembers k e o p
    exact ⟨α,l.indices⟩

end MahloDomains.Stages

module

public import IIR.Heights.Minimum

@[expose] public section

set_option autoImplicit false

/-!
# Closure under total single-valued ordinal graphs

A graph assertion has just one arbitrary witness in front of a bounded
matrix. The target is only required to be closed under the values. There
is no requirement that it contain the parameters or the graph witnesses.
-/
namespace MahloDomains.Graphs
open SetLogic Stratification.Hierarchy
variable {D : Type} {M : Model D} {n : Nat} {A : F (n+3)}
  {ρ : Fin n → D} {x y : D}

def relation (A : F (n+3)) (M : Model D) (ρ : Fin n → D) (x y : D) :=
  ∃ t, Sat M (cons t (cons y (cons x ρ))) A

def Map (A : F (n+3)) (M : Model D) (ρ : Fin n → D) :=
  ∀ x, Origin.Ordinal M x → ∃ y, Origin.Ordinal M y ∧ relation A M ρ x y ∧
    ∀ z, Origin.Ordinal M z → relation A M ρ x z → z = y

def Closed (A : F (n+3)) (M : Model D) (ρ : Fin n → D) (d : D) :=
  ∀ x, M.mem x d → Origin.Ordinal M x → ∀ y, Origin.Ordinal M y →
    relation A M ρ x y → M.mem y d

def Fixed (M : Model D) :=
  ∀ {n} (A : F (n+3)), Matrix A → ∀ ρ, Map A M ρ → ∃ d, Marked M d ∧ Closed A M ρ d

def ask (A : F (n+3)) : F (n+2) :=
  .or (neg (ren (fun _ => 1) (Origin.dOrdinal .bounded).form))
    (bex 0 (.and (ren (fun _ => 0) (Origin.dOrdinal .bounded).form)
      (bex 1 (ren (up (up Fin.succ)) A))))

theorem bounded (m : Matrix A) : Matrix (ask A) := by
  have q : Matrix (Origin.dOrdinal .bounded).form := (Origin.dOrdinal .bounded).valid
  exact .either (q.rename _).dual (.some (.both (q.rename _) (.some (m.rename _))))

theorem read (e : Extensional M) (b x : D) :
    Sat M (cons b (cons x ρ)) (ask A) ↔
      (¬ Origin.Ordinal M x) ∨ (∃ y, M.mem y b ∧ Origin.Ordinal M y ∧
        ∃ t, M.mem t b ∧ Sat M (cons t (cons y (cons x ρ))) A) := by
  simp only [ask,Sat,sat_neg,sat_bex,sat_ren,cons_up]
  apply or_congr (not_congr ((Origin.dOrdinal .bounded).spec M e (fun _ => x)))
  exact exists_congr fun y => and_congr_right fun _ =>
    and_congr ((Origin.dOrdinal .bounded).spec M e (fun _ => y)) Iff.rfl

theorem total (k : KPRules M) (e : Extensional M) (p : Map A M ρ) :
    Move.ForAll (ask A) M ρ := by
  intro x
  by_cases h : Origin.Ordinal M x
  · obtain ⟨y,o,⟨t,g⟩,_⟩ := p _ h
    obtain ⟨b,m,l⟩ := k.pair y t
    exact ⟨b,(read e b x).mpr (.inr ⟨y,m,o,t,l,g⟩)⟩
  exact ⟨x,(read e x x).mpr (.inl h)⟩

theorem forward (k : KPRules M) (e : Extensional M) (u : Full M) : Fixed M := by
  intro n A m ρ p
  obtain ⟨d,b,l,q⟩ := u (ask A) (bounded m) ρ (total k e p)
  refine ⟨d,b,?_⟩
  intro x hx ox y oy hy
  obtain ⟨z,h,r⟩ := (Parameters.inner b.1.trans (bounded m) l).mp q x hx
  obtain ⟨a,m',o',t,_,f⟩ := ((read e z x).mp r).resolve_left (fun bad => bad ox)
  obtain ⟨v,_,_,s⟩ := p x ox
  have eq := (s y oy hy).trans (s a o' ⟨t,f⟩).symm
  exact eq.symm ▸ b.1.trans h m'

end MahloDomains.Graphs

/-!
# Ordinal cost of answering one level

Covering a set by a level is required only for the converse direction.
This is verified for the internal structure of every marked domain.
The sole collection below collects ordinary answers to the given test.
-/
namespace MahloDomains.Graphs
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy Stages
variable {D : Type} {M : Model D} {w p h α ξ η X Y : D} {A : F 3}

def Covered (M : Model D) (w : D) :=
  ∀ x, ∃ ξ, ∃ X, Stages.Index M w ξ X ∧ M.mem x X

def Meeting (A : F 3) (M : Model D) (p X Y : D) :=
  M.mem p Y ∧ ∀ x, M.mem x X → ∃ y, M.mem y Y ∧ Evaluate A M y x p

def Enough (A : F 3) (M : Model D) (w p ξ η : D) :=
  Origin.Ordinal M η ∧ M.mem ξ η ∧
    ∃ X Y, Stage M w ξ X ∧ Stage M w η Y ∧ Meeting A M p X Y

def dMeeting (f : Matrix A) : Defines .bounded (n := 3)
    (fun _ M ρ => Meeting A M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Meeting
  repeat' first | apply onEvaluate f | formula_step

def onMeeting {n : Nat} (f : Matrix A) {u v t : Val n}
    (i : Formula.Index u) (j : Formula.Index v) (l : Formula.Index t) :
    Defines .bounded (n := n) (fun D M ρ =>
      Meeting A M (u D M ρ) (v D M ρ) (t D M ρ)) :=
  at3 (P := fun _ => Meeting A) (dMeeting f) i j l

def dEnough (f : Matrix A) : Defines .unbounded (n := 4)
    (fun _ M ρ => Enough A M (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Enough
  repeat' first | apply Origin.atOrdinal | apply onStage |
    (apply Defines.weaken; apply onMeeting f) | formula_step

variable (k : KPRules M) (e : Extensional M)
include k e

theorem fromMarked (r : Marked M h) :
    ∃ v, Origin.Omega (onDomain M h) v ∧ Covered (onDomain M h) v := by
  obtain ⟨t,v,o,s⟩ := r.2
  let w' : {z // M.mem z h} := ⟨t,v⟩
  let N := onDomain M h
  have a := (kp_rules _).mp (r.admissibleProof k e).2
  have b := ext_domain e r.1.trans
  refine ⟨w',(Origin.absolute_omega e r.1.trans w').mpr o,?_⟩
  intro x
  obtain ⟨c,m,u,l,q,R,j,g⟩ := s x.val x.property
  let c' : {z // M.mem z h} := ⟨c,m⟩
  let u' : {z // M.mem z h} := ⟨u,l⟩
  have z : Stage N w' c' u' :=
    ⟨⟨R,j⟩,(trace_iff e r.1.trans w' ⟨R,j⟩ c' u').mpr g⟩
  obtain ⟨ξ,ox,U,X,h',z',σ⟩ := Stages.bounded a b w' c'
  obtain rfl := deterministic a b w' c' U u' h' z
  exact ⟨ξ,X,⟨ox,z'⟩,σ x q⟩

theorem hasCost (o : Origin.Omega M w) (c : Covered M w)
    (f : Matrix A) (t : Move.ForAll A M (one p)) (a : Origin.Ordinal M ξ) :
    ∃ η, Enough A M w p ξ η := by
  obtain ⟨X,l⟩ := Stratification.Hierarchy.stages k e w ξ
  obtain ⟨U,r⟩ := k.col A f (one p) X (fun x _ => t x)
  let s := Horn.modelStock k
  let xs := [X,U,p]
  obtain ⟨η,Y,h,i⟩ := c (s.finite xs)
  have tr := Stage.trans k e (w := w) (fun {_ _} x y => o.1.1.1 _ x _ y) _ _ h.2
  have m : M.mem ξ η := (Stages.Index.less k e ⟨a,l⟩ h).mpr
    (tr i (s.member (xs := xs) (.head _)))
  refine ⟨η,h.1,m,X,Y,l,h.2,tr i (s.member (xs := xs) (.tail _ (.tail _ (.head _)))),?_⟩
  intro x u
  obtain ⟨y,b,j⟩ := r x u
  exact ⟨y,tr (tr i (s.member (xs := xs) (.tail _ (.head _)))) b,j⟩

theorem cost (o : Origin.Omega M w) (c : Covered M w)
    (f : Matrix A) (t : Move.ForAll A M (one p)) (a : Origin.Ordinal M ξ) :
    ∃ η, Enough A M w p ξ η ∧ ∀ γ, M.mem γ η → ¬ Enough A M w p ξ γ :=
  Origin.minimal k e (dEnough f) (cons ξ (cons p (one w))) (hasCost k e o c f t a)

end MahloDomains.Graphs

/-!
# A single existential witness defines the least answering ordinal

The witness contains the output and its register. Entries for all
smaller candidates are already in the register. Their outputs are
bounded by the very output whose minimality is being checked.
-/
namespace MahloDomains.Graphs
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {w p ξ η : D} {A : F 3}

def Selection (A : F 3) (M : Model D) (w p ξ η : D) :=
  Enough A M w p ξ η ∧ ∀ γ, M.mem γ η → ¬ Enough A M w p ξ γ

def Ticket (A : F 3) (M : Model D) (w p ξ η z : D) :=
  Origin.Ordinal M η ∧ M.mem ξ η ∧
  ∃ R, M.mem R z ∧ Register M w R ∧
    ∃ Y, M.mem Y z ∧ row M.mem R η Y ∧
      ∃ X, M.mem X Y ∧ row M.mem R ξ X ∧ Meeting A M p X Y ∧
        ∀ γ, M.mem γ η → M.mem ξ γ →
          ∀ V, M.mem V Y → row M.mem R γ V → ¬ Meeting A M p X V

def dTicket (f : Matrix A) : Defines .bounded (n := 5)
    (fun _ M ρ => Ticket A M (ρ 4) (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Ticket
  repeat' first | apply Origin.atOrdinal | apply onRegister | apply dRow | apply onMeeting f | formula_step

def args (p w : D) := cons p (one w)

variable (k : KPRules M) (e : Extensional M)
include k e

theorem unique (s : Selection A M w p ξ η) {ν : D}
    (t : Selection A M w p ξ ν) : η = ν := by
  rcases Origin.compare k e η ν s.1.1 t.1.1 with h|h|h
  · exact (t.2 η h s.1).elim
  · exact h
  · exact (s.2 ν h t.1).elim

theorem ticket_iff : (∃ z, Ticket A M w p ξ η z) ↔ Selection A M w p ξ η := by
  constructor
  · rintro ⟨_,o,m,R,_,r,Y,_,t,X,_,s,l,h⟩
    refine ⟨⟨o,m,X,Y,⟨R,r,s⟩,⟨R,r,t⟩,l⟩,?_⟩
    rintro γ v ⟨_,u,B,C,p',q',a⟩
    obtain ⟨V,j,b,_⟩ := (Rows.elim r e t).1 _ v
    obtain rfl := deterministic k e _ _ B X p' ⟨R,r,s⟩
    obtain rfl := deterministic k e _ _ C V q' ⟨R,r,b⟩
    exact h γ v u C j b a
  rintro ⟨⟨o,m,X,Y,s,⟨R,r,t⟩,l⟩,h⟩
  obtain ⟨B,j,b,_⟩ := (Rows.elim r e t).1 _ m
  obtain rfl := deterministic k e _ _ B X ⟨R,r,b⟩ s
  obtain ⟨z,i,g⟩ := k.pair R Y
  refine ⟨z,o,m,R,i,r,Y,g,t,B,j,b,l,?_⟩
  exact fun γ v u V _ c a => h γ v ⟨o.lower v,u,B,V,s,⟨R,r,c⟩,a⟩

theorem graph (f : Matrix A) :
    relation (dTicket f).form M (args p w) ξ η ↔ Selection A M w p ξ η := by
  rw [←ticket_iff k e]
  exact exists_congr fun z =>
    (dTicket f).spec M e (cons z (cons η (cons ξ (args p w))))

theorem totalMap (o : Origin.Omega M w) (c : Covered M w)
    (f : Matrix A) (t : Move.ForAll A M (one p)) :
    Map (dTicket f).form M (args p w) := by
  intro ξ h
  obtain ⟨η,s⟩ := cost k e o c f t h
  exact ⟨η,s.1.1,(graph k e f).mpr s,
    fun ν _ b => unique k e ((graph k e f).mp b) s⟩

end MahloDomains.Graphs

/-!
# From closure of values back to all the answers

The lower target need not receive the parameter by assumption. Apply the
closure condition at one of its indices, then use it at the index where
each new input occurs.
-/
namespace MahloDomains.Graphs
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy Stages
variable {D : Type} {M : Model D} {w p d x α : D} {A : F 3}
variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem position (m : Marked M d) (a : M.mem x d) :
    ∃ ξ, M.mem ξ d ∧ Origin.Ordinal M ξ ∧ ∃ X, Stage M w ξ X ∧ M.mem x X := by
  obtain ⟨v,h,c⟩ := fromMarked k e m
  obtain ⟨ξ,X,⟨r,l⟩,g⟩ := c ⟨x,a⟩
  have f := trace_up e m.1.trans l
  have b := (absolute (Origin.dOrdinal .bounded) e m.1.trans (cons ξ Fin.elim0)).mp r
  have t := Origin.omega_unique k e
    ((Origin.absolute_omega e m.1.trans v).mp h) o
  subst w
  exact ⟨ξ.val,ξ.property,b,X.val,f,g⟩

theorem answer (c : Covered M w) (f : Matrix A) (t : Move.ForAll A M (one p))
    (m : Marked M d) (v : Closed (dTicket f).form M (args p w) d) (a : M.mem x d) :
    M.mem p d ∧ ∃ y, M.mem y d ∧ Evaluate A M y x p := by
  obtain ⟨ξ,s,r,X,l,u⟩ := position k e o m a
  obtain ⟨η,q⟩ := cost k e o c f t r
  have i := v ξ s r η q.1.1 ((graph k e f).mpr q)
  obtain ⟨_,_,B,Y,g,j,b,z⟩ := q.1
  obtain rfl := deterministic k e _ _ X B l g
  have yy := ((m.fixed k e o).below k e j i).1
  obtain ⟨y,jy,bx⟩ := z _ u
  exact ⟨yy _ b,y,yy _ jy,bx⟩

theorem closedTest (c : Covered M w) (f : Matrix A) (t : Move.ForAll A M (one p))
    (m : Marked M d) (v : Closed (dTicket f).form M (args p w) d) :
    ∃ h : M.mem p d, Move.ForAll A (onDomain M d) (one ⟨p,h⟩) := by
  obtain ⟨_,g⟩ := m.1.inhabited
  have h := (answer k e o c f t m v g).1
  exact ⟨h,(opened_iff f e m.1.trans h).mpr
    (fun x l => (answer k e o c f t m v l).2)⟩

theorem recover (c : Covered M w) (r : Fixed M) : Full M := by
  apply Unary.all k e
  intro p t
  have f := Triple.universal.bounded
  obtain ⟨d,m,v⟩ := r _ (dTicket f).valid _ (totalMap k e o c f t)
  exact ⟨d,m,closedTest k e o c f t m v⟩

omit o in
theorem atLevel (p : Stages.Level M w α d) (o : Origin.Omega M w) :
    Fixed (onDomain M d) ↔ Stages.Reflects M w α d := by
  have h := (kp_rules _).mp p.2.2
  have l := ext_domain e p.2.1
  obtain ⟨r,b,c⟩ := fromMarked k e (Stages.marked k e o p)
  rw [Stages.reflectMarked k e o p]
  exact ⟨recover h l b c,forward h l⟩

end MahloDomains.Graphs

/-!
# The ordinal formulation, including the stronger targets

The graph and its witnesses live in the original domain. The value must
fall below the selected ordinal. The parameters need not be below it.
-/
namespace MahloDomains.Graphs
open SetLogic Seven.Graph Seven.Recode Stratification.Hierarchy Stages
variable {D : Type} {M : Model D} {w α β a : D} {i n : Nat} {A : F (n+3)}

def Below (A : F (n+3)) (M : Model D) (a β : D)
    (ρ : Fin n → {z // M.mem z a}) :=
  ∀ x : {z // M.mem z a}, M.mem x.val β →
    ∀ y, Origin.Ordinal (onDomain M a) y →
      relation A (onDomain M a) ρ x y → M.mem y.val β

def Cuts (M : Model D) (w α a : D) (i : Nat) :=
  ∀ {n} (A : F (n+3)), Matrix A → ∀ ρ, Map A (onDomain M a) ρ →
    ∃ β, M.mem β α ∧ Degrees M w i β ∧ Below A M a β ρ

variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem closed_iff (p : Stages.Level M w α a)
    {b : {z // M.mem z a}} (r : Stages.Level M w β b.val)
    (ρ : Fin n → {z // M.mem z a}) :
    Closed A (onDomain M a) ρ b ↔ Below A M a β ρ := by
  have g := levelHeight k e o r
  have abs (z : {z // M.mem z a}) :
      Origin.Ordinal (onDomain M a) z ↔ Origin.Ordinal M z.val :=
    absolute (Origin.dOrdinal .bounded) e p.2.1 (cons z Fin.elim0)
  constructor
  · intro t x h y l s
    obtain ⟨u,m⟩ := g.exact.mp h
    exact g.exact.mpr ⟨t x u ((abs x).mpr m) y l s,(abs y).mp l⟩
  intro t x u m y l s
  exact g.1 _ (t x (g.exact.mpr ⟨u,(abs x).mp m⟩) y l s)

theorem enoughCuts (i : Nat) (p : Stages.Level M w α a)
    (u : Stages.Reflects M w α a) : Cuts M w α a i := by
  intro n A f ρ m
  have r := (kp_rules _).mp p.2.2
  have l := ext_domain e p.2.1
  obtain ⟨β,j,d,b,g,v,h⟩ := (reflection k e o i p).mpr u (ask A) (bounded f) ρ
    (total r l m)
  refine ⟨β,j,d,(closed_iff k e o p g ρ).mp ?_⟩
  intro x hx ox y oy hy
  obtain ⟨z,hz,q⟩ := (Parameters.inner (show Transitive (onDomain M a) b from
    fun {_ _} t u => g.2.1 t u) (bounded f) v).mp h x hx
  obtain ⟨y',s,t,w',_,q'⟩ := ((read l z x).mp q).resolve_left (fun no => no ox)
  obtain ⟨y₀,_,_,j'⟩ := m x ox
  have eq := (j' y oy hy).trans (j' y' t ⟨w',q'⟩).symm
  subst y'
  exact g.2.1 hz s

theorem back (i : Nat) (p : Stages.Level M w α a) (t : Cuts M w α a i) :
    Stages.Reflects M w α a := by
  apply (atLevel k e p o).mp
  intro n A f ρ m
  obtain ⟨β,l,d,u⟩ := t A f ρ m
  obtain ⟨b,q⟩ := d.base
  have hb := (q.1.less k e p.1).mp l
  let b' : {z // M.mem z a} := ⟨b,hb⟩
  exact ⟨b',(marked_iff e p.2.1 b').mpr (marked k e o q),
    (closed_iff k e o p (b := b') q ρ).mpr u⟩

theorem exactOrdinal (i : Nat) :
    Recursive M w α ↔ ∃ a, Stages.Level M w α a ∧ Cuts M w α a i :=
  exists_congr fun _ => and_congr_right fun p =>
    ⟨enoughCuts k e o i p,back k e o i p⟩

end MahloDomains.Graphs

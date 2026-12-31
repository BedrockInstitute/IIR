module

public import IIR.Heights.SingleGraph

@[expose] public section

set_option autoImplicit false

/-!
# First-order definable transitive classes

An external predicate need not inherit induction. A pure definition of
the predicate suffices to turn each induction instance of the class back
into an instance over the ambient structure.
-/
namespace MahloDomains.Section
open SetLogic
variable {D : Type} {M : Model D} {X : D → Prop} {n : Nat} {A : F n} {P : F 1}

def headVar (P : F 1) : F (n+1) := ren (fun _ => 0) P

def translate (P : F 1) {n : Nat} : F n → F n
  | .mem i j => .mem i j
  | .nmem i j => .nmem i j
  | .ad i => .ad i
  | .nad i => .nad i
  | .and A B => .and (translate P A) (translate P B)
  | .or A B => .or (translate P A) (translate P B)
  | .ex A => .ex (.and (headVar P) (translate P A))
  | .all A => .all (imp (headVar P) (translate P A))

theorem isPure (q : Pure P) (b : Pure A) : Pure (translate P A) := by
  induction b with
  | pos => exact .pos
  | negative => exact .negative
  | both _ _ i j => exact .both i j
  | join _ _ i j => exact .join i j
  | each _ i => exact .each ((q.rename _).imp i)
  | some _ i => exact .some (.both (q.rename _) i)

variable (a : ∀ x, Sat M (one x) P ↔ X x)
include a

theorem test (ρ : Fin n → D) (x : D) : Sat M (cons x ρ) (headVar P) ↔ X x := by
  have e : cons x ρ ∘ (fun _ : Fin 1 => 0) = one x :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [headVar,sat_ren,e]
  exact a x

theorem transfer (ρ : Fin n → Subtype X) (B : F n) :
    Sat M (Subtype.val ∘ ρ) (translate P B) ↔ Sat (model M X) ρ B := by
  induction B with
  | mem | nmem | ad | nad => rfl
  | and _ _ i j => rw [translate,Sat,Sat,i,j]
  | or _ _ i j => rw [translate,Sat,Sat,i,j]
  | all B ih =>
    rw [translate,Sat,Sat]
    constructor
    · intro u x
      rw [← ih,Horn.cons_map]
      exact (sat_imp ..).mp (u x.val) ((test a _ _).mpr x.property)
    intro u x
    rw [sat_imp,test a]
    intro m
    have b := (ih (cons ⟨x,m⟩ ρ)).mpr (u ⟨x,m⟩)
    rw [Horn.cons_map] at b
    exact b
  | ex B ih =>
    rw [translate,Sat,Sat]
    constructor
    · rintro ⟨x,m,u⟩
      refine ⟨⟨x,(test a _ _).mp m⟩,?_⟩
      rw [← ih,Horn.cons_map]
      exact u
    rintro ⟨x,u⟩
    have b := (ih (cons x ρ)).mpr u
    rw [Horn.cons_map] at b
    exact ⟨x.val,(test a _ _).mpr x.property,b⟩

theorem inductionRule (q : Pure P) (k : KPRules M) (t : closed M X)
    (B : F (n+1)) (p : Pure B) (ρ : Fin n → Subtype X) :
    SetInd (model M X) (fun x => Sat (model M X) (cons x ρ) B) := by
  let L := imp (headVar P) (translate P B)
  have ok : Pure L := (q.rename _).imp (isPure q p)
  let σ := Subtype.val ∘ ρ
  have eq (x : D) : Sat M (cons x σ) L ↔
      ∀ m : X x, Sat (model M X) (cons ⟨x,m⟩ ρ) B := by
    rw [sat_imp,test a]
    refine forall_congr' fun m => ?_
    have e := transfer a (cons ⟨x,m⟩ ρ) B
    rw [Horn.cons_map] at e
    exact e
  intro step x
  apply (eq x.val).mp (k.induction L ok σ ?_ x.val) x.property
  intro y ih
  exact (eq y).mpr fun m =>
    step ⟨y,m⟩ fun z h => (eq z.val).mp (ih z.val h) (t m h)

end MahloDomains.Section

/-!
# The class obtained by taking all registered levels

The stage indices in this first description range over the whole model.
No large register, proper-class induction or well-foundedness of the
ambient membership relation is assumed.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w x y z c i j : D}

def Made (M : Model D) (x : D) :=
  ∃ w, Origin.Omega M w ∧ ∃ c b, Stage M w c b ∧ M.mem x b

abbrev Entry (M : Model D) := Subtype (Made M)
abbrev world (M : Model D) := Section.model M (Made M)

def dMade : Defines .unbounded (n := 1) (fun _ M ρ => Made M (ρ 0)) := by
  unfold Made
  repeat' first | apply onStage | (apply Defines.weaken; apply onOmega) | formula_step

theorem spec (e : Extensional M) (x : D) : Sat M (one x) dMade.form ↔ Made M x :=
  dMade.spec M e (one x)

variable (k : KPRules M) (e : Extensional M)
include k e

theorem closed : Section.closed M (Made M) := by
  rintro x y ⟨w,o,c,b,p,u⟩ v
  exact ⟨w,o,c,b,p,Stage.trans k e (w := w) (fun {_ _} h t => o.1.1.1 _ h _ t) c b p u v⟩

theorem extensional : Extensional (world M) := Arithmetic.subext (closed k e) e

theorem inductionRule {n} (A : F (n+1)) (a : Pure A) (ρ : Fin n → Entry M) :
    SetInd (world M) (fun x => Sat (world M) (cons x ρ) A) :=
  Section.inductionRule (spec e) dMade.valid k (closed k e) A a ρ

variable (o : Origin.Omega M w)
include o

theorem madeStage (q : Stage M w c x) : Made M x := by
  obtain ⟨i,m,_⟩ := k.pair c c
  obtain ⟨a,p⟩ := stages k e w i
  exact ⟨w,o,i,a,p,(p.below k e q m).2.1⟩

theorem madeMarked (p : Marked M x) : Made M x := madeStage k e o (p.fixed k e o)

theorem natural : Made M w := by
  obtain ⟨a,p⟩ := stages k e w w
  obtain ⟨x,v⟩ := o.1.2.1
  obtain ⟨_,_,b⟩ := p.children e v
  exact ⟨w,o,w,a,p,b.2.2.2.1⟩

theorem level (p : Made M x) : ∃ i a, Stage M w i a ∧ M.mem x a := by
  obtain ⟨v,h,g⟩ := p
  exact Origin.omega_unique k e h o ▸ g

theorem two (p : Made M x) (q : Made M y) :
    ∃ i a, Stage M w i a ∧ M.mem x a ∧ M.mem y a := by
  obtain ⟨i,a,b,m⟩ := level k e o p
  obtain ⟨j,c,f,r⟩ := level k e o q
  obtain ⟨u,h,l⟩ := k.pair i j
  obtain ⟨d,v⟩ := stages k e w u
  exact ⟨u,d,v,(v.below k e b h).1 _ m,(v.below k e f l).1 _ r⟩

theorem four (p : Made M x) (q : Made M y) (r : Made M z) (s : Made M j) :
    ∃ i a, Stage M w i a ∧ M.mem x a ∧ M.mem y a ∧ M.mem z a ∧ M.mem j a := by
  obtain ⟨a,b,c,i,t⟩ := two k e o p q
  obtain ⟨l,h,d,m,n⟩ := two k e o r s
  obtain ⟨u,v,g⟩ := k.pair a l
  obtain ⟨f,x'⟩ := stages k e w u
  have j' := (x'.below k e c v).1
  have i' := (x'.below k e d g).1
  exact ⟨u,f,x',j' _ i,j' _ t,i' _ m,i' _ n⟩

theorem pair : PairBound (world M) := by
  intro x y
  obtain ⟨_,b,p,m,t⟩ := two k e o x.property y.property
  exact ⟨⟨b,madeStage k e o p⟩,m,t⟩

theorem unionBound : UnionBound (world M) := by
  intro x
  obtain ⟨i,a,p,m⟩ := level k e o x.property
  have f := Stage.trans k e (w := w) (fun {_ _} h t => o.1.1.1 _ h _ t) i a p
  exact ⟨⟨a,madeStage k e o p⟩,fun _ t _ n => f (f m t) n⟩

end MahloDomains.Kernel

/-!
# One class collection argument, also for ambient input sets

The input set can lie outside the class. Collection is applied to a
bounded predicate on packages of stage certificates. The union of the
packages supplies a single set-index, not necessarily an ordinal.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {w x y z : D} {A : F 3}
variable (k : KPRules M) (e : Extensional M) (o : Origin.Omega M w)
include k e o

theorem record (p : Made M y) (h : Evaluate A M y x z) :
    ∃ W, Answer A M w z x W := by
  obtain ⟨c,b,⟨R,m⟩,l⟩ := level k e o p
  let s := Horn.modelStock k
  let xs := [c,b,R]
  exact ⟨s.finite xs,c,s.member (xs := xs) (.head _),
    b,s.member (xs := xs) (.tail _ (.head _)),
    R,s.member (xs := xs) (.tail _ (.tail _ (.head _))),m,y,l,h⟩

theorem gather (f : Matrix A) (p : ∀ s, M.mem s x → ∃ y, Made M y ∧ Evaluate A M y s z) :
    ∃ b, Made M b ∧ ∀ s, M.mem s x → ∃ y, M.mem y b ∧ Evaluate A M y s z := by
  have t (s : D) (m : M.mem s x) : ∃ W, Answer A M w z s W := by
    obtain ⟨_,q,h⟩ := p s m
    exact record k e o q h
  obtain ⟨S,h⟩ := (dAnswer f).col k e (cons z (one w)) x t
  obtain ⟨U,u⟩ := k.union S
  obtain ⟨b,g⟩ := stages k e w U
  refine ⟨b,madeStage k e o g,fun s v => ?_⟩
  obtain ⟨W,r,c,l,d,_,R,_,j,y,q,i⟩ := h s v
  have t' : Stage M w c d := ⟨R,j⟩
  exact ⟨y,(g.below k e t' (u W r c l)).1 _ q,i⟩

theorem collect (f : Matrix A) (p : Entry M) :
    CanCollect (world M) (fun s y => Evaluate A (world M) y s p) := by
  have abs (x y : Entry M) :
      Evaluate A (world M) y x p ↔ Evaluate A M y.val x.val p.val := by
    rw [Evaluate,Section.same (closed k e) f,Horn.cons_map,Horn.cons_map,Horn.cons_map]
    have l : Subtype.val ∘ (Fin.elim0 : Fin 0 → Entry M) = (Fin.elim0 : Fin 0 → D) :=
      funext fun i => Fin.elim0 i
    rw [l]
    rfl
  intro X r
  have t (s : D) (m : M.mem s X.val) : ∃ y, Made M y ∧ Evaluate A M y s p.val := by
    let s' : Entry M := ⟨s,closed k e X.property m⟩
    obtain ⟨y,u⟩ := r s' m
    exact ⟨y.val,y.property,(abs s' y).mp u⟩
  obtain ⟨b,v,h⟩ := gather k e o f t
  refine ⟨⟨b,v⟩,fun s u => ?_⟩
  obtain ⟨y,m,g⟩ := h s.val u
  let y' : Entry M := ⟨y,closed k e v m⟩
  exact ⟨y',m,(abs s y').mpr g⟩

/-- If all elements of an arbitrary ambient set are present, they can
be bounded together. The set itself need not be present. -/
theorem cover (p : ∀ s, M.mem s x → Made M s) : ∃ b, Made M b ∧ sub M.mem x b := by
  let eqn : F 3 := eqv 0 1
  have m : Matrix eqn := .both (.every .pos) (.every .pos)
  have eq (y s : D) : Evaluate eqn M y s w ↔ y = s := by
    unfold Evaluate eqn
    rw [sat_eqv]
    exact ⟨e y s,by rintro rfl; exact fun _ => Iff.rfl⟩
  obtain ⟨b,q,g⟩ := gather k e o m (fun s v => ⟨s,p s v,(eq s s).mpr rfl⟩)
  refine ⟨b,q,fun s v => ?_⟩
  obtain ⟨y,h,r⟩ := g s v
  exact (eq y s).mp r ▸ h

end MahloDomains.Kernel

/-!
# The inner structure satisfies the seven clauses

All four primitive bounded cuts are already included in a single
successor step on a common level. The collection clause uses the
ambient collection proof only for actual bounded, positive requests.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {w x y z : D} {n : Nat}
variable (k : KPRules M) (e : Extensional M)
include k e

theorem absolute {P : Rel n} (a : Defines .bounded P) (ρ : Fin n → Entry M) :
    P _ (world M) ρ ↔ P _ M (Subtype.val ∘ ρ) := by
  rw [← a.spec _ (extensional k e),← a.spec M e,Section.same (closed k e) a.valid]

variable (o : Origin.Omega M w)
include o

theorem cut (c : Cut) (f : Allowed c) (u i j z : Entry M) :
    ∃ y, slice c (world M) y u i j z := by
  obtain ⟨a,b,t,l,m,d,h⟩ := four k e o u.property i.property j.property z.property
  obtain ⟨B,s⟩ := Stratification.Hierarchy.bound k e c b
  obtain ⟨y,_,r⟩ := s z.val h j.val d i.val m u.val l
  obtain ⟨v,g,_⟩ := k.pair a a
  obtain ⟨V,p⟩ := stages k e w v
  have q := (p.below k e t g).elim e (Next.cut f ⟨z.val,h,j.val,d,i.val,m,u.val,l,r⟩)
  let y' : Entry M := ⟨y,w,o,v,V,p,q⟩
  exact ⟨y',(absolute k e (dSlice c) (cons y' (cons u (cons i (cons j (cons z Fin.elim0)))))).mpr r⟩

theorem sepStep (c : Cut) (p : Allowed c) (ρ : Fin 3 → Entry M) :
    CanSeparate (world M) (fun x => Sat (world M) (cons x ρ) c.form) := by
  intro u
  obtain ⟨y,l,t⟩ := cut k e o c p u (ρ 0) (ρ 1) (ρ 2)
  have f : cons (ρ 0) (cons (ρ 1) (cons (ρ 2) Fin.elim0)) = ρ := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [f] at l t
  exact ⟨y,fun x => ⟨l x,fun m => (t x m.1 m.2)⟩⟩

theorem padded (c : Seven.Expr (n+1)) (f : Ren (n+1) 4)
    (p : Allowed (pad c f)) (lift : Ren 3 n) (l : ∀ i, up lift (f i) = i) :
    TrueIn (world M) (close (separate c.form)) := by
  apply (true_sep ..).mpr
  intro ρ
  have t := sepStep k e o _ p (ρ ∘ lift)
  have g (x : Entry M) : cons x (ρ ∘ lift) ∘ f = cons x ρ := by
    rw [← cons_up]
    exact funext fun i => congrArg (cons x ρ) (l i)
  simpa only [pad,sat_ren,g] using t

theorem twoParams : TrueIn (world M) (close (separate Seven.sPair.form)) := by
  apply padded k e o Seven.sPair (cons 0 (cons 1 (cons 2 Fin.elim0))) (.inl rfl)
    (cons 0 (cons 1 (cons 1 Fin.elim0)))
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i

theorem oneParam (c : Seven.Expr 2) (p : Allowed (pad c (cons 0 (cons 1 Fin.elim0)))) :
    TrueIn (world M) (close (separate c.form)) := by
  apply padded k e o c (cons 0 (cons 1 Fin.elim0)) p (fun _ => 0)
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i

theorem seven : Seven.Valid (world M) := by
  intro c u
  simp only [Seven.table,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (true_pair ..).mpr (pair k e o)
  · exact (true_union ..).mpr (unionBound k e o)
  · exact twoParams k e o
  · exact oneParam k e o Seven.sUnion (.inr (.inl rfl))
  · exact oneParam k e o Seven.sRow (.inr (.inr (.inl rfl)))
  · exact (true_sep ..).mpr (sepStep k e o Seven.sPack (.inr (.inr (.inr rfl))))
  apply (true_col ..).mpr
  intro ρ
  rw [←Slice.one_eq ρ]
  exact collect k e o Seven.bounded (ρ 0)

end MahloDomains.Kernel

/-!
# The inner class satisfies full KP

Definable relativization supplies induction for every pure formula.
Separation and collection follow from the original seven tests, with
extensionality and the old least infinite ordinal.
-/
namespace MahloDomains.Kernel
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {w : D}
variable (k : KPRules M) (e : Extensional M)
include k e

theorem omega (o : Origin.Omega M w) : Origin.Omega (world M) ⟨w,natural k e o⟩ :=
  (absolute k e (Origin.dOmega .bounded) (one ⟨w,natural k e o⟩)).mpr o

theorem rules : KPRules (world M) := by
  obtain ⟨v,g⟩ := Origin.exists_omega k e
  have t := extensional k e
  have change : LeftSubst (world M).mem := by
    intro x y z q u
    have eq := t x y fun _ => q.right
    exact eq ▸ u
  have base : ∃ x, empty (world M).mem x := by
    obtain ⟨x,m,t⟩ := Origin.first_member k e g.1
    exact ⟨⟨x,closed k e (natural k e g) m⟩,fun y h => t y.val h⟩
  have z := (seven k e g).local_rules change base ⟨_,(omega k e g).1.2⟩
  exact ⟨fun x y _ eq => t x y eq ▸ id,pair k e g,unionBound k e g,z.inf,
    fun A => inductionRule k e A,fun _ => z.can_separate t,fun _ => z.can_collect t⟩

theorem models : Models (world M) KP := (kp_rules _).mpr (rules k e)

end MahloDomains.Kernel

module

public import IIR.Marked.FiniteTails

@[expose] public section

set_option autoImplicit false

/-!
# Membership comparison of the constructed stages

The two inductions are ordinary instances of set induction in the given KP
model. An element in the difference of two levels has an origin one step back.
Comparison with that earlier level forces the entire next step of the smaller
level into the larger one.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}
variable {w x y z a b c : D}

def dUnique : Defines .unbounded (n := 2) (fun _ M ρ =>
    ∀ a b, Stage M (ρ 1) (ρ 0) a → Stage M (ρ 1) (ρ 0) b → a = b) := by
  repeat' first | apply onStage | formula_step

def dTrans : Defines .unbounded (n := 2) (fun _ M ρ =>
    ∀ a, Stage M (ρ 1) (ρ 0) a → Origin.closed M a) := by
  unfold Origin.closed
  repeat' first | apply onStage | formula_step

def Comparable (M : Model D) (w a b : D) := a = b ∨ Covers M w a b ∨ Covers M w b a
def Compare (M : Model D) (w x y : D) :=
  ∀ a b, Stage M w x a → Stage M w y b → Comparable M w a b

def dCompare : Defines .unbounded (n := 3)
    (fun _ M ρ => Compare M (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Compare Comparable
  repeat' first | apply onStage | (apply Defines.weaken; apply onCovers) | formula_step

def dCompareAll : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ y, Compare M (ρ 1) (ρ 0) y) := by
  apply Defines.all
  exact dCompare

def dStretch : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ a b, Stage M (ρ 1) (ρ 0) a → Stage M (ρ 1) a b → sub M.mem a b) := by
  unfold sub
  repeat' first | apply onStage | formula_step

theorem Comparable.flip (q : Comparable M w a b) : Comparable M w b a := by
  rcases q with rfl|h|h
  · exact .inl rfl
  · exact .inr (.inr h)
  · exact .inr (.inl h)

variable (K : KPRules M) (e : Extensional M)
include K e

theorem deterministic (w : D) :
    ∀ x a b, Stage M w x a → Stage M w x b → a = b := by
  apply dUnique.induction K e (cons w Fin.elim0)
  intro x ih a b p q
  have f {r s : D} (g : Stage M w x r) (h : Stage M w x s) : sub M.mem r s := by
    intro u t
    obtain ⟨z,m,c,k,l⟩ := g.origins e t
    obtain ⟨d,j,v⟩ := h.children e m
    obtain rfl := ih z m c d k j
    exact v.elim e l
  exact e a b fun _ => ⟨f p q _,f q p _⟩

theorem Stage.below (t : Stage M w x a) (g : Stage M w y b)
    (m : M.mem y x) : Covers M w b a := by
  obtain ⟨c,u,h⟩ := t.children e m
  exact deterministic K e w y c b u g ▸ h

theorem Stage.trans (ow : Transitive M w) :
    ∀ x a, Stage M w x a → Transitive M a := by
  suffices ∀ x a, Stage M w x a → Origin.closed M a from
    fun x a t _ _ m j => this x a t _ m _ j
  apply dTrans.induction K e (cons w Fin.elim0)
  intro x ih a t y m u b
  obtain ⟨z,v,c,g,h⟩ := t.origins e m
  exact (t.below K e g v).elim e (h.trans (fun _ _ l f => ih z v c g _ l _ f) ow b)

theorem difference (t : Stage M w y b)
    (h : ∀ z, M.mem z y → ∀ c, Stage M w z c → Comparable M w a c)
    (n : ¬ sub M.mem b a) : Covers M w a b := by
  apply Classical.byContradiction
  intro refuse
  apply n
  intro u m
  obtain ⟨z,v,c,g,l⟩ := t.origins e m
  have p := t.below K e g v
  rcases h z v _ g with rfl|q|q
  · exact (refuse p).elim
  · exact (refuse (q.into p.1)).elim
  · exact q.elim e l

theorem linear (w : D) : ∀ x y, Compare M w x y := by
  apply dCompareAll.induction K e (cons w Fin.elim0)
  intro x ih
  apply dCompare.induction K e (cons x (cons w Fin.elim0))
  intro y jh a b p q
  by_cases r : sub M.mem a b
  · by_cases s : sub M.mem b a
    · exact .inl (e _ _ fun _ => ⟨r _,s _⟩)
    · exact .inr (.inl (difference K e q (fun z v c g => jh z v a c p g) s))
  · exact .inr (.inr (difference K e p (fun z v c g => (ih z v y c b g q).flip) r))

theorem compareSub (t : Stage M w x a) (g : Stage M w y b) (s : sub M.mem a b) :
    a = b ∨ Covers M w a b := by
  rcases linear K e w x y a b t g with h|h|h
  · exact .inl h
  · exact .inr h
  · exact (Origin.no_self K e b (s _ h.2.1)).elim

theorem stretch (w : D) : ∀ x a b, Stage M w x a → Stage M w a b → sub M.mem a b := by
  apply dStretch.induction K e (cons w Fin.elim0)
  intro x ih a b p q u j
  obtain ⟨y,m,c,g,l⟩ := p.origins e j
  have v := (p.below K e g m).2.1
  obtain ⟨d,r,h⟩ := q.children e v
  rcases compareSub K e g r (ih y m c d g r) with rfl|o
  · exact h.elim e l
  · exact h.1 _ (o.elim e l)

end Stratification.Hierarchy

/-!
# A bounded predicate for the marked admissible sets

The test asks for records inside the candidate domain only. This keeps even
negative occurrences in bounded formulas absolute. Existence of records in
the ambient model alone would not suffice.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat}
variable {w x y z a b c h R : D}

def Trace (M : Model D) (w R x a : D) := Register M w R ∧ row M.mem R x a

def Visible (M : Model D) (w h z : D) :=
  ∃ x, M.mem x h ∧ ∃ a, M.mem a h ∧ M.mem z a ∧ ∃ R, M.mem R h ∧ Trace M w R x a

def Marked (M : Model D) (h : D) :=
  Interior M h Seven.table ∧
  ∃ w, M.mem w h ∧ Origin.Omega M w ∧ ∀ z, M.mem z h → Visible M w h z

def dTrace : Defines .bounded (n := 4)
    (fun _ M ρ => Trace M (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Trace
  repeat' first | apply onRegister | apply dRow | formula_step

def onTrace {a b c d : Val n}
    (i : Formula.Index a) (j : Formula.Index b) (k : Formula.Index c) (l : Formula.Index d) :
    Defines .bounded (n := n) (fun D M ρ =>
      Trace M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ)) :=
  at4 (P := fun _ => Trace) dTrace i j k l

def onOmega {a : Val n} (i : Formula.Index a) :
    Defines .bounded (n := n) (fun D M ρ => Origin.Omega M (a D M ρ)) :=
  at1 (P := fun _ => Origin.Omega) (Origin.dOmega _) i

def dMarked : Defines .bounded (n := 1) (fun _ M ρ => Marked M (ρ 0)) := by
  unfold Marked Visible
  apply Defines.conj
  · exact ⟨inside 0 Seven.table,matrix_inside ..,fun M _ ρ => sat_inside ..⟩
  · repeat' first | apply onOmega | apply onTrace | formula_step

def onMarked {a : Val n} (i : Formula.Index a) :
    Defines .bounded (n := n) (fun D M ρ => Marked M (a D M ρ)) :=
  at1 (P := fun _ => Marked) dMarked i

theorem trace_iff (e : Extensional M) (tr : Transitive M h)
    (w R x a : {x // M.mem x h}) :
    Trace (onDomain M h) w R x a ↔ Trace M w.val R.val x.val a.val :=
  absolute dTrace e tr (cons w (cons R (cons x (cons a Fin.elim0))))

theorem marked_iff (e : Extensional M) (tr : Transitive M h) (x : {x // M.mem x h}) :
    Marked (onDomain M h) x ↔ Marked M x.val :=
  absolute dMarked e tr (cons x Fin.elim0)

theorem internalTrace (e : Extensional M) (i : admissible M h)
    (ow : M.mem w h) (m : M.mem x h) :
    ∃ a, M.mem a h ∧ ∃ R, M.mem R h ∧ Trace M w R x a := by
  let w' : {x // M.mem x h} := ⟨w,ow⟩
  let x' : {x // M.mem x h} := ⟨x,m⟩
  obtain ⟨a,R,t⟩ := stages ((kp_rules _).mp i.2) (ext_domain e i.1) w' x'
  exact ⟨a.val,a.property,R.val,R.property,(trace_iff e i.1 w' R x' a).mp t⟩

theorem lineAbove (i : admissible M h) (p : M.mem x h) (q : M.mem y h) :
    ∃ z, M.mem z h ∧ M.mem x z ∧ M.mem y z := by
  obtain ⟨z,t,u⟩ := ((kp_rules _).mp i.2).pair ⟨x,p⟩ ⟨y,q⟩
  exact ⟨z.val,z.property,t,u⟩

theorem trace_up (e : Extensional M) (t : Transitive M h)
    {w x a : {z // M.mem z h}}
    (r : Stage (onDomain M h) w x a) : Stage M w.val x.val a.val := by
  obtain ⟨R,g⟩ := r
  exact ⟨R.val,(trace_iff e t w R x a).mp g⟩

variable (K : KPRules M) (e : Extensional M)
include K e

theorem omegaIn (i : admissible M h) (o : Origin.Omega M w) : M.mem w h := by
  obtain ⟨v,hv⟩ := Origin.exists_omega ((kp_rules _).mp i.2) (ext_domain e i.1)
  exact Origin.omega_unique K e ((Origin.absolute_omega e i.1 v).mp hv) o ▸ v.property

theorem Stage.localizes (i : admissible M h) (o : Origin.Omega M w)
    (m : M.mem x h) (p : Stage M w x a) : M.mem a h := by
  obtain ⟨b,hb,R,_,g⟩ := internalTrace e i (omegaIn K e i o) m
  exact deterministic K e w x b a ⟨R,g⟩ p ▸ hb

theorem Stage.runs (q : Stage M w h a) (i : admissible M h) (o : Origin.Omega M w)
    (m : M.mem x a) : Visible M w h x := by
  obtain ⟨u,v,y,g,p⟩ := q.origins e m
  obtain ⟨s,r,t,_⟩ := lineAbove i v v
  obtain ⟨b,hb,R,rR,hR⟩ := internalTrace e i (omegaIn K e i o) r
  exact ⟨s,r,b,hb,((Stage.below K e ⟨R,hR⟩ g t).elim e p),R,rR,hR⟩

theorem Stage.sub (q : Stage M w h a) (i : admissible M h) (o : Origin.Omega M w) :
    sub M.mem a h := by
  intro x v
  obtain ⟨_,_,_,m,t,_⟩ := q.runs K e i o v
  exact i.1 m t

theorem Marked.admissibleProof (p : Marked M h) : admissible M h :=
  ⟨p.1.trans,Seven.all_KP K e p.1⟩

theorem Marked.fixed (p : Marked M h) (o : Origin.Omega M w) : Stage M w h h := by
  obtain ⟨a,g⟩ := stages K e w h
  have u := g.sub K e (p.admissibleProof K e) o
  obtain ⟨_,v,_,r,hits⟩ := p
  obtain rfl := Origin.omega_unique K e o r
  have eq : a = h := by
    apply e
    intro z
    refine ⟨u z,fun i => ?_⟩
    obtain ⟨x,j,b,_,m,R,_,s⟩ := hits z i
    exact (g.below K e (show Stage M _ x b from ⟨R,s⟩) j).1 _ m
  exact eq ▸ g

theorem Marked.comparable (p : Marked M x) (q : Marked M y) :
    M.mem x y ∨ x = y ∨ M.mem y x := by
  obtain ⟨v,o⟩ := Origin.exists_omega K e
  rcases linear K e v x y x y (p.fixed K e o) (q.fixed K e o) with h|h|h
  · exact .inr (.inl h)
  · exact .inl h.2.1
  · exact .inr (.inr h.2.1)

theorem Stage.mark (q : Stage M w h a) (i : admissible M h) (o : Origin.Omega M w)
    (r : Interior M a Seven.table) : Marked M a := by
  have ai : admissible M a := ⟨r.trans,Seven.all_KP K e r⟩
  have v := omegaIn K e ai o
  refine ⟨r,w,v,o,fun z t => ?_⟩
  obtain ⟨x,u,b,_,l,R,_,s⟩ := q.runs K e i o t
  have g : Stage M w x b := ⟨R,s⟩
  have m := (q.below K e g u).2.1
  obtain ⟨c,j,S,f,p⟩ := internalTrace e ai v m
  exact ⟨b,m,c,j,stretch K e w x b c g ⟨S,p⟩ z l,S,f,p⟩

end Stratification.Hierarchy

/-!
# Lower stages and local separation

An admissible input supplies a common lower level for any two members of its
output. Repeating this twice more suffices for the four separation operations.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat}
variable {w h a b : D}

structure Context (M : Model D) (w h a : D) : Prop where
  kp : KPRules M
  ext : Extensional M
  omega : Origin.Omega M w
  adm : admissible M h
  stage : Stage M w h a

def Below (M : Model D) (w h b : D) := ∃ x, M.mem x h ∧ Stage M w x b

namespace Context
variable (v : Context M w h a)
include v

theorem trans : Transitive M a :=
  Stage.trans v.kp v.ext (w := w) (fun {_ _} p q => v.omega.1.1.1 _ p _ q) h a v.stage

theorem subset : sub M.mem a h := v.stage.sub v.kp v.ext v.adm v.omega

theorem wall : M.mem w h := omegaIn v.kp v.ext v.adm v.omega

theorem atBottom : M.mem w a := by
  obtain ⟨_,_,t⟩ := v.stage.children v.ext v.wall
  exact t.2.2.2.1

theorem contains (p : Below M w h b) : Covers M w b a := by
  obtain ⟨x,m,g⟩ := p
  exact v.stage.below v.kp v.ext g m

theorem one {u : D} (p : M.mem u a) :
    ∃ b, Below M w h b ∧ M.mem u b := by
  obtain ⟨x,m,b,_,t,R,_,r⟩ := v.stage.runs v.kp v.ext v.adm v.omega p
  exact ⟨b,⟨x,m,R,r⟩,t⟩

theorem two {u z : D} (p : M.mem u a) (q : M.mem z a) :
    ∃ b, Below M w h b ∧ M.mem u b ∧ M.mem z b := by
  obtain ⟨s,⟨x,m,r⟩,t⟩ := v.one p
  obtain ⟨d,⟨y,l,f⟩,g⟩ := v.one q
  obtain ⟨c,k,o,j⟩ := lineAbove v.adm m l
  obtain ⟨b,u⟩ := stages v.kp v.ext w c
  exact ⟨b,⟨c,k,u⟩,(u.below v.kp v.ext r o).1 _ t,(u.below v.kp v.ext f j).1 _ g⟩

theorem four {u i j k : D} (p : M.mem u a) (q : M.mem i a)
    (r : M.mem j a) (s : M.mem k a) :
    ∃ b, Below M w h b ∧ M.mem u b ∧ M.mem i b ∧ M.mem j b ∧ M.mem k b := by
  obtain ⟨x,t,m,l⟩ := v.two p q
  obtain ⟨y,g,f,o⟩ := v.two r s
  obtain ⟨b,z,e,d⟩ := v.two (v.contains t).2.1 (v.contains g).2.1
  obtain ⟨i,n,j⟩ := z
  have tr := Stage.trans v.kp v.ext (w := w) (fun {_ _} p q => v.omega.1.1.1 _ p _ q) _ _ j
  exact ⟨b,⟨i,n,j⟩,tr e m,tr e l,tr d f,tr d o⟩

theorem pair : PairBound (onDomain M a) := by
  intro u z
  obtain ⟨b,t,n,k⟩ := v.two u.property z.property
  exact ⟨⟨b,(v.contains t).2.1⟩,n,k⟩

theorem union : UnionBound (onDomain M a) := by
  intro u
  obtain ⟨b,⟨x,m,t⟩,g⟩ := v.one u.property
  have tr := Stage.trans v.kp v.ext (w := w) (fun {_ _} p q => v.omega.1.1.1 _ p _ q) _ _ t
  exact ⟨⟨b,(v.contains ⟨x,m,t⟩).2.1⟩,fun _ n _ k => tr (tr g n) k⟩

theorem sliceInside (c : Cut) (f : Allowed c)
    (u i j k : {x // M.mem x a}) :
    ∃ y, slice c (onDomain M a) y u i j k := by
  obtain ⟨b,p,l,m,d,t⟩ := v.four u.property i.property j.property k.property
  obtain ⟨Y,s⟩ := bound v.kp v.ext c b
  obtain ⟨y,_,r⟩ := s k.val t j.val d i.val m u.val l
  have q := (v.contains p).elim v.ext (Next.cut f ⟨k.val,t,j.val,d,i.val,m,u.val,l,r⟩)
  let y' : {x // M.mem x a} := ⟨y,q⟩
  exact ⟨y',(absolute (dSlice c) v.ext v.trans
    (cons y' (cons u (cons i (cons j (cons k Fin.elim0)))))).mpr r⟩

theorem sepStep (c : Cut) (p : Allowed c) (ρ : Fin 3 → {x // M.mem x a}) :
    CanSeparate (onDomain M a) (fun x => Sat (onDomain M a) (cons x ρ) c.form) := by
  intro u
  obtain ⟨y,l,t⟩ := v.sliceInside c p u (ρ 0) (ρ 1) (ρ 2)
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

theorem padded {k : Nat} (c : Seven.Expr (k+1)) (f : Ren (k+1) 4)
    (p : Allowed (pad c f)) (lift : Ren 3 k)
    (l : ∀ i, up lift (f i) = i) :
    TrueIn (onDomain M a) (close (separate c.form)) := by
  apply (true_sep ..).mpr
  intro ρ
  have t := v.sepStep _ p (ρ ∘ lift)
  have g (x : {z // M.mem z a}) : cons x (ρ ∘ lift) ∘ f = cons x ρ := by
    rw [← cons_up]
    exact funext fun i => congrArg (cons x ρ) (l i)
  simpa only [pad,sat_ren,g] using t

end Context
end Stratification.Hierarchy

/-!
# Collecting fresh witnesses over one lower level

An answer records where its witness first becomes available, with a local
record certifying that level. Collection in the original admissible domain
bounds those records after the individual witnesses have been chosen.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat}
variable {w h a x y z W : D}

def Evaluate (A : F 3) (M : Model D) (y x z : D) :=
  Sat M (cons y (cons x (cons z Fin.elim0))) A

def dEvaluate {A : F 3} (f : Matrix A) : Defines .bounded (n := 3)
    (fun _ M ρ => Evaluate A M (ρ 0) (ρ 1) (ρ 2)) := by
  refine ⟨A,f,fun _ _ ρ => ?_⟩
  have e : cons (ρ 0) (cons (ρ 1) (cons (ρ 2) Fin.elim0)) = ρ := by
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
  rw [Evaluate,e]

def onEvaluate {A : F 3} (f : Matrix A) {i j l : Val n}
    (p : Formula.Index i) (q : Formula.Index j) (r : Formula.Index l) :
    Defines .bounded (n := n)
      (fun D M ρ => Evaluate A M (i D M ρ) (j D M ρ) (l D M ρ)) :=
  at3 (P := fun _ => Evaluate A) (dEvaluate f) p q r

def Answer (A : F 3) (M : Model D) (w z x W : D) :=
  ∃ c, M.mem c W ∧ ∃ b, M.mem b W ∧ ∃ R, M.mem R W ∧ Trace M w R c b ∧
  ∃ y, M.mem y b ∧ Evaluate A M y x z

def dAnswer {A : F 3} (f : Matrix A) : Defines .bounded (n := 4)
    (fun _ M ρ => Answer A M (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Answer
  repeat' first | apply onTrace | apply onEvaluate f | formula_step

def onAnswer {A : F 3} (f : Matrix A) {a b c d : Val n}
    (i : Formula.Index a) (j : Formula.Index b) (k : Formula.Index c) (l : Formula.Index d) :
    Defines .bounded (n := n) (fun D M ρ =>
      Answer A M (d D M ρ) (c D M ρ) (b D M ρ) (a D M ρ)) :=
  at4 (P := fun _ M u v s t => Answer A M t s v u) (dAnswer f) i j k l

def Settled (A : F 3) (M : Model D) (w z X S : D) :=
  ∀ x, M.mem x X → ∃ W, M.mem W S ∧ Answer A M w z x W

theorem eval_iff {A : F 3} (f : Matrix A) (e : Extensional M) (t : Transitive M h)
    (y x z : {u // M.mem u h}) :
    Evaluate A (onDomain M h) y x z ↔ Evaluate A M y.val x.val z.val :=
  absolute (dEvaluate f) e t (cons y (cons x (cons z Fin.elim0)))

theorem answer_iff {A : F 3} (f : Matrix A) (e : Extensional M) (t : Transitive M h)
    (w z x W : {u // M.mem u h}) :
    Answer A (onDomain M h) w z x W ↔ Answer A M w.val z.val x.val W.val :=
  absolute (dAnswer f) e t (cons W (cons x (cons z (cons w Fin.elim0))))

theorem pack (i : admissible M h) (l : M.mem x h) (m : M.mem y h) (n : M.mem z h) :
    ∃ W, M.mem W h ∧ M.mem x W ∧ M.mem y W ∧ M.mem z W := by
  let s := Horn.modelStock ((kp_rules _).mp i.2)
  let xs : List {u // M.mem u h} := [⟨x,l⟩,⟨y,m⟩,⟨z,n⟩]
  let W := s.finite xs
  exact ⟨W.val,W.property,s.member (x := ⟨x,l⟩) (xs := xs) (.head _),
    s.member (x := ⟨y,m⟩) (xs := xs) (.tail _ (.head _)),
    s.member (x := ⟨z,n⟩) (xs := xs) (.tail _ (.tail _ (.head _)))⟩

namespace Context
variable (v : Context M w h a) {A : F 3}
include v

theorem oneAnswer (g : M.mem y a) (p : Evaluate A M y x z) :
    ∃ W, M.mem W h ∧ Answer A M w z x W := by
  obtain ⟨c,m,b,r,t,R,j,e⟩ := v.stage.runs v.kp v.ext v.adm v.omega g
  obtain ⟨W,u,d,l,k⟩ := pack v.adm m r j
  exact ⟨W,u,c,d,b,l,R,k,e,y,t,p⟩

theorem collect (f : Matrix A) (m : M.mem z a) (p : M.mem x a)
    (total : ∀ s, M.mem s x → ∃ y, M.mem y a ∧ Evaluate A M y s z) :
    ∃ S, M.mem S h ∧ Settled A M w z x S := by
  let k := (kp_rules _).mp v.adm.2
  let r := v.adm.1
  let z' : {u // M.mem u h} := ⟨z,v.subset _ m⟩
  let w' : {u // M.mem u h} := ⟨w,v.wall⟩
  let x' : {u // M.mem u h} := ⟨x,v.subset _ p⟩
  have t (s : {u // M.mem u h}) (u : M.mem s.val x) :
      ∃ W, Answer A (onDomain M h) w' z' s W := by
    obtain ⟨y,e,l⟩ := total s.val u
    obtain ⟨W,j,g⟩ := v.oneAnswer e l
    exact ⟨⟨W,j⟩,(answer_iff f v.ext r w' z' s ⟨W,j⟩).mpr g⟩
  obtain ⟨S,b⟩ := (dAnswer f).col k (ext_domain v.ext r) (cons z' (cons w' Fin.elim0)) x' t
  refine ⟨S.val,S.property,fun s u => ?_⟩
  let s' : {u // M.mem u h} := ⟨s,r x'.property u⟩
  obtain ⟨W,j,g⟩ := b s' u
  exact ⟨W.val,j,(answer_iff f v.ext r w' z' s' W).mp g⟩

theorem decode {S : D} (m : M.mem S h) (p : Settled A M w z x S) :
    ∃ b, M.mem b a ∧ ∀ s, M.mem s x → ∃ y, M.mem y b ∧ Evaluate A M y s z := by
  obtain ⟨U,u⟩ := ((kp_rules _).mp v.adm.2).union ⟨S,m⟩
  obtain ⟨b,g⟩ := stages v.kp v.ext w U.val
  refine ⟨b,(v.contains ⟨U.val,U.property,g⟩).2.1,fun s t => ?_⟩
  obtain ⟨W,r,c,l,d,_,R,_,j,y,q,i⟩ := p s t
  have n : M.mem c U.val := u ⟨W,v.adm.1 m r⟩ r ⟨c,v.adm.1 (v.adm.1 m r) l⟩ l
  exact ⟨y,(g.below v.kp v.ext (show Stage M w c d from ⟨R,j⟩) n).1 _ q,i⟩

theorem col (f : Matrix A) (z : {u // M.mem u a}) :
    CanCollect (onDomain M a) (fun s y => Evaluate A (onDomain M a) y s z) := by
  intro u r
  obtain ⟨S,j,t⟩ := v.collect f z.property u.property (fun s l => by
    let s' : {x // M.mem x a} := ⟨s,v.trans u.property l⟩
    obtain ⟨y,g⟩ := r s' l
    exact ⟨y.val,y.property,(eval_iff f v.ext v.trans y s' z).mp g⟩)
  obtain ⟨b,m,p⟩ := v.decode j t
  refine ⟨⟨b,m⟩,fun s l => ?_⟩
  obtain ⟨y,d,e⟩ := p s.val l
  let y' : {u // M.mem u a} := ⟨y,v.trans m d⟩
  exact ⟨y',d,(eval_iff f v.ext v.trans y' s z).mpr e⟩

end Context
end Stratification.Hierarchy

/-!
# Every genuine admissible input yields a marked admissible output

The universe of the model is unchanged. The construction need only furnish
a comparable family of marked subsets inside it.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {n : Nat}
variable {w h a : D}

namespace Context
variable (v : Context M w h a)
include v

theorem sPair : TrueIn (onDomain M a) (close (separate Seven.sPair.form)) := by
  apply v.padded Seven.sPair (cons 0 (cons 1 (cons 2 Fin.elim0))) (.inl rfl)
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

theorem sOne (c : Seven.Expr 2) (p : Allowed (pad c (cons 0 (cons 1 Fin.elim0)))) :
    TrueIn (onDomain M a) (close (separate c.form)) := by
  apply v.padded c (cons 0 (cons 1 Fin.elim0)) p (fun _ => 0)
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i

theorem sPack : TrueIn (onDomain M a) (close (separate Seven.sPack.form)) :=
  (true_sep ..).mpr (v.sepStep Seven.sPack (.inr (.inr (.inr rfl))))

theorem collection : TrueIn (onDomain M a) (close (SetLogic.collect Seven.C)) := by
  apply (true_col ..).mpr
  intro ρ
  have q : ρ = cons (ρ 0) Fin.elim0 :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  rw [q]
  exact v.col Seven.bounded (ρ 0)

theorem interior : Interior M a Seven.table := by
  refine ⟨v.trans,⟨w,v.atBottom,v.omega.1.2⟩,fun c u => (true_domain ..).mp ?_⟩
  simp only [Seven.table,List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (true_pair ..).mpr v.pair
  · exact (true_union ..).mpr v.union
  · exact v.sPair
  · exact v.sOne Seven.sUnion (.inr (.inl rfl))
  · exact v.sOne Seven.sRow (.inr (.inr (.inl rfl)))
  · exact v.sPack
  · exact v.collection

theorem marked : Marked M a := v.stage.mark v.kp v.ext v.adm v.omega v.interior
theorem admissibleOut : admissible M a := v.marked.admissibleProof v.kp v.ext

end Context

theorem image (K : KPRules M) (e : Extensional M)
    (o : Origin.Omega M w) (p : admissible M h) :
    ∃ a, Context M w h a ∧ Marked M a := by
  obtain ⟨a,g⟩ := stages K e w h
  have v : Context M w h a := ⟨K,e,o,p,g⟩
  exact ⟨a,v,v.marked⟩

end Stratification.Hierarchy

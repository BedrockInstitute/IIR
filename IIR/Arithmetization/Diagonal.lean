module

public import IIR.Arithmetization.Derivations

@[expose] public section

set_option autoImplicit false

/-! For each external binary term w a bounded formula with one parameter tests whether
an element represents w. Reading the two projections separately lets both recursive
tests use variable 0. -/
namespace SetLogic.Horn.Diag
open Seven Seven.Expr
variable {D : Type} {M : Model D} {m : D → D → Prop}

def coordinate (left : Bool) : Expr 3 :=
  exUnion 2 fun z f =>
    if left then ordered (f 2) (f 0) z else ordered (f 2) z (f 0)

def select (left : Bool) (B : Expr 1) : Expr 1 :=
  exUnion 0 fun _ _ => conj (coordinate left)
    ⟨ren (fun _ => 0) B.form, B.cert.rename _⟩

def describe : Word → Expr 1
  | .var i => Fin.elim0 i
  | .nil => Seven.empty 0
  | .join a b => conj (select true (describe a)) (select false (describe b))

def oriented (m : D → D → Prop) (left : Bool) (x y z : D) :=
  if left then Graph.ordered m x y z else Graph.ordered m x z y

theorem holds_coord (ρ : Fin 3 → D) (left : Bool) :
    Holds M ρ (coordinate left) ↔
      ∃ b, M.mem b (ρ 2) ∧ ∃ z, M.mem z b ∧ oriented M.mem left (ρ 2) (ρ 0) z := by
  cases left <;> simp [coordinate,exUnion,ex₁,oriented] <;> rfl

theorem holds_select (ρ : Fin 1 → D) (left : Bool) (B : Expr 1) :
    Holds M ρ (select left B) ↔
      ∃ y z, oriented M.mem left (ρ 0) y z ∧ Holds M (fun _ => y) B := by
  simp only [select,exUnion,ex₁,holds_some,holds_conj,holds_coord]
  have move (p y : D) : Holds M (cons y (cons p ρ))
      ⟨ren (fun _ : Fin 1 => 0) B.form,B.cert.rename _⟩ ↔ Holds M (fun _ => y) B := by
    rw [Holds,sat_ren]
    rfl
  simp only [move]
  constructor
  · rintro ⟨p,_,y,_,⟨b,_,z,_,o⟩,h⟩
    exact ⟨y,z,o,h⟩
  · rintro ⟨y,z,o,h⟩
    have e := o
    cases left
    · obtain ⟨_,_,p,hp,_,a,_⟩ := show Graph.ordered M.mem (ρ 0) z y from e
      exact ⟨p,hp,y,a.2.1,⟨p,hp,z,a.1,o⟩,h⟩
    · obtain ⟨_,_,p,hp,_,a,_⟩ := show Graph.ordered M.mem (ρ 0) y z from e
      exact ⟨p,hp,y,a.1,⟨p,hp,z,a.2.1,o⟩,h⟩

theorem holds_describe (E : Graph.LeftSubst M.mem) (ρ : Fin 1 → D) (w : Word) :
    Holds M ρ (describe w) ↔ represents M.mem (ρ 0) w := by
  induction w generalizing ρ with
  | var i => exact Fin.elim0 i
  | nil => exact holds_empty M ρ 0
  | join a b ia ib =>
    rw [describe,holds_conj,holds_select,holds_select,represents]
    constructor
    · rintro ⟨⟨y,t,g,fy⟩,⟨z,u,h,fz⟩⟩
      have o : Graph.ordered M.mem (ρ 0) y t := g
      have q : Graph.ordered M.mem (ρ 0) u z := h
      exact ⟨y,t,o,(ia _).mp fy,repr_congr E b (Graph.ordered_unique q o).2 ((ib _).mp fz)⟩
    · rintro ⟨y,z,o,gy,gz⟩
      exact ⟨⟨y,z,o,(ia _).mpr gy⟩,⟨z,y,o,(ib _).mpr gz⟩⟩

end SetLogic.Horn.Diag

/-! Compute the code of the negation of a unary description. The computation uses two
externally specified rules, independently of the proof rules of the theory being
encoded. -/
namespace SetLogic.Horn.Diag
open Raw Pat Rules
variable {k : Nat}

def denyCode (u : Word) : Word := form (neg (describe u).form)

def side (left : Bool) (v : Pat k) :=
  Raw.ball z (Raw.ball z (either (form (neg (coordinate left).form)) v))

def combine (a b : Pat k) := either (side true a) (side false b)

theorem select_code (left : Bool) (B : Seven.Expr 1) :
    form (neg (select left B).form) = side (k := k) left (form (neg B.form)) := by
  change side left (form (neg (ren (fun _ : Fin 1 => (0 : Fin 3)) B.form))) = _
  rw [← ren_neg,Core.stable]
  intro i
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm

theorem code_join (u v : Word) :
    denyCode (join u v) = combine (denyCode u) (denyCode v) := by
  change either (form (neg (select true (describe u)).form))
    (form (neg (select false (describe v)).form)) = _
  rw [select_code,select_code]
  rfl

theorem eval_side (v : Fin k → Word) (left : Bool) (x : Pat k) :
    eval v (side left x) = side left (eval v x) := by
  simp only [side,Raw.ball,every,either,nmem,tag,z,s,eval,eval_lit,eval_form]

theorem eval_combine (v : Fin k → Word) (x y : Pat k) :
    eval v (combine x y) = combine (eval v x) (eval v y) := by
  simp only [combine,either,tag,eval,eval_lit,eval_side]

def leaf : Clause := mk0 (join z (denyCode z),[])
def branch : Clause := mk4 fun x y a b =>
  (join (join x y) (combine a b),[join x a,join y b])
def quoting : Program := [leaf,branch]

theorem generate_quote (u : Word) : Generated quoting (join u (denyCode u)) := by
  induction u with
  | var i => exact Fin.elim0 i
  | nil =>
    rw [← eval_closed (join .nil (denyCode .nil))]
    exact .byRule leaf List.mem_cons_self Fin.elim0 (fun _ h => (List.not_mem_nil h).elim)
  | join u v l r =>
    let σ := cons u (cons v (cons (denyCode u) (cons (denyCode v) Fin.elim0)))
    have h : Generated quoting (eval σ branch.out) := by
      apply Generated.byRule branch (by simp [quoting])
      intro p hp
      rcases List.mem_cons.mp hp with g | g
      · subst p
        exact l
      · have e := List.mem_singleton.mp g
        subst p
        exact r
    change Generated quoting (join (join u v) (eval σ (combine (.var 2) (.var 3)))) at h
    rw [eval_combine] at h
    rw [code_join]
    exact h

end SetLogic.Horn.Diag

/-! Inspect only the next layer reached in the internal quotation table. Trees may be
nonstandard and of arbitrary height. Compare representatives of the same row by mutual
inclusion. -/
namespace SetLogic.Horn
open Seven.Graph Pat
variable {D : Type} {m : D → D → Prop} {A R x y p q h : D}
  {P : Program} {k : Nat}

theorem fit_congr (E : LeftSubst m) {v : Fin k → D} {t : Pat k}
    (g : fits m A v x t) (e : same m x y) : fits m A v y t := by
  cases t with
  | var i => exact e.symm.trans g
  | nil => exact fun u hu => g u (e.2 _ hu)
  | join s t =>
    obtain ⟨a,ha,b,hb,o,u,v⟩ := g
    exact ⟨a,ha,b,hb,ordered_congr E o e (.refl ..) (.refl ..),u,v⟩

theorem Rel.replay (E : LeftSubst m) (ok : Rel.verify m A R P)
    (g : Rel.row m R x h) : Rel.progress m A R P x h := by
  obtain ⟨r,hr,o⟩ := g
  obtain ⟨_,_,_,_,_,_,o',c,hc,v,hv,fy,args⟩ := ok.2 _ hr
  obtain ⟨e,u⟩ := ordered_unique o' o
  refine ⟨c,hc,v,hv,fit_congr E fy e,fun a ha => ?_⟩
  obtain ⟨s,hs,b,hb,fs,g⟩ := args a ha
  exact ⟨s,hs,b,u.1 _ hb,fs,g⟩

namespace Diag

def answers (m : D → D → Prop) (R x y : D) :=
  ∃ p h, Rel.row m R p h ∧ ordered m p x y

theorem from_child (E : LeftSubst m) {v : Fin k → D} {i j : Fin k}
    (u : Rel.demand m A R h v (join (.var i) (.var j))) : answers m R (v i) (v j) := by
  obtain ⟨s,_,t,_,⟨_,_,_,_,o,fi,fj⟩,r⟩ := u
  exact ⟨s,t,r,ordered_congr E o (.refl ..) fi fj⟩

def layer (m : D → D → Prop) (A R x y : D) : Prop :=
  (empty m x ∧ represents m y (denyCode .nil)) ∨
  ∃ v : Fin 4 → D, ordered m x (v 0) (v 1) ∧
    answers m R (v 0) (v 2) ∧ answers m R (v 1) (v 3) ∧
    fits m A v y (combine (.var 2) (.var 3))

theorem read (E : LeftSubst m) (ok : Rel.verify m A R quoting)
    (a : answers m R x y) : layer m A R x y := by
  obtain ⟨_,_,g,o⟩ := a
  obtain ⟨c,hc,v,_,fx,hp⟩ := Rel.replay E ok g
  rcases List.mem_cons.mp hc with rfl | h
  · left
    have f := fit_eval E (w := Fin.elim0) (fun i => Fin.elim0 i) fx
    change represents m _ (eval Fin.elim0 (join .nil (denyCode .nil))) at f
    rw [eval_closed] at f
    obtain ⟨a,b,q,ha,hb⟩ := f
    obtain ⟨e,u⟩ := ordered_unique q o
    exact ⟨repr_congr E .nil e ha,repr_congr E _ u hb⟩
  · right
    have e := List.mem_singleton.mp h
    subst c
    obtain ⟨a,_,b,_,qo,fa,fb⟩ := fx
    obtain ⟨e,u⟩ := ordered_unique qo o
    obtain ⟨_,_,_,_,q,fx,fy⟩ := fa
    exact ⟨v,ordered_congr E q e fx fy,
      from_child E (hp _ List.mem_cons_self),
      from_child E (hp _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      fit_congr E fb u⟩

end Diag
end SetLogic.Horn

/-! For a standard input every answer in the quotation table represents the same
negated description. Induction is on the external input alone. Neither the table nor
its outputs need be externally finite. -/
namespace SetLogic.Horn.Diag
open Seven.Graph Pat
variable {D : Type} {m : D → D → Prop} {A R x y : D}

def four (a b c d : Word) : Fin 4 → Word :=
  cons a (cons b (cons c (cons d Fin.elim0)))

theorem coordinates {a b c d : Word} {v : Fin 4 → D}
    (ha : represents m (v 0) a) (hb : represents m (v 1) b)
    (hc : represents m (v 2) c) (hd : represents m (v 3) d) :
    ∀ i, represents m (v i) (four a b c d i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i =>
    cases i using Fin.cases with
    | zero => exact hb
    | succ i =>
      cases i using Fin.cases with
      | zero => exact hc
      | succ i =>
        cases i using Fin.cases with
        | zero => exact hd
        | succ i => exact Fin.elim0 i

theorem quoted (E : LeftSubst m) (ok : Rel.verify m A R quoting)
    (w : Word) (rx : represents m x w) (a : answers m R x y) :
    represents m y (denyCode w) := by
  induction w generalizing x y with
  | var i => exact Fin.elim0 i
  | nil =>
    rcases read E ok a with g | ⟨_,o,_⟩
    · exact g.2
    · exact (empty_not_pair rx (.refl ..) o).elim
  | join u v l r =>
    obtain ⟨p,q,o,rp,rq⟩ := rx
    rcases read E ok a with ⟨e,_⟩ | ⟨σ,os,s,t,f⟩
    · exact (empty_not_pair e (.refl ..) o).elim
    obtain ⟨sp,sq⟩ := ordered_unique o os
    have ra := repr_congr E _ sp rp
    have rb := repr_congr E _ sq rq
    have g := fit_eval E (coordinates ra rb (l ra s) (r rb t)) f
    rw [eval_combine] at g
    rw [code_join]
    exact g

end SetLogic.Horn.Diag

/-! Allow parameters from the domain in the final term of a program. Introducing
parameters changes only its interpretation. To remove them, add their standard
subterms to the data table, preserving the proof rows. -/
namespace SetLogic.Horn
open Seven Seven.Expr
variable {D : Type} {m : D → D → Prop} {M : Model D} {A R : D}
  {P : Program} {k n : Nat} {w : Fin k → Word} {v : Fin k → D}

def Rel.look (m : D → D → Prop) (A R : D) (v : Fin k → D) (t : Pat k) :=
  Graph.someIn m R fun r => Graph.someIn m r fun b => Graph.someIn m b fun h =>
    Graph.someIn m A fun x => Graph.ordered m r x h ∧ fits m A v x t

def Rel.openProof (m : D → D → Prop) (A R : D) (P : Program) (v : Fin k → D)
    (t : Pat k) := Rel.verify m A R P ∧ Rel.look m A R v t

def Form.look (A R : Fin n) (v : Ren k n) (t : Pat k) : Expr n :=
  ex₁ R fun r f => exUnion r fun h g => ex₁ (g (f A)) fun x i =>
    conj (ordered (i (g r)) x (i h))
      (pattern (i (g (f A))) (i ∘ (g ∘ (f ∘ v))) x t)

def Form.openProof (A R : Fin n) (P : Program) (v : Ren k n) (t : Pat k) : Expr n :=
  conj (Form.verify A R P) (Form.look A R v t)

@[simp] theorem holds_look (M : Model D) (ρ : Fin n → D) (a r : Fin n)
    (σ : Ren k n) (t : Pat k) :
    Holds M ρ (Form.look a r σ t) ↔ Rel.look M.mem (ρ a) (ρ r) (ρ ∘ σ) t := by
  simp [Form.look,ex₁,exUnion,Rel.look,Graph.someIn]
  rfl

@[simp] theorem holds_openProof (M : Model D) (ρ : Fin n → D) (a r : Fin n)
    (P : Program) (σ : Ren k n) (t : Pat k) :
    Holds M ρ (Form.openProof a r P σ t) ↔
      Rel.openProof M.mem (ρ a) (ρ r) P (ρ ∘ σ) t := by
  simp [Form.openProof,Rel.openProof]

theorem fit_open (E : Graph.LeftSubst m) (env : ∀ i, represents m (v i) (w i))
    (p : Pat k) {x : D} (f : fits m A Fin.elim0 x (eval w p)) : fits m A v x p := by
  induction p generalizing x with
  | nil => exact f
  | var i =>
    have g := fit_eval E (w := Fin.elim0) (fun i => Fin.elim0 i) f
    rw [eval_closed] at g
    exact represents_same E (w i) g (env i)
  | join _ _ l r =>
    obtain ⟨s,hs,t,ht,o,fs,ft⟩ := f
    exact ⟨s,hs,t,ht,o,l fs,r ft⟩

theorem read_parameter (E : Graph.LeftSubst m)
    (env : ∀ i, represents m (v i) (w i)) (t : Pat k)
    (g : Rel.certificate m A R P (eval w t)) :
    Rel.openProof m A R P v t := by
  obtain ⟨ok,r,hr,b,hb,h,hh,x,hx,o,f⟩ := g
  exact ⟨ok,r,hr,b,hb,h,hh,x,hx,o,fit_open E env t f⟩

theorem success_of_row (K : KPRules M) (ok : Rel.verify M.mem A R P)
    {x h : D} {t : Word} (g : Rel.row M.mem R x h) (rx : represents M.mem x t) :
    TrueIn M (Form.success P t) := by
  let S := modelStock K
  let ts := clauseTerms ⟨0,t,[]⟩ Fin.elim0
  have inTs : t ∈ gather ts := by
    have e := in_conclusion ⟨0,t,[]⟩ Fin.elim0
    change eval Fin.elim0 t ∈ gather ts at e
    rwa [eval_closed] at e
  obtain ⟨X,a⟩ := unite K A (S.shelf ts)
  have ok' : Rel.verify M.mem X R P :=
    ⟨ok.1.unite a (S.shelf_data _),fun _ h => (ok.2 _ h).up a.left (fun _ h => h)⟩
  obtain ⟨r,hr,o⟩ := g
  have o' := Graph.ordered_congr S.ext o (.refl ..)
    (represents_same S.ext _ rx (S.represented _)) (.refl ..)
  obtain ⟨_,_,b,hb,_,pb,_⟩ := o
  refine (true_success M P t).mpr ⟨X,R,ok',r,hr,b,hb,h,pb.2.1,_,a.right _ (S.included inTs),
    o',fit_up a.right ?_⟩
  have f := S.shelf_fit Fin.elim0 t (ts := ts) (by rw [eval_closed]; exact inTs)
  rw [eval_closed,show S.term ∘ (Fin.elim0 : Fin 0 → Word) = Fin.elim0 from
      funext fun i => Fin.elim0 i] at f
  exact f

theorem open_iff_success (K : KPRules M) (env : ∀ i, represents M.mem (v i) (w i))
    (P : Program) (t : Pat k) :
    (∃ A R, Rel.openProof M.mem A R P v t) ↔ TrueIn M (Form.success P (eval w t)) := by
  constructor
  · rintro ⟨_,_,ok,r,hr,_,_,_,_,_,_,o,f⟩
    exact success_of_row K ok ⟨r,hr,o⟩ (fit_eval (modelStock K).ext env f)
  · intro h
    obtain ⟨a,r,g⟩ := (true_success M _ _).mp h
    exact ⟨a,r,read_parameter (modelStock K).ext env t g⟩

end SetLogic.Horn

/-! The two quotation rules compute the negated description code for a final term with
parameters. Every internal answer works. Instantiating the description yields the
target term of the diagonal sentence. -/
namespace SetLogic.Horn.Diag
open Raw Pat Seven.Graph
variable {D : Type} {m : D → D → Prop} {M : Model D}
  {A R x y : D} {P : Program} {w t : Word}

def two {α : Type} (x y : α) : Fin 2 → α := cons x (cons y Fin.elim0)

def operands : Pat 2 := join (.var 0) (.var 1)
def heading : Pat 2 := derive z (Raw.one (every (either (.var 1) (.var 0))))

theorem two_rep (rx : represents m x w) (ry : represents m y t) :
    ∀ i, represents m (two x y i) (two w t i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact rx
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ry
    | succ i => exact Fin.elim0 i

theorem quote_exists (K : KPRules M) (rx : represents M.mem x w)
    (ry : represents M.mem y (denyCode w)) :
    ∃ A R, Rel.openProof M.mem A R quoting (two x y) operands :=
  (open_iff_success K (two_rep rx ry) _ _).mpr (realize K (generate_quote w))

theorem quote_value (E : LeftSubst m) (rx : represents m x w)
    (h : Rel.openProof m A R quoting (two x y) operands) :
    represents m y (denyCode w) := by
  obtain ⟨ok,r,hr,_,_,b,_,t,_,o,_,_,_,_,p,ex,ey⟩ := h
  exact quoted E ok w rx ⟨t,b,⟨r,hr,o⟩,ordered_congr E p (.refl ..) ex ey⟩

def fixed (B : F 1) : F 0 := .all (imp (describe (form B)).form B)

theorem eval_heading (B : F 1) :
    eval (two (form B) (denyCode (form B))) heading = target [fixed B] := by
  simp only [heading,derive,fact,eval,Raw.one,every,either,Raw.tag,z,Rules.eval_lit]
  rfl

theorem heading_iff (K : KPRules M) (B : F 1) (rx : represents M.mem x (form B))
    (ry : represents M.mem y (denyCode (form B))) :
    (∃ A R, Rel.openProof M.mem A R P (two x y) heading) ↔
       TrueIn M (Form.success P (target [fixed B])) := by
  rw [open_iff_success K (two_rep rx ry),eval_heading]

end SetLogic.Horn.Diag

/-! The fixed quotation check and the check for the given program each use two tables
and share the parameters x and y. One set W contains x and all five witnesses y, B, S,
A and R. -/
namespace SetLogic.Horn.Diag
open Raw Seven Seven.Expr
variable {D : Type} {m : D → D → Prop} {M : Model D}
  {x y W : D} {P : Program}

def counter (P : Program) : Expr 2 :=
  conj (Expr.mem 1 0) (ex₁ 0 fun y f => ex₄ (f 0) fun B S A R g =>
    conj (Form.openProof B S quoting (two (g (f 1)) (g y)) operands)
      (Form.openProof A R P (two (g (f 1)) (g y)) heading))

def foundIn (m : D → D → Prop) (P : Program) (x W : D) :=
  m x W ∧ ∃ y, m y W ∧ ∃ B, m B W ∧ ∃ S, m S W ∧ ∃ A, m A W ∧ ∃ R, m R W ∧
    Rel.openProof m B S quoting (two x y) operands ∧
    Rel.openProof m A R P (two x y) heading

theorem two_comp {α β : Type} (f : α → β) (x y : α) :
    f ∘ two x y = two (f x) (f y) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i

theorem holds_counter (M : Model D) (ρ : Fin 2 → D) (P : Program) :
    Holds M ρ (counter P) ↔ foundIn M.mem P (ρ 1) (ρ 0) := by
  simp only [counter,holds_conj,holds_mem,ex₄,ex₂,ex₁,holds_some,holds_openProof,two_comp]
  rfl

def body (P : Program) : F 1 := neg (.ex (counter P).form)
def sentence (P : Program) : F 0 := fixed (body P)

theorem sat_body (M : Model D) (ρ : Fin 1 → D) (P : Program) :
    Sat M ρ (body P) ↔ ¬ ∃ W, foundIn M.mem P (ρ 0) W := by
  rw [body,sat_neg,Sat]
  apply not_congr
  exact exists_congr fun w => holds_counter M (cons w ρ) P

theorem sentence_iff (E : Graph.LeftSubst M.mem) (P : Program) :
    TrueIn M (sentence P) ↔
      ∀ x, represents M.mem x (form (body P)) → ¬ ∃ W, foundIn M.mem P x W := by
  rw [TrueIn,sentence,fixed,Sat]
  apply forall_congr'
  intro x
  rw [sat_imp,sat_body]
  exact imp_congr (holds_describe E _ _) Iff.rfl

end SetLogic.Horn.Diag

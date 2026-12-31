module

public import IIR.Verification.Rules

@[expose] public section

set_option autoImplicit false

/-! An internal set witnesses a counterexample to a nonstandard sequent. Each step
unpacks only the head and keeps the same witness set for the tail. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace Truth
variable (m : D → D → Prop) (h : D)

def Valid (a : D) : Prop := ∀ d, m d h → Eval m h a d
def Close (n a b : D) : Prop :=
  (∀ d, m d h → Enough m h n d → Eval m h a d) → Valid m h b

def FalseHeads (d W : D) : Prop :=
  ∀ g, m g W → Seven.Graph.empty m g ∨
    ∃ a t, ordered m g a t ∧ ¬ Eval m h a d ∧ m t W
def Bad (g d : D) : Prop := ∃ W, m g W ∧ FalseHeads m h d W
def Lifted (g f : D) : Prop :=
  ∀ d x e, m d h → m x h → ordered m e x d → (Bad m h f e ↔ Bad m h g d)
def Present (a g : D) : Prop :=
  ∀ d, m d h → Bad m h g d → ¬ Eval m h a d
def SubsetSeq (g f : D) : Prop :=
  ∀ d, m d h → Bad m h f d → Bad m h g d
def HoldsSeq (g : D) : Prop :=
  ∀ d, m d h → ¬ Bad m h g d
end Truth

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem close_zero (a : D) : Close M.mem h w.zero a a :=
  fun t d hd => t d hd (w.enough_zero d)

theorem close_succ {n a b : D} (z : Close M.mem h n (w.tag 6 a w.zero) b) :
    Close M.mem h (w.next n) a b := by
  intro t
  apply z
  intro d hd e
  exact (w.eval_all hd).mpr fun x hx => t _ (w.pair_mem hx hd) (w.enough_push e hx hd)

theorem bad_empty (d : D) : Bad M.mem h w.zero d := by
  obtain ⟨S,u⟩ := w.add w.zero w.zero
  refine ⟨S,(u _).mpr (.inr rfl),?_⟩
  intro g hg
  rcases (u g).mp hg with g0 | rfl
  · exact (w.empty_zero g g0).elim
  · exact .inl w.empty_zero

theorem bad_cons {a g d : D} :
    Bad M.mem h (w.pair a g) d ↔ ¬ Eval M.mem h a d ∧ Bad M.mem h g d := by
  constructor
  · rintro ⟨W,p,f⟩
    obtain ⟨b,t,q,v,l⟩ := (f _ p).resolve_left (w.pair_not_empty _ _)
    obtain ⟨rfl,rfl⟩ := w.unpair.mp q
    exact ⟨v,W,l,f⟩
  · rintro ⟨na,W,p,f⟩
    obtain ⟨S,u⟩ := w.add (w.pair a g) W
    refine ⟨S,(u _).mpr (.inr rfl),?_⟩
    intro y hy
    rcases (u y).mp hy with z | rfl
    · rcases f _ z with t | ⟨b,t,q,v,l⟩
      · exact .inl t
      · exact .inr ⟨b,t,q,v,(u _).mpr (.inl l)⟩
    · exact .inr ⟨a,g,w.paired _ _,na,(u _).mpr (.inl p)⟩

theorem lifted_empty : Lifted M.mem h w.zero w.zero :=
  fun _ _ _ _ _ _ => ⟨fun _ => w.bad_empty _,fun _ => w.bad_empty _⟩

theorem lifted_cons {a u g f : D} (r : Rename M.mem h w.zero a u) (l : Lifted M.mem h g f) :
    Lifted M.mem h (w.pair a g) (w.pair u f) := by
  intro d x e hd hx p
  rw [w.bad_cons, w.bad_cons, l d x e hd hx p, w.pair_iff.mp p, r d _ (w.move_shift hx hd)]

theorem first_head (a g : D) : Present M.mem h a (w.pair a g) :=
  fun _ _ s => (w.bad_cons.mp s).1

theorem other_head (b : D) {a g : D} (p : Present M.mem h a g) :
    Present M.mem h a (w.pair b g) :=
  fun d hd s => p d hd (w.bad_cons.mp s).2

theorem no_items (f : D) : SubsetSeq M.mem h w.zero f :=
  fun _ _ _ => w.bad_empty _

theorem more_items {a g f : D} (p : Present M.mem h a f) (s : SubsetSeq M.mem h g f) :
    SubsetSeq M.mem h (w.pair a g) f :=
  fun d hd v => w.bad_cons.mpr ⟨p d hd v,s d hd v⟩

theorem force_head {a g d : D} (s : HoldsSeq M.mem h (w.pair a g)) (hd : M.mem d h)
    (p : Bad M.mem h g d) : Eval M.mem h a d :=
  Classical.byContradiction fun v => s d hd (w.bad_cons.mpr ⟨v,p⟩)

end World
end SetLogic

/-! Internal row-by-row soundness of the nine original derivation rules. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem valid_init {a b : D} (p : Dual M.mem h a b) :
    HoldsSeq M.mem h (w.pair a (w.pair b w.zero)) := by
  intro d hd q
  obtain ⟨x,y⟩ := w.bad_cons.mp q
  exact (w.bad_cons.mp y).1 ((p d hd).mpr x)

theorem valid_ax {a : D} (p : Valid M.mem h a) :
    HoldsSeq M.mem h (w.pair a w.zero) :=
  fun d hd s => (w.bad_cons.mp s).1 (p d hd)

omit w in
theorem valid_sub {g f : D} (s : SubsetSeq M.mem h g f) (p : HoldsSeq M.mem h g) :
    HoldsSeq M.mem h f :=
  fun d hd q => p d hd (s d hd q)

theorem valid_cut {a b g : D} (r : Dual M.mem h a b)
    (p : HoldsSeq M.mem h (w.pair a g)) (q : HoldsSeq M.mem h (w.pair b g)) :
    HoldsSeq M.mem h g :=
  fun d hd z => (r d hd).mp (w.force_head q hd z) (w.force_head p hd z)

theorem valid_both {a b g : D}
    (p : HoldsSeq M.mem h (w.pair a g)) (q : HoldsSeq M.mem h (w.pair b g)) :
    HoldsSeq M.mem h (w.pair (w.tag 2 a b) g) := by
  intro d hd z
  obtain ⟨f,t⟩ := w.bad_cons.mp z
  exact f ((w.eval_and hd).mpr ⟨w.force_head p hd t,w.force_head q hd t⟩)

theorem valid_either {a b g : D} (p : HoldsSeq M.mem h (w.pair a (w.pair b g))) :
    HoldsSeq M.mem h (w.pair (w.tag 3 a b) g) := by
  intro d hd z
  obtain ⟨f,t⟩ := w.bad_cons.mp z
  exact p d hd (w.bad_cons.mpr ⟨fun ha => f ((w.eval_or hd).mpr (.inl ha)),
    w.bad_cons.mpr ⟨fun hb => f ((w.eval_or hd).mpr (.inr hb)),t⟩⟩)

theorem valid_all {a g f : D} (l : Lifted M.mem h g f) (p : HoldsSeq M.mem h (w.pair a f)) :
    HoldsSeq M.mem h (w.pair (w.tag 6 a w.zero) g) := by
  intro d hd z
  obtain ⟨u,t⟩ := w.bad_cons.mp z
  exact u ((w.eval_all hd).mpr fun x hx =>
    w.force_head p (w.pair_mem hx hd) ((l d x _ hd hx (w.paired _ _)).mpr t))

theorem valid_ex {a u i g : D} (r : Rename M.mem h (w.pair (w.num 1) i) a u)
    (p : HoldsSeq M.mem h (w.pair u g)) :
    HoldsSeq M.mem h (w.pair (w.tag 7 a w.zero) g) := by
  intro d hd z
  obtain ⟨s,t⟩ := w.bad_cons.mp z
  exact s ((w.eval_ex hd).mpr
    ⟨w.get i d,w.get_mem _ _,(r _ _ (w.move_assign i hd)).mpr (w.force_head p hd t)⟩)

theorem valid_fresh {g f : D} (l : Lifted M.mem h g f) (p : HoldsSeq M.mem h f) :
    HoldsSeq M.mem h g :=
  fun d hd z => p _ (w.pair_mem w.zero_mem hd)
    ((l d _ _ hd w.zero_mem (w.paired _ _)).mpr z)

end World
end SetLogic

/-! Foundation at a parameter in h is needed only for a code supplied
together with a dual. Full KP can ignore that dual. A weaker ambient
model can first collect graphs for the two signs, then induct on a
bounded test with the collection as a parameter. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace Truth
open Formula

def dOnStack : Defines .unbounded (n := 4) (fun _ M ρ => M.mem (ρ 0) (ρ 1) →
    ∃ v, ordered M.mem v (ρ 0) (ρ 3) ∧ Eval M.mem (ρ 1) (ρ 2) v) := by
  repeat' first | apply onEval | pair_step
end Truth

namespace World

/-- The exact induction step used by the foundation clause. -/
def SignedInduction {assumptions : Prop} [CheckingTheory M assumptions]
    (w : World M h assumptions) : Prop :=
  ∀ {a na d : D}, M.mem d h → Dual M.mem h a na →
    SetInd M (fun x => M.mem x h → Eval M.mem h a (w.pair x d))

section
variable (w : World M h)
include w

theorem induction_for (a d : D) :
    SetInd M (fun x => M.mem x h → Eval M.mem h a (w.pair x d)) := by
  have ind := dOnStack.induction w.base w.ext (cons h (cons a (cons d Fin.elim0)))
  simp only [w.pair_iff, exists_eq_left] at ind
  exact ind

theorem signed : w.SignedInduction :=
  fun {_ _ _} _ _ => w.induction_for _ _

end

variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

noncomputable def ball (x a : D) :=
  w.tag 6 (w.tag 3 (w.tag 1 w.zero (w.next x)) a) w.zero
noncomputable def bex (x a : D) :=
  w.tag 7 (w.tag 2 (w.tag 0 w.zero (w.next x)) a) w.zero

theorem valid_found_of (ind : w.SignedInduction) {a b na n out : D}
    (r : Rename M.mem h (w.pair (w.num 2) w.zero) a b)
    (v : Dual M.mem h a na)
    (c : Close M.mem h n
      (w.tag 3 (w.tag 7 (w.tag 2 (w.ball w.zero b) na) w.zero) (w.tag 6 a w.zero)) out) :
    Valid M.mem h out := by
  apply c
  intro d hd _
  rw [w.eval_or hd, w.eval_ex hd, w.eval_all hd]
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  apply ind hd v
  intro x ih hx
  have xd := w.pair_mem hx hd
  apply Classical.byContradiction
  intro ax
  apply no
  refine ⟨x,hx,(w.eval_and xd).mpr ⟨?_,(v _ xd).mpr ax⟩⟩
  unfold ball
  rw [w.eval_ball xd, w.get_zero hx hd]
  intro y yx
  have hy := w.part.trans hx yx
  exact (r _ _ (w.move_under hy (w.move_shift hx hd))).mp (ih y yx hy)

end World

namespace World
variable (w : World M h)
include w

theorem valid_found {a b na n out : D}
    (r : Rename M.mem h (w.pair (w.num 2) w.zero) a b)
    (v : Dual M.mem h a na)
    (c : Close M.mem h n
      (w.tag 3 (w.tag 7 (w.tag 2 (w.ball w.zero b) na) w.zero) (w.tag 6 a w.zero)) out) :
    Valid M.mem h out :=
  w.valid_found_of w.signed r v c

end World

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem valid_ext : Valid M.mem h (w.code SetLogic.ext) := by
  intro d hd
  apply (w.sentence (KP.pure .extAx) hd).mpr
  apply (true_domain M h _).mp
  apply (true_ext _).mpr
  intro x y z s
  rw [ext_domain w.ext w.part.trans x y s]
  exact id

theorem valid_pair : Valid M.mem h (w.code SetLogic.pair) :=
  fun _ hd => (w.sentence (KP.pure .pairAx) hd).mpr (w.part.2.2
    ⟨SetLogic.pair,.pairAx⟩ (List.mem_cons_self ..))

theorem valid_union : Valid M.mem h (w.code SetLogic.unionAx) :=
  fun _ hd => (w.sentence (KP.pure .union) hd).mpr (w.part.2.2
    ⟨SetLogic.unionAx,.union⟩ (.tail _ (.head _)))

theorem valid_inf : Valid M.mem h (w.code SetLogic.infAx) :=
  fun _ hd => (w.sentence (KP.pure .inf) hd).mpr ((true_domain M h _).mp
    ((true_inf _).mpr (Seven.domain_inf w.part)))

theorem valid_extra {b : Basis} (u : Within M h b.extra) : Valid M.mem h (w.code b.extra) :=
  fun _ hd => (w.sentence b.pure_extra hd).mpr u

end World
end SetLogic

/-! The semantics of successive indices agrees with singleton indices inside the
domain. The code n may be arbitrary and internal. -/

namespace SetLogic.World
open Seven.Graph Truth
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

theorem var_zero (n : D) : VarSem M.mem h (w.next n) w.zero := by
  obtain ⟨j,z⟩ := w.local_rules.zero
  refine ⟨j.val,j.property,?_⟩
  intro d hd en u hu
  obtain ⟨x,r,hx,hr,rfl,_⟩ := w.enough_pop en
  have p := (Seven.ordered_domain w.part.trans ⟨_,hd⟩ ⟨x,hx⟩ ⟨r,hr⟩).mpr (w.paired x r)
  rw [w.innerL_iff j.property hd hu,w.local_rules.read_zero z p,w.read_iff,w.get_zero hx hr]
  have same₀ : same (onDomain M h).mem ⟨u,hu⟩ ⟨x,hx⟩ ↔ u = x :=
    ⟨fun k => w.ext u x ((Seven.same_domain w.part.trans).mp k),
      fun e => by subst u; exact .refl _ _⟩
  exact same₀.trans eq_comm

theorem var_next {n i : D} (v : VarSem M.mem h n i) :
    VarSem M.mem h (w.next n) (w.next i) := by
  obtain ⟨j,hj,l⟩ := v
  obtain ⟨a,sa⟩ := (Seven.domain_valid w.part).singleton ⟨j,hj⟩
  refine ⟨a.val,a.property,?_⟩
  intro d hd en u hu
  obtain ⟨x,r,hx,hr,rfl,er⟩ := w.enough_pop en
  have p := (Seven.ordered_domain w.part.trans ⟨_,hd⟩ ⟨x,hx⟩ ⟨r,hr⟩).mpr (w.paired x r)
  rw [w.innerL_iff a.property hd hu,w.local_rules.read_next sa p,w.read_iff,w.get_next i hx hr]
  exact (w.innerL_iff hj hr hu).symm.trans ((l _ hr er u hu).trans w.read_iff)

theorem small_glyph (n : Nat) : ∃ z, glyph (onDomain M h).mem n z := by
  induction n with
  | zero => exact w.local_rules.zero
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨z,p⟩ := (Seven.domain_valid w.part).singleton i
    exact ⟨z,i,p,hi⟩

theorem small_shape (n : Nat) (a b : {x // M.mem x h}) :
    ∃ t, shape (onDomain M h).mem n t a b := by
  obtain ⟨z,hz⟩ := w.small_glyph n
  obtain ⟨p,hp⟩ := (Seven.domain_valid w.part).make_ordered a b
  obtain ⟨t,ht⟩ := (Seven.domain_valid w.part).make_ordered z p
  exact ⟨t,z,p,hz,ht,hp⟩

theorem local_answer (e x d : {t // M.mem t h}) :
    answer (onDomain M h).mem e x d ↔ InnerH M.mem h e.val (w.pair x.val d.val) := by
  rw [w.innerH_iff e.property (w.pair_mem x.property d.property)]
  constructor
  · rintro ⟨v,q,p⟩
    have eq : v = ⟨_,w.pair_mem x.property d.property⟩ :=
      Subtype.ext (w.pair_iff.mp ((Seven.ordered_domain w.part.trans v x d).mp q))
    exact eq ▸ p
  · exact fun p => ⟨_,(Seven.ordered_domain w.part.trans _ x d).mpr (w.paired _ _),p⟩

theorem local_reply (e y x d : {t // M.mem t h}) :
    reply (onDomain M h).mem e y x d ↔
      InnerH M.mem h e.val (w.pair y.val (w.pair x.val d.val)) := by
  let v : {t // M.mem t h} := ⟨_,w.pair_mem x.property d.property⟩
  change _ ↔ InnerH M.mem h e.val (w.pair y.val v.val)
  rw [← w.local_answer e y v]
  constructor
  · rintro ⟨u,q,p,p',t⟩
    have eq : u = v :=
      Subtype.ext (w.pair_iff.mp ((Seven.ordered_domain w.part.trans u x d).mp p))
    exact ⟨q,eq ▸ p',t⟩
  · rintro ⟨q,p,t⟩
    exact ⟨v,q,(Seven.ordered_domain w.part.trans _ x d).mpr (w.paired _ _),p,t⟩

end
end SetLogic.World

/-! Evaluate the positive and negative codes of bounded atoms only in valid
environments. The left side uses internal lookup and the right side uses the original
formula semantics. -/

namespace SetLogic.World
open Seven.Graph Truth
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

omit w in
theorem bound_dual {n a b : D} (p : BoundSem M.mem h n a)
    (f : ∀ d, M.mem d h → (Eval M.mem h b d ↔ ¬Eval M.mem h a d)) :
    BoundSem M.mem h n b := by
  obtain ⟨e,g,he,hg,k⟩ := p
  refine ⟨g,e,hg,he,fun d hd en => ?_⟩
  rw [f d hd]
  exact ⟨(k d hd en).2,(k d hd en).1.trans ⟨fun e h => h e,Classical.byContradiction⟩⟩

theorem bound_mem {n i j : D} (u : VarSem M.mem h n i) (v : VarSem M.mem h n j) :
    BoundSem M.mem h n (w.tag 0 i j) := by
  obtain ⟨a,ha,p⟩ := u
  obtain ⟨b,hb,q⟩ := v
  let A : {x // M.mem x h} := ⟨a,ha⟩
  let B : {x // M.mem x h} := ⟨b,hb⟩
  obtain ⟨e,pe⟩ := w.small_shape 0 A B
  obtain ⟨f,pf⟩ := w.small_shape 1 A B
  refine ⟨e.val,f.val,e.property,f.property,fun d hd en => ?_⟩
  let r : {x // M.mem x h} := ⟨d,hd⟩
  have l (x : {x // M.mem x h}) :
      readAt (onDomain M h).mem A r x ↔ w.get i d = x.val :=
    (w.innerL_iff ha hd x.property).symm.trans ((p d hd en x.val x.property).trans w.read_iff)
  have t (x : {x // M.mem x h}) :
      readAt (onDomain M h).mem B r x ↔ w.get j d = x.val :=
    (w.innerL_iff hb hd x.property).symm.trans ((q d hd en x.val x.property).trans w.read_iff)
  let I := (⟨_, w.get_mem i d⟩ : {x // M.mem x h})
  let J := (⟨_, w.get_mem j d⟩ : {x // M.mem x h})
  rw [w.innerH_iff e.property hd,w.innerH_iff f.property hd,
      w.local_rules.eval pe,w.local_rules.eval pf,w.mem_iff hd]
  constructor
  · constructor
    · rintro ⟨x,y,x',y',m⟩
      rw [(l _).mp x', (t _).mp y']
      exact m
    · exact fun m => ⟨I,J,(l I).mpr rfl,(t J).mpr rfl,m⟩
  · constructor
    · rintro ⟨x,y,x',y',m⟩
      rw [(l _).mp x', (t _).mp y']
      exact m
    · exact fun m => ⟨I,J,(l I).mpr rfl,(t J).mpr rfl,m⟩

theorem bound_nmem {n i j : D} (u : VarSem M.mem h n i) (v : VarSem M.mem h n j) :
    BoundSem M.mem h n (w.tag 1 i j) :=
  bound_dual (w.bound_mem u v) fun _ hd =>
    (w.nmem_iff hd).trans (not_congr (w.mem_iff hd).symm)

end
end SetLogic.World

/-! Positive codes retain the connectives. Negative codes interchange conjunction and
disjunction. -/

namespace SetLogic.World
open Seven.Graph Truth
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

theorem bound_and {n a b : D} (u : BoundSem M.mem h n a) (v : BoundSem M.mem h n b) :
    BoundSem M.mem h n (w.tag 2 a b) := by
  obtain ⟨ap,an,hap,han,l⟩ := u
  obtain ⟨bp,bn,hbp,hbn,r⟩ := v
  obtain ⟨e,pe⟩ := w.small_shape 2 ⟨ap,hap⟩ ⟨bp,hbp⟩
  obtain ⟨f,pf⟩ := w.small_shape 3 ⟨an,han⟩ ⟨bn,hbn⟩
  refine ⟨e.val,f.val,e.property,f.property,fun d hd en => ?_⟩
  obtain ⟨lp,ln⟩ := l _ hd en
  obtain ⟨rp,rn⟩ := r _ hd en
  rw [w.innerH_iff hap hd] at lp
  rw [w.innerH_iff han hd] at ln
  rw [w.innerH_iff hbp hd] at rp
  rw [w.innerH_iff hbn hd] at rn
  rw [w.innerH_iff e.property hd,w.innerH_iff f.property hd,
    w.local_rules.eval pe,w.local_rules.eval pf,w.eval_and hd]
  simp only [effect, lp, ln, rp, rn]
  grind

theorem bound_or {n a b : D} (u : BoundSem M.mem h n a) (v : BoundSem M.mem h n b) :
    BoundSem M.mem h n (w.tag 3 a b) := by
  obtain ⟨ap,an,hap,han,l⟩ := u
  obtain ⟨bp,bn,hbp,hbn,r⟩ := v
  obtain ⟨e,pe⟩ := w.small_shape 3 ⟨ap,hap⟩ ⟨bp,hbp⟩
  obtain ⟨f,pf⟩ := w.small_shape 2 ⟨an,han⟩ ⟨bn,hbn⟩
  refine ⟨e.val,f.val,e.property,f.property,fun d hd en => ?_⟩
  obtain ⟨lp,ln⟩ := l _ hd en
  obtain ⟨rp,rn⟩ := r _ hd en
  rw [w.innerH_iff hap hd] at lp
  rw [w.innerH_iff han hd] at ln
  rw [w.innerH_iff hbp hd] at rp
  rw [w.innerH_iff hbn hd] at rn
  rw [w.innerH_iff e.property hd,w.innerH_iff f.property hd,
    w.local_rules.eval pe,w.local_rules.eval pf,w.eval_or hd]
  simp only [effect, lp, ln, rp, rn]
  grind

end
end SetLogic.World

module

public import IIR.Verification.Induction

@[expose] public section

set_option autoImplicit false

/-! The set actually read supplies the quantifier bound. Push each y separately onto
the current stack without forming the power set of all environments. -/

namespace SetLogic.World
open Seven.Graph Truth
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

theorem small_ball {d i : D} (hd : M.mem d h) (a b : {x // M.mem x h}) (P : D → Prop)
    (l : ∀ y, M.mem y h → (InnerL M.mem h a.val d y ↔ Truth.read M.mem h i d y))
    (s : ∀ z, M.mem z h → (InnerH M.mem h b.val (w.pair z d) ↔ P z)) :
    effect (onDomain M h).mem a b ⟨d,hd⟩ 4 ↔ ∀ z, M.mem z (w.get i d) → P z := by
  have u (y : {x // M.mem x h}) :
      readAt (onDomain M h).mem a ⟨d,hd⟩ y ↔ w.get i d = y.val :=
    (w.innerL_iff a.property hd y.property).symm.trans ((l _ y.property).trans w.read_iff)
  constructor
  · rintro ⟨y,q,p⟩ z hz
    let x := (⟨z,w.part.trans (w.get_mem i d) hz⟩ : {x // M.mem x h})
    exact (s z x.property).mp ((w.local_answer b x ⟨d,hd⟩).mp
      (p x (show M.mem z y.val from (u y).mp q ▸ hz)))
  · intro p
    let y := (⟨_,w.get_mem i d⟩ : {x // M.mem x h})
    exact ⟨y,(u y).mpr rfl,fun x hx => (w.local_answer b x ⟨d,hd⟩).mpr
      ((s x.val x.property).mpr (p x.val hx))⟩

theorem small_bex {d i : D} (hd : M.mem d h) (a b : {x // M.mem x h}) (P : D → Prop)
    (l : ∀ y, M.mem y h → (InnerL M.mem h a.val d y ↔ Truth.read M.mem h i d y))
    (s : ∀ z, M.mem z h → (InnerH M.mem h b.val (w.pair z d) ↔ P z)) :
    effect (onDomain M h).mem a b ⟨d,hd⟩ 5 ↔ ∃ z, M.mem z (w.get i d) ∧ P z := by
  have u (y : {x // M.mem x h}) :
      readAt (onDomain M h).mem a ⟨d,hd⟩ y ↔ w.get i d = y.val :=
    (w.innerL_iff a.property hd y.property).symm.trans ((l _ y.property).trans w.read_iff)
  constructor
  · rintro ⟨y,q,x,hx,p⟩
    exact ⟨x.val,(u y).mp q ▸ (show M.mem x.val y.val from hx),
      (s x.val x.property).mp ((w.local_answer b x ⟨d,hd⟩).mp p)⟩
  · rintro ⟨z,hz,p⟩
    let y := (⟨_,w.get_mem i d⟩ : {x // M.mem x h})
    let x := (⟨z,w.part.trans (w.get_mem i d) hz⟩ : {x // M.mem x h})
    exact ⟨y,(u y).mpr rfl,x,hz,(w.local_answer b x ⟨d,hd⟩).mpr ((s z x.property).mpr p)⟩

theorem bound_ball {n i a : D} (u : VarSem M.mem h n i)
    (v : BoundSem M.mem h (w.next n) a) :
    BoundSem M.mem h n (w.tag 6 (w.tag 3 (w.tag 1 w.zero (w.next i)) a) w.zero) := by
  obtain ⟨j,hj,l⟩ := u
  obtain ⟨p,q,hp,hq,c⟩ := v
  obtain ⟨e,pe⟩ := w.small_shape 4 ⟨j,hj⟩ ⟨p,hp⟩
  obtain ⟨f,pf⟩ := w.small_shape 5 ⟨j,hj⟩ ⟨q,hq⟩
  refine ⟨e.val,f.val,e.property,f.property,fun d hd en => ?_⟩
  have ok (z : D) (hz : M.mem z h) :=
    c _ (w.pair_mem hz hd) (w.enough_push en hz hd)
  rw [w.innerH_iff e.property hd,w.innerH_iff f.property hd,
    w.local_rules.eval pe,w.local_rules.eval pf,w.eval_ball hd]
  refine ⟨w.small_ball hd _ _ (fun z => Eval M.mem h a (w.pair z d))
    (l _ hd en) (fun z hz => (ok z hz).1), ?_⟩
  refine (w.small_bex hd _ _ (fun z => ¬Eval M.mem h a (w.pair z d))
    (l _ hd en) (fun z hz => (ok z hz).2)).trans ?_
  grind

theorem bound_bex {n i a : D} (u : VarSem M.mem h n i)
    (v : BoundSem M.mem h (w.next n) a) :
    BoundSem M.mem h n (w.tag 7 (w.tag 2 (w.tag 0 w.zero (w.next i)) a) w.zero) := by
  obtain ⟨j,hj,l⟩ := u
  obtain ⟨p,q,hp,hq,c⟩ := v
  obtain ⟨e,pe⟩ := w.small_shape 5 ⟨j,hj⟩ ⟨p,hp⟩
  obtain ⟨f,pf⟩ := w.small_shape 4 ⟨j,hj⟩ ⟨q,hq⟩
  refine ⟨e.val,f.val,e.property,f.property,fun d hd en => ?_⟩
  have ok (z : D) (hz : M.mem z h) :=
    c _ (w.pair_mem hz hd) (w.enough_push en hz hd)
  rw [w.innerH_iff e.property hd,w.innerH_iff f.property hd,
    w.local_rules.eval pe,w.local_rules.eval pf,w.eval_bex hd]
  refine ⟨w.small_bex hd _ _ (fun z => Eval M.mem h a (w.pair z d))
    (l _ hd en) (fun z hz => (ok z hz).1), ?_⟩
  refine (w.small_ball hd _ _ (fun z => ¬Eval M.mem h a (w.pair z d))
    (l _ hd en) (fun z hz => (ok z hz).2)).trans ?_
  grind

end
end SetLogic.World

/-! Separation and collection for internal bounded formulas. Both n and a may be
nonstandard codes. The evidence comes from closure of VarSem and BoundSem under the
actual Horn branches. -/

namespace SetLogic.World
open Seven.Graph Truth
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
include w

theorem bound_sep {n a d : D} (b : BoundSem M.mem h (w.next n) a)
    (hd : M.mem d h) (e : Enough M.mem h n d) (X : D) (hx : M.mem X h) :
    ∃ Z, M.mem Z h ∧ ∀ x, M.mem x Z ↔ M.mem x X ∧ Eval M.mem h a (w.pair x d) := by
  obtain ⟨p,q,hp,hq,c⟩ := b
  let P : {x // M.mem x h} := ⟨p,hp⟩
  let Q : {x // M.mem x h} := ⟨q,hq⟩
  let A : {x // M.mem x h} := ⟨d,hd⟩
  have ok (x : {x // M.mem x h}) :=
    c _ (w.pair_mem x.property hd) (w.enough_push e x.property hd)
  obtain ⟨Z,v,t⟩ := w.local_rules.separate ⟨X,hx⟩ P Q A (by
    intro x _
    have pos := (w.local_answer P x A).trans (ok x).1
    have neg := (w.local_answer Q x A).trans (ok x).2
    exact pos.trans ⟨fun h nt => (neg.mp nt) h,
      fun nh => Classical.byContradiction fun ns => nh (neg.mpr ns)⟩)
  refine ⟨Z.val,Z.property,fun x => ?_⟩
  constructor
  · intro xZ
    let z := (⟨x,w.part.trans Z.property xZ⟩ : {t // M.mem t h})
    have xX := v z xZ
    exact ⟨xX,(ok z).1.mp ((w.local_answer P z A).mp ((t z xX).mp xZ))⟩
  · rintro ⟨xX,r⟩
    let z := (⟨x,w.part.trans hx xX⟩ : {t // M.mem t h})
    exact (t z xX).mpr ((w.local_answer P z A).mpr ((ok z).1.mpr r))

theorem bound_col {n a d : D} (b : BoundSem M.mem h (w.next (w.next n)) a)
    (hd : M.mem d h) (e : Enough M.mem h n d) (X : D) (hx : M.mem X h)
    (p : ∀ x, M.mem x X → ∃ y, M.mem y h ∧ Eval M.mem h a (w.pair y (w.pair x d))) :
    ∃ Z, M.mem Z h ∧ ∀ x, M.mem x X →
      ∃ y, M.mem y Z ∧ Eval M.mem h a (w.pair y (w.pair x d)) := by
  obtain ⟨f,_,hf,_,c⟩ := b
  let P : {x // M.mem x h} := ⟨f,hf⟩
  let A : {x // M.mem x h} := ⟨d,hd⟩
  have ok (x y : {x // M.mem x h}) :=
    (w.local_reply P y x A).trans
      (c _ (w.pair_mem y.property (w.pair_mem x.property hd))
        (w.enough_push (w.enough_push e x.property hd) y.property (w.pair_mem x.property hd))).1
  obtain ⟨Z,t⟩ := w.local_rules.collect ⟨X,hx⟩ P A (by
    intro x xX
    obtain ⟨y,hy,r⟩ := p x.val xX
    exact ⟨⟨y,hy⟩,(ok x ⟨y,hy⟩).mpr r⟩)
  refine ⟨Z.val,Z.property,fun x xX => ?_⟩
  let z := (⟨x,w.part.trans hx xX⟩ : {t // M.mem t h})
  obtain ⟨y,hy,r⟩ := t z xX
  exact ⟨y.val,hy,(ok z y).mp r⟩

end
end SetLogic.World

/-! Verify separation and collection. Under the second witness quantifier, push x
first and then y. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem get_one {x y d : D} (hx : M.mem x h) (hy : M.mem y h) (hd : M.mem d h) :
    w.get (w.num 1) (w.pair x (w.pair y d)) = y :=
  (w.get_next _ hx (w.pair_mem hy hd)).trans (w.get_zero hy hd)

theorem get_two {x y z d : D} (hx : M.mem x h) (hy : M.mem y h)
    (hz : M.mem z h) (hd : M.mem d h) :
    w.get (w.num 2) (w.pair x (w.pair y (w.pair z d))) = z :=
  (w.get_next _ hx (w.pair_mem hy (w.pair_mem hz hd))).trans (w.get_one hy hz hd)

theorem valid_sep {n a b nb out : D}
    (s : BoundSem M.mem h (w.next n) a)
    (r : Rename M.mem h (w.pair (w.num 2) (w.num 1)) a b)
    (v : Dual M.mem h b nb)
    (c : Close M.mem h n (w.tag 6 (w.tag 7 (w.tag 2
      (w.ball w.zero (w.tag 2 (w.tag 0 w.zero (w.num 2)) b))
      (w.ball (w.num 1) (w.tag 3 nb (w.tag 0 w.zero (w.num 1))))) w.zero) w.zero) out) :
    Valid M.mem h out := by
  apply c
  intro d hd e
  apply (w.eval_all hd).mpr
  intro X hx
  obtain ⟨Z,hz,l⟩ := w.bound_sep s hd e X hx
  have xd := w.pair_mem hx hd
  have zd := w.pair_mem hz xd
  refine (w.eval_ex xd).mpr ⟨Z,hz,(w.eval_and zd).mpr ?_⟩
  unfold ball
  rw [w.eval_ball zd, w.eval_ball zd, w.get_zero hz xd, w.get_one hz hx hd]
  constructor
  · intro t tz
    have ht := w.part.trans hz tz
    have td := w.pair_mem ht zd
    rw [w.eval_and td, w.mem_iff td, w.get_zero ht zd, w.get_two ht hz hx hd]
    exact ⟨((l t).mp tz).1,(r _ _ (w.move_under ht (w.move_shift₂ hz hx hd))).mp ((l t).mp tz).2⟩
  · intro t tx
    have ht := w.part.trans hx tx
    have td := w.pair_mem ht zd
    rw [w.eval_or td, v _ td, w.mem_iff td, w.get_zero ht zd, w.get_one ht hz xd]
    apply Classical.or_iff_not_imp_left.mpr
    intro u
    exact (l t).mpr ⟨tx,(r _ _ (w.move_under ht (w.move_shift₂ hz hx hd))).mpr (Classical.byContradiction u)⟩

theorem valid_col {n a b nb u out : D}
    (s : BoundSem M.mem h (w.next (w.next n)) a)
    (r : Rename M.mem h (w.pair (w.num 2) (w.pair (w.num 2) w.zero)) a b)
    (v : Dual M.mem h b nb)
    (r' : Rename M.mem h (w.pair (w.num 2) (w.pair (w.num 2) (w.num 1))) a u)
    (c : Close M.mem h n (w.tag 6 (w.tag 3 (w.bex w.zero (w.tag 6 nb w.zero))
      (w.tag 7 (w.ball (w.num 1) (w.bex (w.num 1) u)) w.zero)) w.zero) out) :
    Valid M.mem h out := by
  apply c
  intro d hd e
  apply (w.eval_all hd).mpr
  intro X hx
  have xd := w.pair_mem hx hd
  unfold ball bex
  rw [w.eval_or xd, w.eval_bex xd, w.get_zero hx hd, w.eval_ex xd]
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  obtain ⟨Z,hz,l⟩ := w.bound_col s hd e X hx (by
    intro x tx
    have ht := w.part.trans hx tx
    have td := w.pair_mem ht xd
    apply Classical.byContradiction
    intro f
    apply no
    refine ⟨x,tx,(w.eval_all td).mpr ?_⟩
    intro y hy
    apply (v _ (w.pair_mem hy td)).mpr
    exact fun p => f ⟨y,hy,(r _ _ (w.move_under hy (w.move_under ht (w.move_shift hx hd)))).mpr p⟩)
  have zd := w.pair_mem hz xd
  refine ⟨Z,hz,?_⟩
  rw [w.eval_ball zd, w.get_one hz hx hd]
  intro x tx
  have ht := w.part.trans hx tx
  obtain ⟨y,yz,t⟩ := l _ tx
  have hy := w.part.trans hz yz
  rw [w.eval_bex (w.pair_mem ht zd), w.get_one ht hz xd]
  exact ⟨y,yz,(r' _ _ (w.move_under hy (w.move_under ht (w.move_shift₂ hz hx hd)))).mp t⟩

end World
end SetLogic

/-! Compile environments, the two evaluations and the variable correspondence into
pure formulas available in the ambient domain. -/
namespace SetLogic
namespace Truth
open Seven.Graph Seven.Recode Formula
variable {n : Nat}

def onTruth {a b i r : Val n} (aa : Formula.Index a) (bb : Formula.Index b)
    (ii : Formula.Index i) (rr : Formula.Index r) :
    Defines .bounded (n := n) (fun D M ρ => Seven.Graph.truth M.mem
      (a D M ρ) (b D M ρ) (i D M ρ) (r D M ρ)) :=
  ⟨_, (Seven.truth aa.pos bb.pos ii.pos rr.pos).cert, fun M _ ρ => by
    rw [aa.read, bb.read, ii.read, rr.read]
    exact Seven.holds_truth M ρ ..⟩

def dEnough : Defines .unbounded (n := 3)
    (fun _ M ρ => Enough M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Enough Rows StackLine succ
  repeat' first | (apply Defines.weaken; apply dRow) | pair_step

def onEnough {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Enough M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Enough M.mem) dEnough a0 a1 a2

def dInnerL : Defines .unbounded (n := 4)
    (fun _ M ρ => InnerL M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold InnerL
  repeat' first | (apply Defines.weaken; apply dBook) | (apply Defines.weaken; apply dLookup) | pair_step

def onInnerL {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .unbounded (n := n) (fun D M ρ => InnerL M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => InnerL M.mem) dInnerL a0 a1 a2 a3

def dInnerH : Defines .unbounded (n := 3)
    (fun _ M ρ => InnerH M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold InnerH
  repeat' first | (apply Defines.weaken; apply dBook) | (apply Defines.weaken; apply onTruth) | pair_step

def onInnerH {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => InnerH M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => InnerH M.mem) dInnerH a0 a1 a2

def dVarSem : Defines .unbounded (n := 3)
    (fun _ M ρ => VarSem M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold VarSem
  repeat' first | apply onEnough | apply onInnerL | (apply Defines.weaken; apply onRead) | pair_step

def onVarSem {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => VarSem M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => VarSem M.mem) dVarSem a0 a1 a2

def dBoundSem : Defines .unbounded (n := 3)
    (fun _ M ρ => BoundSem M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold BoundSem
  repeat' first | apply onEnough | apply onInnerH | apply onEval | pair_step

def onBoundSem {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => BoundSem M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => BoundSem M.mem) dBoundSem a0 a1 a2

end Truth
end SetLogic

/-! Pure formulas needed for closure operations, counterexamples to sequents and the
sequent rules. -/
namespace SetLogic
namespace Truth
open Seven.Graph Seven.Recode Formula
variable {n : Nat}

def dValid : Defines .unbounded (n := 2)
    (fun _ M ρ => Valid M.mem (ρ 0) (ρ 1)) := by
  unfold Valid
  repeat' first | apply onEval | pair_step

def onValid {x0 x1 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) :
    Defines .unbounded (n := n) (fun D M ρ => Valid M.mem (x0 D M ρ) (x1 D M ρ)) :=
  at2 (P := fun _ M => Valid M.mem) dValid a0 a1

def dClose : Defines .unbounded (n := 4)
    (fun _ M ρ => Close M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Close
  repeat' first | apply onValid | apply onEnough | apply onEval | pair_step

def onClose {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .unbounded (n := n) (fun D M ρ => Close M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => Close M.mem) dClose a0 a1 a2 a3

def dBad : Defines .unbounded (n := 3)
    (fun _ M ρ => Bad M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Bad FalseHeads
  repeat' first | apply onEval | pair_step

def onBad {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Bad M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Bad M.mem) dBad a0 a1 a2

def dLifted : Defines .unbounded (n := 3)
    (fun _ M ρ => Lifted M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Lifted
  repeat' first | apply onBad | pair_step

def onLifted {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Lifted M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Lifted M.mem) dLifted a0 a1 a2

def dPresent : Defines .unbounded (n := 3)
    (fun _ M ρ => Present M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Present
  repeat' first | apply onBad | apply onEval | pair_step

def onPresent {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Present M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Present M.mem) dPresent a0 a1 a2

def dSubsetSeq : Defines .unbounded (n := 3)
    (fun _ M ρ => SubsetSeq M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold SubsetSeq
  repeat' first | apply onBad | pair_step

def onSubsetSeq {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => SubsetSeq M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => SubsetSeq M.mem) dSubsetSeq a0 a1 a2

def dHoldsSeq : Defines .unbounded (n := 2)
    (fun _ M ρ => HoldsSeq M.mem (ρ 0) (ρ 1)) := by
  unfold HoldsSeq
  repeat' first | apply onBad | pair_step

def onHoldsSeq {x0 x1 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) :
    Defines .unbounded (n := n) (fun D M ρ => HoldsSeq M.mem (x0 D M ρ) (x1 D M ρ)) :=
  at2 (P := fun _ M => HoldsSeq M.mem) dHoldsSeq a0 a1

end Truth
end SetLogic

/-! Compile changes of environment and duality into pure formulas without external
recursion. -/
namespace SetLogic
namespace Truth
open Seven.Graph Seven.Recode Formula
variable {n : Nat}

def dSlide : Defines .unbounded (n := 5)
    (fun _ M ρ => slide M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  unfold slide linked
  repeat' first | (apply Defines.weaken; apply dRow) | (apply Defines.weaken; apply onNumeral) | (apply Defines.weaken; apply onRead) | pair_step

def onSlide {x0 x1 x2 x3 x4 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) (a4 : Formula.Index x4) :
    Defines .unbounded (n := n) (fun D M ρ => slide M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ) (x4 D M ρ)) :=
  at5 (P := fun _ M => slide M.mem) dSlide a0 a1 a2 a3 a4

def dMotion : Defines .unbounded (n := 4)
    (fun _ M ρ => Motion M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Motion chain Rows linked
  repeat' first | (apply Defines.weaken; apply dRow) | apply onSlide | pair_step

def onMotion {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .unbounded (n := n) (fun D M ρ => Motion M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => Motion M.mem) dMotion a0 a1 a2 a3

def dDual : Defines .unbounded (n := 3)
    (fun _ M ρ => Dual M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Dual
  repeat' first | apply onEval | pair_step

def onDual {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Dual M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Dual M.mem) dDual a0 a1 a2

def dMove : Defines .unbounded (n := 4)
    (fun _ M ρ => Move M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Move
  repeat' first | apply onMotion | (apply Defines.weaken; apply onRead) | pair_step

def onMove {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .unbounded (n := n) (fun D M ρ => Move M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => Move M.mem) dMove a0 a1 a2 a3

def dRename : Defines .unbounded (n := 4)
    (fun _ M ρ => Rename M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  unfold Rename
  repeat' first | apply onMotion | apply onEval | pair_step

def onRename {x0 x1 x2 x3 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) :
    Defines .unbounded (n := n) (fun D M ρ => Rename M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ)) :=
  at4 (P := fun _ M => Rename M.mem) dRename a0 a1 a2 a3

end Truth
end SetLogic

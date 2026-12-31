module

public import IIR.Upper.Reflection

@[expose] public section

set_option autoImplicit false

/-! Make an edge of a closed program readable in the ambient model and two inner
domains. Only the program table itself must belong to those domains. The progressive
set under test may lie outside them. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open IIR.Access Arithmetic Numeric Epoch

variable {A : Type} {m : Machine A} {R : A → A → Prop} {v : View m M w}

theorem required_check (a : Basic v R) : Check v (required R) := by
  intro X s P i g h
  unfold required
  apply Seen.all
  exact (((a.any _).down.use (Seen.new s v)).use h.down).imp
    (g.down.use (Seen.new _ _))

theorem required_screen (a : Basic v R) (x : A) :
    Select v (fun y P => R y x → P y) := by
  intro X s i P g h
  exact (((a.any s).use g).use (Seen.fixed v x)).imp (h.use g)

variable {W : Type} {K : Model W} {b : W}
    (f : Frame M w) (B : D) (k : Digits M w)
    {u : View (machine f) K b}

theorem edge_check (p : Basic u (Lookup (w := w) M B)) :
    Basic u (Action.Edge f.ops B k) := by
  apply Seen.lam
  intro X s π _ y z
  apply Seen.lam
  intro Y t σ l x j
  have g := Seen.fixed (s := t) u (machine f).zero
  exact (p.any t).use ((Seen.fixed u k).pair (((z.map l).pair (j.pair g)).pair g))

theorem edge_here : Basic (actual f) (Action.Edge f.ops B k) :=
  edge_check f B k (Seen.table (actual f) (E.fixed B))

theorem edge_there (t : Transitive M d) (h : M.mem w d)
    (p : Frame (onDomain M d) ⟨w,h⟩) (m : M.mem B d) :
    Basic (within f t h p) (Action.Edge f.ops B k) :=
  edge_check f B k (Seen.table (s := Scope.fixed _) (R := fun _ =>
      Lookup (onDomain M d) (w := ⟨w,h⟩) ⟨B,m⟩) (within f t h p)
    (E.fixed (M := onDomain M d) (w := ⟨w,h⟩) ⟨B,m⟩))

def emptyQuery : Basis :=
  ⟨Seven.table,.or (.mem 0 0) (.nmem 0 0),.either .pos .negated⟩

include f in
theorem cover_once (i : Heights.Domain M d) (m : M.mem B d) :
    ∃ a, M.mem a d ∧ Interior M a Seven.table ∧ M.mem B a := by
  have pay : Sat (onDomain M d) (one (⟨B,m⟩ : Digits M d)) emptyQuery.total := by
    intro x
    exact ⟨x,Classical.em _⟩
  obtain ⟨a,p⟩ := (Seven.sat_action _).mp (i.reflect f.kp f.ext emptyQuery) _ pay
  obtain ⟨l,j,_⟩ := (Seven.sat_conclusion _).mp p
  exact ⟨a.val,a.property,interior_out i.1.trans j,l⟩

end
end IIR.FiniteTarget

/-! Set induction for a closed program in d implies set induction for the same
relation in the ambient model. Use a ∈ d as a smaller ordinal bound, then reason about
arbitrary progressive sets solely in the ambient model. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Access Numeric Arithmetic Epoch

variable (f : Frame M w) {R : Digits M w → Digits M w → Prop}
    {k : Digits M w} {B : D}

theorem ascend (t : Transitive M d) (m : M.mem w d)
    (u : Frame (onDomain M d) ⟨w,m⟩)
    (aIn : M.mem a d) (q : Transitive M a)
    (l : M.mem w a) (v : Frame (onDomain M a) ⟨w,l⟩)
    (main : Basic (actual f) R) (middle : Basic (within f t m u) R)
    (low : Basic (within f q l v) R)
    (ti : ∀ Y, M.mem Y d → Frame.ForSet (M := M) (w := w) R Y) :
    SetInduction M w R := by
  have root : Bounded M w (required R) := parent f (required_check main)
  have mid : Bounded (onDomain M d) ⟨w,m⟩ (toInner t m (required R)) := child f t m u (required_check middle)
  have end₀ : Bounded (onDomain M a) ⟨w,l⟩ (toInner q l (required R)) := child f q l v (required_check low)
  have e := ordinal_height f q
  have g : M.mem (height f a) d := by
    let y : Digits M d := ⟨a,aIn⟩
    exact sameHeight t m f u.kp y ▸ (height (localFrame t m f u.kp) y).property
  obtain ⟨Y,i,b,h⟩ := tableInside t m f u.kp mid g e
  have all : ∀ x : Digits M w, M.mem x.val Y := by
    apply ti Y i b
    intro x j
    apply (h x).mpr
    apply Access.close f q l v.kp root end₀ (fun z => subject f q l v (required_screen low z))
    exact fun y p => (h y).mp (j y p)
  intro A _ stepA x
  exact Access.least f root e stepA x ((h x).mp (all x))

theorem carried (i : Heights.Domain M d) (b : M.mem B d)
    (ti : ∀ Y, M.mem Y d → Frame.ForSet (Action.Edge f.ops B k) Y) :
    SetInduction M w (Action.Edge f.ops B k) := by
  obtain ⟨a,g,h,p⟩ := cover_once f B i b
  obtain ⟨m,u⟩ := holdsDigits f i.1.trans (i.kp f.kp f.ext)
  obtain ⟨l,v⟩ := holdsDigits f h.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext h))
  exact ascend f i.1.trans m u g h.trans l v (edge_here f B k)
    (edge_there f B k i.1.trans m u b) (edge_there f B k h.trans l v p) ti

end
end IIR.FiniteTarget

/-! Obtain the program B in a single local domain, retaining both B ∈ d and the local
induction proof. Derive the inner pairing graph from the KP instances of that domain. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Test PR.Arith Action Action.Object Numeric
variable (f : Frame M w) {G h : D}

theorem insideGraph (t : Transitive M d) (h : M.mem w d)
    (u : Frame (onDomain M d) ⟨w,h⟩) : ∃ G, M.mem G d ∧ Given f f.ops G := by
  obtain ⟨G,g⟩ := u.ops_graph
  refine ⟨G.val,G.property,rfl,rfl,?_⟩
  intro i j v
  rw [← sameAt f u t G,args_down]
  exact (g _ _ _).trans (by rw [sameJoin f u t]; exact (down_inj (h := h) t).eq_iff)

-- Strengthen SetLogic.PR.Frame.relative_L by retaining evidence of membership for the
-- original table.
theorem table_L (k : Digits M w)
    (d : Given f f.ops G) (tr : Transitive M h) (hw : M.mem w h) (hg : M.mem G h)
    (l : Scoped M h (Algebra.single k.val) L) :
    ∃ B, M.mem B h ∧ Closed f.ops action (fun i => M.mem i.val B) ∧
    ∀ A, M.mem A h → Frame.ForSet (Edge f.ops B k) A := by
  let ρ := Algebra.single k.val
  have hρ : Members M h ρ := by
    intro i
    have : i = 0 := by omega
    subst i
    exact tr hw k.property
  rw [L,Scoped] at l
  have s := l w hw
  rw [scoped_imp, mNatSet.absolute tr (hρ.extend hw), satNatSet f.ext,scoped_imp] at s
  have e := s f.nat k.property
  rw [Scoped] at e
  have t := e G hg
  let σ := cons G (cons w ρ)
  have m := (hρ.extend hw).extend hg
  rw [scoped_imp,mFunction.absolute tr m,scoped_imp,mLaws.absolute tr m] at t
  have ans := t ((satFunction (ρ := σ) (u := v₁) f rfl 0).mpr d.total)
    ((satLaws d (ρ := σ) (W := v₁) (g := 0) rfl rfl).mpr f.pair_law)
  rw [Object.answer,Scoped] at ans
  obtain ⟨B,hB,q⟩ := ans
  rw [Scoped, mProgram.absolute tr (m.extend hB)] at q
  refine ⟨B,hB,(satProgram d (ρ := cons B σ) (W := v₁.succ) (g := (0 : Fin 3).succ)
    (b := 0) rfl rfl rfl action).mp q.1,?_⟩
  intro A ha
  exact f.relative_ti d tr (m.extend hB) rfl rfl rfl rfl q.2 ha

theorem funded (i : Heights.Domain M d) {k : Digits M w}
    (l : Scoped M d (Algebra.single k.val) Action.L) :
    SetInduction M w (fun y x => ∃ b, Line.edge Uniform.actionEdge f.ops k b y x) := by
  obtain ⟨m,u⟩ := holdsDigits f i.1.trans (i.kp f.kp f.ext)
  obtain ⟨_,hg,g⟩ := insideGraph f i.1.trans m u
  obtain ⟨B,b,c,ti⟩ := table_L f k g i.1.trans m hg l
  intro A subA progressive
  apply carried f i b ti A subA
  intro x all
  apply progressive x
  rintro y ⟨_,e⟩
  exact all y (Uniform.in_closed f c e)

end
end IIR.FiniteTarget

/-! Each standard level's uniform order is provably well-founded at the next level.
Strict growth puts every level below the supremum. A separate uniform order is needed
to compare the supremum strictly with the full table. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Ordinal

def test (i : Nat) := Increment.order (sentence i)

theorem rise_line (i : Nat) : L (theory (i+1)) (test i) := by
  refine ⟨Increment.ordered _,Increment.paid (pure (i+1)) _ _ ?_⟩
  intro D M w f h k cost p
  obtain ⟨d,j⟩ := (meaning ..).mp h
  obtain ⟨t,e⟩ := inside_previous j
  obtain ⟨m,_⟩ := Numeric.holdsDigits f t.1.trans (t.kp f.kp f.ext)
  exact funded f t (Increment.pay f ⟨f.kp,f.ext,t.1⟩ (pure i) e m p)

theorem well (i : Nat) : WellFounded (PR.holds (test i)) :=
  HC.small_reliable Origin.original _ ⟨(rise_line i).1,Heights.move (into (rise_line i).2)⟩

end
end IIR.FiniteTarget

/-! For one standard or nonstandard index, build a new history in a domain containing
all earlier histories. Combine all valid subtables in that domain without requiring
the original witnesses to belong to it. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Heights

theorem assemble (k : KPRules M) (e : Extensional M)
    (q : Domain M d) (p : M.mem a d)
    (h : ∀ x, M.mem x a → ∃ y, M.mem y d ∧ Exhibit M x y) :
    ∃ y, Exhibit M a y := by
  obtain ⟨S,c,v⟩ := gather k e d
  have l : Heights.Line M S d a := by
    refine ⟨(Rank.cell_read ..).mpr ⟨p,q⟩,?_⟩
    intro x m
    obtain ⟨y,r,z,i,V,j,b,g,s,o⟩ := h x m
    exact ⟨z,q.1.trans r i,g,v V (q.1.trans r j) b g s,o⟩
  obtain ⟨V,b,j⟩ := add k e c l
  obtain ⟨y,i,r⟩ := k.pair d V
  exact ⟨y,d,i,V,r,b,j⟩

theorem makeInside (k : KPRules M) (e : Extensional M)
    {z : D} (p : Domain M d) (m : M.mem z d) (q : Domain M z)
    (l : M.mem a z)
    (h : ∀ x, M.mem x a → ∃ y, M.mem y z ∧ Exhibit M x y) :
    ∃ y, M.mem y d ∧ Exhibit M a y := by
  let t := p.1.trans
  let a' : Digits M d := ⟨a,t m l⟩
  have low : Domain (onDomain M d) ⟨z,m⟩ := (subdomain (n := 0) t m).mpr q
  have hi (x : Digits M d) (r : (onDomain M d).mem x a') :
      ∃ y, M.mem y.val z ∧ Exhibit (onDomain M d) x y := by
    obtain ⟨y,v,i⟩ := h x.val r
    let y' : Digits M d := ⟨y,t m v⟩
    exact ⟨y',v,(Seven.Recode.absolute dExhibit e t (two y' x)).mpr i⟩
  obtain ⟨y,g⟩ := assemble (p.kp k e) (ext_domain e t) low (a := a') l hi
  exact ⟨y.val,y.property,(Seven.Recode.absolute dExhibit e t (two y a')).mp g⟩

end
end IIR.FiniteTarget

/-! Use full set induction for pure formulas in the ambient model at an arbitrary row
of the table to rebuild the earlier certificate in adjacent inner domains. Choose i+1
only at the last step, allowing i to be nonstandard. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Heights

def Prepared (M : Model D) (a : D) :=
  ∀ S d, Chart M S → row M.mem S d a →
    ∀ x, M.mem x a → ∃ y, M.mem y d ∧ Exhibit M x y

def dPrepared : Defines .unbounded (n := 1)
    (fun _ M ρ => Prepared M (ρ 0)) := by
  unfold Prepared
  apply Defines.all
  apply Defines.all
  apply Defines.weaken
  unfold Exhibit
  repeat' first | apply atChart | apply dRow | formula_step

theorem prepare (k : KPRules M) (e : Extensional M) :
    ∀ a, Prepared M a := by
  apply dPrepared.induction k e Fin.elim0
  intro a ih S d c r x m
  obtain ⟨u,v⟩ := c.get e r
  obtain ⟨z,i,j⟩ := v x m
  have q : M.mem x z ∧ Domain M z := (Rank.cell_read ..).mp (c.get e j).1
  exact makeInside k e ((Rank.cell_read ..).mp u).2 i q.2 q.1 (ih x m S z c j)

theorem uniform (f : Frame M w) (s : TrueIn M Heights.sentence)
    (i : Digits M w) : ∃ d, Domain M d ∧ ∃ y, M.mem y d ∧ Exhibit M i.val y := by
  obtain ⟨_,b,t,u⟩ := (Heights.meaning f.ext).mp s
  obtain rfl := Origin.omega_unique f.kp f.ext t ((Origin.natural_iff f.kp f.ext).mp f.nat)
  obtain ⟨_,_,d,_,S,_,c,r⟩ := u _ (f.succ i).property
  exact ⟨d,((Rank.cell_read ..).mp (c.get f.ext r).1).2,
    prepare f.kp f.ext _ S d c r _ (f.correct.next i).1⟩

end
end IIR.FiniteTarget

/-! All fixed targets share a binary open formula for well-foundedness. The outer
choice fixes the level count and the inner choice the program number. At standard
inputs the prefix table yields the fixed target axiom, with KP alone sufficing for the
syntactic proof. -/
namespace IIR.FiniteTarget
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D X : Type} {M : Model D} {d a S w : D} {n : Nat}

open Uniform PR.Arith

def gate : F 1 := .ex Heights.dExhibit.form
def rule : F 2 := imp (wk gate) (ren (fun _ => 0) Action.L)
def framed (n k : Nat) : F 0 := .all (.or (reject n) (.all (.or (reject k) rule)))

theorem pure_gate : SetLogic.Pure gate := .some Heights.dExhibit.valid.pure
theorem pure_rule : SetLogic.Pure rule := .imp (pure_gate.rename _) (Action.pure_L.rename _)

theorem pure_framed (n k : Nat) : SetLogic.Pure (framed n k) :=
  .each (.join (pure_reject _) (.each (.join (pure_reject _) pure_rule)))

theorem digits (f : Frame M w) (j : Nat) (ρ : Fin (n+1) → D)
    (h : ¬ Sat M ρ (reject j)) : ρ 0 = (f.numeral j).val := by
  induction j generalizing n with
  | zero =>
    rw [reject,sat_neg,satEmpty] at h
    exact equalZero f.ext (Classical.byContradiction h) f.emp
  | succ j ih =>
    apply Classical.byContradiction
    intro no
    apply h
    rw [reject,Sat]
    intro x
    rw [Sat,sat_neg,satNext f.ext]
    by_cases b : Sat M (cons x ρ) (reject j)
    · exact .inr b
    left
    intro e
    have r : x = (f.numeral j).val := ih (cons x ρ) b
    rw [r] at e
    exact no (equalNext f.ext e (f.follows _))

theorem gate_read (e : Extensional M) (ρ : Fin 1 → D) :
    Sat M ρ gate ↔ ∃ y, Heights.Exhibit M (ρ 0) y :=
  exists_congr fun y => Heights.dExhibit.spec M e (cons y ρ)

theorem from_gate (f : Frame M w) (i : Nat) (ρ : Fin 1 → D)
    (h : ¬ Sat M ρ (reject i)) (p : Sat M ρ gate) : TrueIn M (sentence i) := by
  obtain ⟨_,d,_,_,_,c,r⟩ := (gate_read f.ext ρ).mp p
  rw [digits f i ρ h] at r
  exact (meaning ..).mpr ⟨d,c.down f i r⟩

theorem front (i : Nat) {q : PR 2} (u : Provable (theory i) (PR.WF q)) :
    Provable KP (framed i (Action.compile q)) := by
  apply complete_extensional .extAx (fun _ => KP.pure) (pure_framed ..)
  intro D M e t
  have k := (kp_rules M).mp t
  letI : Nonempty D := k.nonempty
  obtain ⟨w,v⟩ := Origin.has_natural k e
  let f : Frame M w := ⟨k,e,v⟩
  intro z
  by_cases h : Sat M (cons z Fin.elim0) (reject i)
  · exact .inl h
  right
  intro x
  rw [Sat]
  by_cases a : Sat M (cons x (cons z Fin.elim0)) (reject (Action.compile q))
  · exact .inl a
  right
  rw [rule,sat_imp,sat_wk,sat_ren]
  intro j
  have p : Models M (theory i) := by
    intro A r
    cases r with
    | base g => exact t g
    | step => exact from_gate f i _ h j
  exact Action.wf_L k e q (sound p u) _ (fun _ g m => read_reject g _ (cons x (cons z Fin.elim0)) m a)

end
end IIR.FiniteTarget

module

public import IIR.Intermediate.Strictness

@[expose] public section

set_option autoImplicit false

/-!
# A position for the private marker in an actual proof table

The marker of a formula A in proof row i stands for a witness of A
at or below each chart domain in row i. Ordinary rules only read the
old invariant. The input proof checker and the PR comparison stay fixed.
-/
namespace Stratification.Reserve
open SetLogic SetLogic.PR SetLogic.Truth SetLogic.Formula SetLogic.Seven.Graph SetLogic.Seven.Recode
variable {D : Type} {M : Model D} {w h S i a x : D}

def Room (M : Model D) (h S i a : D) :=
  ∀ d, M.mem d h → row M.mem S d i → ∀ e, M.mem e h →
    ∃ y, M.mem y h ∧ (y = d ∨ M.mem y d) ∧ ∃ p, ordered M.mem p y e ∧ Eval M.mem h a p

def Paid (M : Model D) (h S t i x : D) :=
  Invariant M.mem h x ∧ ∀ a, ordered M.mem x t a → Room M h S i a

def dPaid : Defines .unbounded (n := 5)
    (fun _ M ρ => Paid M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  unfold Paid Room
  repeat' first | apply onInvariant | apply onEval | (apply Defines.weaken; apply dRow) | pair_step

noncomputable section
variable (f : Frame M w) (r : World M h)

def Ready (S : D) (i z : Digits M w) := Paid M h S (r.num 16) i.val (f.expand z)

theorem define (S : D) :
    Express M .unbounded
      ((Scope.one (@Subtype.val _ (fun x => M.mem x w))).extend (@Subtype.val _ (fun x => M.mem x w)))
      (fun p : Digits M w × Digits M w => Ready f r S p.1 p.2) := by
  letI : Nonempty D := f.kp.nonempty
  let s := (Scope.one (@Subtype.val _ (fun x => M.mem x w))).extend
    (@Subtype.val _ (fun x => M.mem x w))
  have u : Express M .unbounded s (fun p : Digits M w × Digits M w =>
      ∃ z, f.expand p.2 = z ∧ Paid M h S (r.num 16) p.1.val z) := by
    apply Express.ex
    apply Express.and
    · exact f.expand_def (Scope.extend_prev _ (Scope.extend_last _ _)) (Scope.extend_last _ _)
    · let v : Fin 5 → (Digits M w × Digits M w) × D → D :=
        cons (fun _ => h) (cons (fun _ => S) (cons (fun _ => r.num 16)
          (cons (fun p => p.1.1.val) (cons Prod.snd Fin.elim0))))
      apply Express.apply dPaid f.ext v
      intro j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl
      · exact Scope.const _ _
      · exact Scope.const _ _
      · exact Scope.const _ _
      · exact Scope.extend_prev _ (Scope.extend_prev _ (Scope.only _))
      · exact Scope.extend_last _ _
  exact u.transport fun p => by simp [Ready]

def Row (S : D) (V k i : Digits M w) :=
  f.ops.less i k → ∀ z, f.ops.less z k → f.ops.mark V (f.ops.join i z) → Ready f r S i z

theorem induct (S : D) (V k : Digits M w) :
    (∀ i, (∀ j, f.ops.less j i → Row f r S V k j) → Row f r S V k i) →
      ∀ i, Row f r S V k i := by
  have e : Express M .unbounded (Scope.one Subtype.val) (Row f r S V k) := by
    unfold Row
    apply Express.imp
    · exact Express.mem (Scope.only _) (Scope.const _ _)
    apply Express.ball
    apply Express.imp
    · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)
    apply Express.imp
    · apply Express.pure
      apply f.mark_name (Named.fixed f.ext _)
      apply f.name₂ Algebra.join
      · exact Named.of_var f.ext (Scope.extend_prev _ (Scope.only _))
      · exact Named.of_var f.ext (Scope.extend_last _ _)
    · exact define f r S
  exact e.on_digits f.kp

end
end Stratification.Reserve

/-!
# No ordinary output uses the private marker

Only inspect the first component of the output pattern. This is a finite
computation in the kernel on the actual common list of clauses.
-/
namespace Stratification.Reserve
open SetLogic SetLogic.Truth SetLogic.Horn SetLogic.Horn.Rules SetLogic.Seven.Graph
variable {D : Type} {M : Model D} {h S x i a : D} {n : Nat}

def index : Pat n → Option Nat
  | .nil => some 0
  | .join .nil b => (index b).map Nat.succ
  | _ => none

def outer : Pat n → Bool
  | .join t _ => ((index t).map (fun i => decide (i < 16))).getD false
  | _ => false

theorem ordinary : common.all (fun c => outer c.out) = true := by decide

theorem literal {t : Pat n} {j : Nat} (u : index t = some j) : t = Raw.lit j := by
  induction t generalizing j with
  | var _ => cases u
  | nil => cases u; rfl
  | join a b _ ih =>
    cases a with
    | var _ | join _ _ => cases u
    | nil =>
      rw [index] at u
      cases h : index b with
      | none => rw [h] at u; cases u
      | some k =>
        rw [h] at u
        cases u
        rw [ih h]
        rfl

noncomputable section
variable (r : World M h)

theorem split (b : Paid M h S (r.num 16) i (r.fact 16 x)) :
    Room M h S i x := b.2 _ (r.paired _ _)

theorem atLabel (p : Room M h S i x) :
    Paid M h S (r.num 16) i (r.fact 16 x) := by
  refine ⟨Finite.Program.marked r x,fun a e => ?_⟩
  exact (r.unpair.mp e).2 ▸ p

theorem other {j : Nat} (g : j < 16)
    (b : Invariant M.mem h (r.fact j a)) :
    Paid M h S (r.num 16) i (r.fact j a) := by
  refine ⟨b,fun _ o => ?_⟩
  exact (Nat.ne_of_lt g (r.num_inj.mp (r.unpair.mp o).1)).elim

theorem exclude {p : Pat n} (v : Fin n → D) (b : outer p = true)
    (c : Invariant M.mem h (r.put v p)) :
    Paid M h S (r.num 16) i (r.put v p) := by
  cases p with
  | var _ | nil => cases b
  | join x y =>
    rw [outer] at b
    cases g : index x with
    | none => rw [g] at b; cases b
    | some j =>
      rw [g] at b
      have l : j < 16 := by simpa using b
      rw [literal g,World.put,r.put_lit] at c ⊢
      exact other r l c

theorem commonPaid {c : Clause} (u : c ∈ common) (v : Fin c.arity → D)
    (p : ∀ t ∈ c.args, Invariant M.mem h (r.put v t)) :
    Paid M h S (r.num 16) i (r.put v c.out) :=
  exclude r v (List.all_eq_true.mp ordinary c u) (r.common_ok u v p)

end
end Stratification.Reserve

/-!
# Later proof rows can spend an actual higher domain

The witness for the private formula in row j is at or below the
corresponding domain. A strict decrease j < i puts it inside the
domain in row i, which can then be used as the next witness.
-/
namespace Stratification.Reserve
open SetLogic SetLogic.PR SetLogic.Truth SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Uniform
open IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {w h S d e a b y z : D} {i j : Digits M w}
noncomputable section
variable (f : Frame M w) (r : World M h)

abbrev Base (M : Model D) (S : D) := Charts.Chart (IIR.FiniteTarget.layers 0) M S
def start : F 1 := insidePart 0 fixedPart

include f r in
theorem initialDomain (g : Base M S) (v : M.mem d h) (u : row M.mem S d i.val) :
    ∃ y, M.mem y h ∧ (y = d ∨ M.mem y d) ∧ IIR.Heights.Domain M y := by
  have p := Charts.get g f.ext u
  rcases f.nat.linear _ f.zero.property _ i.property with m|m|m
  · obtain ⟨x,l,y⟩ := p.2 _ m
    have v' := ((Charts.readEntry ..).mp (Charts.get g f.ext y).1).2 f.emp
    exact ⟨x,r.part.trans v l,.inr l,(IIR.FiniteTarget.read_base ..).mp v'⟩
  · have e : empty M.mem i.val := m ▸ f.emp
    exact ⟨d,v,.inl rfl,(IIR.FiniteTarget.read_base ..).mp (((Charts.readEntry ..).mp p.1).2 e)⟩
  · exact (f.emp _ m).elim

theorem baseEval (v : M.mem d h) (g : IIR.Heights.Domain M d) (m : M.mem e h) :
    Eval M.mem h (r.code start) (r.pair d e) := by
  have c : Matrix start := bounded _ _
  rw [push_one r c.pure v m,c.absolute (ρ := Algebra.single d) r.part.trans (by intro j; rw [show j = 0 by omega]; exact v)]
  exact (read_part ..).mpr (mahlo.supports ((domain_iff r.base r.ext).mp g))

include f in
theorem beginAt (g : Base M S) (i : Digits M w) : Room M h S i.val (r.code start) := by
  intro d m u e p
  obtain ⟨y,j,l,y'⟩ := initialDomain f r g m u
  exact ⟨y,j,l,_,r.paired _ _,baseEval r j y' p⟩

def next (b : D) := r.tag 2 (r.code (inside (n := 1) 0 Seven.table))
  (r.tag 7 (r.tag 2 (r.tag 0 r.zero (r.next r.zero)) b) r.zero)

def Moved (a b : D) := Rename M.mem h (r.pair (r.num 2) r.zero) a b

theorem atNext (l : Interior M d Seven.table) (m : M.mem d h)
    (u : M.mem y d) (n : M.mem y h) (p : M.mem e h)
    (v : Eval M.mem h a (r.pair y e)) (q : Moved r a b) :
    Eval M.mem h (next r b) (r.pair d e) := by
  have m' := r.pair_mem m p
  have m'' := r.pair_mem n m'
  refine (r.eval_and m').mpr ⟨?_,(r.eval_ex m').mpr ⟨y,n,(r.eval_and m'').mpr ⟨?_,?_⟩⟩⟩
  · rw [push_one r (matrix_inside ..).pure m p,
      (matrix_inside ..).absolute (ρ := Algebra.single d) r.part.trans (by intro j; rw [show j = 0 by omega]; exact m),sat_inside]
    exact l
  · rw [r.mem_iff m'',r.get_zero n m',r.get_next _ n m',r.get_zero m p]
    exact u
  · exact (q _ _ (r.move_under n (r.move_shift m p))).mp v

theorem increase (g : Base M S) (v : M.mem d h) (u : row M.mem S d i.val)
    (l : M.mem j.val i.val) (o : Room M h S j.val a) (q : Moved r a b) (p : M.mem e h) :
    Eval M.mem h (next r b) (r.pair d e) := by
  obtain ⟨c,t⟩ := Charts.get g r.ext u
  have w := ((Charts.readEntry ..).mp c).1
  obtain ⟨x,s,dx⟩ := t _ l
  obtain ⟨y,hy,byd,k,ky,v'⟩ := o x (r.part.trans v s) dx e p
  rw [r.pair_iff.mp ky] at v'
  exact atNext r w v (by rcases byd with rfl | b'; exact s; exact w.trans s b') hy p v' q

theorem extendAt (g : Base M S) (l : M.mem j.val i.val)
    (o : Room M h S j.val a) (q : Moved r a b) :
    Room M h S i.val (next r b) := by
  intro d v u e p
  exact ⟨d,v,.inl rfl,_,r.paired _ _,increase r g v u l o q p⟩

end
end Stratification.Reserve

/-!
# Recognizing the original four extra Horn clauses

The last clause can use the chart at the actual bound of the test,
even if the chart height and the formula being promoted are nonstandard.
-/
namespace Stratification.Reserve
open SetLogic SetLogic.PR SetLogic.Truth SetLogic.Horn SetLogic.Horn.Rules SetLogic.Horn.Raw SetLogic.Seven.Recode
open IIR.RecursiveMahlo
open Stratification.Finite.Program
variable {D : Type} {M : Model D} {w h S d a b : D} {i j k : Digits M w}

noncomputable section
variable (f : Frame M w) (r : World M h)

def Seen (S : D) (i : Digits M w) (x : D) :=
  ∃ j : Digits M w, M.mem j.val i.val ∧ Paid M h S (r.num 16) j.val x

include f in
theorem initial (g : Base M S) (m : M.mem d h) (u : row M.mem S d k.val) :
    Valid M.mem h (r.tag 7 (r.code start) r.zero) := by
  intro e p
  obtain ⟨y,l,_,z,o,t⟩ := beginAt f r g k d m u e p
  rw [r.pair_iff.mp o] at t
  exact (r.eval_ex p).mpr ⟨y,l,t⟩

include f in
theorem promoteAt (g : Base M S) (m : M.mem d h) (u : row M.mem S d k.val)
    (l : M.mem i.val k.val) (p : Seen r S i (r.fact 16 a)) (q : Moved r a b) :
    Valid M.mem h (advance r Seven.table b) := by
  obtain ⟨j,jl,v⟩ := p
  intro e z
  exact (r.eval_ex z).mpr ⟨d,m,increase r g m u (f.nat.hereditary _ k.property l jl)
    (split r v) q z⟩

include f in
theorem funded {L : Part}
    (init : Valid M.mem h (r.tag 7 (r.code (insidePart (n := 1) 0 L)) r.zero))
    (first : Room M h S i.val (r.code (insidePart (n := 1) 0 L)))
    (g : Base M S) (m : M.mem d h) (u : row M.mem S d k.val)
    (l : M.mem i.val k.val) {c : Clause} (t : c ∈ program L Seven.table)
    (v : Fin c.arity → D) (p : ∀ b ∈ c.args, Seen r S i (r.put v b)) :
    Paid M h S (r.num 16) i.val (r.put v c.out) := by
  have old : ∀ b ∈ c.args, Invariant M.mem h (r.put v b) :=
    fun b y => (p b y).choose_spec.2.1
  simp only [program,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with c | rfl | rfl | rfl | rfl
  · exact commonPaid r c v old
  · change Fin 0 → D at v
    change Paid M h S (r.num 16) i.val (r.fact 16 (r.put v (form (insidePart (n := 1) 0 L))))
    rw [r.put_form]
    exact atLabel r first
  · change Fin 0 → D at v
    change Paid M h S (r.num 16) i.val (r.fact 14 (r.put v (form (.ex (insidePart (n := 1) 0 L)))))
    rw [r.put_form]
    exact other r (by decide) (r.q_ax.mpr init)
  · change Fin 2 → D at v
    change Paid M h S (r.num 16) i.val (r.fact 16 (r.tag 2
      (r.put v (form (inside (n := 1) 0 Seven.table))) (r.tag 7 (r.tag 2
        (r.tag 0 r.zero (r.next r.zero)) (v 1)) r.zero)))
    rw [r.put_form]
    obtain ⟨j,y,z⟩ := p _ (.head _)
    exact atLabel r (extendAt r (j := j) (i := i) (a := v 0) (b := v 1) g y
      (split r z) (r.q_rename.mp (old _ (.tail _ (.head _)))))
  · change Fin 2 → D at v
    change Paid M h S (r.num 16) i.val (r.fact 14 (r.tag 7 (r.tag 2
      (r.put v (form (inside (n := 1) 0 Seven.table))) (r.tag 7 (r.tag 2
        (r.tag 0 r.zero (r.next r.zero)) (v 1)) r.zero)) r.zero))
    rw [r.put_form]
    exact other r (by decide) (r.q_ax.mpr
      (promoteAt f r (i := i) (a := v 0) (b := v 1) g m u l (p _ (.head _))
        (r.q_rename.mp (old _ (.tail _ (.tail _ (.head _)))))))

include f in
theorem clause (g : Base M S) (m : M.mem d h) (u : row M.mem S d k.val)
    (l : M.mem i.val k.val) {c : Clause} (t : c ∈ archive)
    (v : Fin c.arity → D) (p : ∀ b ∈ c.args, Seen r S i (r.put v b)) :
    Paid M h S (r.num 16) i.val (r.put v c.out) :=
  funded f r (L := fixedPart) (initial f r g m u) (beginAt f r g i) g m u l t v p

end
end Stratification.Reserve

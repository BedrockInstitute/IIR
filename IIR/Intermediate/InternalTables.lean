module

public import IIR.Intermediate.Access

@[expose] public section

set_option autoImplicit false

/-! Fixed external numerals suffice for interpreting the finite
restrictions. Internal nonstandard inputs are retained throughout. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open SetLogic.Formula IIR.FiniteTarget

def frame (G : F 1) (i k : Nat) : F 0 :=
  .all (.or (reject i) (.all (.or (reject k)
    (imp (wk G) (ren (fun _ => 0) Action.L)))))

theorem obtainClaim (f : Frame M w) {G : F 1}
    (h : TrueIn M (frame G i k)) (p : Sat M (one (f.numeral i).val) G) :
    TrueIn M (claim k) := by
  let g := one (f.numeral i).val
  have t := h (f.numeral i).val
  rw [Sat] at t
  have r := (t.resolve_left (notRejected f i _)) (f.numeral k).val
  rw [Sat] at r
  have s := r.resolve_left (notRejected f k _)
  rw [sat_imp,sat_wk,sat_ren] at s
  have eq : (cons (f.numeral k).val g ∘ (fun _ : Fin 1 => (0 : Fin 2))) =
      one (f.numeral k).val := by
    funext j
    have : j = 0 := by omega
    subst j
    rfl
  have v := s p
  rw [show (cons (f.numeral k).val (cons (f.numeral i).val Fin.elim0) ∘
    (fun _ : Fin 1 => (0 : Fin 2))) = one (f.numeral k).val from eq] at v
  intro x
  rw [Sat]
  by_cases a : Sat M (one x) (reject k)
  · exact Or.inl a
  right
  have u : x = (f.numeral k).val := digits f k (one x) a
  exact u.symm ▸ v

theorem approvedStamp (C : F 0)
    (p : (hit ledger).eval usual (args d (encode (SetLogic.Horn.Raw.target [C])))) :
    Provable KP C := by
  have t := (Increment.checker SetLogic.infAx [C]).mp ((ofHorn_hit (P:=Increment.rules SetLogic.infAx) (w:=SetLogic.Horn.Raw.target [C])).mp ⟨d,p⟩)
  apply t.replace
  intro _ h
  cases h with
  | base b => exact ax_theorem b
  | step => exact ax_theorem .inf

theorem number {u : Nat}
    (e : (hit quoted).eval usual (args d (usual.join i u))) : u = numCode i :=
  quoteOnly (hit_iff.mp ⟨d,e⟩)

theorem proofAbove (p : header IIR.FiniteTarget.pass usual k d) :
    ∃ i, Provable KP (frame IIR.FiniteTarget.gate i k) := by
  obtain ⟨i,_,u,_,v,_,a,b,c⟩ := (IIR.FiniteTarget.read_pass usual k d).mp p
  rw [number a,number b,stamp_nat] at c
  exact ⟨i,approvedStamp (IIR.FiniteTarget.framed i k) (d:=d) c⟩

theorem proofTail {A : F 1} (a : Matrix A) (p : header (Tails.pass a) usual k d) :
    ∃ i, Provable KP (frame (Tails.gate a) i k) := by
  obtain ⟨i,_,u,_,v,_,b,c,h⟩ := (Tails.read_pass a usual k d).mp p
  rw [number b,number c,Tails.stamp_nat] at h
  exact ⟨i,approvedStamp (Tails.framed a i k) (d:=d) h⟩

end Stratification.FiniteBounds.Series

/-! Standard length is used only to build a finite list of rows.
The chart, the domains and their contents may be nonstandard. -/
namespace Stratification.FiniteBounds.Series
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
variable {D : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t x y u v : Nat} {q : PR 2}
open SetLogic.Formula SetLogic.Seven.Graph SetLogic.Seven.Recode
variable (f : Frame M w) {P : D → D → Prop} {S₀ d₀ a x₀ : D}

def Cell (M : Model D) (P : D → D → Prop) (V d x : D) :=
  P d x ∧ ∀ j, M.mem j x → ∃ z, M.mem z d ∧ Seven.Recode.row M.mem V z j

def Table (M : Model D) (P : D → D → Prop) (V : D) :=
  ∀ r, M.mem r V → parts M.mem r (Cell M P V)

theorem enlarge {V : D} (g : Cell M P S₀ d₀ a) (p : sub M.mem S₀ V) : Cell M P V d₀ a := by
  refine ⟨g.1,fun c t => ?_⟩
  obtain ⟨z,j,r,m,b⟩ := g.2 c t
  exact ⟨z,j,r,p r m,b⟩

include f in
theorem extend (b : Table M P S₀) (v : Cell M P S₀ d₀ a) :
    ∃ V, Table M P V ∧ Seven.Recode.row M.mem V d₀ a := by
  obtain ⟨r,o⟩ := (kp_valid f.kp).make_ordered d₀ a
  obtain ⟨V,h⟩ := Horn.insert_rule f.kp r S₀
  have g : sub M.mem S₀ V := fun z m => (h z).mpr (.inl m)
  refine ⟨V,?_,r,(h r).mpr (.inr (.refl ..)),o⟩
  intro z t
  rcases (h z).mp t with l|l
  · obtain ⟨u,y,e,p⟩ := b z l
    exact ⟨u,y,e,enlarge p g⟩
  · obtain rfl := rep f.ext l
    exact ⟨d₀,a,o,enlarge v g⟩

theorem read (b : Table M P S₀) (r : Seven.Recode.row M.mem S₀ d₀ a) :
    Extensional M → Cell M P S₀ d₀ a := by
  intro e
  obtain ⟨t,i,p⟩ := r
  obtain ⟨u,y,o,l⟩ := b t i
  obtain ⟨rfl,rfl⟩ := unpair e p o
  exact l

def Sequence (M : Model D) (w : D) (f : Frame M w)
    (P : D → D → Prop) : Nat → D → Prop
  | 0, d => P d f.zero.val
  | i+1, d => P d (f.numeral (i+1)).val ∧ Transitive M d ∧
      ∃ e, M.mem e d ∧ Sequence M w f P i e

theorem chart (t : Sequence M w f P i d₀) :
    ∃ V, Table M P V ∧ Seven.Recode.row M.mem V d₀ (f.numeral i).val := by
  induction i generalizing d₀ with
  | zero =>
    exact extend f (S₀:=f.zero.val) (fun x h => (f.emp x h).elim)
      ⟨t,fun j m => (f.emp j m).elim⟩
  | succ i ih =>
    obtain ⟨u,h,d,z,g⟩ := t
    obtain ⟨V,c,r⟩ := ih g
    apply extend f c
    refine ⟨u,fun j m => ?_⟩
    rcases (f.follows (f.numeral i)).2.2 j m with y|rfl
    · obtain ⟨e,i,q⟩ := (read c r f.ext).2 j y
      exact ⟨e,h z i,q⟩
    · exact ⟨d,z,r⟩

theorem packed (t : Sequence M w f P i d₀) :
    ∃ y d, M.mem d y ∧ ∃ V, M.mem V y ∧ Table M P V ∧
      Seven.Recode.row M.mem V d (f.numeral i).val := by
  obtain ⟨V,c,r⟩ := chart f t
  obtain ⟨y,z,m⟩ := f.kp.pair d₀ V
  exact ⟨y,d₀,z,V,m,c,r⟩

end Stratification.FiniteBounds.Series

/-!
# Paying internal requests after reading the actual height

Adapted from IIR.FiniteTargetPay.
-/
namespace Stratification.Tails
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D : Type} {M : Model D} {d w : D} {A : F 1} (cert : Matrix A)

open Uniform Horn Test PR.Arith Truth IIR.FiniteTarget

variable (f : Frame M w) (r : World M d)

include r in
theorem extract {i k u v t : Digits M w} (m : M.mem w d)
    (q : ∃ y, M.mem y d ∧ Charts.Exhibit A M i.val y)
    (b : Within M d SetLogic.infAx)
    (a : (hit quoted).eval f.ops (args t (f.ops.join i u)))
    (j : (hit quoted).eval f.ops (args t (f.ops.join k v)))
    (p : (hit ledger).eval f.ops (args t (stamp cert f.ops u v))) :
    Scoped M d (Algebra.single k.val) Action.L := by
  have z := f.read_hit (guard_def f r) (guard_closed f r m) a i u rfl
  have z' := f.read_hit (guard_def f r) (guard_closed f r m) j k v rfl
  have y := f.read_hit (stable_def f d)
    (Increment.checked_rules f r (KP.pure .inf) b) p
  rw [StableAt, read_stamp cert f r] at y
  have top := r.force_head (r.q_seq.mp y) r.zero_mem (r.bad_empty _)
  have mi := r.part.trans m i.property
  have mk := r.part.trans m k.property
  have mm := r.pair_mem mi r.zero_mem
  have x := (r.eval_all r.zero_mem).mp top _ mi
  rw [r.eval_or mm] at x
  have g := (r.eval_all mm).mp (x.resolve_left (z _ r.zero_mem)) _ mk
  rw [r.eval_or (r.pair_mem mk mm)] at g
  exact back cert r mi mk q (g.resolve_left (z' _ mm))

theorem pays (s : TrueIn M (Charts.sentence cert)) : f.Pays (pass cert) actionEdge := by
  intro k cost h
  obtain ⟨i,_,u,_,v,_,a,j,p⟩ := (read_pass cert f.ops k cost).mp h
  obtain ⟨d,g,⟨z,jz,r₀⟩,t⟩ := Charts.uniform cert f s i
  let r : World M d := ⟨f.kp,f.ext,g⟩
  obtain ⟨m,_⟩ := IIR.Numeric.holdsDigits f g.trans ((kp_rules _).mp (Seven.all_KP f.kp f.ext g))
  have b : Within M d SetLogic.infAx :=
    (true_domain ..).mp (Seven.all_KP f.kp f.ext g .inf)
  exact Visible.lift f k g jz r₀ (extract cert (t := cost) (u := u) (v := v) (i := i) (k := k) f r m t b a j p)

end
end Stratification.Tails

/-!
# Strictness above all standard tails by one effective linear order

Adapted from IIR.FiniteTargetStrict.
-/
namespace Stratification.Tails
open SetLogic SetLogic.PR SetLogic.Formula
open SetLogic.Seven.Graph SetLogic.Seven.Recode SetLogic.Triple
noncomputable section
variable {D : Type} {M : Model D} {d w : D} {A : F 1} (cert : Matrix A)

open Uniform Test PR.Arith Ordinal IIR.FiniteTarget

def mega := Algebra.compile (Line.U (pass cert) actionEdge)

theorem read_mega (u v : Nat) :
    PR.holds (mega cert) u v ↔ Line.r (pass cert) actionEdge usual u v :=
  (Algebra.eval_compile _ _).trans (Line.eval_U _ _ _ _ _)

theorem linear : Line.Strict (PR.holds (mega cert)) := by
  have e : PR.holds (mega cert) = Line.r (pass cert) actionEdge usual :=
    funext fun u => funext fun v => propext (read_mega cert u v)
  rw [e]
  exact Line.strict _ _

theorem top (u : Nat) (h : u ≠ 0) : PR.holds (mega cert) u 0 :=
  (read_mega cert _ _).mpr (Line.below_top _ _ _ h)

theorem contains (q : PR 2) (p : L (theory A) q) :
    ∃ f : Nat → Nat, (∀ u, f u ≠ 0) ∧
      ∀ y x, PR.holds q y x → PR.holds (mega cert) (f y) (f x) := by
  obtain ⟨i,g⟩ := finite p.2
  obtain ⟨f,h,_,d⟩ := Line.copy (pass cert) actionEdge (Action.compile q) (PR.holds q)
    (eventual cert (front cert i g)) p.1 (edge_iff q)
  exact ⟨f,h,fun y x t => (read_mega cert ..).mpr ((d y x).mp t)⟩

theorem paid : L (Increment.theory (Charts.sentence cert)) (mega cert) :=
  ⟨linear cert,Increment.paid (Charts.pure cert) (pass cert) actionEdge (fun f => pays cert f)⟩

theorem strict (h : WellFounded (PR.holds (mega cert))) :
    o (theory A) < o (Increment.theory (Charts.sentence cert)) :=
  gap _ (paid cert) (top cert) (contains cert) h

theorem separates (h : WellFounded (PR.holds (mega cert))) :
    Provable (Increment.theory (Charts.sentence cert)) (PR.WF (mega cert)) ∧
    ¬ Provable (theory A) (PR.WF (mega cert)) := by
  refine ⟨(paid cert).2,fun r => ?_⟩
  have b := bounds _ (paid cert) (top cert) (contains cert) h
  exact lt_not_ge.mp (le_lt b.1 b.2.1) (line_le ⟨(paid cert).1,r⟩ h)

end
end Stratification.Tails

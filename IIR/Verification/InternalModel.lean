module

public import IIR.Verification.Invariants

@[expose] public section

set_option autoImplicit false

/-! Include all the equations for internal evaluation in one assertion about a
transitive model, quantifying over nonstandard codes as well. -/
namespace SetLogic
namespace Truth
open Seven.Graph Seven.Recode Formula
variable {n : Nat}

variable {D : Type}
def Task (m : D → D → Prop) (h t x y d : D) : Prop := select m h (Eval m h) t x y d
def Correct (m : D → D → Prop) (h a d : D) : Prop := recordOK m h (Eval m h) a d
def Tarski (m : D → D → Prop) (h : D) : Prop :=
  ∀ a d, Eval m h a d ↔ Correct m h a d

def dTask : Defines .unbounded (n := 5)
    (fun _ M ρ => Task M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  simp only [Task, select, step, child]
  repeat' first | (apply Defines.weaken; apply onNumeral) | (apply Defines.weaken; apply onAtom) | apply onEval | pair_step

def onTask {x0 x1 x2 x3 x4 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) (a3 : Formula.Index x3) (a4 : Formula.Index x4) :
    Defines .unbounded (n := n) (fun D M ρ => Task M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ) (x3 D M ρ) (x4 D M ρ)) :=
  at5 (P := fun _ M => Task M.mem) dTask a0 a1 a2 a3 a4

def dCorrect : Defines .unbounded (n := 3)
    (fun _ M ρ => Correct M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Correct recordOK
  repeat' first | apply onTask | pair_step

def onCorrect {x0 x1 x2 : Val n} (a0 : Formula.Index x0) (a1 : Formula.Index x1) (a2 : Formula.Index x2) :
    Defines .unbounded (n := n) (fun D M ρ => Correct M.mem (x0 D M ρ) (x1 D M ρ) (x2 D M ρ)) :=
  at3 (P := fun _ M => Correct M.mem) dCorrect a0 a1 a2

def dTarski : Defines .unbounded (n := 1)
    (fun _ M ρ => Tarski M.mem (ρ 0)) := by
  unfold Tarski
  repeat' first | apply onEval | apply onCorrect | pair_step

end Truth
open Truth Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {h : D}

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem tag_of_task {t x y d : D} (u : Task M.mem h t x y d) : ∃ k, t = w.num k := by
  rcases u with ⟨p,_⟩|⟨p,_⟩|⟨p,_⟩|⟨p,_⟩|⟨p,_⟩|⟨p,_⟩|p <;>
    exact ⟨_,w.numeral_iff.mp p⟩

theorem compositional : Tarski M.mem h := by
  intro a d
  constructor
  · exact w.read_record
  · rintro ⟨hd,t,p,q,x,y,s,u⟩
    obtain ⟨k,rfl⟩ := w.tag_of_task u
    rw [w.pair_iff.mp q, w.pair_iff.mp s]
    exact (w.eval_step hd).mpr (w.select_iff.mp u)

end World
end SetLogic

/-! A single object sentence quantifies over all internal axiom codes. It asserts
transitivity, the original seven-clause auxiliary table, the extra axiom and all truth
equations together. -/
namespace SetLogic
namespace Truth
open Seven.Graph Seven.Recode Formula
variable {n : Nat}

variable {D : Type}
open Horn.Rules

/-- Inspect only axiomOf rows from the verifier, covering all base axioms and one
fixed extra axiom. -/
def Axioms (b : Basis) (m : D → D → Prop) (h : D) : Prop :=
  ∀ A R, Horn.Rel.verify m A R (small b) → ∀ r, m r R →
    ∀ x k, ordered m r x k → ∀ t a, ordered m x t a → numeral m 14 t → Valid m h a

def IsModel (b : Basis) (M : Model D) (h : D) : Prop :=
  b.DomainFor M Seven.table h ∧ Tarski M.mem h ∧ Axioms b M.mem h

def dVerify (P : Horn.Program) {x y : Val n} (s : Formula.Index x) (t : Formula.Index y) :
    Defines .unbounded (n := n) (fun D M ρ => Horn.Rel.verify M.mem (x D M ρ) (y D M ρ) P) :=
  ⟨_, (Horn.Form.verify s.pos t.pos P).cert.pure, fun M _ ρ => by
    rw [s.read, t.read]
    exact Horn.holds_verify M ρ ..⟩

def dAxioms (b : Basis) : Defines .unbounded (n := 1)
    (fun _ M ρ => Axioms b M.mem (ρ 0)) := by
  unfold Axioms
  repeat' first | apply dVerify | apply onValid | (apply Defines.weaken; apply onNumeral) | pair_step

def dDomain (b : Basis) : Defines .unbounded (n := 1)
    (fun _ M ρ => b.DomainFor M Seven.table (ρ 0)) := by
  refine ⟨.and (inside 0 Seven.table) (restrict 0 (embed b.extra)),?_,?_⟩
  · exact (Matrix.both (matrix_inside _ _) ((b.pure_extra.rename Fin.elim0).within 0)).pure
  · intro D M _ ρ
    rw [Sat, sat_inside, sat_restrict, scoped_embed]
    rfl

def dIsModel (b : Basis) : Defines .unbounded (n := 1)
    (fun _ M ρ => IsModel b M (ρ 0)) :=
  (dDomain b).conj (dTarski.conj (dAxioms b))

def dModelsAbove (b : Basis) : Defines .unbounded (n := 0)
    (fun _ M _ => ∀ z, ∃ h, M.mem z h ∧ IsModel b M h) := by
  apply Defines.all
  unfold enter
  apply Defines.ex
  unfold enter
  apply Defines.conj
  · exact Defines.mem (.var 1) (.var 0)
  · exact at1 (P := fun _ M => IsModel b M) (dIsModel b) (.var 0)
end Truth
open Truth Horn
variable {D : Type} {M : Model D} {h : D}

namespace World
variable (w : World M h)
include w

theorem models_all {b : Basis} (extra : Within M h b.extra) : IsModel b M h := by
  refine ⟨⟨w.part, extra⟩, w.compositional, ?_⟩
  intro A R ok r hr x k o t a p u
  have q := w.each_row extra ok k r hr x o
  rw [w.pair_iff.mp p, w.numeral_iff.mp u] at q
  exact w.q_ax.mp q
end World

namespace Basis
variable (b : Basis)
def modelsAbove : F 0 := (dModelsAbove b).form

theorem prove_models : Provable T b.modelsAbove := by
  apply (dModelsAbove b).prove
  intro D M e t z
  obtain ⟨h,zh,v,u⟩ := b.third t Seven.table z
  exact ⟨h,zh,World.models_all ⟨t.kp,e,v⟩ u⟩

theorem use_models (e : Extensional M) (t : Models M T) (z : D) :
    ∃ h, M.mem z h ∧ IsModel b M h := by
  letI : Nonempty D := t.kp.nonempty
  exact ((dModelsAbove b).spec M e Fin.elim0).mp (sound t b.prove_models) z

end Basis
end SetLogic

/-! Each standard derivation yields a table in every KP model. Reading the existential
assertion back as an external derivation requires a separate assumption of external
well-foundedness. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {M : Model D} {m : D → D → Prop}
variable {ts : List Ticket} {P : Program} {t : Word}

namespace Stock
variable (S : Stock m)

def place (e : Ticket) := S.mkPair (S.term e.result) (S.ordinal e.height)
def table (ts : List Ticket) := S.finite (ts.map S.place)

theorem place_mem {e : Ticket} (he : e ∈ ts) : m (S.place e) (S.table ts) :=
  S.member (List.mem_map.mpr ⟨_,he,rfl⟩)

theorem row_exists {e : Ticket} (he : e ∈ ts) :
    Rel.row m (S.table ts) (S.term e.result) (S.ordinal e.height) :=
  ⟨_,S.place_mem he,S.paired _ _⟩

theorem line_ok (good : Good P ts) {r : D} (hr : m r (S.table ts)) :
    Rel.line m (S.shelf ts) (S.table ts) P r := by
  obtain ⟨z,hz,s⟩ := (S.contents _ r).mp hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  have o : ordered m r (S.term e.result) (S.ordinal e.height) :=
    ordered_congr S.ext (S.paired _ _) s.symm (.refl ..) (.refl ..)
  have o' := o
  obtain ⟨_,_,u,hu,_,pu,_⟩ := o'
  refine ⟨u,hu,_,pu.2.1,_,S.included (has_out he),o,e.c,(good _ he).1,S.term ∘ e.v,
     fun i => S.included (has_val he i),S.shelf_fit _ _ (has_out he),?_⟩
  intro p hp
  obtain ⟨a,ha,hv,lt⟩ := (good _ he).2 p hp
  refine ⟨_,S.included (has_out ha),_,S.earlier lt,?_,S.row_exists ha⟩
  rw [hv]
  apply S.shelf_fit
  rw [← hv]
  exact has_out ha

theorem assemble (good : Good P ts) (served : Served ts t) :
    Rel.certificate m (S.shelf ts) (S.table ts) P t := by
  refine ⟨⟨S.shelf_data _,fun _ hr => S.line_ok good hr⟩,?_⟩
  obtain ⟨e,he,rfl⟩ := served
  have o : ordered m (S.place e) (S.term e.result) (S.ordinal e.height) := S.paired _ _
  obtain ⟨_,_,u,hu,_,pu,_⟩ := S.paired (S.term e.result) (S.ordinal e.height)
  refine ⟨_,S.place_mem he,u,hu,_,pu.2.1,_,S.included (has_out he),o,?_⟩
  have h := S.shelf_fit Fin.elim0 e.result (ts := ts) (by rw [eval_closed]; exact has_out he)
  rw [eval_closed,show S.term ∘ (Fin.elim0 : Fin 0 → Word) = Fin.elim0 from
    funext fun i => Fin.elim0 i] at h
  exact h

end Stock

theorem realize (K : KPRules M) (g : Generated P t) :
    TrueIn M (Form.success P t) := by
  obtain ⟨ts,h,ht⟩ := ticket_of g
  exact (true_success M P t).mpr ⟨_,_,(modelStock K).assemble h ht⟩

end SetLogic.Horn

/-! In any KP model, merge the two given tables using only weak pairing, weak union
and the original separation instances. Preserve every old row and its internal height
exactly. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop} {M : Model D}
  {A B X R U Z r x h : D} {P : Program} {k : Nat}

def Together (m : D → D → Prop) (x y z : D) := ∀ w, m w z ↔ m w x ∨ m w y

theorem Together.left (e : Together m A B X) : sub m A X :=
  fun w hw => (e w).mpr (.inl hw)

theorem Together.right (e : Together m A B X) : sub m B X :=
  fun w hw => (e w).mpr (.inr hw)

theorem unite (K : KPRules M) (x y : D) : ∃ z, Together M.mem x y z := by
  obtain ⟨p,hx,hy⟩ := K.pair x y
  obtain ⟨u,hu⟩ := K.union p
  obtain ⟨z,hz⟩ := K.sep (n := 2) (.or (.mem 0 1) (.mem 0 2))
    (.either .pos .pos) (cons x (cons y Fin.elim0)) u
  refine ⟨z, fun a => ?_⟩
  have ha : M.mem a z ↔ M.mem a u ∧ (M.mem a x ∨ M.mem a y) := hz a
  rw [ha]
  exact and_iff_right_of_imp fun d => d.elim (hu _ hx _) (hu _ hy _)

theorem fit_up {v : Fin k → D} {p : Pat k} (a : sub m A X)
    (g : fits m A v x p) : fits m X v x p := by
  induction p generalizing x with
  | nil | var => exact g
  | join _ _ l r =>
    obtain ⟨s,hs,t,ht,o,gs,gt⟩ := g
    exact ⟨s,a _ hs,t,a _ ht,o,l gs,r gt⟩

namespace Rel

theorem row.up (u : sub m R Z) (g : row m R x h) : row m Z x h := by
  obtain ⟨s,hs,o⟩ := g
  exact ⟨s,u _ hs,o⟩

theorem line.up (a : sub m A X) (u : sub m R Z) (g : line m A R P r) :
    line m X Z P r := by
  obtain ⟨b,hb,h,hh,y,hy,o,c,hc,v,hv,fg,args⟩ := g
  refine ⟨b,hb,h,hh,y,a _ hy,o,c,hc,v,fun i => a _ (hv i),fit_up a fg,?_⟩
  intro p hp
  obtain ⟨w,hw,k,hk,fw,rr⟩ := args p hp
  exact ⟨w,a _ hw,k,hk,fit_up a fw,rr.up u⟩

theorem data.unite (a : Together m A B X) (p : data m A) (q : data m B) :
    data m X := by
  intro t ht
  rcases (a t).mp ht with h | h
  · rcases p t h with e | ⟨u,hu,v,hv,o⟩
    · exact .inl e
    · exact .inr ⟨u,a.left _ hu,v,a.left _ hv,o⟩
  · rcases q t h with e | ⟨u,hu,v,hv,o⟩
    · exact .inl e
    · exact .inr ⟨u,a.right _ hu,v,a.right _ hv,o⟩

theorem verify.unite (a : Together m A B X) (u : Together m R U Z)
    (p : verify m A R P) (q : verify m B U P) : verify m X Z P :=
  ⟨p.1.unite a q.1,fun t ht => ((u t).mp ht).elim
    (fun h => (p.2 _ h).up a.left u.left) (fun h => (q.2 _ h).up a.right u.right)⟩

end Rel

end SetLogic.Horn

/-! Combine internal derivations over any externally finite list. Their original
tables can be arbitrarily large in the model. Replace only the coordinates of the
standard conclusions by common representatives. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop} {M : Model D}
  {A R : D} {P : Program} {t : Word}

theorem represents_same (E : LeftSubst m) (w : Word) {x y : D}
    (hx : represents m x w) (hy : represents m y w) : same m x y := by
  induction w generalizing x y with
  | var i => exact Fin.elim0 i
  | nil => exact empty_same hx hy
  | join _ _ l r =>
    obtain ⟨_,_,ox,s,t⟩ := hx
    obtain ⟨_,_,oy,u,v⟩ := hy
    exact ordered_same E ox oy (l s u) (r t v)

namespace Stock
variable (S : Stock m)

theorem canonical (hit : Rel.hit m A R t) : ∃ h, Rel.row m R (S.term t) h := by
  obtain ⟨r,hr,_,_,h,_,x,_,o,f⟩ := hit
  have rt := fit_eval S.ext (w := Fin.elim0) (fun i => Fin.elim0 i) f
  rw [eval_closed] at rt
  exact ⟨h,r,hr,ordered_congr S.ext o (.refl ..)
    (represents_same S.ext t rt (S.represented t)) (.refl ..)⟩

theorem heights (ws : List Word) (ok : ∀ w ∈ ws, ∃ k, Rel.row m R (S.term w) k) :
    ∃ ks : List D, ∀ w ∈ ws, ∃ k ∈ ks, Rel.row m R (S.term w) k := by
  induction ws with
  | nil => exact ⟨[],by simp⟩
  | cons w ws ih =>
    obtain ⟨k,hk⟩ := ok w List.mem_cons_self
    obtain ⟨ks,hks⟩ := ih fun w h => ok w (List.mem_cons_of_mem _ h)
    refine ⟨k :: ks, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨k,List.mem_cons_self,hk⟩
    · obtain ⟨u,hu,o⟩ := hks t h
      exact ⟨u,List.mem_cons_of_mem _ hu,o⟩

end Stock

theorem gather_proofs (K : KPRules M) (S : Stock M.mem) (ws : List Word)
    (ok : ∀ w ∈ ws, TrueIn M (Form.success P w)) :
    ∃ A R, Rel.verify M.mem A R P ∧ ∀ w ∈ ws, ∃ h, Rel.row M.mem R (S.term w) h := by
  induction ws with
  | nil =>
    exact ⟨S.finite [],S.finite [],
      ⟨fun _ h => (S.void _ h).elim,fun _ h => (S.void _ h).elim⟩,by simp⟩
  | cons w ws ih =>
    obtain ⟨A,R,p,t⟩ := (true_success M P w).mp (ok w List.mem_cons_self)
    obtain ⟨B,U,q,f⟩ := ih fun t h => ok t (List.mem_cons_of_mem _ h)
    obtain ⟨X,a⟩ := unite K A B
    obtain ⟨Z,u⟩ := unite K R U
    refine ⟨X,Z,p.unite a u q,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | h
    · obtain ⟨k,g⟩ := S.canonical t
      exact ⟨k,g.up u.left⟩
    · obtain ⟨k,g⟩ := f x h
      exact ⟨k,g.up u.right⟩

end SetLogic.Horn

/-! Group the production rules by name. Forward instantiation and converse induction
use the same rule from the original program. -/
namespace SetLogic.Horn

def Ready (Q : Word → Prop) (c : Clause) := ∀ v,
  (∀ p ∈ c.args, Q (eval v p)) → Q (eval v c.out)

def Closed (Q : Word → Prop) (P : Program) := ∀ c ∈ P, Ready Q c

variable {Q : Word → Prop} {P U : Program}

theorem Closed.append_iff :
    Closed Q (P ++ U) ↔ Closed Q P ∧ Closed Q U := by
  simp [Closed, or_imp, forall_and]

theorem Closed.cons_iff {c : Clause} :
    Closed Q (c :: P) ↔ Ready Q c ∧ Closed Q P := List.forall_mem_cons

theorem Closed.nil_iff : Closed Q [] ↔ True := by simp [Closed]

theorem generated_closed (P : Program) : Closed (Generated P) P :=
  fun c h v => Generated.byRule c h v

theorem Closed.run (h : Closed Q P) {w : Word} (g : Generated P w) : Q w := by
  induction g with
  | byRule c hc v _ ih => exact h c hc v ih

theorem ready_nil {k : Nat} {v : Fin k → Word} :
    (∀ p ∈ [], Q (eval v p)) ↔ True := by simp

namespace Rules
open Raw Pat

variable {n k : Nat}

@[simp] theorem eval_lit (v : Fin k → Word) (i : Nat) :
    eval v (lit i) = lit i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [lit, s, z, eval, ih]

@[simp] theorem eval_form (v : Fin k → Word) (A : F n) :
    eval v (form A) = form A := by
  induction A <;> simp only [form, mem, nmem, ad, nad, both, either, every, exists₁, tag, eval,
    z, eval_lit, *]

end Rules
end SetLogic.Horn

module

public import IIR.Arithmetization.ProofTrees

@[expose] public section

set_option autoImplicit false

/-! Every member of an internal data table has a unique number. Use set induction with
the table as parameter. Since decoding an ordered pair descends two membership edges,
include the result for immediate members in the induction predicate. -/
namespace SetLogic.PR.Frame
open Seven.Graph Formula
variable {D X : Type} {M : Model D} {w : D} {s : Scope D X} (f : Frame M w)
include f

theorem table_numbered {A : D} (d : Horn.Rel.data M.mem A) :
    ∀ x, M.mem x A → ∃ i, f.expand i = x := by
  letI := f.kp.nonempty
  let P (x : D) := M.mem x A → ∃ i, f.expand i = x
  let Q (x : D) := P x ∧ ∀ y, M.mem y x → P y
  have e : Express M .bounded (Scope.one id) Q := by
    unfold Q P
    apply Express.and
    · exact (Express.mem (Scope.only id) (Scope.const _ A)).imp
        (f.numbered_def (Scope.only id))
    apply Express.every (Scope.only id)
    exact (Express.mem (Scope.extend_last _ _) (Scope.const _ A)).imp
      (f.numbered_def (Scope.extend_last _ _))
  have all : ∀ x, Q x := by
    apply e.induction f.kp
    intro x ih
    refine ⟨?_, fun y h => (ih y h).1⟩
    intro h
    rcases d x h with emp | ⟨y,hy,z,hz,p⟩
    · exact ⟨f.zero, f.expand_zero.trans (f.ext _ _ fun u =>
        iff_of_false (f.emp u) (emp u))⟩
    obtain rfl := f.pair_iff.mp p
    obtain ⟨Y,m,n⟩ := f.left_part y z
    obtain ⟨Z,u,v⟩ := f.last_part y z
    obtain ⟨i,a⟩ := (ih _ m).2 y n hy
    obtain ⟨j,b⟩ := (ih _ u).2 z v hz
    exact ⟨f.ops.join i j, by rw [f.expand_join,a,b]⟩
  exact fun x => (all x).1

theorem number_of_located {x : D} (g : Horn.Located M.mem x) : ∃ i, f.expand i = x := by
  obtain ⟨A,d,h⟩ := g
  exact f.table_numbered d x h

noncomputable def number (x : D) (p : Horn.Located M.mem x) : Digits M w :=
  (f.number_of_located p).choose

theorem expand_number (x : D) (p : Horn.Located M.mem x) : f.expand (f.number x p) = x :=
  (f.number_of_located p).choose_spec

end SetLogic.PR.Frame

/-! Use the primitive recursive graphs to express verification and validity. The
induction predicates needed to read the results back are all definable. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

theorem usual_iff (P : Program) (x : Nat) :
    Has standard P x ↔ Produces P x := by
  have cl : Closed (inputs standard (· < ·)) P (Produces P) := by
    rw [inputs_nat]
    exact fun c h v => Produces.step c h v
  constructor
  · exact read actual P (fun i => Nat.strongRecOn i (reads_step actual P cl))
  · intro h
    have d := has_closed actual P
    rw [inputs_nat] at d
    induction h with
    | step c hc v _ ih => exact d c hc v ih

variable (f : Frame M w) {s : Scope D X} {p : X → Digits M w} (P : Program)
include f

theorem pass_def (h : Named s p) : Express M .bounded s
    (fun x => Pass f.arithmetic P (p x)) :=
  Named.equal (f.name₁ (valid P) h) (Named.fixed f.ext f.zero)

theorem has_def (h : Named s p) : Express M .bounded s
    (fun x => Has f.arithmetic P (p x)) := by
  unfold Has
  apply Express.bex
  apply pass_def
  apply f.name₂ join
  · exact Named.under h _
  · exact Named.of_var f.ext (Scope.extend_last _ _)

theorem read_def {Q : Digits M w → Prop} (d : Express M c (Scope.one Subtype.val) Q) :
    Express M .unbounded (Scope.one Subtype.val) (ReadsAt f.arithmetic P Q) := by
  unfold ReadsAt
  apply Express.imp
  · exact (pass_def f P (Named.of_var f.ext (Scope.only _))).pure
  · have h : Named (Scope.one Subtype.val) (fun x => f.arithmetic.app History.left x) := f.name₁ History.left (Named.of_var (s := Scope.one Subtype.val)
      (p := id) f.ext (Scope.only _))
    apply Named.use h (P := fun _ z => Q z)
    exact d.pure.reindex (Scope.from_one (Scope.extend_last _ _))

theorem read_digit {Q : Digits M w → Prop} (d : Express M c (Scope.one Subtype.val) Q)
    (g : Closed f.ops P Q) {x} (p : Has f.arithmetic P x) : Q x :=
  read f.tools P ((read_def f P d).on_digits f.kp (reads_step f.tools P g)) p

end SetLogic.Cert

/-! Decode numeric terms as model elements over any number domain. A pure formula
expresses the existence of an internal proof without requiring external
well-foundedness of the model. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open Horn
variable (f : Frame M w) (P : Horn.Program) {s : Scope D X}

include f

theorem expanded (v : Fin n → Digits M w) (t : Pat n) :
    f.expand ((ofPat t).eval f.ops v) =
      (modelStock f.kp).value (fun i => f.expand (v i)) t := by
  induction t with
  | nil => exact f.expand_zero.trans (f.eq (empty_same f.emp (modelStock f.kp).void))
  | var i => rfl
  | join a b ha hb =>
    rw [ofPat,Tm.eval,f.expand_join,ha,hb]
    rfl

theorem match_value {A x : D} {v : Fin n → D} {t : Pat n}
    (h : fits M.mem A v x t) : x = (modelStock f.kp).value v t := by
  induction t generalizing x with
  | nil => exact f.eq (empty_same h (modelStock f.kp).void)
  | var i => exact f.eq h
  | join a b ha hb =>
    obtain ⟨y,_,z,_,o,g,p⟩ := h
    rw [ha g,hb p] at o
    exact f.pair_iff.mp o

def Accepted (f : Frame M w) (P : Horn.Program) (x : Digits M w) :=
  Proved M.mem P (f.expand x)

theorem accepted_closed : Test.Closed f.ops (ofHorn P) (Accepted f P) := by
  rw [closed_ofHorn]
  intro c hc v p
  unfold Accepted at *
  rw [expanded]
  apply internal_rule f.kp (modelStock f.kp) c hc _ (fun i => f.expand_located (v i))
  intro t ht
  rw [← expanded]
  exact p t ht

omit f in
theorem proved_def {x : X → D} (h : s.available x) :
    Express M .unbounded s (fun u => Proved M.mem P (x u)) := by
  refine ⟨1,fun _ => x,fun _ => h,Runtime.provedForm P,Runtime.proved_pure P,fun u => ?_⟩
  have e : (fun _ : Fin 1 => x u) = cons (x u) Fin.elim0 := by
    funext i
    have : i = 0 := by omega
    subst i
    rfl
  rw [e,Runtime.sat_proved]

theorem accepted_def : Express M .unbounded (Scope.one Subtype.val) (Accepted f P) := by
  haveI := f.kp.nonempty
  have g : Express M .unbounded (Scope.one Subtype.val)
      (fun i => ∃ x, f.expand i = x ∧ Proved M.mem P x) := by
    apply Express.ex
    apply Express.and
    · exact f.expand_def (Scope.extend_prev _ (Scope.only _)) (Scope.extend_last _ _)
    · exact proved_def P (Scope.extend_last _ _)
  exact g.transport fun i => by simp [Accepted]

theorem of_numeric {i} (p : Has f.arithmetic (ofHorn P) i) : Proved M.mem P (f.expand i) :=
  read_digit f _ (accepted_def f P) (accepted_closed f P) p

end SetLogic.Cert

/-! Convert each proof table row to a numeric tree recording the full conclusion. Use
the internal height only in set induction within the model. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open Horn
variable (f : Frame M w) (P : Horn.Program)
include f

def Coded (f : Frame M w) (P : Horn.Program) (x : D) :=
  ∃ i, f.expand i = x ∧ Has f.arithmetic (ofHorn P) i

theorem coded_def : Horn.Defines M (Coded f P) := by
  have d : Express M .bounded (Scope.one id) (Coded f P) := by
    unfold Coded
    apply Express.bex
    apply Express.and
    · exact f.expand_bounded (Scope.extend_last _ _) (Scope.extend_prev _ (Scope.only _))
    · exact has_def f _ (Named.of_var f.ext (Scope.extend_last _ _))
  obtain ⟨n,ρ,A,b,h⟩ := d.expose w
  exact ⟨n,ρ,A,b.isPure,h⟩

theorem coded_at (i : Digits M w) :
    Coded f P (f.expand i) ↔ Has f.arithmetic (ofHorn P) i :=
  ⟨fun ⟨_,h,p⟩ => f.expand_injective h ▸ p,fun p => ⟨i,rfl,p⟩⟩

theorem coded_closed {A : D} (d : Rel.data M.mem A) :
    Respects M.mem A P (Coded f P) := by
  have h := (closed_ofHorn (a := f.ops) (P := P)
    (Q := Has f.arithmetic (ofHorn P))).mp (has_closed f.tools (ofHorn P))
  intro c hc v hv x _ o children
  let p := fun i => show Located M.mem (v i) from ⟨A,d,hv i⟩
  let u := fun i => f.number (v i) (p i)
  have uv : (fun i => f.expand (u i)) = v := funext fun i => f.expand_number _ _
  have eq {t : Pat c.arity} {b} (g : fits M.mem A v b t) :
      b = f.expand ((ofPat t).eval f.ops u) := by
    rw [expanded,uv]
    exact match_value f g
  rw [eq o,coded_at]
  apply h c hc u
  intro t ht
  obtain ⟨y,_,g,e⟩ := children t ht
  rwa [eq g,coded_at] at e

theorem of_table {x : D} (g : Proved M.mem P x) : Coded f P x := by
  obtain ⟨A,R,h,t,r,hr,o⟩ := g
  exact rows ((kp_rules _).mpr f.kp) (coded_def f P) (coded_closed f P t.1)
    t h r hr x o

theorem iff_proved (i : Digits M w) :
    Has f.arithmetic (ofHorn P) i ↔ Proved M.mem P (f.expand i) :=
  ⟨of_numeric f P,fun h => (coded_at f P i).mp (of_table f P h)⟩

end SetLogic.Cert

/-! For the converse on standard numbers, enumerate the coordinates on each diagonal
of the pairing function. Every positive number decodes as a pair, and every successful
standard certificate gives a proof in the original program. -/
namespace SetLogic.Test
variable {n : Nat}

def coords : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 =>
    match coords k with
    | (0,j) => (j+1,0)
    | (i+1,j) => (i,j+1)

theorem join_coords (k : Nat) : joinNat (coords k).1 (coords k).2 = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [coords]
    cases h : coords k with
    | mk i j =>
      rw [h] at ih
      cases i with
      | zero =>
        simp only [joinNat,Nat.add_zero,Nat.zero_add] at ih ⊢
        rw [triangle]
        omega
      | succ i =>
        simp only [joinNat] at ih ⊢
        rw [show i + (j+1) = i+1+j by omega]
        omega

theorem coords_left (k : Nat) : (coords k).1 < k+1 := by
  rw [← join_coords k]
  exact join_left _ _

theorem coords_right (k : Nat) : (coords k).2 < k+1 := by
  rw [← join_coords k]
  exact join_right _ _

def decode : Nat → Horn.Word
  | 0 => .nil
  | k+1 => .join (decode (coords k).1) (decode (coords k).2)
termination_by k => k
decreasing_by
  · exact coords_left _
  · exact coords_right _

@[simp] theorem decode_join (i j : Nat) :
    decode (joinNat i j) = .join (decode i) (decode j) := by
  let k := triangle (i+j) + j
  change decode (k+1) = _
  have h : joinNat (coords k).1 (coords k).2 = joinNat i j := join_coords k
  obtain ⟨u,v⟩ := join_inj h
  rw [decode,u,v]

@[simp] theorem decode_encode (u : Horn.Word) : decode (encode u) = u := by
  induction u with
  | var i => exact Fin.elim0 i
  | nil => rw [encode,decode]
  | join _ _ f g => rw [encode,decode_join,f,g]

@[simp] theorem encode_decode (u : Nat) : encode (decode u) = u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    cases u with
    | zero => rw [decode,encode]
    | succ k => rw [decode,encode,ih _ (coords_left k),ih _ (coords_right k),join_coords]

theorem decode_eval (v : Fin n → Nat) (t : Horn.Pat n) :
    decode ((ofPat t).eval usual v) = Horn.eval (fun i => decode (v i)) t := by
  induction t with
  | var => rfl
  | nil => exact decode.eq_1
  | join x y dx dy =>
    change decode (joinNat _ _) = _
    rw [decode_join,dx,dy]
    rfl

theorem decoded {P : Horn.Program} {u : Nat} (h : Produces (ofHorn P) u) :
    Horn.Generated P (decode u) := by
  have c : Closed usual (ofHorn P) (fun i => Horn.Generated P (decode i)) := by
    rw [closed_ofHorn]
    intro d m v f
    rw [decode_eval]
    exact .byRule d m _ fun t e => (decode_eval v t) ▸ f t e
  induction h with
  | step d m v _ ih => exact c d m v ih

theorem ofHorn_iff {P : Horn.Program} {w : Horn.Word} :
    Produces (ofHorn P) (encode w) ↔ Horn.Generated P w :=
  ⟨fun h => decode_encode w ▸ decoded h,encoded⟩

theorem ofHorn_hit {P : Horn.Program} {w : Horn.Word} :
    (∃ b, (hit (ofHorn P)).eval usual (PR.args b (encode w))) ↔ Horn.Generated P w :=
  hit_iff.trans ofHorn_iff

end SetLogic.Test

/-! A uniform binary primitive recursive proof predicate. The first input encodes the
whole certified tree and the second gives the claimed conclusion code. The same
program checks every derivation. -/
namespace SetLogic.Cert
open Seven.Graph Formula
variable {D X Y Z : Type} {M : Model D} {m n : Nat} {c : Formula.Class}
open PR PR.Algebra Test
variable {N : Type} {a : Algebra N} {lt : N → N → Prop} {w : D}

open Horn Raw Rules
variable (P : Horn.Program)

def checker : PR 2 :=
  switch (unary (valid (ofHorn P)) (.var 0))
    (equalTo (unary History.left (.var 0)) (.var 1)) Algebra.one

theorem checker_iff (u : Tools a lt) (d p : N) :
    a.rel (checker P) d p ↔ Pass a (ofHorn P) d ∧ a.app History.left d = p := by
  simp only [Algebra.rel,checker,u.switch_correct,u.one_ne,and_false,or_false,
    u.equal_correct,a.run_unary,a.var,Pass]
  rfl

theorem tree_exists (u : Tools a lt) (p : N) :
    (∃ d, a.rel (checker P) d p) ↔ Has a (ofHorn P) p := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨g,rfl⟩ := (checker_iff P u d p).mp h
    obtain ⟨i,v,t,rfl,_⟩ := (view u _ _).mp g
    change ∃ b, Pass _ _ (a.pair (a.app History.left (a.pair _ _)) b)
    rw [History.left_pair u]
    exact ⟨_,g⟩
  · rintro ⟨b,g⟩
    exact ⟨_,(checker_iff P u _ p).mpr ⟨g,History.left_pair u _ _⟩⟩

theorem nonstandard (f : Frame M w) (p : Digits M w) :
    (∃ d, f.arithmetic.rel (checker P) d p) ↔ Proved M.mem P (f.expand p) :=
  (tree_exists P f.tools _).trans (iff_proved f P _)

theorem external (x : Word) :
    (∃ d, PR.holds (checker P) d (encode x)) ↔ Generated P x :=
  (tree_exists P actual _).trans ((usual_iff _ _).trans ofHorn_iff)

end SetLogic.Cert

module

public import IIR.Verification.InternalModel

@[expose] public section

set_option autoImplicit false

/-! Append an external rule instance to the internal table. The new height contains
every actual premise height directly, without any external well-foundedness assumption
on those heights. -/
namespace SetLogic.Horn
open Seven.Graph
variable {D : Type} {m : D → D → Prop} {M : Model D}
  {A R : D} {P : Program} {c : Clause} {v : Fin c.arity → Word}

def clauseTerms (c : Clause) (v : Fin c.arity → Word) : List Ticket :=
  ⟨c,v,0⟩ :: c.args.map fun p => ⟨⟨c.arity,p,[]⟩,v,0⟩

theorem in_terms {p : Pat c.arity} (hp : p ∈ c.args) :
    eval v p ∈ gather (clauseTerms c v) :=
  has_out (e := ⟨⟨c.arity,p,[]⟩,v,0⟩)
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem in_conclusion (c : Clause) (v : Fin c.arity → Word) :
    eval v c.out ∈ gather (clauseTerms c v) :=
  has_out (e := ⟨c,v,0⟩) List.mem_cons_self

theorem Stock.take_step (S : Stock m) (hc : c ∈ P)
    (a : sub m (S.shelf (clauseTerms c v)) A)
    {h : D} (args : ∀ p ∈ c.args, ∃ k, m k h ∧ Rel.row m R (S.term (eval v p)) k) :
    Rel.progress m A R P (S.term (eval v c.out)) h := by
  refine ⟨c,hc,S.term ∘ v,
    fun i => a _ (S.included (has_val (e := ⟨c,v,0⟩) List.mem_cons_self i)),
    fit_up a (S.shelf_fit v c.out (in_conclusion c v)),?_⟩
  intro p hp
  obtain ⟨k,hk,o⟩ := args p hp
  exact ⟨_,a _ (S.included (in_terms hp)),k,hk,
    fit_up a (S.shelf_fit v p (in_terms hp)),o⟩

theorem Stock.last_step (S : Stock m) (K : ∀ x b, ∃ z, ∀ w, m w z ↔ m w b ∨ same m w x)
    (hc : c ∈ P) (a : sub m (S.shelf (clauseTerms c v)) A)
    (old : Rel.verify m A R P)
    (args : ∀ p ∈ c.args, ∃ k, Rel.row m R (S.term (eval v p)) k) :
    ∃ Z, Rel.certificate m A Z P (eval v c.out) := by
  obtain ⟨ks,hks⟩ := S.heights (c.args.map (eval v)) (R := R) (by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact args p hp)
  let x := S.term (eval v c.out)
  let h := S.finite ks
  let r := S.mkPair x h
  obtain ⟨Z,hz⟩ := K r R
  have u : sub m R Z := fun w hw => (hz w).mpr (.inl hw)
  have o : ordered m r x h := S.paired _ _
  have hx : m x A := a _ (S.included (in_conclusion c v))
  refine ⟨Z,⟨old.1,?_⟩,?_⟩
  · intro w hw
    rcases (hz w).mp hw with e | e
    · exact (old.2 _ e).up (fun _ h => h) u
    · have o' := ordered_congr S.ext o e.symm (.refl ..) (.refl ..)
      obtain ⟨_,_,b,hb,_,pb,_⟩ := show ordered m w x h from o'
      refine ⟨b,hb,h,pb.2.1,x,hx,o',S.take_step hc a ?_⟩
      intro p hp
      obtain ⟨k,hk,ok⟩ := hks _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      exact ⟨k,S.member hk,ok.up u⟩
  · obtain ⟨_,_,b,hb,_,pb,_⟩ := show ordered m r x h from o
    refine ⟨r,(hz r).mpr (.inr (.refl ..)),b,hb,h,pb.2.1,x,hx,o,fit_up a ?_⟩
    have g := S.shelf_fit Fin.elim0 (eval v c.out)
      (ts := clauseTerms c v) (by rw [eval_closed]; exact in_conclusion c v)
    rw [eval_closed,show S.term ∘ (Fin.elim0 : Fin 0 → Word) = Fin.elim0 from
      funext fun i => Fin.elim0 i] at g
    exact g

theorem success_closed (K : KPRules M) (P : Program) :
    Closed (fun t => TrueIn M (Form.success P t)) P := by
  intro c hc v f
  let S := modelStock K
  obtain ⟨A,R,g,args⟩ := gather_proofs (P := P) K S (c.args.map (eval v)) (by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact f p hp)
  obtain ⟨X,a⟩ := unite K A (S.shelf (clauseTerms c v))
  have ok : Rel.verify M.mem X R P :=
    ⟨g.1.unite a (S.shelf_data _),fun _ h => (g.2 _ h).up a.left (fun _ h => h)⟩
  obtain ⟨Z,cert⟩ := S.last_step (insert_rule K) hc a.right ok fun p hp =>
    args _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact (true_success M P _).mpr ⟨X,Z,cert⟩

end SetLogic.Horn

/-! Unfold the atomic rules individually, making explicit that the premises and
conclusion use the same arguments. -/
namespace SetLogic.Horn.Rules
open Raw Pat
variable {Q : Word → Prop}

theorem accepts_zeroNat : Ready Q zeroNat ↔
    Q (num z) := by
  unfold Ready zeroNat mk0
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h  => h Fin.elim0,
         fun h σ => h ⟩

theorem accepts_succNat : Ready Q succNat ↔
    ∀ n, Q (num n) → Q (num (s n)) := by
  unfold Ready succNat mk1
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n => h (cons n Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_zeroVar : Ready Q zeroVar ↔
    ∀ n, Q (num n) → Q (variableAt (s n) z) := by
  unfold Ready zeroVar mk1
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n => h (cons n Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_succVar : Ready Q succVar ↔
    ∀ n i, Q (variableAt n i) → Q (variableAt (s n) (s i)) := by
  unfold Ready succVar mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n i => h (cons n (cons i Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

structure NumbersSem (Q : Word → Prop) : Prop where
  zeroNat : Q (num z)
  succNat : ∀ n, Q (num n) → Q (num (s n))
  zeroVar : ∀ n, Q (num n) → Q (variableAt (s n) z)
  succVar : ∀ n i, Q (variableAt n i) → Q (variableAt (s n) (s i))

theorem numbers_iff : Closed Q numbers ↔ NumbersSem Q := by
  simp only [numbers, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_zeroNat, accepts_succNat, accepts_zeroVar, accepts_succVar]
  exact ⟨fun ⟨u0,u1,u2,u3⟩ => ⟨u0,u1,u2,u3⟩, fun ⟨u0,u1,u2,u3⟩ => ⟨u0,u1,u2,u3⟩⟩

end SetLogic.Horn.Rules

/-! Unfold the atomic rules individually, making explicit that the premises and
conclusion use the same arguments. -/
namespace SetLogic.Horn.Rules
open Raw Pat
variable {Q : Word → Prop}

theorem accepts_formulaMem : Ready Q formulaMem ↔
    ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (formula n (mem i j)) := by
  unfold Ready formulaMem mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n i j => h (cons n (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_formulaNmem : Ready Q formulaNmem ↔
    ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (formula n (nmem i j)) := by
  unfold Ready formulaNmem mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n i j => h (cons n (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_formulaAd : Ready Q formulaAd ↔
    ∀ n i, Q (variableAt n i) → Q (formula n (ad i)) := by
  unfold Ready formulaAd mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n i => h (cons n (cons i Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_formulaNad : Ready Q formulaNad ↔
    ∀ n i, Q (variableAt n i) → Q (formula n (nad i)) := by
  unfold Ready formulaNad mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n i => h (cons n (cons i Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_formulaBoth : Ready Q formulaBoth ↔
    ∀ n a b, Q (formula n a) → Q (formula n b) → Q (formula n (both a b)) := by
  unfold Ready formulaBoth mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b => h (cons n (cons a (cons b Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_formulaEither : Ready Q formulaEither ↔
    ∀ n a b, Q (formula n a) → Q (formula n b) → Q (formula n (either a b)) := by
  unfold Ready formulaEither mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b => h (cons n (cons a (cons b Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_formulaEvery : Ready Q formulaEvery ↔
    ∀ n a, Q (formula (s n) a) → Q (formula n (every a)) := by
  unfold Ready formulaEvery mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n a => h (cons n (cons a Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_formulaExists₁ : Ready Q formulaExists₁ ↔
    ∀ n a, Q (formula (s n) a) → Q (formula n (exists₁ a)) := by
  unfold Ready formulaExists₁ mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n a => h (cons n (cons a Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

structure FormulaRulesSem (Q : Word → Prop) : Prop where
  formulaMem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (formula n (mem i j))
  formulaNmem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (formula n (nmem i j))
  formulaAd : ∀ n i, Q (variableAt n i) → Q (formula n (ad i))
  formulaNad : ∀ n i, Q (variableAt n i) → Q (formula n (nad i))
  formulaBoth : ∀ n a b, Q (formula n a) → Q (formula n b) → Q (formula n (both a b))
  formulaEither : ∀ n a b, Q (formula n a) → Q (formula n b) → Q (formula n (either a b))
  formulaEvery : ∀ n a, Q (formula (s n) a) → Q (formula n (every a))
  formulaExists₁ : ∀ n a, Q (formula (s n) a) → Q (formula n (exists₁ a))

theorem formulaRules_iff : Closed Q formulaRules ↔ FormulaRulesSem Q := by
  simp only [formulaRules, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_formulaMem, accepts_formulaNmem, accepts_formulaAd, accepts_formulaNad, accepts_formulaBoth, accepts_formulaEither, accepts_formulaEvery, accepts_formulaExists₁]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩, fun ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩⟩

theorem accepts_pureFormMem : Ready Q pureFormMem ↔
    ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (pureForm n (mem i j)) := by
  unfold Ready pureFormMem mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n i j => h (cons n (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_pureFormNmem : Ready Q pureFormNmem ↔
    ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (pureForm n (nmem i j)) := by
  unfold Ready pureFormNmem mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n i j => h (cons n (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_pureFormBoth : Ready Q pureFormBoth ↔
    ∀ n a b, Q (pureForm n a) → Q (pureForm n b) → Q (pureForm n (both a b)) := by
  unfold Ready pureFormBoth mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b => h (cons n (cons a (cons b Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_pureFormEither : Ready Q pureFormEither ↔
    ∀ n a b, Q (pureForm n a) → Q (pureForm n b) → Q (pureForm n (either a b)) := by
  unfold Ready pureFormEither mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b => h (cons n (cons a (cons b Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_pureFormEvery : Ready Q pureFormEvery ↔
    ∀ n a, Q (pureForm (s n) a) → Q (pureForm n (every a)) := by
  unfold Ready pureFormEvery mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n a => h (cons n (cons a Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_pureFormExists₁ : Ready Q pureFormExists₁ ↔
    ∀ n a, Q (pureForm (s n) a) → Q (pureForm n (exists₁ a)) := by
  unfold Ready pureFormExists₁ mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n a => h (cons n (cons a Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

structure PureRulesSem (Q : Word → Prop) : Prop where
  pureFormMem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (pureForm n (mem i j))
  pureFormNmem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (pureForm n (nmem i j))
  pureFormBoth : ∀ n a b, Q (pureForm n a) → Q (pureForm n b) → Q (pureForm n (both a b))
  pureFormEither : ∀ n a b, Q (pureForm n a) → Q (pureForm n b) → Q (pureForm n (either a b))
  pureFormEvery : ∀ n a, Q (pureForm (s n) a) → Q (pureForm n (every a))
  pureFormExists₁ : ∀ n a, Q (pureForm (s n) a) → Q (pureForm n (exists₁ a))

theorem pureRules_iff : Closed Q pureRules ↔ PureRulesSem Q := by
  simp only [pureRules, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_pureFormMem, accepts_pureFormNmem, accepts_pureFormBoth, accepts_pureFormEither, accepts_pureFormEvery, accepts_pureFormExists₁]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5⟩ => ⟨u0,u1,u2,u3,u4,u5⟩, fun ⟨u0,u1,u2,u3,u4,u5⟩ => ⟨u0,u1,u2,u3,u4,u5⟩⟩

theorem accepts_boundedMem : Ready Q boundedMem ↔
    ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (bounded n (mem i j) (mem i j) (nmem i j)) := by
  unfold Ready boundedMem mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n i j => h (cons n (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_boundedNmem : Ready Q boundedNmem ↔
    ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (bounded n (nmem i j) (nmem i j) (mem i j)) := by
  unfold Ready boundedNmem mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n i j => h (cons n (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_boundedBoth : Ready Q boundedBoth ↔
    ∀ n a b p q u v, Q (bounded n a p q) → Q (bounded n b u v) → Q (bounded n (both a b) (both p u) (either q v)) := by
  unfold Ready boundedBoth mk7
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b p q u v => h (cons n (cons a (cons b (cons p (cons q (cons u (cons v Fin.elim0))))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6)⟩

theorem accepts_boundedEither : Ready Q boundedEither ↔
    ∀ n a b p q u v, Q (bounded n a p q) → Q (bounded n b u v) → Q (bounded n (either a b) (either p u) (both q v)) := by
  unfold Ready boundedEither mk7
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b p q u v => h (cons n (cons a (cons b (cons p (cons q (cons u (cons v Fin.elim0))))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6)⟩

theorem accepts_boundedBall : Ready Q boundedBall ↔
    ∀ n x a p q, Q (variableAt n x) → Q (bounded (s n) a p q) → Q (bounded n (Raw.ball x a) (bany x p) (bone x q)) := by
  unfold Ready boundedBall mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n x a p q => h (cons n (cons x (cons a (cons p (cons q Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_boundedBex : Ready Q boundedBex ↔
    ∀ n x a p q, Q (variableAt n x) → Q (bounded (s n) a p q) → Q (bounded n (Raw.bex x a) (bone x p) (bany x q)) := by
  unfold Ready boundedBex mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n x a p q => h (cons n (cons x (cons a (cons p (cons q Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

structure BoundedRulesSem (Q : Word → Prop) : Prop where
  boundedMem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (bounded n (mem i j) (mem i j) (nmem i j))
  boundedNmem : ∀ n i j, Q (variableAt n i) → Q (variableAt n j) → Q (bounded n (nmem i j) (nmem i j) (mem i j))
  boundedBoth : ∀ n a b p q u v, Q (bounded n a p q) → Q (bounded n b u v) → Q (bounded n (both a b) (both p u) (either q v))
  boundedEither : ∀ n a b p q u v, Q (bounded n a p q) → Q (bounded n b u v) → Q (bounded n (either a b) (either p u) (both q v))
  boundedBall : ∀ n x a p q, Q (variableAt n x) → Q (bounded (s n) a p q) → Q (bounded n (Raw.ball x a) (bany x p) (bone x q))
  boundedBex : ∀ n x a p q, Q (variableAt n x) → Q (bounded (s n) a p q) → Q (bounded n (Raw.bex x a) (bone x p) (bany x q))

theorem boundedRules_iff : Closed Q boundedRules ↔ BoundedRulesSem Q := by
  simp only [boundedRules, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_boundedMem, accepts_boundedNmem, accepts_boundedBoth, accepts_boundedEither, accepts_boundedBall, accepts_boundedBex]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5⟩ => ⟨u0,u1,u2,u3,u4,u5⟩, fun ⟨u0,u1,u2,u3,u4,u5⟩ => ⟨u0,u1,u2,u3,u4,u5⟩⟩

end SetLogic.Horn.Rules

/-! Unfold the atomic rules individually, making explicit that the premises and
conclusion use the same arguments. -/
namespace SetLogic.Horn.Rules
open Raw Pat
variable {Q : Word → Prop}

theorem accepts_dualMem : Ready Q dualMem ↔
    ∀ i j, Q (dual (mem i j) (nmem i j)) := by
  unfold Ready dualMem mk2
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i j => h (cons i (cons j Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_dualNmem : Ready Q dualNmem ↔
    ∀ i j, Q (dual (nmem i j) (mem i j)) := by
  unfold Ready dualNmem mk2
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i j => h (cons i (cons j Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_dualAd : Ready Q dualAd ↔
    ∀ i, Q (dual (ad i) (nad i)) := by
  unfold Ready dualAd mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i => h (cons i Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_dualNad : Ready Q dualNad ↔
    ∀ i, Q (dual (nad i) (ad i)) := by
  unfold Ready dualNad mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i => h (cons i Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_dualBoth : Ready Q dualBoth ↔
    ∀ a b u v, Q (dual a u) → Q (dual b v) → Q (dual (both a b) (either u v)) := by
  unfold Ready dualBoth mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h a b u v => h (cons a (cons b (cons u (cons v Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_dualEither : Ready Q dualEither ↔
    ∀ a b u v, Q (dual a u) → Q (dual b v) → Q (dual (either a b) (both u v)) := by
  unfold Ready dualEither mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h a b u v => h (cons a (cons b (cons u (cons v Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_dualEvery : Ready Q dualEvery ↔
    ∀ a u, Q (dual a u) → Q (dual (every a) (exists₁ u)) := by
  unfold Ready dualEvery mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h a u => h (cons a (cons u Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_dualExists : Ready Q dualExists ↔
    ∀ a u, Q (dual a u) → Q (dual (exists₁ a) (every u)) := by
  unfold Ready dualExists mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h a u => h (cons a (cons u Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

structure DualRulesSem (Q : Word → Prop) : Prop where
  dualMem : ∀ i j, Q (dual (mem i j) (nmem i j))
  dualNmem : ∀ i j, Q (dual (nmem i j) (mem i j))
  dualAd : ∀ i, Q (dual (ad i) (nad i))
  dualNad : ∀ i, Q (dual (nad i) (ad i))
  dualBoth : ∀ a b u v, Q (dual a u) → Q (dual b v) → Q (dual (both a b) (either u v))
  dualEither : ∀ a b u v, Q (dual a u) → Q (dual b v) → Q (dual (either a b) (both u v))
  dualEvery : ∀ a u, Q (dual a u) → Q (dual (every a) (exists₁ u))
  dualExists : ∀ a u, Q (dual a u) → Q (dual (exists₁ a) (every u))

theorem dualRules_iff : Closed Q dualRules ↔ DualRulesSem Q := by
  simp only [dualRules, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_dualMem, accepts_dualNmem, accepts_dualAd, accepts_dualNad, accepts_dualBoth, accepts_dualEither, accepts_dualEvery, accepts_dualExists]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩, fun ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩⟩

theorem accepts_moveShift : Ready Q moveShift ↔
    ∀ i, Q (move shift i (s i)) := by
  unfold Ready moveShift mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i => h (cons i Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_moveShift₂ : Ready Q moveShift₂ ↔
    ∀ i, Q (move Raw.shift₂ i (s (s i))) := by
  unfold Ready moveShift₂ mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i => h (cons i Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_moveHead : Ready Q moveHead ↔
    ∀ i, Q (move (assign i) z i) := by
  unfold Ready moveHead mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i => h (cons i Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_moveTail : Ready Q moveTail ↔
    ∀ i j, Q (move (assign i) (s j) j) := by
  unfold Ready moveTail mk2
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h i j => h (cons i (cons j Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_moveBound : Ready Q moveBound ↔
    ∀ r, Q (move (under r) z z) := by
  unfold Ready moveBound mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h r => h (cons r Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_moveStep : Ready Q moveStep ↔
    ∀ r i j, Q (move r i j) → Q (move (under r) (s i) (s j)) := by
  unfold Ready moveStep mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h r i j => h (cons r (cons i (cons j Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

structure MoveRulesSem (Q : Word → Prop) : Prop where
  moveShift : ∀ i, Q (move shift i (s i))
  moveShift₂ : ∀ i, Q (move Raw.shift₂ i (s (s i)))
  moveHead : ∀ i, Q (move (assign i) z i)
  moveTail : ∀ i j, Q (move (assign i) (s j) j)
  moveBound : ∀ r, Q (move (under r) z z)
  moveStep : ∀ r i j, Q (move r i j) → Q (move (under r) (s i) (s j))

theorem moveRules_iff : Closed Q moveRules ↔ MoveRulesSem Q := by
  simp only [moveRules, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_moveShift, accepts_moveShift₂, accepts_moveHead, accepts_moveTail, accepts_moveBound, accepts_moveStep]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5⟩ => ⟨u0,u1,u2,u3,u4,u5⟩, fun ⟨u0,u1,u2,u3,u4,u5⟩ => ⟨u0,u1,u2,u3,u4,u5⟩⟩

theorem accepts_renameMem : Ready Q renameMem ↔
    ∀ r i j u v, Q (move r i u) → Q (move r j v) → Q (rename r (mem i j) (mem u v)) := by
  unfold Ready renameMem mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h r i j u v => h (cons r (cons i (cons j (cons u (cons v Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_renameNmem : Ready Q renameNmem ↔
    ∀ r i j u v, Q (move r i u) → Q (move r j v) → Q (rename r (nmem i j) (nmem u v)) := by
  unfold Ready renameNmem mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h r i j u v => h (cons r (cons i (cons j (cons u (cons v Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_renameAd : Ready Q renameAd ↔
    ∀ r i u, Q (move r i u) → Q (rename r (ad i) (ad u)) := by
  unfold Ready renameAd mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h r i u => h (cons r (cons i (cons u Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_renameNad : Ready Q renameNad ↔
    ∀ r i u, Q (move r i u) → Q (rename r (nad i) (nad u)) := by
  unfold Ready renameNad mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h r i u => h (cons r (cons i (cons u Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_renameBoth : Ready Q renameBoth ↔
    ∀ r a b u v, Q (rename r a u) → Q (rename r b v) → Q (rename r (both a b) (both u v)) := by
  unfold Ready renameBoth mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h r a b u v => h (cons r (cons a (cons b (cons u (cons v Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_renameEither : Ready Q renameEither ↔
    ∀ r a b u v, Q (rename r a u) → Q (rename r b v) → Q (rename r (either a b) (either u v)) := by
  unfold Ready renameEither mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h r a b u v => h (cons r (cons a (cons b (cons u (cons v Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_renameEvery : Ready Q renameEvery ↔
    ∀ r a u, Q (rename (under r) a u) → Q (rename r (every a) (every u)) := by
  unfold Ready renameEvery mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h r a u => h (cons r (cons a (cons u Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_renameExists₁ : Ready Q renameExists₁ ↔
    ∀ r a u, Q (rename (under r) a u) → Q (rename r (exists₁ a) (exists₁ u)) := by
  unfold Ready renameExists₁ mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h r a u => h (cons r (cons a (cons u Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

structure RenameRulesSem (Q : Word → Prop) : Prop where
  renameMem : ∀ r i j u v, Q (move r i u) → Q (move r j v) → Q (rename r (mem i j) (mem u v))
  renameNmem : ∀ r i j u v, Q (move r i u) → Q (move r j v) → Q (rename r (nmem i j) (nmem u v))
  renameAd : ∀ r i u, Q (move r i u) → Q (rename r (ad i) (ad u))
  renameNad : ∀ r i u, Q (move r i u) → Q (rename r (nad i) (nad u))
  renameBoth : ∀ r a b u v, Q (rename r a u) → Q (rename r b v) → Q (rename r (both a b) (both u v))
  renameEither : ∀ r a b u v, Q (rename r a u) → Q (rename r b v) → Q (rename r (either a b) (either u v))
  renameEvery : ∀ r a u, Q (rename (under r) a u) → Q (rename r (every a) (every u))
  renameExists₁ : ∀ r a u, Q (rename (under r) a u) → Q (rename r (exists₁ a) (exists₁ u))

theorem renameRules_iff : Closed Q renameRules ↔ RenameRulesSem Q := by
  simp only [renameRules, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_renameMem, accepts_renameNmem, accepts_renameAd, accepts_renameNad, accepts_renameBoth, accepts_renameEither, accepts_renameEvery, accepts_renameExists₁]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩, fun ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩⟩

end SetLogic.Horn.Rules

/-! Unfold the atomic rules individually, making explicit that the premises and
conclusion use the same arguments. -/
namespace SetLogic.Horn.Rules
open Raw Pat
variable {Q : Word → Prop}

theorem accepts_closeZero : Ready Q closeZero ↔
    ∀ a, Q (closure z a a) := by
  unfold Ready closeZero mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h a => h (cons a Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_closeSucc : Ready Q closeSucc ↔
    ∀ n a b, Q (closure n (every a) b) → Q (closure (s n) a b) := by
  unfold Ready closeSucc mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n a b => h (cons n (cons a (cons b Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_liftEmpty : Ready Q liftEmpty ↔
    Q (lifted z z) := by
  unfold Ready liftEmpty mk0
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h  => h Fin.elim0,
         fun h σ => h ⟩

theorem accepts_liftCons : Ready Q liftCons ↔
    ∀ a u g d, Q (rename shift a u) → Q (lifted g d) → Q (lifted (join a g) (join u d)) := by
  unfold Ready liftCons mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h a u g d => h (cons a (cons u (cons g (cons d Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_first : Ready Q first ↔
    ∀ a g, Q (present a (join a g)) := by
  unfold Ready first mk2
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h a g => h (cons a (cons g Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_later : Ready Q later ↔
    ∀ a b g, Q (present a g) → Q (present a (join b g)) := by
  unfold Ready later mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h a b g => h (cons a (cons b (cons g Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_noItems : Ready Q noItems ↔
    ∀ d, Q (subset z d) := by
  unfold Ready noItems mk1
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h d => h (cons d Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_moreItems : Ready Q moreItems ↔
    ∀ a g d, Q (present a d) → Q (subset g d) → Q (subset (join a g) d) := by
  unfold Ready moreItems mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h a g d => h (cons a (cons g (cons d Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_manyEmpty : Ready Q manyEmpty ↔
    ∀ n, Q (num n) → Q (many n z) := by
  unfold Ready manyEmpty mk1
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h n => h (cons n Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_manyCons : Ready Q manyCons ↔
    ∀ n a g, Q (formula n a) → Q (many n g) → Q (many n (join a g)) := by
  unfold Ready manyCons mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a g => h (cons n (cons a (cons g Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

structure ListsSem (Q : Word → Prop) : Prop where
  closeZero : ∀ a, Q (closure z a a)
  closeSucc : ∀ n a b, Q (closure n (every a) b) → Q (closure (s n) a b)
  liftEmpty : Q (lifted z z)
  liftCons : ∀ a u g d, Q (rename shift a u) → Q (lifted g d) → Q (lifted (join a g) (join u d))
  first : ∀ a g, Q (present a (join a g))
  later : ∀ a b g, Q (present a g) → Q (present a (join b g))
  noItems : ∀ d, Q (subset z d)
  moreItems : ∀ a g d, Q (present a d) → Q (subset g d) → Q (subset (join a g) d)
  manyEmpty : ∀ n, Q (num n) → Q (many n z)
  manyCons : ∀ n a g, Q (formula n a) → Q (many n g) → Q (many n (join a g))

theorem lists_iff : Closed Q lists ↔ ListsSem Q := by
  simp only [lists, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_closeZero, accepts_closeSucc, accepts_liftEmpty, accepts_liftCons, accepts_first, accepts_later, accepts_noItems, accepts_moreItems, accepts_manyEmpty, accepts_manyCons]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩, fun ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9⟩⟩

theorem accepts_extAx : Ready Q extAx ↔
    Q (base (form SetLogic.ext)) := by
  unfold Ready extAx mk0
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h  => h Fin.elim0,
         fun h σ => h ⟩

theorem accepts_pairAx : Ready Q pairAx ↔
    Q (base (form SetLogic.pair)) := by
  unfold Ready pairAx mk0
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h  => h Fin.elim0,
         fun h σ => h ⟩

theorem accepts_unionAx : Ready Q unionAx ↔
    Q (base (form SetLogic.unionAx)) := by
  unfold Ready unionAx mk0
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h  => h Fin.elim0,
         fun h σ => h ⟩

theorem accepts_infAx : Ready Q infAx ↔
    Q (base (form SetLogic.infAx)) := by
  unfold Ready infAx mk0
  dsimp only
  simp only [ready_nil, true_implies]
  exact ⟨fun h  => h Fin.elim0,
         fun h σ => h ⟩

theorem accepts_foundation : Ready Q foundation ↔
    ∀ n a w na out, Q (pureForm (s n) a) → Q (rename (under shift) a w) → Q (dual a na) → Q (closure n (indOut w na a) out) → Q (base out) := by
  unfold Ready foundation mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a w na out => h (cons n (cons a (cons w (cons na (cons out Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_separation : Ready Q separation ↔
    ∀ n a p q w nw out, Q (bounded (s n) a p q) → Q (rename (under Raw.shift₂) a w) → Q (dual w nw) → Q (closure n (sepOut w nw) out) → Q (base out) := by
  unfold Ready separation mk7
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a p q w nw out => h (cons n (cons a (cons p (cons q (cons w (cons nw (cons out Fin.elim0))))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6)⟩

theorem accepts_collection : Ready Q collection ↔
    ∀ n a p q w nw u out, Q (bounded (s (s n)) a p q) → Q (rename (under (under shift)) a w) → Q (dual w nw) → Q (rename (under (under Raw.shift₂)) a u) → Q (closure n (colOut nw u) out) → Q (base out) := by
  unfold Ready collection mk8
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a p q w nw u out => h (cons n (cons a (cons p (cons q (cons w (cons nw (cons u (cons out Fin.elim0)))))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)⟩

structure BasicSem (Q : Word → Prop) : Prop where
  extAx : Q (base (form SetLogic.ext))
  pairAx : Q (base (form SetLogic.pair))
  unionAx : Q (base (form SetLogic.unionAx))
  infAx : Q (base (form SetLogic.infAx))
  foundation : ∀ n a w na out, Q (pureForm (s n) a) → Q (rename (under shift) a w) → Q (dual a na) → Q (closure n (indOut w na a) out) → Q (base out)
  separation : ∀ n a p q w nw out, Q (bounded (s n) a p q) → Q (rename (under Raw.shift₂) a w) → Q (dual w nw) → Q (closure n (sepOut w nw) out) → Q (base out)
  collection : ∀ n a p q w nw u out, Q (bounded (s (s n)) a p q) → Q (rename (under (under shift)) a w) → Q (dual w nw) → Q (rename (under (under Raw.shift₂)) a u) → Q (closure n (colOut nw u) out) → Q (base out)

theorem basic_iff : Closed Q basic ↔ BasicSem Q := by
  simp only [basic, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_extAx, accepts_pairAx, accepts_unionAx, accepts_infAx, accepts_foundation, accepts_separation, accepts_collection]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5,u6⟩ => ⟨u0,u1,u2,u3,u4,u5,u6⟩, fun ⟨u0,u1,u2,u3,u4,u5,u6⟩ => ⟨u0,u1,u2,u3,u4,u5,u6⟩⟩

theorem accepts_init : Ready Q init ↔
    ∀ n a b, Q (many n (join a (Raw.one b))) → Q (dual a b) → Q (derive n (join a (Raw.one b))) := by
  unfold Ready init mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b => h (cons n (cons a (cons b Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_axiomRule : Ready Q axiomRule ↔
    ∀ n a, Q (many n (Raw.one a)) → Q (axiomOf a) → Q (derive n (Raw.one a)) := by
  unfold Ready axiomRule mk2
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a => h (cons n (cons a Fin.elim0)),
         fun h σ => h (σ 0) (σ 1)⟩

theorem accepts_sub : Ready Q sub ↔
    ∀ n g d, Q (many n (d)) → Q (subset g d) → Q (derive n g) → Q (derive n (d)) := by
  unfold Ready sub mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n g d => h (cons n (cons g (cons d Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

theorem accepts_cut : Ready Q cut ↔
    ∀ n a b g, Q (many n (g)) → Q (dual a b) → Q (derive n (join a g)) → Q (derive n (join b g)) → Q (derive n (g)) := by
  unfold Ready cut mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b g => h (cons n (cons a (cons b (cons g Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_bothRule : Ready Q bothRule ↔
    ∀ n a b g, Q (many n (join (both a b) g)) → Q (derive n (join a g)) → Q (derive n (join b g)) → Q (derive n (join (both a b) g)) := by
  unfold Ready bothRule mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b g => h (cons n (cons a (cons b (cons g Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_eitherRule : Ready Q eitherRule ↔
    ∀ n a b g, Q (many n (join (either a b) g)) → Q (derive n (join a (join b g))) → Q (derive n (join (either a b) g)) := by
  unfold Ready eitherRule mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a b g => h (cons n (cons a (cons b (cons g Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_allRule : Ready Q allRule ↔
    ∀ n a g d, Q (many n (join (every a) g)) → Q (lifted g d) → Q (derive (s n) (join a d)) → Q (derive n (join (every a) g)) := by
  unfold Ready allRule mk4
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a g d => h (cons n (cons a (cons g (cons d Fin.elim0)))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3)⟩

theorem accepts_existsRule : Ready Q existsRule ↔
    ∀ n a x u g, Q (many n (join (exists₁ a) g)) → Q (variableAt n x) → Q (rename (assign x) a u) → Q (derive n (join u g)) → Q (derive n (join (exists₁ a) g)) := by
  unfold Ready existsRule mk5
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n a x u g => h (cons n (cons a (cons x (cons u (cons g Fin.elim0))))),
         fun h σ => h (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)⟩

theorem accepts_fresh : Ready Q fresh ↔
    ∀ n g d, Q (many n (g)) → Q (lifted g d) → Q (derive (s n) d) → Q (derive n (g)) := by
  unfold Ready fresh mk3
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true, and_imp]
  exact ⟨fun h n g d => h (cons n (cons g (cons d Fin.elim0))),
         fun h σ => h (σ 0) (σ 1) (σ 2)⟩

structure LogicSem (Q : Word → Prop) : Prop where
  init : ∀ n a b, Q (many n (join a (Raw.one b))) → Q (dual a b) → Q (derive n (join a (Raw.one b)))
  axiomRule : ∀ n a, Q (many n (Raw.one a)) → Q (axiomOf a) → Q (derive n (Raw.one a))
  sub : ∀ n g d, Q (many n (d)) → Q (subset g d) → Q (derive n g) → Q (derive n (d))
  cut : ∀ n a b g, Q (many n (g)) → Q (dual a b) → Q (derive n (join a g)) → Q (derive n (join b g)) → Q (derive n (g))
  bothRule : ∀ n a b g, Q (many n (join (both a b) g)) → Q (derive n (join a g)) → Q (derive n (join b g)) → Q (derive n (join (both a b) g))
  eitherRule : ∀ n a b g, Q (many n (join (either a b) g)) → Q (derive n (join a (join b g))) → Q (derive n (join (either a b) g))
  allRule : ∀ n a g d, Q (many n (join (every a) g)) → Q (lifted g d) → Q (derive (s n) (join a d)) → Q (derive n (join (every a) g))
  existsRule : ∀ n a x u g, Q (many n (join (exists₁ a) g)) → Q (variableAt n x) → Q (rename (assign x) a u) → Q (derive n (join u g)) → Q (derive n (join (exists₁ a) g))
  fresh : ∀ n g d, Q (many n (g)) → Q (lifted g d) → Q (derive (s n) d) → Q (derive n (g))

theorem logic_iff : Closed Q logic ↔ LogicSem Q := by
  simp only [logic, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_init, accepts_axiomRule, accepts_sub, accepts_cut, accepts_bothRule, accepts_eitherRule, accepts_allRule, accepts_existsRule, accepts_fresh]
  exact ⟨fun ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8⟩, fun ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8⟩ => ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8⟩⟩

end SetLogic.Horn.Rules

/-! Every relation satisfying the original rules contains the generated relation. The
smaller theory admits only b.extra in addition. -/
namespace SetLogic.Horn.Rules
open Raw Pat
variable {Q : Word → Prop}

theorem accepts_fromBase : Ready Q fromBase ↔
    ∀ a, Q (base a) → Q (axiomOf a) := by
  unfold Ready fromBase mk1
  dsimp only
  simp only [List.forall_mem_cons, ready_nil, and_true]
  exact ⟨fun h a => h (cons a Fin.elim0),
         fun h σ => h (σ 0)⟩

theorem accepts_fixed (b : Basis) : Ready Q (fixed b) ↔ Q (axiomOf (form b.extra)) := by
  unfold Ready fixed mk0
  dsimp only
  simp only [ready_nil, true_implies, axiomOf, fact, eval, eval_lit, eval_form]
  exact ⟨fun h => h Fin.elim0, fun h _ => h⟩

structure Core (Q : Word → Prop) : Prop extends NumbersSem Q, FormulaRulesSem Q, PureRulesSem Q,
    BoundedRulesSem Q, DualRulesSem Q, MoveRulesSem Q, RenameRulesSem Q, ListsSem Q,
    BasicSem Q, LogicSem Q where
  fromBase : ∀ a, Q (base a) → Q (axiomOf a)

theorem core_iff : Closed Q common ↔ Core Q := by
  simp only [common, Closed.append_iff, numbers_iff, formulaRules_iff, pureRules_iff,
    boundedRules_iff, dualRules_iff, moveRules_iff, renameRules_iff, lists_iff,
    basic_iff, logic_iff, Closed.cons_iff, Closed.nil_iff, and_true, accepts_fromBase]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k⟩,
    fun ⟨a,b,c,d,e,f,g,h,i,j,k⟩ => ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩,k⟩⟩

theorem small_iff (b : Basis) : Closed Q (small b) ↔ Core Q ∧ Q (axiomOf (form b.extra)) := by
  simp only [small, Closed.append_iff, core_iff, Closed.cons_iff, Closed.nil_iff, and_true,
    accepts_fixed]

end SetLogic.Horn.Rules

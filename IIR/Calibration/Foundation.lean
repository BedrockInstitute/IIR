module

public import IIR.Calibration.FixedTables

@[expose] public section

set_option autoImplicit false

/-!
# How much of the mother theory is needed?

A relativized instance of full induction is bounded in the mother.  Only
extensionality and induction for bounded formulas are retained in the
mother theory.  The transitive member carries its own seven entries and
infinite member.  The mother has no pairing, union, infinity, separation
or collection axiom here.
-/
namespace MahloDomains.Floor
open SetLogic SetLogic.Seven IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {h : D} {n : Nat} {C : F 0}

inductive Theory : AxSet where
  | extensional : Theory ext
  | induction {n : Nat} (A : F (n+1)) : Matrix A → Theory (close (found A))

theorem included (r : Theory C) : KP C := by
  cases r with
  | extensional => exact .extAx
  | induction A m => exact .ind A m.pure

theorem valid (r : Theory C) : SetLogic.Pure C := (included r).pure

theorem boundedInduction (k : Models M Theory) (A : F (n+1)) (b : Matrix A) (ρ : Fin n → D) :
    SetInd M (fun x => Sat M (cons x ρ) A) :=
  (true_ind M A).mp (k (.induction A b)) ρ

theorem inheritAll (k : Models M Theory) (t : Transitive M h)
    (B : F (n+1)) (p : SetLogic.Pure B) (ρ : Fin n → {x // M.mem x h}) :
    SetInd (onDomain M h) (fun x => Sat (onDomain M h) (cons x ρ) B) := by
  let f : Ren (n+1) (n+2) := up Fin.succ
  let Q : F (n+2) := imp (.mem 0 1) (restrict 1 (ren f B))
  have q : Matrix Q := .either .negated ((p.rename f).within _)
  let σ := cons h (Subtype.val ∘ ρ)
  have eq (x : D) : Sat M (cons x σ) Q ↔
      ∀ hx : M.mem x h, Sat (onDomain M h) (cons ⟨x,hx⟩ ρ) B := by
    simp only [Q,f,sat_imp,Sat,sat_restrict,scoped_ren,cons_up,sat_domain,Horn.cons_map]
    rfl
  intro step x
  refine (eq x.val).mp (boundedInduction k Q q σ ?_ x.val) x.property
  intro y earlier
  apply (eq y).mpr
  exact fun hy => step ⟨y,hy⟩ fun z hz => (eq z.val).mp (earlier z.val hz) (t hy hz)

theorem localZero (k : Models M Theory) (g : ∃ x, M.mem x h) :
    ∃ z, Graph.empty (onDomain M h).mem z := by
  apply Classical.byContradiction
  intro bad
  have f : SetInd M (fun x => ¬ M.mem x h) :=
    boundedInduction k (.nmem 0 1) .negated (one h)
  obtain ⟨x,hx⟩ := g
  exact f (fun a ih ha => bad ⟨⟨a,ha⟩, fun y r => ih y.val r y.property⟩) x hx

theorem derive (k : Models M Theory) (em : Extensional M) (g : Interior M h table) :
    KPRules (onDomain M h) := by
  have s := (domain_valid g).local_rules
    (domain_subst ((true_ext M).mp (k .extensional)) g.trans)
    (localZero k g.inhabited) (domain_inf g)
  have e := ext_domain em g.trans
  refine ⟨fun x y _ eq => e x y eq ▸ id,?_,?_,s.inf,fun B => inheritAll k g.trans B,
    fun _ => s.can_separate e,fun _ => s.can_collect e⟩
  · intro x y
    obtain ⟨z,p,q,_⟩ := s.pair x y
    exact ⟨z,p,q⟩
  · intro x
    obtain ⟨u,su⟩ := s.union x
    exact ⟨u,fun y hy z hz => (su z).mpr ⟨y,hy,hz⟩⟩

theorem seven (L : Fragment) : Provable Theory (onAdmissible L) := by
  apply complete_extensional (C := onAdmissible L) .extensional (fun _ => valid)
    ((matrix_inside (n := 1) 0 table).pure.imp (matrix_inside 0 L).pure).closed
  intro E N e u
  rw [onAdmissible,sat_close]
  intro ρ
  rw [sat_imp,sat_inside,sat_inside]
  intro g
  exact (admissible.interior ⟨g.trans,(kp_rules _).mpr (derive u e g)⟩ L)

theorem admits (k : Models M Theory) : Interior M h table ↔ admissible M h := by
  refine ⟨fun g => ⟨g.trans, ?_⟩, fun g => g.interior _⟩
  intro a r
  letI : Nonempty D := ⟨h⟩
  have p := (sat_close ..).mp (sound k (seven [⟨a,r⟩])) (one h)
  rw [sat_imp,sat_inside,sat_inside] at p
  exact (true_domain ..).mpr ((p g).2.2 ⟨a,r⟩ (List.mem_singleton_self _))

end MahloDomains.Floor

/-!
# A single quantified assertion for nonstandard inputs

An input consists of an instruction object and its environment. Neither is
presupposed to have an external parse tree. Every success is witnessed by the
eight-clause table itself. No satisfaction predicate for arbitrary set theory
is being assumed.
-/
namespace MahloDomains.Books
open SetLogic IIR.RecursiveMahlo SetLogic.Seven.Graph SetLogic.Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

def total (M : Model D) (e a : D) : Prop :=
  ∀ x, ∃ y, reply M.mem e y x a

/-- In the context [R,A,w,v,y,x,e,a], the two extra variables v,w
are the result of pushing first x and then y onto a. -/
def body : Seven.Expr 8 :=
  Seven.Expr.conj (Seven.ordered 3 5 7)
    (Seven.Expr.conj (Seven.ordered 2 4 3)
      (Seven.Expr.conj (Seven.book 1 0) (Seven.truth 1 0 6 2)))

def text : F 2 := .all (.ex (.ex (.ex (.ex (.ex body.form)))))

theorem pure : Pure text :=
  .each (.some (.some (.some (.some (.some body.cert.pure)))))

theorem read (ρ : Fin 2 → D) : Sat M ρ text ↔ total M (ρ 0) (ρ 1) := by
  apply forall_congr'
  intro x
  apply exists_congr
  intro y
  let σ := cons y (cons x ρ)
  change (∃ v w A R, Seven.Holds M (cons R (cons A (cons w (cons v σ)))) body) ↔
    reply M.mem (ρ 0) y x (ρ 1)
  unfold reply proved
  apply exists_congr
  intro v
  apply exists_congr
  intro w
  simp only [body,Seven.holds_conj,Seven.holds_ordered,Seven.holds_book,Seven.holds_truth]
  change (∃ A R, ordered M.mem v x (ρ 1) ∧ ordered M.mem w y v ∧
    book M.mem A R ∧ truth M.mem A R (ρ 0) w) ↔ _
  exact ⟨fun ⟨A,R,p,q,z⟩ => ⟨p,q,A,R,z⟩,fun ⟨p,q,A,R,z⟩ => ⟨A,R,p,q,z⟩⟩

def rule (L : Fragment) : F 0 :=
  close (imp text (.ex (Sharing.home L text)))

theorem pure_rule (L : Fragment) : Pure (rule L) :=
  (pure.imp (.some (Sharing.home_bounded L pure).pure)).closed

def follows (M : Model D) (L : Fragment) : Prop :=
  ∀ e a, total M e a →
    ∃ d, Interior M d L ∧ ∃ he : M.mem e d, ∃ ha : M.mem a d,
      total (onDomain M d) ⟨e,he⟩ ⟨a,ha⟩

theorem meaning (L : Fragment) : TrueIn M (rule L) ↔ follows M L := by
  rw [rule,sat_close]
  constructor
  · intro h e a p
    let ρ := cons e (one a)
    obtain ⟨d,g⟩ := (sat_imp ..).mp (h ρ) ((read ρ).mpr p)
    obtain ⟨i,m,s⟩ := (Sharing.read_home L).mp g
    exact ⟨d,i,m 0,m 1,(read (Slice.down m)).mp ((sat_domain M d _ _).mpr s)⟩
  · intro h ρ
    apply (sat_imp ..).mpr
    intro g
    obtain ⟨d,i,he,ha,v⟩ := h _ _ ((read ρ).mp g)
    have m : Members M d ρ := by
      intro j
      cases j using Fin.cases with
      | zero => exact he
      | succ k =>
        cases k using Fin.cases with
        | zero => exact ha
        | succ k => exact Fin.elim0 k
    exact ⟨d,(Sharing.read_home L).mpr
      ⟨i,m,(sat_domain M d _ _).mp ((read (Slice.down m)).mpr v)⟩⟩

/-- Totality of a book is the existential-package test used by the original
reflection axiom. The code and its environment can be arbitrary objects. -/
theorem packed (k : KPRules M) (em : Extensional M) {p e a : D}
    (o : ordered M.mem p e a) :
    Sat M (one p) Triple.universal.total ↔ total M e a :=
  forall_congr' fun x => Origin.witness k em o x

theorem lower (k : KPRules M) (em : Extensional M)
    (h : TrueIn M Triple.universal.rule) (L : Fragment) : follows M L := by
  intro e a f
  obtain ⟨p,o⟩ := (kp_valid k).make_ordered e a
  obtain ⟨d,g⟩ := (Seven.sat_action _).mp h p ((packed k em o).mpr f)
  obtain ⟨m,i,t⟩ := (Seven.sat_conclusion _).mp g
  have he := left_part i.trans m o
  have ha := right_part i.trans m o
  exact ⟨d,Seven.all_fragments k em i L,he,ha,
    (packed ((kp_rules _).mp (Seven.all_KP k em i)) (ext_domain em i.trans)
      ((Seven.ordered_domain i.trans _ _ _).mpr o)).mp t⟩

end MahloDomains.Books

/-!
# Exact coverage of internal bounded codes

One formula describes reflection of totality for the two-argument book test.
Its quantifiers range over *all* code and environment objects of the model.
The decoding theorem for an external formula uses its own finite derivation
of boundedness; no internal satisfaction class for unbounded formulas occurs.
-/
namespace MahloDomains.Books
open SetLogic IIR.RecursiveMahlo Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {d : D} {n : Nat}

/-- Adequacy on a particular external matrix and an arbitrary environment. -/
theorem decodes (k : KPRules M) (em : Extensional M)
    {B : F (n+2)} {e a : D} {ρ : Fin n → D}
    (t : Seven.Encoded M.mem B e) (l : Seven.Listed M.mem ρ a) :
    total M e a ↔ Move.ForAll B M ρ := by
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  exact forall_congr' fun x => exists_congr fun y => s.reply_value em t l x y

theorem higher (k : KPRules M) (em : Extensional M)
    (h : follows M Seven.table) : reflects M := by
  intro m B b ρ g
  obtain ⟨_,e,a,t,l,_⟩ := Move.make k b ρ
  obtain ⟨v,i,he,ha,f⟩ := h e a ((decodes k em t l).mpr g)
  obtain ⟨m',s⟩ := Slice.unpack_env l i.trans ha
  have j := Seven.all_KP k em i
  exact ⟨v,⟨i.trans,j⟩,m',(decodes ((kp_rules _).mp j)
    (ext_domain em i.trans) (t.down em i.trans he) s).mp f⟩

/-- Object-theory implications, with no external parameters left free. -/
theorem out (L : Fragment) :
    Provable KP (imp Triple.universal.rule (rule L)) := by
  apply completeKP (Triple.universal.pure_rule.imp (pure_rule L))
  intro E N e k
  exact (sat_imp ..).mpr fun h => (meaning L).mpr (lower k e h L)

theorem back :
    Provable KP (imp (rule Seven.table) Triple.universal.rule) := by
  apply completeKP ((pure_rule Seven.table).imp Triple.universal.pure_rule)
  intro E N e k
  exact (sat_imp ..).mpr fun h => unary (higher k e ((meaning _).mp h)) _

/-- No restriction on the external well-foundedness or extensionality of M. -/
theorem allTexts (k : Models M KP) : follows M Seven.table ↔ Models M KPM := by
  letI := ((kp_rules M).mp k).nonempty
  rw [← oneRule k,← meaning]
  exact ⟨(sat_imp ..).mp (sound k back),(sat_imp ..).mp (sound k (out _))⟩

theorem targets (k : Models M KP) : follows M Seven.table ↔
    ∀ e a, total M e a → ∃ v, admissible M v ∧ ∃ he : M.mem e v, ∃ ha : M.mem a v,
      total (onDomain M v) ⟨e,he⟩ ⟨a,ha⟩ := by
  unfold follows
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr Iff.rfl
    (exists_congr fun _ => and_congr_left' (admits k))

theorem atSet (k : Models M KP) : supports M d Fstar ↔
    Interior M d Seven.table ∧ follows (onDomain M d) Seven.table := by
  rw [MahloDomains.atModel k]
  constructor
  · intro h
    have s := (readsKPM.mp h.2).1
    exact ⟨(admits k).mpr ⟨h.1,s⟩,(allTexts s).mpr h.2⟩
  · rintro ⟨s,t⟩
    exact ⟨s.trans,(allTexts ((admits k).mp s).2).mp t⟩

def checkAt (L : Fragment) : F 1 :=
  .and (inside 0 Seven.table) (restrict 0 (embed (rule L)))

theorem boundedCheck (L : Fragment) : Matrix (checkAt L) :=
  .both (matrix_inside ..) (((pure_rule L).rename _).within _)

theorem checkMeaning (L : Fragment) (ρ : Fin 1 → D) : Sat M ρ (checkAt L) ↔
    Interior M (ρ 0) Seven.table ∧ follows (onDomain M (ρ 0)) L := by
  rw [checkAt,Sat,sat_inside,sat_restrict,scoped_embed,← true_domain,meaning]

theorem uniform (L : Fragment) :
    Provable KP (close (imp (insidePart (n := 1) 0 Fstar) (checkAt L))) := by
  apply complete
  intro N k
  rw [sat_close]
  intro ρ
  rw [sat_imp,read_part,checkMeaning]
  intro h
  obtain ⟨i,s⟩ := (atSet k).mp h
  have g := ((admits k).mp i).2
  letI := ((kp_rules _).mp g).nonempty
  refine ⟨i,(meaning _).mp ?_⟩
  exact (sat_imp ..).mp (sound g (out L)) ((oneRule g).mpr ((allTexts g).mp s))

theorem converse :
    Provable KP (close (imp (checkAt Seven.table) (insidePart 0 Fstar))) := by
  apply complete
  intro N k
  rw [sat_close]
  intro ρ
  rw [sat_imp,checkMeaning,read_part]
  exact (atSet k).mpr

end MahloDomains.Books

/-!
# Uniform local testing in a weak outer model

The eight-entry test works in any model of bounded induction and
extensionality.  The omitted mother axioms are recovered only *inside*
the specified transitive members carrying the test.
-/
namespace MahloDomains.Floor
open SetLogic IIR.RecursiveMahlo
variable {D : Type} {M : Model D} {h : D}

theorem atModel (k : Models M Theory) : supports M h Fstar ↔ mahlo M h := by
  refine ⟨fun s => ?_, fun g => g.supports⟩
  obtain ⟨i,r⟩ := tested _ _ s
  exact ⟨i.trans,(oneRule ((admits k).mp i).2).mp r⟩

theorem compare (k : Models M Theory) : supports M h Fstar ↔ recursiveSet M h :=
  (atModel k).trans (and_congr_right' readsKPM)

theorem compress (L : Part) : Provable Theory (onSet L) := by
  apply complete
  intro N k
  rw [onSet,sat_close]
  intro ρ
  rw [sat_imp,read_part,read_part]
  intro s
  exact ((atModel k).mp s).supports

theorem atChain (k : Models M Theory) (n : Nat) :
    chain M (fun x => supports M x Fstar) n h ↔ chain M (recursiveSet M) n h :=
  ⟨chain.map (fun _ => (compare k).mp), chain.map (fun _ => (compare k).mpr)⟩

theorem compressChain (n : Nat) (L : Part) : Provable Theory (onChain n L) := by
  apply complete
  intro N k
  rw [onChain,sat_close]
  intro ρ
  rw [← Slice.one_eq ρ,sat_imp,read_many,read_many]
  exact chain.map fun _ s => ((atModel k).mp s).supports

theorem domain (k : Models M Theory) :
    IIR.Heights.Domain M h ↔ recursiveSet M h := by
  refine ⟨fun g => ?_, fun s => sufficient ((compare k).mpr s)⟩
  have i := ((admits k).mp g.1).2
  exact ⟨g.1.trans,readsKPM.mp ((oneRule i).mp ((true_domain ..).mpr g.2))⟩

/-- Internal instruction objects and their environments are quantified inside h. -/
theorem book (k : Models M Theory) : supports M h Fstar ↔
    Interior M h Seven.table ∧ Books.follows (onDomain M h) Seven.table := by
  rw [atModel k]
  constructor
  · intro p
    have s := (readsKPM.mp p.2).1
    exact ⟨(admits k).mpr ⟨p.1,s⟩,(Books.allTexts s).mpr p.2⟩
  · rintro ⟨s,t⟩
    exact ⟨s.trans,(Books.allTexts ((admits k).mp s).2).mp t⟩

theorem check :
    Provable Theory (close (imp (insidePart (n := 1) 0 Fstar)
      (Books.checkAt Seven.table))) := by
  apply complete
  intro N k
  rw [sat_close]
  intro ρ
  rw [sat_imp,read_part,Books.checkMeaning]
  exact (book k).mp

theorem restore :
    Provable Theory (close (imp (Books.checkAt Seven.table)
      (insidePart 0 Fstar))) := by
  apply complete
  intro N k
  rw [sat_close]
  intro ρ
  rw [sat_imp,Books.checkMeaning,read_part]
  exact (book k).mpr

end MahloDomains.Floor

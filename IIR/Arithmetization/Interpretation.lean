module

public import IIR.Arithmetization.Parameters

@[expose] public section

set_option autoImplicit false

/-! Evaluate patterns using ordered pairs in the model. The interpretation agrees with
the original value in the extensional quotient. -/
namespace SetLogic.Horn.Runtime
open Seven.Graph
variable {u : Site} {k : Nat}

theorem exact_value {A x : u.D} {σ : Fin k → Element u} {p : Pat k}
    (hp : fits u.M.mem A (Element.val ∘ σ) x p) :
    x = (applyPat σ p).val := by
  induction p generalizing x with
  | var i => exact Site.equal hp
  | nil => exact Site.equal (empty_same hp Element.empty)
  | join a b l r =>
    obtain ⟨y,_,z,_,o,g,h⟩ := hp
    rw [l g,r h] at o
    exact Site.equal (ordered_same u.S.ext o (Element.paired _ _) (.refl ..) (.refl ..))

theorem fit_value (v : Fin k → Element u) (p : Pat k) :
    ∃ A, fits u.M.mem A (Element.val ∘ v) (applyPat v p).val p := by
  obtain ⟨A,_,_,g⟩ := u.S.fill u.K (v := Element.val ∘ v) (fun i => (v i).present) p
  rw [Element.value]
  exact ⟨A,g⟩

end SetLogic.Horn.Runtime

/-! Compile properties quantifying over elements with value tables into pure formulas
of the ambient model. Pat n uses finite syntax throughout and requires no internal
truth predicate. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {k n : Nat}

abbrev Tuple (u : Site) (n : Nat) := Fin n → Element u

def Term (a : Tuple u n → Element u) :=
  ∃ p : Pat n, ∀ σ, applyPat σ p = a σ

def Defined (R : Tuple u n → Prop) :=
  ∃ B : F n, Pure B ∧ ∀ σ, Sat u.M (Element.val ∘ σ) B ↔ R σ

namespace Term

theorem var (i : Fin n) : Term (u := u) (fun σ => σ i) :=
  ⟨.var i,fun _ => rfl⟩

theorem zero : Term (u := u) (n := n) (fun _ => z) :=
  ⟨.nil,fun _ => rfl⟩

theorem pair {a b : Tuple u n → Element u} (g : Term a) (h : Term b) :
    Term (fun σ => join (a σ) (b σ)) := by
  obtain ⟨p,f⟩ := g
  obtain ⟨q,r⟩ := h
  exact ⟨.join p q,fun σ => by rw [applyPat,f,r]⟩

theorem number (i : Nat) : Term (u := u) (n := n) (fun _ => lit i) :=
  ⟨Raw.lit i,fun _ => inst_lit _ i⟩

theorem original (A : F k) : Term (u := u) (n := n) (fun _ => form A) :=
  ⟨Raw.form A,fun _ => inst_form _ A⟩

end Term

def termFormula (t : Pat n) : F (n+1) := .ex (pattern 0 (Fin.succ ∘ Fin.succ) 1 t).form

theorem term_pure (t : Pat n) : Pure (termFormula t) := .some (pattern _ _ _ t).cert.pure

theorem term_sat (t : Pat n) (σ : Tuple u n) (x : u.D) :
    Sat u.M (cons x (Element.val ∘ σ)) (termFormula t) ↔ x = (applyPat σ t).val := by
  rw [termFormula,Sat]
  have f (A : u.D) : Sat u.M (cons A (cons x (Element.val ∘ σ)))
      (pattern 0 (Fin.succ ∘ Fin.succ) 1 t).form ↔
      fits u.M.mem A (Element.val ∘ σ) x t := holds_pattern u.M _ _ _ _ _
  simp only [f]
  exact ⟨fun ⟨_,h⟩ => exact_value h,fun eq => by rw [eq]; exact fit_value σ t⟩

theorem unary {D : Type} (x : D) (ρ : Fin n → D) :
    cons x ρ ∘ (fun _ : Fin 1 => (0 : Fin (n+1))) = cons x Fin.elim0 := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact Fin.elim0 i

theorem proved_pure (P : Program) : Pure (provedForm P) :=
  .some (.some (.some (.both (Form.verify _ _ _).cert.pure (Form.row _ _ _).cert.pure)))

theorem located_pure : Pure locatedForm := .some (.both (Form.data _).cert.pure .pos)

theorem Defined.proved (P : Program) {a : Tuple u n → Element u} (g : Term a) :
    Defined (fun σ => Element.accepted u P (a σ)) := by
  obtain ⟨p,f⟩ := g
  refine ⟨.ex (.and (termFormula p) (ren (fun _ => 0) (provedForm P))),
    .some (.both (term_pure p) ((proved_pure P).rename _)),fun σ => ?_⟩
  simp only [Sat,term_sat,sat_ren,unary,sat_proved]
  simp [Element.accepted,f]

theorem Defined.eq {a b : Tuple u n → Element u} (g : Term a) (h : Term b) :
    Defined (fun σ => a σ = b σ) := by
  obtain ⟨p,f⟩ := g
  obtain ⟨q,r⟩ := h
  refine ⟨.ex (.and (termFormula p) (termFormula q)),
    .some (.both (term_pure p) (term_pure q)),fun σ => ?_⟩
  simp only [Sat,term_sat,f,r,exists_eq_left]
  exact ⟨Element.ext,fun h => congrArg Element.val h⟩

end SetLogic.Horn.Runtime

/-! Relativise each quantifier over internal codes to elements admitting value tables.
Negation, implication and quantification over such elements preserve definability by
pure formulas. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {n : Nat}

namespace Defined
variable {R S : Tuple u n → Prop}

theorem of_iff (d : Defined R) (h : ∀ σ, R σ ↔ S σ) : Defined S := by
  obtain ⟨B,p,g⟩ := d
  exact ⟨B,p,fun σ => (g σ).trans (h σ)⟩

theorem and (d : Defined R) (e : Defined S) : Defined (fun σ => R σ ∧ S σ) := by
  obtain ⟨A,p,g⟩ := d
  obtain ⟨B,q,h⟩ := e
  exact ⟨.and A B,.both p q,fun σ => and_congr (g σ) (h σ)⟩

theorem imp (d : Defined R) (e : Defined S) : Defined (fun σ => R σ → S σ) := by
  obtain ⟨A,p,g⟩ := d
  obtain ⟨B,q,h⟩ := e
  exact ⟨SetLogic.imp A B,.imp p q,fun σ => (sat_imp ..).trans (imp_congr (g σ) (h σ))⟩

def enter (P : Tuple u n → Element u → Prop) (σ : Tuple u (n+1)) :=
  P (fun i => σ i.succ) (σ 0)

theorem cons_val (x : Element u) (σ : Tuple u n) :
    Element.val ∘ cons x σ = cons x.val (Element.val ∘ σ) := cons_map Element.val x σ

theorem all {P : Tuple u n → Element u → Prop} (d : Defined (enter P)) :
    Defined (fun σ => ∀ x, P σ x) := by
  obtain ⟨B,b,g⟩ := d
  refine ⟨.all (SetLogic.imp (ren (fun _ => 0) locatedForm) B),
    .each (.imp (located_pure.rename _) b),fun σ => ?_⟩
  simp only [Sat,sat_imp,sat_ren,unary,sat_located]
  constructor
  · intro h x
    have a := g (cons x σ)
    rw [cons_val] at a
    exact a.mp (h x.val x.present)
  · intro f x h
    have a := g (cons ⟨x,h⟩ σ)
    rw [cons_val] at a
    exact a.mpr (f _)

theorem ex {P : Tuple u n → Element u → Prop} (d : Defined (enter P)) :
    Defined (fun σ => ∃ x, P σ x) := by
  obtain ⟨B,b,g⟩ := d
  refine ⟨.ex (.and (ren (fun _ => 0) locatedForm) B),
    .some (.both (located_pure.rename _) b),fun σ => ?_⟩
  simp only [Sat,sat_ren,unary,sat_located]
  constructor
  · rintro ⟨x,h,f⟩
    have a := g (cons ⟨x,h⟩ σ)
    rw [cons_val] at a
    exact ⟨_,a.mp f⟩
  · rintro ⟨x,h⟩
    have a := g (cons x σ)
    rw [cons_val] at a
    exact ⟨x.val,x.present,a.mpr h⟩

def unary (P : Element u → Prop) := Defined (n := 1) (fun σ => P (σ 0))
def restrictTo (P : Element u → Prop) (x : u.D) := ∀ g, P ⟨x,g⟩

theorem trace {P : Element u → Prop} (d : unary P) :
    Defines u.M (restrictTo P) := by
  obtain ⟨B,b,g⟩ := d
  refine ⟨0,Fin.elim0,SetLogic.imp locatedForm B,.imp located_pure b, fun x => ?_⟩
  rw [sat_imp,sat_located]
  apply forall_congr'
  intro h
  have e := g (cons ⟨x,h⟩ Fin.elim0)
  rw [cons_val,show Element.val ∘ (Fin.elim0 : Fin 0 → Element u) = Fin.elim0 from funext fun i => Fin.elim0 i] at e
  exact e

end Defined
end SetLogic.Horn.Runtime

/-! Two inductions on pure formulas. Since unpacking an ordered pair traverses two
membership edges, strengthen the set induction predicate to include the assertion for
immediate members. For certificate rows use the heights recorded in the table. -/
namespace SetLogic.Horn.Runtime
open Seven.Graph
variable {u : Site} {P : Program} {Q : Element u → Prop}

theorem double_induct {D : Type} {M : Model D} (K : KPRules M)
    {R : D → Prop} (r : Defines M R)
    (step : ∀ x, (∀ b, M.mem b x → ∀ a, M.mem a b → R a) → R x) :
    ∀ x, R x := by
  obtain ⟨n,ρ,B,b,e⟩ := r
  let C : F (n+1) := .and B (SetLogic.ball 0 (ren (up Fin.succ) B))
  have p : Pure C := .both b (.each (.join .negative (b.rename _)))
  have t (x : D) : Sat M (cons x ρ) C ↔ R x ∧ ∀ y, M.mem y x → R y := by
    unfold C
    rw [Sat,sat_ball,e]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    apply imp_congr_right
    intro _
    rw [sat_ren,cons_up]
    exact e _
  have d := K.induction C p ρ
  simp only [t] at d
  exact fun x => (d (fun a ih => ⟨step a (fun z hz => (ih z hz).2),
    fun z hz => (ih z hz).1⟩) x).1

theorem onPairs (r : Defined.unary Q) (a : Q z)
    (f : ∀ x y, Q x → Q y → Q (join x y)) : ∀ x, Q x := by
  have step : ∀ x, (∀ b, u.M.mem b x → ∀ y, u.M.mem y b → Defined.restrictTo Q y) →
      Defined.restrictTo Q x := by
    rintro x ih ⟨A,d,h⟩
    rcases d _ h with g | ⟨b,hb,c,hc,o⟩
    · have e := Site.equal (empty_same g Element.empty)
      exact (show (⟨x,_⟩ : Element u) = z from Element.ext e).symm ▸ a
    · let y : Element u := ⟨b,A,d,hb⟩
      let t : Element u := ⟨c,A,d,hc⟩
      have e : x = (join y t).val :=
        Site.equal (ordered_same u.S.ext o (Element.paired y t) (.refl ..) (.refl ..))
      obtain ⟨_,_,z,hz,_,p,_⟩ := o
      have q : Q (join y t) :=
        f y t (ih z hz b p.1 y.present) (ih z hz c p.2.1 t.present)
      exact (show (⟨x,_⟩ : Element u) = join y t from Element.ext e).symm ▸ q
  exact fun x => double_induct u.K (Defined.trace r) step x.val x.present

theorem onRows (r : Defined.unary Q) (closedQ : closed Q P) :
    ∀ t, Element.accepted u P t → Q t := by
  rintro t ⟨A,R,h,ok,s,hs,o⟩
  have g : Respects u.M.mem A P (Defined.restrictTo Q) := by
    intro c hc v hv x _ fx args hx
    let σ : Fin c.arity → Element u := fun i => ⟨v i,A,ok.1,hv i⟩
    have e : (⟨x,hx⟩ : Element u) = applyPat σ c.out :=
      Element.ext (exact_value (σ := σ) fx)
    rw [e]
    apply closedQ c hc σ
    intro p hp
    obtain ⟨y,hy,fy,f⟩ := args p hp
    have d : (⟨y,A,ok.1,hy⟩ : Element u) = applyPat σ p :=
      Element.ext (exact_value (σ := σ) fy)
    rw [← d]
    exact f _
  exact rows ((kp_rules _).mpr u.K) (Defined.trace r) g ok h s hs t.val o t.present

end SetLogic.Horn.Runtime

/-! Finite binary terms implement these operations. Define stability by the judgements
for numerals, formulas, renaming and duality in the same program. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {n k : Nat} {P : Program} {a b c : Tuple u n → Element u}

namespace Term

def raise : Pat n → Pat (n+1)
  | .var i => .var i.succ
  | .nil => .nil
  | .join r s => .join (raise r) (raise s)

theorem weaken (q : Term a) : Term (fun σ : Tuple u (n+1) => a (fun i => σ i.succ)) := by
  obtain ⟨p,d⟩ := q
  have lift (t : Pat n) (σ : Tuple u (n+1)) :
      applyPat σ (raise t) = applyPat (fun i => σ i.succ) t := by
    induction t with
    | var | nil => rfl
    | join _ _ x y => rw [raise,applyPat,applyPat,x,y]
  exact ⟨raise p,fun σ => (lift p σ).trans (d _)⟩

theorem successor (p : Term a) : Term (fun σ => s (a σ)) := zero.pair p

theorem tagged (i : Nat) (p : Term a) (q : Term b) :
    Term (fun σ => tag i (a σ) (b σ)) :=
  (number i).pair (p.pair q)

theorem head (i : Nat) (p : Term a) : Term (fun σ => fact i (a σ)) :=
  (number i).pair p

theorem plain_spell (ρ : Fin k → Nat) (B : Scheme.F k) :
    Term (n := n) (u := u) (fun _ => spell plain ρ B) := by
  induction B with
  | mem x y => exact tagged 0 (number (ρ x)) (number (ρ y))
  | nmem x y => exact tagged 1 (number (ρ x)) (number (ρ y))
  | ad i x => exact tagged 8 (number (ρ x)) zero
  | nad i x => exact tagged 9 (number (ρ x)) zero
  | and _ _ x y => exact tagged 2 (x ρ) (y ρ)
  | or _ _ x y => exact tagged 3 (x ρ) (y ρ)
  | all _ x => exact tagged 6 (x _) zero
  | ex _ x => exact tagged 7 (x _) zero

theorem yes (p : Term a) (i : Nat) :
    Term (fun σ => (marker ⟨a σ,b σ⟩).pos i) :=
  tagged 7 (tagged 2 (plain_spell (positions i) equal) p) zero

theorem no (p : Term b) (i : Nat) :
    Term (fun σ => (marker ⟨a σ,b σ⟩).neg i) :=
  tagged 6 (tagged 3 (plain_spell (positions i) (Scheme.neg equal)) p) zero

end Term

theorem Defined.strong (P : Program) (g : Term a) :
    Defined (fun σ => Strong (Element.accepted u P) (a σ)) := by
  apply Defined.all (P := fun σ n => Element.accepted u P (num n) →
    Element.accepted u P (derive n (singleton (a σ))))
  exact (Defined.proved P (Term.head 0 (Term.var 0))).imp
    (Defined.proved P (Term.head 15 ((Term.var 0).pair (g.weaken.pair Term.zero))))

def stableCodes (P : Program) (t : Name (Element u)) :=
  let Q := Element.accepted u P
  (∀ n, Q (num n) → Q (formula (s n) t.pos)) ∧
  (∀ n, Q (num n) → Q (formula (s n) t.neg)) ∧
  Q (dual t.pos t.neg) ∧ Q (dual t.neg t.pos) ∧
  (∀ r, Q (rename (under r) t.pos t.pos)) ∧
  (∀ r, Q (rename (under r) t.neg t.neg))

theorem Defined.stable (P : Program) (g : Term a) (h : Term b) :
    Defined (fun σ => Stable (Element.accepted u P) ⟨a σ,b σ⟩) := by
  have both (f : Tuple u n → Element u) (q : Term f) :
      Defined (fun σ => ∀ n, Element.accepted u P (num n) →
        Element.accepted u P (formula (s n) (f σ))) := by
    apply Defined.all
    exact (Defined.proved P (Term.head 0 (Term.var 0))).imp
      (Defined.proved P (Term.head 2 ((Term.var 0).successor.pair q.weaken)))
  have fixed (f : Tuple u n → Element u) (q : Term f) :
      Defined (fun σ => ∀ r, Element.accepted u P (rename (under r) (f σ) (f σ))) := by
    apply Defined.all
    exact Defined.proved P (Term.head 7 (((Term.number 2).pair (Term.var 0)).pair
      (q.weaken.pair q.weaken)))
  have d : Defined (fun σ => stableCodes P ⟨a σ,b σ⟩) :=
    (both _ g).and ((both _ h).and ((Defined.proved P (Term.head 5 (g.pair h))).and
      ((Defined.proved P (Term.head 5 (h.pair g))).and ((fixed _ g).and (fixed _ h)))))
  refine d.of_iff fun σ => ?_
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun t =>
    ⟨t.pos,t.neg,t.forward,t.reverse,t.fixPos,t.fixNeg⟩⟩

end SetLogic.Horn.Runtime

/-! Pure formulas of the ambient model express the three tests for names and the
translation of internal proofs. -/
namespace SetLogic.Horn.Runtime.Defined
variable {u : Site} {n : Nat} {a b : Tuple u n → Element u}

theorem marked (P : Program) (h : Term b) (B : F 1) :
    Defined (fun σ => Strong (Element.accepted u P) (allCode ⟨a σ,b σ⟩ B)) :=
  Defined.strong P (Term.tagged 6 (Term.tagged 3 (h.no (a := a) 0) (Term.original B))
    Term.zero)

theorem sound (P : Program) (g : Term a) (h : Term b) :
    Defined (fun σ => SoundName (Element.accepted u P) ⟨a σ,b σ⟩) := by
  have x : Term (fun σ => hasName ⟨a σ,b σ⟩) :=
    Term.tagged 7 (g.yes (b := b) 0) Term.zero
  have y : Term (fun σ => uniqueCode ⟨a σ,b σ⟩) :=
    Term.tagged 6 (Term.tagged 6 (Term.tagged 3 (h.no (a := a) 1)
      (Term.tagged 3 (h.no (a := a) 0) (Term.original (eqv (n := 2) 1 0)))) Term.zero)
        Term.zero
  exact (Defined.strong P x).and ((Defined.strong P y).and (marked P (a := a) h locatedForm))

theorem claim (P : Program) (h : Term b) :
    Defined (fun σ => NameProof (Element.accepted u P) ⟨a σ,b σ⟩ P) :=
  marked P h (provedForm P)

end SetLogic.Horn.Runtime.Defined

/-! Explicit finite patterns introduce and combine names. Substitution preserves both
the external formula and its inserted positive and negative predicate occurrences
without traversing the internal term represented by a name. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {n k : Nat} (v : Fin k → α)

instance patternCells : Cells (Pat k) where
  nil := Pat.nil
  pair := Pat.join

theorem pat_pair (a b : Pat k) :
    applyPat v (join a b) = join (applyPat v a) (applyPat v b) := rfl

theorem pat_zero : applyPat v z = z := rfl

theorem pat_lit (i : Nat) : applyPat v (lit i) = lit i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [lit,s,pat_pair,pat_zero,ih]

def act (s : Spelling (Pat k)) : Spelling α :=
  ⟨fun i => applyPat v (s.pos i),fun i => applyPat v (s.neg i)⟩

def applyName (t : Name (Pat k)) : Name α := ⟨applyPat v t.pos,applyPat v t.neg⟩

theorem pat_spell (ξ : Nat → Spelling (Pat k)) (ρ : Fin n → Nat) (B : Scheme.F n) :
    applyPat v (spell ξ ρ B) = spell (act v ∘ ξ) ρ B := by
  induction B <;>
    simp only [spell,mem,nmem,both,either,every,exists₁,tag,pat_pair,pat_lit,pat_zero, *] <;> rfl

theorem pat_ad : act v originalAd = originalAd := by
  unfold act originalAd
  simp only [ad,nad,tag,pat_pair,pat_lit,pat_zero]

theorem pat_plain : act v ∘ plain = plain := funext fun _ => pat_ad v

theorem pat_marker (t : Name (Pat k)) :
    act v (marker t) = marker (applyName v t) := by
  unfold act marker applyName
  simp only [both,either,every,exists₁,tag,pat_pair,pat_lit,pat_zero,pat_spell,pat_plain]

theorem pat_overlay (a b : Name (Pat k)) :
    act v ∘ overlay a b = overlay (applyName v a) (applyName v b) := by
  funext i
  match i with
  | 0 | _+3 => exact pat_ad v
  | 1 => exact pat_marker v a
  | 2 => exact pat_marker v b

theorem pat_seed : applyName v seed = seed := by
  simp only [applyName,seed,byFormula,send,pat_spell,pat_plain]

theorem pat_link (a b : Name (Pat k)) :
    applyName v (link a b) = link (applyName v a) (applyName v b) := by
  simp only [applyName,link,byFormula,send,pat_spell,pat_overlay]

end SetLogic.Horn.Runtime

module

public import IIR.Arithmetization.Provability

@[expose] public section

set_option autoImplicit false

/-! A name consists of the positive and negative codes of a unary formula. To read
variable i, quantify over an equal element so the body of the name uses only the new
variable 0. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop} {ξ : Nat → Spelling α}

structure Name (α : Type) where
  pos : α
  neg : α

structure Stable (Q : α → Prop) (t : Name α) : Prop where
  pos : ∀ n, Q (num n) → Q (formula (s n) t.pos)
  neg : ∀ n, Q (num n) → Q (formula (s n) t.neg)
  forward : Q (dual t.pos t.neg)
  reverse : Q (dual t.neg t.pos)
  fixPos : ∀ r, Q (rename (under r) t.pos t.pos)
  fixNeg : ∀ r, Q (rename (under r) t.neg t.neg)

def byFormula (ξ : Nat → Spelling α) (B : Scheme.F 1) : Name α :=
  ⟨send ξ B,send ξ (Scheme.neg B)⟩

theorem Filled.ofFormula (L : Filled Q ξ) (B : Scheme.F 1) : Stable Q (byFormula ξ B) := by
  have f (r : α) : Move Q (under r) (Fin.val : Fin 1 → Nat) Fin.val := by
    intro i
    cases i using Fin.cases with
    | zero => exact L.moveBound _
    | succ j => exact Fin.elim0 j
  exact ⟨fun _ h => L.typed h B,fun _ h => L.typed h (Scheme.neg B),L.negative _,
    by simpa only [Scheme.neg_neg,byFormula] using L.negative (Scheme.neg B),
    fun r => L.moved (f r) B,fun r => L.moved (f r) (Scheme.neg B)⟩

def plain : Nat → Spelling α := fun _ => originalAd

theorem basic (L : Logic Q) : Filled Q plain := ⟨L,fun _ => regular_ad L⟩

def equal : Scheme.F 2 := Scheme.original (eqv 0 1)

def positions (i : Nat) : Fin 2 → Nat := cons 0 (cons (i+1) Fin.elim0)

def marker (t : Name α) : Spelling α :=
  ⟨fun i => exists₁ (both (spell plain (positions i) equal) t.pos),
    fun i => every (either (spell plain (positions i) (Scheme.neg equal)) t.neg)⟩

theorem marker_regular (L : Logic Q) {t : Name α} (g : Stable Q t) :
    Regular Q (marker t) := by
  have e := basic L
  have bounded (n : α) (i : Nat) (a : Q (num n)) (f : Q (variableAt n (lit i))) :
      Bounds Q (s n) (positions i) := by
    intro j
    cases j using Fin.cases with
    | zero => exact L.zeroVar _ a
    | succ j => cases j using Fin.cases with
      | zero => exact L.succVar _ _ f
      | succ k => exact Fin.elim0 k
  have moved (r : α) (i j : Nat) (f : Q (move r (lit i) (lit j))) :
      Move Q (under r) (positions i) (positions j) := by
    intro l
    cases l using Fin.cases with
    | zero => exact L.moveBound _
    | succ l => cases l using Fin.cases with
      | zero => exact L.moveStep _ _ _ f
      | succ k => exact Fin.elim0 k
  constructor
  · intro n i a f
    exact L.formulaExists₁ _ _ (L.formulaBoth _ _ _
      (e.valid_spell (L.succNat _ a) (bounded n i a f) equal) (g.pos n a))
  · intro n i a f
    exact L.formulaEvery _ _ (L.formulaEither _ _ _
      (e.valid_spell (L.succNat _ a) (bounded n i a f) (Scheme.neg equal)) (g.neg n a))
  · intro i
    exact L.dualExists _ _ (L.dualBoth _ _ _ _ (e.opposite (positions i) equal) g.forward)
  · intro i
    have back := e.opposite (positions i) (Scheme.neg equal)
    rw [Scheme.neg_neg] at back
    exact L.dualEvery _ _ (L.dualEither _ _ _ _ back g.reverse)
  · intro r i j f
    exact L.renameExists₁ _ _ _ (L.renameBoth _ _ _ _ _
      (e.moved (moved r i j f) equal) (g.fixPos r))
  · intro r i j f
    exact L.renameEvery _ _ _ (L.renameEither _ _ _ _ _
      (e.moved (moved r i j f) (Scheme.neg equal)) (g.fixNeg r))

end SetLogic.Horn.Runtime

/-! Both shapes use the same naming construction, compatible with substitution.
Forming the name requires no prior representation of arbitrary internal parameters by
standard external terms. -/
namespace SetLogic.Horn.Runtime
variable {α : Type} [Cells α] {Q : α → Prop} {ξ : Nat → Spelling α}

def seedBody : Scheme.F 1 := Scheme.original (Seven.empty 0).form
def linkBody (i j : Nat) : Scheme.F 1 :=
  .ex (.ex (.and (Scheme.original (Seven.ordered 2 1 0).form)
    (.and (Scheme.atom i 1) (Scheme.atom j 0))))

def wrap (B : Scheme.F 1) : Scheme.F 1 :=
  .ex (.and equal (Scheme.ren (fun _ => 0) B))

def overlay (a b : Name α) : Nat → Spelling α
  | 1 => marker a
  | 2 => marker b
  | _ => originalAd

def seed : Name α := byFormula plain seedBody
def link (a b : Name α) : Name α := byFormula (overlay a b) (linkBody 0 1)

theorem seed_stable (L : Logic Q) : Stable Q seed := (basic L).ofFormula _

theorem link_stable (L : Logic Q) {a b : Name α} (g : Stable Q a) (h : Stable Q b) :
    Stable Q (link a b) := by
  have f : Filled Q (overlay a b) := by
    refine ⟨L,fun k => ?_⟩
    match k with
    | 0 => exact regular_ad L
    | 1 => exact marker_regular L g
    | 2 => exact marker_regular L h
    | _+3 => exact regular_ad L
  exact f.ofFormula _

theorem spell_zero (e : ξ 0 = originalAd) :
    send ξ seedBody = (seed : Name α).pos := by
  change send ξ (Scheme.original _) = send (plain (α := α)) (Scheme.original _)
  rw [send_original _ e,send_original _ rfl]

theorem spell_link (e : ξ 0 = originalAd) {i j : Nat} {a b : Name α}
    (p : ξ (i+1) = marker a) (q : ξ (j+1) = marker b) :
    send ξ (linkBody i j) = (link a b).pos := by
  have l : send ξ (Scheme.atom i (n := 3) 1) = (marker a).pos 1 := by
    change (ξ (i+1)).pos 1 = _
    rw [p]
  have r : send ξ (Scheme.atom j (n := 3) 0) = (marker b).pos 0 := by
    change (ξ (j+1)).pos 0 = _
    rw [q]
  change send ξ (linkBody i j) = send (overlay a b) (linkBody 0 1)
  have joinCode {ζ : Nat → Spelling α} (x y : Scheme.F 3) :
      send ζ (.and x y) = both (send ζ x) (send ζ y) := rfl
  simp only [linkBody,send_some,joinCode,send_original ξ e,l,r]
  rw [send_original (overlay a b) rfl]
  rfl

theorem spell_wrap (e : ξ 0 = originalAd) (B : Scheme.F 1) :
    send ξ (wrap B) = (marker (byFormula ξ B)).pos 0 := by
  rw [wrap,send_some]
  change exists₁ (both (send ξ equal) (send ξ (Scheme.ren (fun _ => (0 : Fin 2)) B))) = _
  have u : send ξ equal = spell plain (positions 0) equal := by
    have a : positions 0 = (Fin.val : Fin 2 → Nat) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases with
        | zero => rfl
        | succ k => exact Fin.elim0 k
    rw [a,← send,equal,send_original ξ e,send_original plain rfl]
  have r : send ξ (Scheme.ren (fun _ => (0 : Fin 2)) B) = send ξ B := by
    rw [send,spell_ren,send]
    apply congrArg (fun f => spell ξ f B)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  rw [u,r]
  rfl

end SetLogic.Horn.Runtime

/-! Interpret names by the shape equations for the empty set and ordered pairs. The
model supplies its own interpretation of the unary predicates. Formula evaluation
needs no truth assignment to nonstandard codes. -/
namespace SetLogic.Horn.Runtime
open Seven.Graph
variable {α : Type} [Cells α] {Q : α → Prop} {N : Scheme.Model Nat}

structure Dictionary (Q : α → Prop) where
  word : α → Name α
  empty : word z = seed
  paired : ∀ a b, word (join a b) = link (word a) (word b)
  key : α → Nat
  slots : Nat → Spelling α
  zero : slots 0 = originalAd
  entry : ∀ x, slots (key x + 1) = marker (word x)
  valid : Filled Q slots

theorem sat_wrap (B : Scheme.F 1) (x : Nat) :
    Scheme.Sat N (cons x Fin.elim0) (wrap B) ↔ ∃ y, same N.mem y x ∧
      Scheme.Sat N (cons y Fin.elim0) B := by
  rw [wrap,Scheme.Sat]
  apply exists_congr
  intro y
  rw [Scheme.Sat,equal,Scheme.sat_original]
  have env : cons y (cons x Fin.elim0) ∘ (fun _ : Fin 1 => (0 : Fin 2)) = cons y Fin.elim0 := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  have ren {n m : Nat} (A : Scheme.F n) (ρ : Fin m → Nat) (f : Ren n m) :
      Scheme.Sat N ρ (Scheme.ren f A) ↔ Scheme.Sat N (ρ ∘ f) A := by
    induction A generalizing m <;> simp_all only [Scheme.ren,Scheme.Sat,cons_up,
      Function.comp_apply] <;> rfl
  rw [ren,env]
  exact and_congr (Seven.holds_same (Scheme.forget N) _ 0 1) Iff.rfl

theorem sat_seed (x : Nat) : Scheme.Sat N (cons x Fin.elim0) seedBody ↔ empty N.mem x := by
  rw [seedBody,Scheme.sat_original]
  exact Seven.holds_empty _ _ _

theorem sat_link (x i j : Nat) : Scheme.Sat N (cons x Fin.elim0) (linkBody i j) ↔
    ∃ a b, ordered N.mem x a b ∧ Scheme.assigned N i a ∧ Scheme.assigned N j b := by
  rw [linkBody,Scheme.Sat]
  apply exists_congr
  intro a
  rw [Scheme.Sat]
  apply exists_congr
  intro b
  rw [Scheme.Sat,Scheme.sat_original]
  exact and_congr (Seven.holds_ordered (Scheme.forget N) _ 2 1 0) Iff.rfl

namespace Dictionary
variable (d : Dictionary Q) (m : Scheme.Models N (Assumptions d.slots Q))

def picks (d : Dictionary Q) (N : Scheme.Model Nat) (u : α) := Scheme.assigned N (d.key u)

include m
theorem test (u : α) (B : Scheme.F 1) (e : send d.slots B = (d.word u).pos) (x : Nat) :
    d.picks N u x ↔ ∃ y, same N.mem y x ∧ Scheme.Sat N (cons y Fin.elim0) B := by
  have h : send d.slots (Scheme.atom (n := 1) (d.key u) 0) = send d.slots (wrap B) := by
    rw [spell_wrap d.zero]
    change (d.slots (d.key u+1)).pos 0 = _
    rw [d.entry]
    change exists₁ (both (spell plain (positions 0) equal) (d.word u).pos) = exists₁ (both (spell plain (positions 0) equal) (send d.slots B))
    rw [e]
  exact (d.valid.equivalent h m x).trans (sat_wrap B x)

theorem picks_nil (x : Nat) : d.picks N z x ↔ Seven.Graph.empty N.mem x := by
  rw [d.test m z seedBody (by rw [d.empty, spell_zero d.zero])]
  constructor
  · rintro ⟨y,e,p⟩ a h
    exact (sat_seed _).mp p a (e.2 _ h)
  · exact fun h => ⟨x,.refl ..,(sat_seed _).mpr h⟩

theorem picks_join (E : LeftSubst N.mem) (u v : α) (x : Nat) :
    d.picks N (join u v) x ↔
      ∃ a b, ordered N.mem x a b ∧ d.picks N u a ∧ d.picks N v b := by
  have h := spell_link d.zero (d.entry u) (d.entry v)
  rw [d.test m _ _ (by rw [d.paired]; exact h)]
  constructor
  · rintro ⟨y,e,g⟩
    obtain ⟨a,b,o,p,q⟩ := (sat_link ..).mp g
    exact ⟨a,b,ordered_congr E o e (.refl ..) (.refl ..),p,q⟩
  · exact fun p => ⟨x,.refl ..,(sat_link ..).mpr p⟩

end Dictionary
end SetLogic.Horn.Runtime

/-! Three external sentences require that a name have a value, that this value be
unique and that it admit an internal table. A fourth asserts an internal proof of the
corresponding program fact. -/
namespace SetLogic.Horn.Runtime
open Seven.Graph

def locatedForm : F 1 := .ex (.and (Form.data 0).form (.mem 1 0))

def provedForm (P : Program) : F 1 :=
  .ex (.ex (.ex (.and (Form.verify 2 1 P).form (Form.row 1 3 0).form)))

theorem sat_located {D : Type} (M : Model D) (x : D) :
    Sat M (cons x Fin.elim0) locatedForm ↔ Located M.mem x := by
  rw [locatedForm,Sat]
  apply exists_congr
  intro a
  rw [Sat]
  exact and_congr (holds_data M _ _) Iff.rfl

theorem sat_proved {D : Type} (M : Model D) (x : D) (P : Program) :
    Sat M (cons x Fin.elim0) (provedForm P) ↔ Proved M.mem P x := by
  simp only [provedForm,Sat,Proved]
  exact exists_congr fun A => exists_congr fun R => exists_congr fun h =>
    and_congr (holds_verify M (cons h (cons R (cons A (cons x Fin.elim0)))) 2 1 P)
      (holds_row M _ 1 3 0)

def names (k : Nat) : Scheme.F 0 := .ex (Scheme.atom k 0)
def uniqueName (k : Nat) : Scheme.F 0 :=
  .all (.all (Scheme.imp (Scheme.atom k 1)
    (Scheme.imp (Scheme.atom k 0) (Scheme.original (eqv 1 0)))))
def allNamed (k : Nat) (B : F 1) : Scheme.F 0 :=
  .all (Scheme.imp (Scheme.atom k 0) (Scheme.original B))

variable {α : Type} [Cells α] {Q : α → Prop} {N : Scheme.Model Nat}

def hasName (t : Name α) := exists₁ ((marker t).pos 0)
def uniqueCode (t : Name α) :=
  every (every (either ((marker t).neg 1)
    (either ((marker t).neg 0) (form (eqv (n := 2) 1 0)))))
def allCode (t : Name α) (B : F 1) := every (either ((marker t).neg 0) (form B))

def SoundName (Q : α → Prop) (t : Name α) :=
  Strong Q (hasName t) ∧ Strong Q (uniqueCode t) ∧ Strong Q (allCode t locatedForm)
def NameProof (Q : α → Prop) (t : Name α) (P : Program) := Strong Q (allCode t (provedForm P))

def Identifies (N : Scheme.Model Nat) (X : Nat → Prop) :=
  (∃ x, X x) ∧ (∀ x y, X x → X y → same N.mem x y) ∧ ∀ x, X x → Located N.mem x
def Succeeds (N : Scheme.Model Nat) (X : Nat → Prop) (P : Program) :=
  ∀ x, X x → Proved N.mem P x

theorem true_unique (N : Scheme.Model Nat) (k : Nat) :
    Scheme.TrueIn N (uniqueName k) ↔ ∀ x y, Scheme.assigned N k x → Scheme.assigned N k y →
      same N.mem x y := by
  rw [Scheme.TrueIn,uniqueName,Scheme.Sat]
  apply forall_congr'
  intro x
  rw [Scheme.Sat]
  apply forall_congr'
  intro y
  rw [Scheme.sat_imp,Scheme.sat_imp,Scheme.sat_original]
  exact imp_congr Iff.rfl (imp_congr Iff.rfl (Seven.holds_same (Scheme.forget N) _ 1 0))

theorem true_named (N : Scheme.Model Nat) (k : Nat) (B : F 1) :
    Scheme.TrueIn N (allNamed k B) ↔
    ∀ x, Scheme.assigned N k x → Sat (Scheme.forget N) (cons x Fin.elim0) B := by
  rw [Scheme.TrueIn,allNamed,Scheme.Sat]
  apply forall_congr'
  intro x
  rw [Scheme.sat_imp,Scheme.sat_original]
  rfl

namespace Dictionary
variable (d : Dictionary Q)

theorem existence (u : α) : send d.slots (names (d.key u)) = hasName (d.word u) := by
  rw [names,send_some]
  change exists₁ ((d.slots _).pos 0) = _
  rw [d.entry]
  rfl

theorem only (u : α) : send d.slots (uniqueName (d.key u)) = uniqueCode (d.word u) := by
  rw [uniqueName,send_every,send_every]
  change every (every (either ((d.slots (d.key u+1)).neg 1)
    (either ((d.slots (d.key u+1)).neg 0)
      (send d.slots (Scheme.original (eqv (n := 2) 1 0)))))) = _
  rw [d.entry,send_original _ d.zero]
  rfl

theorem all (u : α) (B : F 1) :
    send d.slots (allNamed (d.key u) B) = allCode (d.word u) B := by
  rw [allNamed,send_every]
  change every (either ((d.slots (d.key u+1)).neg 0) (send d.slots (Scheme.original B))) = _
  rw [d.entry,send_original _ d.zero]
  rfl

end Dictionary
end SetLogic.Horn.Runtime

/-! Transfer the consequences of these four sentences in all compatible models back
into the original program. The predicates on codes on the left are the ones used for
induction in the ambient model. -/
namespace SetLogic.Horn.Runtime.Dictionary
variable {α : Type} [Cells α] {Q : α → Prop} {N : Scheme.Model Nat}
  (d : Dictionary Q) {u : α} {P : Program}

theorem assigned_value (g : SoundName Q (d.word u))
    (m : Scheme.Models N (Assumptions d.slots Q)) : Identifies N (d.picks N u) := by
  rw [SoundName,← d.existence,← d.only,← d.all] at g
  have a := m (C := names (d.key u)) g.1
  have b := m (C := uniqueName (d.key u)) g.2.1
  have c := m (C := allNamed (d.key u) locatedForm) g.2.2
  exact ⟨a,(true_unique N _).mp b,fun x h =>
    (sat_located _ _).mp ((true_named N _ _).mp c x h)⟩

theorem sound_value
    (e : ∀ N : Scheme.Model Nat, Scheme.Models N (Assumptions d.slots Q) →
      Identifies N (d.picks N u)) : SoundName Q (d.word u) := by
  rw [SoundName,← d.existence,← d.only,← d.all]
  exact ⟨d.valid.strong_of_models fun N h => (e N h).1,
    d.valid.strong_of_models fun N h => (true_unique N _).mpr (e N h).2.1,
    d.valid.strong_of_models fun N h => (true_named N _ _).mpr fun x g =>
      (sat_located _ _).mpr ((e N h).2.2 x g)⟩

theorem assigned_proof (g : NameProof Q (d.word u) P)
    (m : Scheme.Models N (Assumptions d.slots Q)) : Succeeds N (d.picks N u) P := by
  rw [NameProof,← d.all] at g
  have h := m (C := allNamed (d.key u) (provedForm P)) g
  exact fun x hx => (sat_proved _ _ P).mp ((true_named N _ _).mp h x hx)

theorem sound_proof
    (e : ∀ N : Scheme.Model Nat, Scheme.Models N (Assumptions d.slots Q) →
      Succeeds N (d.picks N u) P) : NameProof Q (d.word u) P := by
  rw [NameProof,← d.all]
  exact d.valid.strong_of_models fun N h => (true_named N _ _).mpr fun x g =>
    (sat_proved _ _ P).mpr (e N h x g)

end SetLogic.Horn.Runtime.Dictionary

/-! Interpret the empty set and pairing in every compatible model. If the two
coordinates have unique values, the combined name passes the same three tests, without
any extra induction scheme for names in that model. -/
namespace SetLogic.Horn.Runtime.Dictionary
open Seven.Graph
variable {u : Site} {P : Program} (d : Dictionary (Element.accepted u P))

abbrev Allowed (d : Dictionary (Element.accepted u P)) (N : Scheme.Model Nat) :=
  Scheme.Models N (Assumptions d.slots (Element.accepted u P))

def Adequate (d : Dictionary (Element.accepted u P)) (x : Element u) :=
  SoundName (Element.accepted u P) (d.word x)

theorem empty_ok (p : Rules.common ⊆ P) : d.Adequate z := by
  apply d.sound_value
  intro N h
  have k := model_kp p d.valid d.zero h
  let S := modelStock k
  refine ⟨⟨_,(d.picks_nil h _).mpr S.void⟩,fun x y hx hy =>
    empty_same ((d.picks_nil h _).mp hx) ((d.picks_nil h _).mp hy),?_⟩
  intro x hx
  obtain ⟨a,g,v⟩ := S.located_zero
  exact ⟨a,g,S.ext (empty_same S.void ((d.picks_nil h _).mp hx)) v⟩

theorem join_ok (p : Rules.common ⊆ P) {a b : Element u} (f : d.Adequate a)
    (g : d.Adequate b) : d.Adequate (join a b) := by
  apply d.sound_value
  intro N h
  have k := model_kp p d.valid d.zero h
  let S := modelStock k
  have E : LeftSubst N.mem := S.ext
  obtain ⟨⟨x,hx⟩,fx,dx⟩ := d.assigned_value f h
  obtain ⟨⟨y,hy⟩,fy,dy⟩ := d.assigned_value g h
  refine ⟨⟨_,(d.picks_join h E _ _ _).mpr ⟨x,y,S.paired _ _,hx,hy⟩⟩,?_,?_⟩
  · intro c t hc ht
    obtain ⟨_,_,e,h₁,h₂⟩ := (d.picks_join h E _ _ _).mp hc
    obtain ⟨_,_,o,g₁,g₂⟩ := (d.picks_join h E _ _ _).mp ht
    exact ordered_same E e o (fx _ _ h₁ g₁) (fy _ _ h₂ g₂)
  · intro c hc
    obtain ⟨r,s,e,h₁,h₂⟩ := (d.picks_join h E _ _ _).mp hc
    obtain ⟨A,d,v⟩ := Located.join k S (dx r h₁) (dy s h₂)
    exact ⟨A,d,E (ordered_same E (S.paired _ _) e (.refl ..) (.refl ..)) v⟩

end SetLogic.Horn.Runtime.Dictionary

/-! If all arguments have valid names, each rule turns internal proofs of its premises
into an internal proof of its conclusion. The tuple of parameters has the arity of
that rule. -/
namespace SetLogic.Horn.Runtime.Dictionary
open Seven.Graph
variable {u : Site} {P : Program} (d : Dictionary (Element.accepted u P))

def Written (d : Dictionary (Element.accepted u P)) (x : Element u) :=
  NameProof (Element.accepted u P) (d.word x) P

theorem with_values {N : Scheme.Model Nat} (h : d.Allowed N)
    (S : Stock (Scheme.forget N).mem) {k : Nat} {v : Fin k → Element u} {x : Fin k → Nat}
    (g : ∀ i, d.picks N (v i) (x i)) (a : Pat k) :
    d.picks N (applyPat v a) (S.value x a) := by
  induction a with
  | var i => exact g i
  | nil => exact (d.picks_nil h _).mpr S.void
  | join a b l r => exact (d.picks_join h S.ext _ _ _).mpr ⟨_,_,S.paired _ _,l,r⟩

theorem pays (p : Rules.common ⊆ P) (good : ∀ x, d.Adequate x) : closed d.Written P := by
  intro c hc v args
  apply d.sound_proof
  intro N h
  have k := model_kp p d.valid d.zero h
  let S := modelStock k
  have g := fun i => d.assigned_value (good (v i)) h
  let x := fun i => Classical.choose (g i).1
  have reps : ∀ i, d.picks N (v i) (x i) := fun i => Classical.choose_spec (g i).1
  have pc := internal_rule k S c hc x
    (fun i => (g i).2.2 _ (reps i))
    (fun t ht => d.assigned_proof (args t ht) h _ (d.with_values h S reps t))
  intro y hy
  exact pc.congr S.ext ((d.assigned_value (good _) h).2.1 _ _
    (d.with_values h S reps c.out) hy)

end SetLogic.Horn.Runtime.Dictionary

/-! The name of a fixed standard final term takes us from its internal code back to
the original sentence. To apply this fact, construct the names in the ambient model,
verify them and establish Written by induction on certificate height. -/
namespace SetLogic.Horn.Runtime.Dictionary
open Seven.Graph
variable {u : Site} {P : Program} (d : Dictionary (Element.accepted u P))

theorem standard_value {N : Scheme.Model Nat} (h : d.Allowed N)
    (k : KPRules (Scheme.forget N)) (w : Word) {x : Nat}
    (t : d.picks N (literal w) x) : represents N.mem x w := by
  induction w generalizing x with
  | var i => exact Fin.elim0 i
  | nil => exact (d.picks_nil h _).mp t
  | join a b l r =>
    obtain ⟨y,z,o,g,f⟩ := (d.picks_join h (modelStock k).ext (literal a) (literal b) x).mp t
    exact ⟨y,z,o,l g,r f⟩

theorem success (p : Rules.common ⊆ P) (good : ∀ x, d.Adequate x)
    (w : Word) (a : d.Written (literal w)) :
    TrueIn u.M (box P (Form.success P w)) := by
  have t : Strong (Element.accepted u P) (send d.slots (Scheme.original (Form.success P w))) := by
    apply d.valid.strong_of_models
    intro N h
    apply (Scheme.true_original _ _).mpr
    obtain ⟨x,hx⟩ := (d.assigned_value (good (literal w)) h).1
    obtain ⟨_,_,_,g,e⟩ := d.assigned_proof a h x hx
    have k := model_kp p d.valid d.zero h
    exact success_of_row k g e (d.standard_value h k w hx)
  rw [send_original _ d.zero] at t
  apply (Element.standard u P _).mp
  simp only [literal,Raw.target,Raw.seq,Raw.derive,Raw.fact,Raw.z,applyPat,inst_lit,inst_form]
  exact t _ d.valid.zeroNat

theorem positive_introspection (p : Rules.common ⊆ P) (good : ∀ x, d.Adequate x)
    (lift : ∀ x, Element.accepted u P x → d.Written x)
    (C : F 0) (e : TrueIn u.M (box P C)) : TrueIn u.M (box P (box P C)) :=
  d.success p good (Raw.target [C]) (lift _ ((Element.standard u P _).mpr e))

end SetLogic.Horn.Runtime.Dictionary

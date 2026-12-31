module

public import IIR.Judgments.Contradiction

@[expose] public section

set_option autoImplicit false

/-!
# One recursively Mahlo set and finitely many admissible sets above it

This module works in the pure membership language. A single axiom names one
set satisfying a given finite KPM table and requires an externally specified
finite sequence of transitive admissible sets above that very set. A fixed KP
table suffices at the higher levels. There is no axiom of a uniform internal
sequence and no demand that all admissible sets in the universe be comparable.
-/
namespace Stratification
open SetLogic IIR IIR.RecursiveMahlo

namespace Finite
variable {D : Type} {M : Model D} {n : Nat}

/-- The first set satisfies `L`, and each new set above it satisfies `P`. -/
def tower (L : Part) (P : Fragment) : Nat → F 1
  | 0 => insidePart 0 L
  | k+1 => .and (inside 0 P) (bex 0 (ren (fun _ => 0) (tower L P k)))

def demandAbove (k : Nat) (L : Part) (P : Fragment) : F 0 :=
  .ex (tower L P k)

inductive Theory : AxSet where
  | base {a : F 0} : KP a → Theory a
  | top (k : Nat) (L : Part) (P : Fragment) : Theory (demandAbove k L P)

/-- A fixed upper limit on the number of sets above the bottom set. -/
inductive AtMost (n : Nat) : AxSet where
  | base {a : F 0} : KP a → AtMost n a
  | top {k : Nat} (bound : k ≤ n) (L : Part) (P : Fragment) : AtMost n (demandAbove k L P)

def Tower (M : Model D) (B A : D → Prop) : Nat → D → Prop
  | 0, x => B x
  | k+1, x => A x ∧ ∃ y, M.mem y x ∧ Tower M B A k y

theorem readTower (L : Part) (P : Fragment) (k : Nat) (x : D) :
    Sat M (one x) (tower L P k) ↔
      Tower M (fun y => supports M y L) (fun y => Interior M y P) k x := by
  induction k generalizing x with
  | zero => exact read_part 0 _ _
  | succ k ih =>
    rw [tower,Sat,sat_inside,sat_bex,Tower]
    refine and_congr_right' (exists_congr fun y => and_congr_right' ?_)
    rw [sat_ren]
    have e : cons y (one x) ∘ (fun _ : Fin 1 => 0) = one y :=
      funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [e,ih]

theorem read (k : Nat) (L : Part) (P : Fragment) :
    TrueIn M (demandAbove k L P) ↔
      ∃ x, Tower M (fun y => supports M y L) (fun y => Interior M y P) k x :=
  exists_congr (readTower L P k)

theorem boundedTower (L : Part) (P : Fragment) (k : Nat) : Matrix (tower L P k) := by
  induction k with
  | zero => exact bounded _ _
  | succ k h => exact .both (matrix_inside ..) (.some (h.rename _))

theorem pure {a : F 0} (c : Theory a) : Pure a := by
  cases c with
  | base h => exact h.pure
  | top k L P => exact .some (boundedTower L P k).pure

theorem Tower.map {B A B' A' : D → Prop} {k : Nat} {x : D}
    (fb : ∀ x, B x → B' x) (fa : ∀ x, A x → A' x)
    (t : Tower M B A k x) : Tower M B' A' k x := by
  induction k generalizing x with
  | zero => exact fb x t
  | succ k ih =>
    obtain ⟨p,y,i,u⟩ := t
    exact ⟨fa x p,y,i,ih u⟩

theorem Tower.shorten {B A : D → Prop} {k l : Nat} {x : D}
    (t : Tower M B A k x) (h : l ≤ k) : ∃ y, Tower M B A l y := by
  induction k generalizing x with
  | zero => exact ⟨x, (Nat.eq_zero_of_le_zero h).symm ▸ t⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact ⟨x,t⟩
    · obtain ⟨_,y,_,u⟩ := t
      exact ih u (Nat.le_of_lt_succ lt)

theorem characterize (e : Extensional M) (k : Nat) :
    Models M (AtMost k) ↔ Models M KP ∧ ∃ x, Tower M (mahlo M) (admissible M) k x := by
  constructor
  · intro a
    have b : Models M KP := fun _ h => a (.base h)
    have u := (kp_rules _).mp b
    obtain ⟨x,t⟩ := (read ..).mp (a (.top (Nat.le_refl k) fixedPart Seven.table))
    exact ⟨b,x,Tower.map (fun _ p => (domain_iff u e).mp (sufficient p))
      (fun _ p => ⟨p.trans,Seven.all_KP u e p⟩) t⟩
  · rintro ⟨b,x,t⟩ a h
    cases h with
    | base g => exact b g
    | top h L P =>
      obtain ⟨d,r⟩ := Tower.shorten t h
      exact (read ..).mpr ⟨d,Tower.map (fun _ a => mahlo.supports a)
        (fun _ a => a.interior P) r⟩

end Finite
end Stratification

/-!
# Bounded separation as a finite operation

All four separation instances in the seven-entry table fit three external
parameters. Arguments are drawn from one input set. The bound on the family
of outputs uses four ordinary bounded collections and three unions.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

abbrev Cut := Expr 4

def slice (c : Cut) (M : Model D) (y u i j k : D) :=
  (∀ z, M.mem z y → M.mem z u ∧ Sat M (cons z (cons i (cons j (cons k Fin.elim0)))) c.form) ∧
  ∀ z, M.mem z u → Sat M (cons z (cons i (cons j (cons k Fin.elim0)))) c.form → M.mem z y

def dEval (c : Cut) {a b g d : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index g) (l : Formula.Index d) : Defines .bounded (n := n)
    (fun D M ρ => Sat M (cons (a D M ρ) (cons (b D M ρ)
      (cons (g D M ρ) (cons (d D M ρ) Fin.elim0)))) c.form) := by
  have v : Defines .bounded (n := 4) (fun _ M ρ => Sat M ρ c.form) :=
    ⟨_,c.cert,fun _ _ _ => Iff.rfl⟩
  refine (v.place (cons i.pos (cons j.pos (cons k.pos (cons l.pos Fin.elim0))))).change ?_
  intro D M _ ρ
  rw [i.read,j.read,k.read,l.read]
  have h : ρ ∘ cons i.pos (cons j.pos (cons k.pos (cons l.pos Fin.elim0))) =
      cons (ρ i.pos) (cons (ρ j.pos) (cons (ρ k.pos) (cons (ρ l.pos) Fin.elim0))) := by
    funext t
    cases t using Fin.cases with
    | zero => rfl
    | succ t =>
      cases t using Fin.cases with
      | zero => rfl
      | succ t =>
        cases t using Fin.cases with
        | zero => rfl
        | succ t =>
          cases t using Fin.cases with
          | zero => rfl
          | succ t => exact Fin.elim0 t
  rw [h]

def dSlice (c : Cut) : Defines .bounded (n := 5)
    (fun _ M ρ => slice c M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4)) := by
  unfold slice
  repeat' first | apply dEval | formula_step

def onSlice (c : Cut) {a b g d f : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (k : Formula.Index g) (l : Formula.Index d) (s : Formula.Index f) :
    Defines .bounded (n := n) (fun D M ρ =>
      slice c M (a D M ρ) (b D M ρ) (g D M ρ) (d D M ρ) (f D M ρ)) :=
  at5 (P := fun _ => slice c) (dSlice c) i j k l s

def Capped (c : Cut) (M : Model D) (X Y : D) :=
  ∀ k, M.mem k X → ∀ j, M.mem j X → ∀ i, M.mem i X →
    ∀ u, M.mem u X → ∃ y, M.mem y Y ∧ slice c M y u i j k

def CutOf (c : Cut) (M : Model D) (X y : D) :=
  ∃ k, M.mem k X ∧ ∃ j, M.mem j X ∧ ∃ i, M.mem i X ∧
    ∃ u, M.mem u X ∧ slice c M y u i j k

def dCapped (c : Cut) : Defines .bounded (n := 2) (fun _ M ρ => Capped c M (ρ 0) (ρ 1)) := by
  unfold Capped
  repeat' first | apply onSlice | formula_step

def dCutOf (c : Cut) : Defines .bounded (n := 2) (fun _ M ρ => CutOf c M (ρ 0) (ρ 1)) := by
  unfold CutOf
  repeat' first | apply onSlice | formula_step

def dOne (c : Cut) : Defines .bounded (n := 5)
    (fun _ M ρ => ∀ u, M.mem u (ρ 4) → ∃ y, M.mem y (ρ 0) ∧
      slice c M y u (ρ 1) (ρ 2) (ρ 3)) := by
  repeat' first | apply onSlice | formula_step

def dTwo (c : Cut) : Defines .bounded (n := 4)
    (fun _ M ρ => ∀ i, M.mem i (ρ 3) → ∀ u, M.mem u (ρ 3) →
      ∃ y, M.mem y (ρ 0) ∧ slice c M y u i (ρ 1) (ρ 2)) := by
  repeat' first | apply onSlice | formula_step

def dThree (c : Cut) : Defines .bounded (n := 3)
    (fun _ M ρ => ∀ j, M.mem j (ρ 2) → ∀ i, M.mem i (ρ 2) → ∀ u, M.mem u (ρ 2) →
      ∃ y, M.mem y (ρ 0) ∧ slice c M y u i j (ρ 1)) := by
  repeat' first | apply onSlice | formula_step

theorem unique (e : Extensional M) {c : Cut} {x y u i j k : D}
    (p : slice c M x u i j k) (q : slice c M y u i j k) : x = y := by
  apply e
  intro z
  exact ⟨fun h => (p.1 z h).elim (q.2 z),fun h => (q.1 z h).elim (p.2 z)⟩

theorem bound (K : KPRules M) (e : Extensional M) (c : Cut) (X : D) :
    ∃ Y, Capped c M X Y := by
  have single (i j k u : D) : ∃ y, slice c M y u i j k := by
    obtain ⟨y,q⟩ := K.sep c.form c.cert (cons i (cons j (cons k Fin.elim0))) u
    exact ⟨y,fun z => (q z).mp,fun z a b => (q z).mpr ⟨a,b⟩⟩
  have one (i j k : D) : ∃ s, ∀ u, M.mem u X → ∃ y, M.mem y s ∧ slice c M y u i j k :=
    (dSlice c).col K e (cons i (cons j (cons k Fin.elim0))) X fun u _ => single i j k u
  have two (j k : D) : ∃ s, ∀ i, M.mem i X → ∀ u, M.mem u X →
      ∃ y, M.mem y s ∧ slice c M y u i j k := by
    obtain ⟨S,f⟩ := (dOne c).col K e (cons j (cons k (cons X Fin.elim0))) X
      (fun i _ => one i j k)
    obtain ⟨s,g⟩ := K.union S
    refine ⟨s,fun i hi u hu => ?_⟩
    obtain ⟨r,a,b⟩ := f i hi
    obtain ⟨y,m,h⟩ := b u hu
    exact ⟨y,g r a y m,h⟩
  have three (k : D) : ∃ s, ∀ j, M.mem j X → ∀ i, M.mem i X → ∀ u, M.mem u X →
      ∃ y, M.mem y s ∧ slice c M y u i j k := by
    obtain ⟨S,f⟩ := (dTwo c).col K e (cons k (cons X Fin.elim0)) X (fun j _ => two j k)
    obtain ⟨s,g⟩ := K.union S
    refine ⟨s,fun j hj i hi u hu => ?_⟩
    obtain ⟨r,a,b⟩ := f j hj
    obtain ⟨y,m,h⟩ := b i hi u hu
    exact ⟨y,g r a y m,h⟩
  obtain ⟨S,f⟩ := (dThree c).col K e (cons X Fin.elim0) X (fun k _ => three k)
  obtain ⟨s,g⟩ := K.union S
  refine ⟨s,fun k hk j hj i hi u hu => ?_⟩
  obtain ⟨r,a,b⟩ := f k hk
  obtain ⟨y,m,h⟩ := b j hj i hi u hu
  exact ⟨y,g r a y m,h⟩

theorem Capped.holds {c : Cut} {X Y y : D} (e : Extensional M) (q : Capped c M X Y)
    (u : CutOf c M X y) : M.mem y Y := by
  obtain ⟨k,hk,j,hj,i,hi,a,ha,v⟩ := u
  obtain ⟨z,m,w⟩ := q k hk j hj i hi a ha
  exact (unique e w v) ▸ m

theorem CutOf.up {c : Cut} {X Y y : D} (s : sub M.mem X Y) (t : CutOf c M X y) :
    CutOf c M Y y := by
  obtain ⟨k,hk,j,hj,i,hi,a,ha,v⟩ := t
  exact ⟨k,s _ hk,j,s _ hj,i,s _ hi,a,s _ ha,v⟩

end Stratification.Hierarchy

/-!
# One step of the hierarchy

The step adds the old set as an element. It need not be monotone for ordinary
inclusion. Instead we will compare levels using containment of whole steps.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

def pad (c : Expr n) (f : Ren n 4) : Cut := ⟨ren f c.form,c.cert.rename f⟩

def cPair := pad sPair (cons 0 (cons 1 (cons 2 Fin.elim0)))
def cUnion := pad sUnion (cons 0 (cons 1 Fin.elim0))
def cRow := pad sRow (cons 0 (cons 1 Fin.elim0))
def cPack := sPack

def Allowed (c : Cut) := c = cPair ∨ c = cUnion ∨ c = cRow ∨ c = cPack

def Next (M : Model D) (w X y : D) : Prop :=
  M.mem y X ∨ y = X ∨ M.mem y w ∨ y = w ∨
  CutOf cPair M X y ∨ CutOf cUnion M X y ∨ CutOf cRow M X y ∨ CutOf cPack M X y

def Covers (M : Model D) (w X Y : D) : Prop :=
  sub M.mem X Y ∧ M.mem X Y ∧ sub M.mem w Y ∧ M.mem w Y ∧
  Capped cPair M X Y ∧ Capped cUnion M X Y ∧ Capped cRow M X Y ∧ Capped cPack M X Y

def onCutOf (c : Cut) {a b : Val n} (i : Formula.Index a) (j : Formula.Index b) :
    Defines .bounded (n := n) (fun D M ρ => CutOf c M (a D M ρ) (b D M ρ)) :=
  at2 (P := fun _ => CutOf c) (dCutOf c) i j

def onCapped (c : Cut) {a b : Val n} (i : Formula.Index a) (j : Formula.Index b) :
    Defines .bounded (n := n) (fun D M ρ => Capped c M (a D M ρ) (b D M ρ)) :=
  at2 (P := fun _ => Capped c) (dCapped c) i j

def dNext : Defines .bounded (n := 3) (fun _ M ρ => Next M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Next
  repeat' first | apply onCutOf | formula_step

def dCovers : Defines .bounded (n := 3) (fun _ M ρ => Covers M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Covers sub
  repeat' first | apply onCapped | formula_step

def onNext {a b c : Val n} (i : Formula.Index a) (j : Formula.Index b) (k : Formula.Index c) :
    Defines .bounded (n := n) (fun D M ρ => Next M (a D M ρ) (b D M ρ) (c D M ρ)) :=
  at3 (P := fun _ => Next) dNext i j k

def onCovers {a b c : Val n} (i : Formula.Index a) (j : Formula.Index b) (k : Formula.Index c) :
    Defines .bounded (n := n) (fun D M ρ => Covers M (a D M ρ) (b D M ρ) (c D M ρ)) :=
  at3 (P := fun _ => Covers) dCovers i j k

variable {w X Y Z u v : D} {c : Cut}

theorem Next.cut (h : Allowed c) (a : CutOf c M X u) : Next M w X u := by
  refine .inr (.inr (.inr (.inr ?_)))
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr a))

theorem Covers.elim (e : Extensional M) (q : Covers M w X Y)
    (p : Next M w X u) : M.mem u Y := by
  obtain ⟨f,x,g,y,t,r,s,l⟩ := q
  rcases p with h|rfl|h|rfl|h|h|h|h
  · exact f _ h
  · exact x
  · exact g _ h
  · exact y
  · exact t.holds e h
  · exact r.holds e h
  · exact s.holds e h
  · exact l.holds e h

theorem Covers.into (p : Covers M w X Y) (s : sub M.mem Y Z) : Covers M w X Z := by
  have up {c} (p : Capped c M X Y) : Capped c M X Z := by
    intro k hk j hj i hi u hu
    obtain ⟨y,m,f⟩ := p k hk j hj i hi u hu
    exact ⟨y,s _ m,f⟩
  obtain ⟨f,x,g,y,t,r,i,l⟩ := p
  exact ⟨fun a m => s _ (f a m),s _ x,fun a m => s _ (g a m),s _ y,
    up t,up r,up i,up l⟩

theorem coverage (K : KPRules M) (e : Extensional M)
    (h : ∀ u, Next M w X u → M.mem u Y) : Covers M w X Y := by
  have q {c} (p : Allowed c) : Capped c M X Y := by
    obtain ⟨W,t⟩ := bound K e c X
    intro k hk j hj i hi u hu
    obtain ⟨y,_,g⟩ := t k hk j hj i hi u hu
    exact ⟨y,h y (Next.cut p ⟨k,hk,j,hj,i,hi,u,hu,g⟩),g⟩
  exact ⟨fun a m => h a (.inl m),h X (.inr (.inl rfl)),fun a m => h a (.inr (.inr (.inl m))),
    h w (.inr (.inr (.inr (.inl rfl)))),q (.inl rfl),q (.inr (.inl rfl)),
    q (.inr (.inr (.inl rfl))),q (.inr (.inr (.inr rfl)))⟩

theorem subcut (p : CutOf c M X u) (t : Transitive M X) (h : M.mem v u) :
    M.mem v X := by
  obtain ⟨_,_,_,_,_,_,a,b,f⟩ := p
  exact t b (f.1 _ h).1

theorem Next.trans (p : Next M w X u) (tx : Transitive M X)
    (tw : Transitive M w) (h : M.mem v u) : Next M w X v := by
  rcases p with a|rfl|a|rfl|a|a|a|a
  · exact .inl (tx a h)
  · exact .inl h
  · exact .inr (.inr (.inl (tw a h)))
  · exact .inr (.inr (.inl h))
  all_goals exact .inl (subcut a tx h)

theorem envelope (K : KPRules M) (e : Extensional M) (w X : D) :
    ∃ H, ∀ Y, M.mem Y X → ∀ u, Next M w Y u → M.mem u H := by
  obtain ⟨U,l⟩ := K.union X
  obtain ⟨A,g⟩ := union_two (kp_valid K) e U X
  obtain ⟨B,t⟩ := union_two (kp_valid K) e w A
  obtain ⟨C,i,m,_⟩ := add (kp_valid K) e B w
  obtain ⟨D₁,d₁⟩ := bound K e cPair U
  obtain ⟨D₂,d₂⟩ := bound K e cUnion U
  obtain ⟨D₃,d₃⟩ := bound K e cRow U
  obtain ⟨D₄,d₄⟩ := bound K e cPack U
  obtain ⟨F,r⟩ := union_two (kp_valid K) e D₁ D₂
  obtain ⟨G,s⟩ := union_two (kp_valid K) e D₃ D₄
  obtain ⟨E,b⟩ := union_two (kp_valid K) e F G
  obtain ⟨H,f⟩ := union_two (kp_valid K) e C E
  refine ⟨H,fun Y a u o => (f u).mpr ?_⟩
  rcases o with p|rfl|p|rfl|p|p|p|p
  · exact .inl (i _ ((t _).mpr (.inr ((g _).mpr (.inl (l _ a _ p))))))
  · exact .inl (i _ ((t _).mpr (.inr ((g _).mpr (.inr a)))))
  · exact .inl (i _ ((t _).mpr (.inl p)))
  · exact .inl m
  · exact .inr ((b _).mpr (.inl ((r _).mpr (.inl (d₁.holds e (p.up (l _ a)))))))
  · exact .inr ((b _).mpr (.inl ((r _).mpr (.inr (d₂.holds e (p.up (l _ a)))))))
  · exact .inr ((b _).mpr (.inr ((s _).mpr (.inl (d₃.holds e (p.up (l _ a)))))))
  · exact .inr ((b _).mpr (.inr ((s _).mpr (.inr (d₄.holds e (p.up (l _ a)))))))

end Stratification.Hierarchy

/-!
# Bounded records for the hierarchy

A row for x covers the entire next step of a row for each y in x. Each member
of the result is justified by such a row. No global totality or uniqueness
test occurs in the record. Both clauses persist under expansion of the table.
-/
namespace Stratification.Hierarchy
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

def Rule (M : Model D) (w R x a : D) :=
  (∀ y, M.mem y x → ∃ b, M.mem b a ∧ row M.mem R y b ∧ Covers M w b a) ∧
  (∀ z, M.mem z a → ∃ y, M.mem y x ∧ ∃ b, M.mem b a ∧ row M.mem R y b ∧ Next M w b z)

def Register (M : Model D) (w R : D) := Rows M.mem R (Rule M w R)
def Works (M : Model D) (w x R : D) := Register M w R ∧ ∃ a, row M.mem R x a
def Stage (M : Model D) (w x a : D) := ∃ R, Register M w R ∧ row M.mem R x a

def dRule : Defines .bounded (n := 4)
    (fun _ M ρ => Rule M (ρ 3) (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Rule
  repeat' first | apply onCovers | apply onNext | apply dRow | formula_step

def dRegister : Defines .bounded (n := 2) (fun _ M ρ => Register M (ρ 0) (ρ 1)) := by
  unfold Register Rows
  apply Defines.ball (Formula.Index.var 1)
  unfold enter
  change Defines .bounded (fun _ M ρ => parts M.mem (ρ 0) (Rule M (ρ 1) (ρ 2)))
  apply dParts (Formula.Index.var 0)
  exact dRule.place (cons 0 (cons 2 (cons 6 (cons 5 Fin.elim0))))

def onRegister {a b : Val n} (i : Formula.Index a) (j : Formula.Index b) :
    Defines .bounded (n := n) (fun D M ρ => Register M (a D M ρ) (b D M ρ)) :=
  at2 (P := fun _ => Register) dRegister i j

def dWorks : Defines .bounded (n := 3) (fun _ M ρ => Works M (ρ 2) (ρ 1) (ρ 0)) := by
  let p : Rel 3 := fun _ M ρ => Register M (ρ 2) (ρ 0) ∧
      ∃ s, M.mem s (ρ 0) ∧ parts M.mem s (fun x _ => x = ρ 1)
  have d : Defines .bounded p := by
    unfold p
    repeat' first | apply onRegister | apply dParts | unfold unpacked | formula_step
  refine d.change (fun M _ ρ => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨s,h,x,a,e,rfl⟩
    exact ⟨a,s,h,e⟩
  · rintro ⟨a,s,h,e⟩
    exact ⟨s,h,_,a,e,rfl⟩

def dStage : Defines .unbounded (n := 3) (fun _ M ρ => Stage M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Stage
  apply Defines.ex
  apply Defines.weaken
  repeat' first | apply onRegister | apply dRow | formula_step

def onStage {a b c : Val n} (i : Formula.Index a) (j : Formula.Index b) (k : Formula.Index c) :
    Defines .unbounded (n := n) (fun D M ρ => Stage M (a D M ρ) (b D M ρ) (c D M ρ)) :=
  at3 (P := fun _ => Stage) dStage i j k

def dChosen : Defines .bounded (n := 3)
    (fun _ M ρ => ∃ R, M.mem R (ρ 1) ∧ Register M (ρ 2) R ∧ M.mem (ρ 0) R) := by
  repeat' first | apply onRegister | formula_step

def dAttach : Defines .bounded (n := 5)
    (fun _ M ρ => ∃ y, M.mem y (ρ 1) ∧ ∃ b, M.mem b (ρ 2) ∧
      row M.mem (ρ 3) y b ∧ Next M (ρ 4) b (ρ 0)) := by
  repeat' first | apply dRow | apply onNext | formula_step

def dTotal : Defines .unbounded (n := 2)
    (fun _ M ρ => ∃ R, Works M (ρ 1) (ρ 0) R) := by
  apply Defines.ex
  exact dWorks.weaken

variable {R S w x y b a : D}

theorem Rule.up (h : Rule M w R x a) (inc : sub M.mem R S) : Rule M w S x a := by
  constructor
  · intro y m
    obtain ⟨b,t,u,v⟩ := h.1 y m
    exact ⟨b,t,u.up inc,v⟩
  · intro z m
    obtain ⟨y,t,b,l,u,v⟩ := h.2 z m
    exact ⟨y,t,b,l,u.up inc,v⟩

theorem Stage.children (e : Extensional M) (t : Stage M w x a) (m : M.mem y x) :
    ∃ b, Stage M w y b ∧ Covers M w b a := by
  obtain ⟨R,r,h⟩ := t
  obtain ⟨b,_,f,p⟩ := (Rows.elim r e h).1 _ m
  exact ⟨b,⟨R,r,f⟩,p⟩

theorem Stage.origins (e : Extensional M) (t : Stage M w x a) (m : M.mem y a) :
    ∃ z, M.mem z x ∧ ∃ b, Stage M w z b ∧ Next M w b y := by
  obtain ⟨R,r,h⟩ := t
  obtain ⟨z,f,b,_,g,p⟩ := (Rows.elim r e h).2 _ m
  exact ⟨z,f,b,⟨R,r,g⟩,p⟩

variable (K : KPRules M) (e : Extensional M)
include K e

theorem gather (w W : D) : ∃ R, Register M w R ∧
    ∀ S, M.mem S W → Register M w S → sub M.mem S R := by
  obtain ⟨U,u⟩ := K.union W
  obtain ⟨R,f⟩ := dChosen.sep K e (cons W (cons w Fin.elim0)) U
  have inc : ∀ S, M.mem S W → Register M w S → sub M.mem S R :=
    fun S s g t b => (f t).mpr ⟨u S s t b,S,s,g,b⟩
  refine ⟨R,?_,inc⟩
  intro t b
  obtain ⟨_,S,s,g,v⟩ := (f t).mp b
  obtain ⟨x,y,p,l⟩ := g t v
  exact ⟨x,y,p,l.up (inc S s g)⟩

theorem localRule (w R x : D)
    (q : ∀ y, M.mem y x → ∃ b, row M.mem R y b) :
    ∃ a, Rule M w R x a := by
  obtain ⟨U,u⟩ := Origin.output K e R
  obtain ⟨H,h⟩ := envelope K e w U
  obtain ⟨a,g⟩ := dAttach.sep K e (cons x (cons U (cons R (cons w Fin.elim0)))) H
  have recv (y : D) (m : M.mem y x) (b : D) (r : row M.mem R y b) :
      Covers M w b a := by
    have l := (u b).mpr ⟨y,r⟩
    exact coverage K e fun t j => (g t).mpr ⟨h b l t j,y,m,b,l,r,j⟩
  refine ⟨a,?_,?_⟩
  · intro y m
    obtain ⟨b,p⟩ := q y m
    exact ⟨b,(recv y m b p).2.1,p,recv y m b p⟩
  · intro t m
    obtain ⟨_,y,v,b,_,r,j⟩ := (g t).mp m
    exact ⟨y,v,b,(recv y v b r).2.1,r,j⟩

theorem total (w : D) : ∀ x, ∃ S, Works M w x S := by
  apply dTotal.induction K e (cons w Fin.elim0)
  intro x ih
  obtain ⟨W,f⟩ := dWorks.col K e (cons w Fin.elim0) x ih
  obtain ⟨R,r,v⟩ := gather K e w W
  have q : ∀ y, M.mem y x → ∃ b, row M.mem R y b := by
    intro y t
    obtain ⟨S,s,g,b,u⟩ := f y t
    exact ⟨b,u.up (v S s g)⟩
  obtain ⟨a,p⟩ := localRule K e w R x q
  obtain ⟨t,m⟩ := (kp_valid K).make_ordered x a
  obtain ⟨S,j,b,l⟩ := Seven.Recode.add (kp_valid K) e R t
  refine ⟨S,?_,a,t,b,m⟩
  intro z i
  rcases l z i with h|rfl
  · obtain ⟨y,c,u,g⟩ := r z h
    exact ⟨y,c,u,g.up j⟩
  · exact ⟨x,a,m,p.up j⟩

theorem stages (w x : D) : ∃ a, Stage M w x a := by
  obtain ⟨R,h,a,p⟩ := total K e w x
  exact ⟨a,R,h,p⟩

end Stratification.Hierarchy

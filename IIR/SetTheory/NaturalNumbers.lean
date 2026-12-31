module

public import IIR.SetTheory.Recoding

@[expose] public section

set_option autoImplicit false

/-! The least nonzero limit ordinal satisfies Natural. Take the successor to be the
least member of the domain containing the original number and obtain a predecessor by
finding a maximal member. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open PR
variable (K : KPRules M) (e : Extensional M)
include K e

theorem minimal_limit (p : ∃ x, Limit M x) : ∃ w, Omega M w :=
  minimal K e (dLimit .bounded) Fin.elim0 p

theorem smallest {w x : D} (a : Omega M w) (b : Limit M x) :
    w = x ∨ M.mem w x := by
  rcases compare K e w x a.1.1 b.1 with h|h|h
  · exact .inr h
  · exact .inl h
  · exact (a.2 x h b).elim

theorem omega_unique {w v : D} (a : Omega M w) (b : Omega M v) : w = v :=
  (smallest K e a b.1).resolve_right fun h => b.2 w h a.1

theorem first_member {w : D} (a : Limit M w) : ∃ x, M.mem x w ∧ empty M.mem x := by
  have d : Defines .bounded (n := 2) (fun _ M ρ => M.mem (ρ 0) (ρ 1)) := by compile_formula
  obtain ⟨x,h,g⟩ := minimal K e d (cons w Fin.elim0) a.2.1
  exact ⟨x,h,fun y hy => g y hy (a.1.1 _ h _ hy)⟩

theorem adjacent {x y : D} (p : Ordinal M y) (h : M.mem x y)
    (f : ∀ z, M.mem z y → ¬M.mem x z) : Follows M x y := by
  refine ⟨h,fun z t => p.1 _ h _ t,?_⟩
  intro z hz
  exact (compare K e z x (p.lower hz) (p.lower h)).imp_right
    (fun q => q.resolve_right (f z hz))

theorem has_next {w x : D} (a : Limit M w) (h : M.mem x w) :
    ∃ y, M.mem y w ∧ Follows M x y := by
  have d : Defines .bounded (n := 3)
      (fun _ M ρ => M.mem (ρ 0) (ρ 1) ∧ M.mem (ρ 2) (ρ 0)) := by compile_formula
  obtain ⟨y,⟨b,r⟩,l⟩ := minimal K e d (args w x) (a.2.2 x h)
  exact ⟨y,b,adjacent K e (a.1.lower b) r (fun z hz q => l z hz ⟨a.1.1 _ b _ hz,q⟩)⟩

theorem has_prev {w x : D} (a : Omega M w) (h : M.mem x w) :
    empty M.mem x ∨ ∃ y, M.mem y x ∧ Follows M y x := by
  have o := a.1.1.lower h
  by_cases u : ∃ y, M.mem y x
  · right
    apply Classical.byContradiction
    intro none
    refine a.2 x h ⟨o,u,?_⟩
    intro y hy
    apply Classical.byContradiction
    intro no
    exact none ⟨y,hy,adjacent K e o hy (fun z hz hz' => no ⟨z,hz,hz'⟩)⟩
  · exact .inl fun z hz => u ⟨z,hz⟩

theorem natural {w : D} (a : Omega M w) : Natural M w := by
  have o := a.1.1
  exact ⟨fun {_ _} h q => o.1 _ h _ q,fun x hx {_ _} h q => o.2 x hx _ h _ q,
    fun x hx y hy => compare K e x y (o.lower hx) (o.lower hy),
    first_member K e a.1,fun _ hx => has_next K e a.1 hx,fun _ hx => has_prev K e a hx⟩

end SetLogic.Origin

/-! An element may initially have several ordinal labels. Each row must exhibit a
strictly smaller label along membership, with all witnesses in the same table. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

def Covers (M : Model D) (R x a : D) : Prop :=
  ∀ y, M.mem y x → ∃ b, M.mem b a ∧ row M.mem R y b

def Bounds (M : Model D) (R x a : D) := Ordinal M a ∧ Covers M R x a

def Labelled (M : Model D) (R : D) := Rows M.mem R (Bounds M R)

def Shows (M : Model D) (x R : D) := Labelled M R ∧ ∃ a, row M.mem R x a

def Output (M : Model D) (a R : D) := ∃ x, row M.mem R x a

def dBounds : Defines .bounded (n := 3) (fun _ M ρ => Bounds M (ρ 2) (ρ 1) (ρ 0)) := by
  unfold Bounds Covers
  repeat' first | apply atOrdinal | apply dRow | formula_step

def dLabelled : Defines .bounded (n := 1) (fun _ M ρ => Labelled M (ρ 0)) := by
  unfold Labelled Rows
  apply Defines.ball (Formula.Index.var 0)
  unfold enter
  change Defines .bounded (fun _ M ρ => parts M.mem (ρ 0) (Bounds M (ρ 1)))
  apply dParts (Formula.Index.var 0)
  exact dBounds.place (cons 0 (cons 2 (cons 5 Fin.elim0)))

def atLabelled {x : Val n} (u : Formula.Index x) :
    Defines .bounded (n := n) (fun D M ρ => Labelled M (x D M ρ)) :=
  at1 (P := fun _ => Labelled) dLabelled u

def dShows : Defines .bounded (n := 2) (fun _ M ρ => Shows M (ρ 1) (ρ 0)) := by
  let q : Rel 2 := fun _ M ρ => Labelled M (ρ 0) ∧
      ∃ p, M.mem p (ρ 0) ∧ parts M.mem p (fun x _ => x = ρ 1)
  have d : Defines .bounded q := by
    unfold q
    repeat' first | apply atLabelled | apply dParts | unfold unpacked | formula_step
  refine d.change (fun M _ ρ => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨p,h,x,a,e,rfl⟩
    exact ⟨a,p,h,e⟩
  · rintro ⟨a,p,h,e⟩
    exact ⟨p,h,_,a,e,rfl⟩

def dOutput : Defines .bounded (n := 2) (fun _ M ρ => Output M (ρ 0) (ρ 1)) := by
  let q : Rel 2 := fun _ M ρ => ∃ p, M.mem p (ρ 1) ∧ parts M.mem p (fun _ a => a = ρ 0)
  have d : Defines .bounded q := by
    unfold q
    repeat' first | apply dParts | unfold unpacked | formula_step
  refine d.change (fun M _ ρ => ?_)
  constructor
  · rintro ⟨p,h,x,a,e,rfl⟩
    exact ⟨x,p,h,e⟩
  · rintro ⟨x,p,h,e⟩
    exact ⟨p,h,x,_,e,rfl⟩

def dSelected : Defines .bounded (n := 2)
    (fun _ M ρ => ∃ R, M.mem R (ρ 1) ∧ Labelled M R ∧ M.mem (ρ 0) R) := by
  repeat' first | apply atLabelled | formula_step

def dHeight : Defines .unbounded (n := 1) (fun _ M ρ => ∃ R, Shows M (ρ 0) R) := by
  apply Defines.ex
  exact dShows.weaken

end SetLogic.Origin

/-! Combine only certified subtables. Use bounded separation to gather the labels,
then take the union of the label set with its union to obtain a new upper bound. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

theorem Bounds.up {R S x a : D} (h : Bounds M R x a) (inc : sub M.mem R S) :
    Bounds M S x a := by
  refine ⟨h.1,fun y hy => ?_⟩
  obtain ⟨b,m,r⟩ := h.2 y hy
  exact ⟨b,m,r.up inc⟩

variable (K : KPRules M) (e : Extensional M)
include K e

theorem combine (W : D) : ∃ J, Labelled M J ∧
    ∀ R, M.mem R W → Labelled M R → sub M.mem R J := by
  obtain ⟨U,u⟩ := K.union W
  obtain ⟨J,j⟩ := dSelected.sep K e (cons W Fin.elim0) U
  have inc : ∀ R, M.mem R W → Labelled M R → sub M.mem R J :=
    fun R m h p t => (j p).mpr ⟨u R m p t,R,m,h,t⟩
  refine ⟨J,?_,inc⟩
  intro p hp
  obtain ⟨_,R,m,h,t⟩ := (j p).mp hp
  obtain ⟨x,a,f,b⟩ := h p t
  exact ⟨x,a,f,b.up (inc R m h)⟩

theorem output (R : D) : ∃ Z, ∀ a, M.mem a Z ↔ Output M a R := by
  obtain ⟨U,u⟩ := K.union R
  obtain ⟨V,v⟩ := K.union U
  obtain ⟨Z,z⟩ := dOutput.sep K e (cons R Fin.elim0) V
  refine ⟨Z,fun a => (z a).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,p,hp,_,_,q,m,_,f,_⟩ := h
  exact v q (u p hp q m) a f.2.1

theorem ordinal_bound (Z : D) (h : ∀ a, M.mem a Z → Ordinal M a) :
    ∃ A, Ordinal M A ∧ sub M.mem Z A := by
  obtain ⟨Y,y⟩ := (kp_valid K).exact_union Z
  obtain ⟨A,b⟩ := union_two (kp_valid K) e Z Y
  refine ⟨A,⟨?_,?_⟩,fun x t => (b x).mpr (.inl t)⟩
  · intro x t z hz
    refine (b z).mpr (.inr ((y z).mpr ?_))
    rcases (b x).mp t with m|m
    · exact ⟨x,m,hz⟩
    · obtain ⟨a,s,l⟩ := (y x).mp m
      exact ⟨a,s,(h a s).1 _ l _ hz⟩
  · intro x t
    rcases (b x).mp t with m|m
    · exact (h x m).1
    · obtain ⟨a,s,l⟩ := (y x).mp m
      exact (h a s).2 _ l

theorem heights : ∀ x, ∃ R, Shows M x R := by
  apply dHeight.induction K e Fin.elim0
  intro x ih
  obtain ⟨W,w⟩ := dShows.col K e Fin.elim0 x ih
  obtain ⟨J,j,inc⟩ := combine K e W
  obtain ⟨Z,z⟩ := output K e J
  have good : ∀ a, M.mem a Z → Ordinal M a := by
    intro a ha
    obtain ⟨y,r⟩ := (z a).mp ha
    exact (Rows.elim j e r).1
  obtain ⟨A,ha,b⟩ := ordinal_bound K e Z good
  have fresh : Bounds M J x A := by
    refine ⟨ha,fun y hy => ?_⟩
    obtain ⟨R,m,h,a,t⟩ := w y hy
    have f := t.up (inc R m h)
    exact ⟨a,b _ ((z a).mpr ⟨y,f⟩),f⟩
  obtain ⟨p,c⟩ := (kp_valid K).make_ordered x A
  obtain ⟨S,i,m,l⟩ := add (kp_valid K) e J p
  refine ⟨S,?_,A,p,m,c⟩
  intro r hr
  rcases l r hr with t|rfl
  · obtain ⟨y,a,f,g⟩ := j r t
    exact ⟨y,a,f,g.up i⟩
  · exact ⟨x,A,c,fresh.up i⟩

end SetLogic.Origin

/-! Take the least ordinal covering the witness to weak infinity. If j has no larger
element there, one proper extension of each member suffices to lower the bound for the
whole table to j. -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

variable (K : KPRules M) (e : Extensional M)
include K e

theorem weak_limit {x : D} (h : Infinite M x) : ∃ a, Limit M a := by
  obtain ⟨R,s,t,r⟩ := heights K e x
  obtain ⟨a,g,least⟩ := minimal K e dBounds (cons x (cons R Fin.elim0))
    ⟨t,Rows.elim s e r⟩
  change Bounds M R x a at g
  change ∀ j, M.mem j a → ¬Bounds M R x j at least
  refine ⟨a,g.1,?_,?_⟩
  · obtain ⟨y,hy⟩ := h.1
    obtain ⟨b,m,_⟩ := g.2 y hy
    exact ⟨b,m⟩
  · intro j hj
    apply Classical.byContradiction
    intro stop
    have oj := g.1.lower hj
    refine least j hj ⟨oj,fun y hy => ?_⟩
    obtain ⟨z,hz,yz⟩ := h.2 y hy
    obtain ⟨b,hb,u⟩ := g.2 z hz
    obtain ⟨c,hc,v⟩ := (Rows.elim s e u).2 y yz
    refine ⟨c,?_,v⟩
    rcases compare K e b j (g.1.lower hb) oj with m|m|m
    · exact oj.1 b m c hc
    · exact m ▸ hc
    · exact (stop ⟨b,hb,m⟩).elim

theorem exists_omega : ∃ w, Omega M w := by
  obtain ⟨x,h⟩ := K.inf
  exact minimal_limit K e (weak_limit K e h)

theorem available : ∃ w, Omega M w ∧ PR.Natural M w := by
  obtain ⟨w,g⟩ := exists_omega K e
  exact ⟨w,g,natural K e g⟩

theorem has_natural : ∃ w, PR.Natural M w := by
  obtain ⟨w,_,o⟩ := available K e
  exact ⟨w,o⟩

end SetLogic.Origin

/-! For a given parameter, a KP model supplies a transitive domain containing both
that parameter and an infinite set. The domain satisfies the first six clauses of the
original table, even if the ambient numbers are externally nonstandard. No seventh
clause is claimed. -/

namespace SetLogic.Thin
open PR
variable {D : Type} {M : Model D}

def filters : List Cut :=
  [⟨2,Seven.sPair⟩,⟨1,Seven.sUnion⟩,⟨1,Seven.sRow⟩,⟨3,Seven.sPack⟩]

theorem first_six : entries filters = Seven.table.take 6 := rfl

theorem with_seed {w : D} (f : Frame M w) (L : List Cut) (seed : D) (p : M.mem w seed) :
    ∃ h, (∀ x, M.mem x seed → M.mem x h) ∧ Interior M h (entries L) := by
  obtain ⟨R,u,v⟩ := history f L seed
  obtain ⟨h,t⟩ := along_set f R
  have g : Chain f L seed R h := ⟨u,v,t⟩
  exact ⟨h,fun _ r => g.enter g.start r,g.interior p⟩

theorem of_rules (k : KPRules M) (e : Extensional M) (z : D) :
    ∃ h, M.mem z h ∧ Interior M h (Seven.table.take 6) := by
  obtain ⟨w,n⟩ := Origin.has_natural k e
  obtain ⟨seed,s,p⟩ := k.pair z w
  obtain ⟨h,t,v⟩ := with_seed ⟨k,e,n⟩ filters seed p
  exact ⟨h,t _ s,first_six ▸ v⟩

end SetLogic.Thin

/-! Obtain a common bound for the bounded requirements and then use the resulting
small domain. This step needs no prior assumption of collection in that domain. -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open OneMatrix (six)
variable {A : F (n+3)} {σ : Fin (n+1) → D}

theorem insist (p : Ask (test A) M σ) :
    ∀ x, M.mem x (σ 0) → ∃ y, Part A M σ x y := by
  intro x m
  obtain ⟨y,q⟩ := p x
  exact ⟨y,((read_test M A σ x y x).mp (q x)).1 m⟩

theorem gather (k : KPRules M) (e : Extensional M) (a : Matrix A)
    (p : Ask (test A) M σ) : ∃ d, Ready A M σ d := by
  have q := k.col (part A) (part_mat A a) σ (σ 0)
  obtain ⟨s,w⟩ := q (fun x m =>
    (insist p x m).imp fun y g => (read_part M A σ x y).mpr g)
  obtain ⟨d,i,b⟩ := joint k (Thin.of_rules k e) (cons s σ)
  refine ⟨d,i,fun j => b j.succ, ?_⟩
  intro x m
  obtain ⟨y,r,u⟩ := w x m
  exact ⟨y,i.trans (b 0) r,(read_part M A σ x y).mp u⟩

theorem promote (p : Ask A M (σ ∘ Fin.succ)) : Ask (test A) M σ := by
  intro x
  obtain ⟨y,u⟩ := p x
  exact ⟨y,fun t => (read_test M A σ x y t).mpr
    ⟨fun _ q _ => u q,fun _ q _ => u q⟩⟩

theorem resume (k : KPRules M) (e : Extensional M) (a : Matrix A)
    (p : Ask (test A) M σ) : Ask A M (σ ∘ Fin.succ) := by
  obtain ⟨d,g⟩ := gather k e a p
  intro x
  obtain ⟨y,w⟩ := p x
  refine ⟨y,fun q => ?_⟩
  obtain ⟨t,s,r⟩ := k.pair d q
  exact ((read_test M A σ x y t).mp (w t)).2 ⟨d,s,g⟩ q r

end SetLogic.Slice

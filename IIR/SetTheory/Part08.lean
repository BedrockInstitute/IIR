import IIR.SetTheory.Part07

set_option autoImplicit false

section
/-! 对照表的物理操作。母模型的外延性只用于从互含得到实际代表相同。 -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} {M : Model D} {m : D → D → Prop}
variable {x y p q a b I R : D}

theorem rep (em : Extensional M) (h : same M.mem x y) : x = y :=
  em _ _ (fun t => h.right (z := t))

theorem unpair (em : Extensional M)
    (h : Graph.ordered M.mem p x y) (g : Graph.ordered M.mem p a b) :
    x = a ∧ y = b :=
  ⟨rep em (ordered_unique h g).1, rep em (ordered_unique h g).2⟩

theorem row.up (h : row m I x y) (e : sub m I R) : row m R x y := by
  obtain ⟨r, hr, p⟩ := h
  exact ⟨r, e _ hr, p⟩

theorem Rows.elim {F : D → D → Prop} (h : Rows M.mem R F) (em : Extensional M)
    (w : row M.mem R x y) : F x y := by
  obtain ⟨r, hr, p⟩ := w
  obtain ⟨_, _, q, f⟩ := h r hr
  obtain ⟨rfl, rfl⟩ := unpair em p q
  exact f

theorem kp_valid (k : KPRules M) : Valid M := valid_of_KP ((kp_rules M).mpr k)

theorem union_two (k : Valid M) (em : Extensional M) (I R : D) :
    ∃ T, ∀ z, M.mem z T ↔ M.mem z I ∨ M.mem z R := by
  obtain ⟨p, h, g, e⟩ := k.exact_pair I R
  obtain ⟨T, j⟩ := k.exact_union p
  refine ⟨T, fun z => (j z).trans ?_⟩
  constructor
  · rintro ⟨u, hu, hz⟩
    rcases e u hu with a | a
    · exact .inl (rep em a ▸ hz)
    · exact .inr (rep em a ▸ hz)
  · exact fun w => w.elim (fun f => ⟨I,h,f⟩) (fun f => ⟨R,g,f⟩)

theorem add (k : Valid M) (em : Extensional M) (I p : D) :
    ∃ T, sub M.mem I T ∧ M.mem p T ∧ ∀ r, M.mem r T → M.mem r I ∨ r = p := by
  obtain ⟨s, h, j⟩ := k.singleton p
  obtain ⟨T, t⟩ := union_two k em I s
  exact ⟨T, fun x w => (t x).mpr (.inl w), (t p).mpr (.inr h),
    fun r w => ((t r).mp w).imp_right (fun v => rep em (j _ v))⟩

end SetLogic.Seven.Recode

end

section
/-! 序数只要求传递且元素传递。相互比较用两次原集合归纳，最小见证只对原语言可定义的性质取。 -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

def closed (M : Model D) (a : D) :=
  ∀ x, M.mem x a → ∀ y, M.mem y x → M.mem y a

def Ordinal (M : Model D) (a : D) :=
  closed M a ∧ ∀ x, M.mem x a → closed M x

def Limit (M : Model D) (a : D) := Ordinal M a ∧ Infinite M a

def Omega (M : Model D) (a : D) := Limit M a ∧ ∀ b, M.mem b a → ¬ Limit M b

def dOrdinal (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => Ordinal M (ρ 0)) := by
  unfold Ordinal closed
  compile_formula

def atOrdinal {x : Val n} {c : Formula.Class} (u : Formula.Index x) :
    Defines c (n := n) (fun D M ρ => Ordinal M (x D M ρ)) :=
  at1 (P := fun _ => Ordinal) (dOrdinal c) u

def dWitness (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => ∃ x, M.mem x (ρ 0)) := by
  refine (Formula.dEmpty c).not.change ?_
  intro D M e ρ
  simp [Seven.Graph.empty]

def atWitness {x : Val n} {c : Formula.Class} (u : Formula.Index x) :
    Defines c (n := n) (fun D M ρ => ∃ y, M.mem y (x D M ρ)) :=
  at1 (P := fun _ M a => ∃ y, M.mem y a) (dWitness c) u

def dLimit (c : Formula.Class) : Defines c (n := 1)
    (fun _ M ρ => Limit M (ρ 0)) := by
  unfold Limit Infinite
  repeat' first | apply atOrdinal | apply atWitness | formula_step

def dLinear : Defines .bounded (n := 2)
    (fun _ M ρ => Ordinal M (ρ 1) → Ordinal M (ρ 0) →
      M.mem (ρ 1) (ρ 0) ∨ ρ 1 = ρ 0 ∨ M.mem (ρ 0) (ρ 1)) := by
  repeat' first | apply atOrdinal | formula_step

def dCompare : Defines .unbounded (n := 1)
    (fun _ M ρ => ∀ y, Ordinal M (ρ 0) → Ordinal M y →
      M.mem (ρ 0) y ∨ ρ 0 = y ∨ M.mem y (ρ 0)) := by
  apply Defines.all
  exact dLinear.weaken

variable (K : KPRules M) (e : Extensional M)
include K e

theorem minimal {c : Formula.Class} {P : Rel (n+1)} (d : Defines c P) (ρ : Fin n → D)
    (h : ∃ x, P D M (cons x ρ)) :
    ∃ x, P D M (cons x ρ) ∧ ∀ y, M.mem y x → ¬ P D M (cons y ρ) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,t⟩ := h
  exact d.not.induction K e ρ (fun y ih p => bad ⟨y,p,ih⟩) x t

omit K e in
theorem Ordinal.lower {x y : D} (a : Ordinal M x) (h : M.mem y x) : Ordinal M y :=
  ⟨a.2 y h,fun z u => a.2 z (a.1 _ h _ u)⟩

theorem compare : ∀ x y, Ordinal M x → Ordinal M y → M.mem x y ∨ x = y ∨ M.mem y x := by
  apply dCompare.induction K e Fin.elim0
  intro x ix
  apply dLinear.induction K e (cons x Fin.elim0)
  intro y iy a b
  change Ordinal M x at a
  change Ordinal M y at b
  change M.mem x y ∨ x = y ∨ M.mem y x
  by_cases xy : M.mem x y
  · exact .inl xy
  by_cases yx : M.mem y x
  · exact .inr (.inr yx)
  refine .inr (.inl (e x y (fun z => ?_)))
  constructor
  · intro h
    rcases ix z h y (a.lower h) b with p|p|p
    · exact p
    · exact (yx (p ▸ h)).elim
    · exact (yx (a.1 z h y p)).elim
  · intro h
    rcases iy z h a (b.lower h) with p|p|p
    · exact (xy (b.1 z h x p)).elim
    · change x = z at p
      exact (xy (p.symm ▸ h)).elim
    · exact p

end SetLogic.Origin

end

section
/-! 最小非零极限序数满足项目的 Natural。后继取域内含原数的最小成员，前驱取不再有上方成员的点。 -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open PR
variable (K : KPRules M) (e : Extensional M)
include K e

theorem minimal_limit (p : ∃ x, Limit M x) : ∃ w, Omega M w :=
  minimal K e (dLimit .bounded) Fin.elim0 p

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

end

section
/-! 暂允许同一元素有多个序数标号。每行必须能沿成员关系找到严格变小的标号，所需证明均在同表。 -/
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

end

section
/-! 只合并有证的子表。有界分离收下各标号，再把标号集与它的并取并作新上界。 -/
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

end

section
/-! 取覆盖弱无穷见证的最小序数。若某 j 在其中再无上项，沿每个成员的一次真扩张即可把全表的要求降到 j。 -/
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

end

section
/-! 母域中编译的有界二叉查址图。每个译码及每个实证表都在指定的 h 内。 -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {n : Nat} {h : D}

theorem absolute {P : Rel n} (f : Defines .bounded P) (em : Extensional M)
    (tr : Transitive M h) (ρ : Fin n → {x // M.mem x h}) :
    P _ (onDomain M h) ρ ↔ P _ M (Subtype.val ∘ ρ) :=
  (f.spec _ (ext_domain em tr) ρ).symm.trans
    ((absolute_expr tr ρ ⟨f.form, f.valid⟩).trans (f.spec _ em _))

end SetLogic.Seven.Recode

end

section
/-! 二叉查址的反向读回。索引不需另给归纳语法树。 -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i r x y f a b p : D}

theorem left_part (tr : Transitive M h) (hp : M.mem p h) (s : Graph.ordered M.mem p a b) :
    M.mem a h := by
  obtain ⟨_, hx, _, _, t, _⟩ := s
  exact tr (tr hp hx) t.1

theorem right_part (tr : Transitive M h) (hp : M.mem p h) (s : Graph.ordered M.mem p a b) :
    M.mem b h := by
  obtain ⟨_, _, _, hx, _, t, _⟩ := s
  exact tr (tr hp hx) t.2.1

end SetLogic.Seven.Recode

end

section
/-! 对照表中，有限标签两侧都可用有界检查，但两种后继须分开验证。 -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {n : Nat} {v : Val n}

def dGlyph : (k : Nat) → Defines .bounded (n := 1) (fun _ M ρ => glyph M.mem k (ρ 0))
  | 0 => dEmpty (.var 0)
  | k+1 => by
    have d : Defines .bounded (n := 1) (fun _ M ρ =>
        ∃ y, M.mem y (ρ 0) ∧ Graph.single M.mem (ρ 0) y ∧ glyph M.mem k y) := by
      apply Defines.bex (Formula.Index.var 0)
      unfold enter
      apply Defines.conj
      · exact dSingle (.var 1) (.var 0)
      · exact (dGlyph k).place (fun _ => 0)
    refine d.change ?_
    intro D M _ ρ
    constructor
    · rintro ⟨f,_,p,g⟩
      exact ⟨f,p,g⟩
    · rintro ⟨f,p,g⟩
      exact ⟨f,p.1,p,g⟩

end SetLogic.Seven.Recode

end

section
/-! 母域证明的任一已译出结果都在子域。源字及原证书本身可在子域之外。 -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i j r t x y a b : D} {n : Nat}

theorem single_abs (tr : Transitive M h) (a b : {x // M.mem x h}) :
    Graph.single (onDomain M h).mem a b ↔ Graph.single M.mem a.val b.val := by
  let ρ := cons a (cons b Fin.elim0)
  exact (holds_single _ ρ 0 1).symm.trans ((absolute_expr tr ρ _).trans (holds_single M _ 0 1))

theorem empty_abs (tr : Transitive M h) (a : {x // M.mem x h}) :
    Graph.empty (onDomain M h).mem a ↔ Graph.empty M.mem a.val :=
  ⟨fun s x w => s ⟨x,tr a.property w⟩ w, fun s x w => s x.val w⟩

variable (k : KPRules M) (em : Extensional M) (s : Interior M h table)
include k em s

end SetLogic.Seven.Recode

end

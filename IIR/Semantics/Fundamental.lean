module

public import IIR.Semantics.DependentTypes

@[expose] public section

set_option autoImplicit false

/-! In every realisation satisfying the required finite-level rules, a derivation
yields evaluations of both sides together with a proof that their values are related. -/
namespace IIR

open Space

theorem Deriv.sound {g : Goal} (h : Deriv g) : Valid g := by
  induction h with
  | empty => exact ⟨0,fun _ _ _ _ => rfl⟩
  | extend _ _ p q => exact p.two q fun _ => Space.longer
  | symCtx _ p => exact p.one fun _ => Eq.symm
  | transCtx _ _ p q => exact p.two q fun _ => Eq.trans
  | symSub _ p => exact p.one fun _ => Space.sends_rev
  | transSub _ _ p q => exact p.two q fun _ => Space.sends_chain
  | sym _ p => exact p.one fun _ => Space.Equal.reverse
  | trans _ _ p q => exact p.two q fun _ => Space.Equal.trans
  | convSub _ _ _ p q r => exact p.three q r fun _ => Space.change_sub
  | convCtx _ _ p q => exact p.two q fun _ => Space.change_ctx
  | conv _ _ p q => exact p.two q fun _ => Space.convert
  | terminal => exact ⟨0,fun V _ _ _ => V.terminal _⟩
  | unique _ p => exact p.one fun _ => Space.unique
  | identity => exact ⟨0,fun V _ _ _ => V.id _⟩
  | comp _ _ p q => exact p.two q fun _ => Space.comp
  | leftId _ p => exact p.one fun _ => Space.leftId
  | rightId _ p => exact p.one fun _ => Space.rightId
  | assoc _ _ _ p q r => exact p.three q r fun _ => Space.assoc
  | wk => exact ⟨0,fun V _ _ _ => V.projection _ _⟩
  | last => exact ⟨0,fun V _ _ _ => V.latest _ _⟩
  | snoc _ _ _ p q r => exact p.three q r fun _ => Space.snoc
  | first _ _ _ _ q r => exact q.two r fun _ => Space.takeFirst
  | second _ _ _ _ q r => exact q.two r fun _ => Space.takeLast
  | snocComp _ _ _ _ p q r s => exact p.four q r s fun _ => Space.snocComp
  | snocId => exact ⟨0,fun V _ _ _ => V.snocId _ _⟩
  | subst _ _ p q => exact p.two q fun _ => Space.replace
  | substId _ p => exact p.one fun _ => Space.substId
  | substComp _ _ _ p q r => exact p.three q r fun _ => Space.substComp
  | app _ _ p q => exact p.two q fun _ => Space.application
  | applyLast _ p => exact p.one fun _ => Space.applyLast
  | beta _ _ _ _ p _ r s => exact p.three r s fun _ => Space.beta
  | eta _ p => exact p.one fun _ => Space.eta
  | unlam _ _ _ _ _ r => exact r.one fun _ => Space.unlam
  | appSub _ _ _ p q r => exact p.three q r fun _ => Space.appSub
  | univ i => exact ⟨i+1,fun _ _ e w => university (w.levels i e)⟩
  | univSub i _ p =>
    obtain ⟨a,p⟩ := p
    exact ⟨max a (i+1),fun V _ e w =>
      Space.univSub (w.levels i (by omega)) (p V (by omega) w)⟩
  | declared s => exact ⟨s.cut,fun _ _ e w => w.symbols s e _⟩
  | constSub s _ p =>
    obtain ⟨a,p⟩ := p
    exact ⟨max a s.cut,fun V _ e w =>
      Space.constSub (w.symbols s (by omega) _) (p V (by omega) w)⟩
  | computation r => exact ⟨r.cut,fun _ _ e w => w.equations r e _⟩
  | @pi _ _ _ _ _ i j _ _ p q =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    exact ⟨max a (max b (max i j)),fun V _ e w =>
      form (w.products i j (by omega))
        (p V (by omega) w) (q V (by omega) w)⟩
  | @piSub _ _ _ _ i j _ _ _ _ p q r =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    exact ⟨max a (max b (max c (max i j))),fun V _ e w =>
      Space.piSub (w.products i j (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)⟩
  | @lam _ _ _ i j _ _ _ _ _ p q r =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    exact ⟨max a (max b (max c (max i j))),fun V _ e w =>
      Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)⟩
  | @lamSub _ _ _ _ i j _ _ _ _ _ _ p q r s =>
    obtain ⟨a,p⟩ := p
    obtain ⟨b,q⟩ := q
    obtain ⟨c,r⟩ := r
    obtain ⟨d,s⟩ := s
    exact ⟨max a (max b (max c (max d (max i j)))),fun V _ e w =>
      Space.lamSub (Space.abstract (w.products i j (by omega)) (w.functions _ (by omega))
        (p V (by omega) w) (q V (by omega) w) (r V (by omega) w)) (s V (by omega) w)⟩

end IIR

/-! The target below S₀ uses one bounded table to supply a sequence of reflecting
domains for each internally finite length. Different sequences need not agree. -/
namespace IIR

open SetLogic Seven.Graph Seven.Recode Formula
open SetLogic.Triple SetLogic.Increment SetLogic.Rank
namespace Heights
variable {D : Type} {M : Model D} {n : Nat} {S V d h a b x y w : D}

def Line (M : Model D) (S d a : D) :=
  Sat M (two d a) (cell universal.rule) ∧
    ∀ c, M.mem c a → ∃ u, M.mem u d ∧ row M.mem S u c

def Chart (M : Model D) (S : D) :=
  ∀ r, M.mem r S → parts M.mem r (Line M S)

/-- The only requirement on y is that it contain the two witnesses d and S. -/
def Exhibit (M : Model D) (a y : D) :=
  ∃ d, M.mem d y ∧ ∃ S, M.mem S y ∧ Chart M S ∧ row M.mem S d a

def Stack (M : Model D) (w b : D) :=
  Origin.Omega M w ∧ ∀ a, M.mem a w → ∃ y, M.mem y b ∧ Exhibit M a y

def dChart : Defines .bounded (n := 1)
    (fun _ M ρ => Chart M (ρ 0)) := by
  unfold Chart
  apply Defines.ball (.var 0)
  unfold Formula.enter
  apply dParts (p := fun _ M ρ => Line M (ρ 1)) (.var 0)
  unfold unpacked Line
  repeat' first | apply dTwo (valid universal.pure_rule) | apply dRow | formula_step

def atChart {v : Val n} (x : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => Chart M (v D M ρ)) :=
  ((dChart.place (one x.pos))).change (fun _ _ _ => by rw [x.read]; rfl)

def dExhibit : Defines .bounded (n := 2)
    (fun _ M ρ => Exhibit M (ρ 1) (ρ 0)) := by
  unfold Exhibit
  repeat' first | apply atChart | apply dRow | formula_step

def dStack : Defines .bounded (n := 2)
    (fun _ M ρ => Stack M (ρ 1) (ρ 0)) := by
  unfold Stack
  formula_step
  · exact at1 (P := fun _ => Origin.Omega) (Origin.dOmega .bounded) (.var 1)
  unfold Exhibit
  repeat' first | apply atChart | apply dRow | formula_step

def sentence : F 0 := .ex (.ex dStack.form)
def theory := Increment.theory sentence

theorem pure : SetLogic.Pure sentence := .some (.some dStack.valid.pure)

theorem meaning (e : Extensional M) : TrueIn M sentence ↔ ∃ w b, Stack M w b := by
  refine exists_congr fun w => exists_congr fun b => ?_
  exact dStack.spec M e (two b w)

end Heights

end IIR

/-! Separate the valid tables inside a given set and take their union. A successor
domain need only contain a set bounding all witnesses obtained so far. -/
namespace IIR

open SetLogic Seven.Graph Seven.Recode Formula
open SetLogic.Triple SetLogic.Increment SetLogic.Rank
namespace Heights
variable {D : Type} {M : Model D} {n : Nat} {S V d h a b x y w : D}

theorem Line.grow (e : Line M S d a) (i : sub M.mem S V) :
    Line M V d a := by
  refine ⟨e.1,?_⟩
  intro l f
  obtain ⟨w,u,r,q,z⟩ := e.2 l f
  exact ⟨w,u,r,i r q,z⟩

theorem gather (k : KPRules M) (em : Extensional M) (d : D) :
    ∃ V, Chart M V ∧ ∀ S, M.mem S d → Chart M S → sub M.mem S V := by
  obtain ⟨l,q⟩ := dChart.sep k em Fin.elim0 d
  obtain ⟨V,j⟩ := (kp_valid k).exact_union l
  have all (S : D) (i : M.mem S l) : sub M.mem S V :=
    fun r g => (j r).mpr ⟨S,i,g⟩
  refine ⟨V,?_,fun S i good => all S ((q S).mpr ⟨i,good⟩)⟩
  intro r f
  obtain ⟨S,b,g⟩ := (j r).mp f
  have kS : Chart M S := ((q S).mp b).2
  obtain ⟨w,y,o,e⟩ := kS r g
  exact ⟨w,y,o,e.grow (all S b)⟩

theorem add (k : KPRules M) (em : Extensional M)
    (g : Chart M S) (e : Line M S d a) :
    ∃ V, Chart M V ∧ Seven.Recode.row M.mem V d a := by
  obtain ⟨r,o⟩ := (kp_valid k).make_ordered d a
  obtain ⟨V,i⟩ := Horn.insert_rule k r S
  have h : sub M.mem S V := fun z m => (i z).mpr (.inl m)
  refine ⟨V,?_,r,(i r).mpr (.inr (.refl ..)),o⟩
  intro z f
  rcases (i z).mp f with m | m
  · obtain ⟨w,y,ow,ew⟩ := g z m
    exact ⟨w,y,ow,ew.grow h⟩
  · obtain rfl := rep em m
    exact ⟨d,a,o,e.grow h⟩

theorem collect (k : KPRules M) (e : Extensional M) (a : D)
    (g : ∀ x, M.mem x a → ∃ y, Exhibit M x y) :
    ∃ b, ∀ x, M.mem x a → ∃ y, M.mem y b ∧ Exhibit M x y := by
  have r (x y : D) := dExhibit.spec M e (two y x)
  obtain ⟨b,v⟩ := k.col dExhibit.form dExhibit.valid Fin.elim0 a fun x j => by
    obtain ⟨y,p⟩ := g x j
    exact ⟨y,(r x y).mpr p⟩
  refine ⟨b,fun x j => ?_⟩
  obtain ⟨y,u,h⟩ := v x j
  exact ⟨y,u,(r x y).mp h⟩

theorem make (k : KPRules M) (e : Extensional M)
    (s : TrueIn M (Increment.next universal.rule)) (a : D)
    (g : ∀ x, M.mem x a → ∃ y, Exhibit M x y) :
    ∃ y, Exhibit M a y := by
  obtain ⟨b,u⟩ := collect k e a g
  obtain ⟨z,i,j⟩ := k.pair a b
  obtain ⟨d,f,t,h⟩ := (Increment.read ..).mp s z
  obtain ⟨S,c,v⟩ := gather k e d
  have l : Line M S d a := by
    refine ⟨(cell_read ..).mpr ⟨t.1 f i,t,h⟩,?_⟩
    intro x m
    obtain ⟨y,yb,w,wy,V,Vy,gV,r,p,o⟩ := u x m
    have q := t.1 (t.1 f j) yb
    exact ⟨w,t.1 q wy,r,v V (t.1 q Vy) gV r p,o⟩
  obtain ⟨V,b,h⟩ := add k e c l
  obtain ⟨y,i,j⟩ := k.pair d V
  exact ⟨y,d,i,V,j,b,h⟩

end Heights

end IIR

/-! In S₀, collect over arbitrary set heights and then bound the witnesses over the
natural numbers. Carrying the same witness transfers the new sentence down to a domain
containing any prescribed parameter. -/
namespace IIR

open SetLogic Seven.Graph Seven.Recode Formula
open SetLogic.Triple SetLogic.Increment SetLogic.Rank
namespace Heights
variable {D : Type} {M : Model D} {n : Nat} {S V d h a b x y w : D}

theorem stages (s : TrueIn M universal.extra) :
    TrueIn M (Increment.next universal.rule) := by
  refine (Increment.read ..).mpr (fun x => ?_)
  obtain ⟨d,m,i,v⟩ := (Seven.sat_outer universal).mp s x
  exact ⟨d,m,i,(true_domain ..).mp v⟩

def dExists : Defines .unbounded (n := 1)
    (fun _ M ρ => ∃ y, Exhibit M (ρ 0) y) := by
  apply Defines.ex
  exact dExhibit.weaken

theorem many (k : KPRules M) (e : Extensional M) (s : TrueIn M universal.extra) :
    ∀ a, ∃ y, Exhibit M a y :=
  dExists.induction k e Fin.elim0 (fun a ih => make k e (stages s) a ih)

theorem get (k : KPRules M) (e : Extensional M) (s : TrueIn M universal.extra) :
    ∃ w b, Stack M w b := by
  obtain ⟨w,v⟩ := Origin.has_natural k e
  obtain ⟨b,j⟩ := collect k e w (fun x _ => many k e s x)
  exact ⟨w,b,(Origin.natural_iff k e).mp v,j⟩

theorem enter (e : Extensional M) (tr : Transitive M h) (v : Stack M w b)
    (i : M.mem w h) (j : M.mem b h) : Within M h sentence := by
  apply (true_domain ..).mp
  apply (meaning (ext_domain e tr)).mpr
  let x : {z // M.mem z h} := ⟨w,i⟩
  let y : {z // M.mem z h} := ⟨b,j⟩
  exact ⟨x,y,(Seven.Recode.absolute dStack e tr (two y x)).mpr v⟩

theorem capture (k : KPRules M) (e : Extensional M) (s : TrueIn M universal.extra) :
    TrueIn M (Increment.next sentence) := by
  obtain ⟨w,b,v⟩ := get k e s
  refine (Increment.read ..).mpr (fun x => ?_)
  obtain ⟨y,i,j⟩ := k.pair w b
  obtain ⟨z,p,q⟩ := k.pair x y
  obtain ⟨h,l,a,_⟩ := (Increment.read ..).mp (stages s) z
  have o := a.1 l q
  exact ⟨h,a.1 l p,a,enter e a.trans v (a.1 o i) (a.1 o j)⟩

end Heights

end IIR

/-! For the fixed original table, S₀ proves well-foundedness of the uniform linear
order for the new theory, giving a strict inequality of proof-theoretic ordinals
independently of IIR soundness. -/
namespace IIR

open SetLogic Seven.Graph Seven.Recode Formula
open SetLogic.Triple SetLogic.Increment SetLogic.Rank
namespace Heights
variable {D : Type} {M : Model D} {n : Nat} {S V d h a b x y w : D}

def fixed := S₀ Origin.original

theorem transfer {C : F 0} (t : Provable (S₀ universal) C) : Provable fixed C :=
  (Origin.same_sentences _).mpr (Seven.untagged.mp t)

theorem more : Provable fixed (Increment.next sentence) := by
  apply transfer
  apply complete_extensional (.base .extAx) (fun _ h => S₀.pure h) (pure_next pure)
  intro D M e g
  have k := (kp_rules M).mp fun _ h => g (.base h)
  exact capture k e (g .extra)

theorem available : Provable fixed sentence := by
  apply transfer
  apply complete_extensional (.base .extAx) (fun _ h => S₀.pure h) pure
  intro D M e g
  have k := (kp_rules M).mp fun _ h => g (.base h)
  exact (meaning e).mpr (get k e (g .extra))

theorem move {C : F 0} (t : Provable theory C) : Provable fixed C := by
  apply t.replace
  intro A h
  cases h with
  | base k => exact ax_theorem (.base k)
  | step => exact available

open SetLogic.Ordinal

abbrev test := Increment.order sentence

theorem paid : L fixed test := by
  refine ⟨Increment.ordered _,?_⟩
  apply (from_next pure).replace
  intro A h
  cases h with
  | base k => exact ax_theorem (.base k)
  | step => exact more

theorem well : WellFounded (PR.holds test) :=
  HC.small_reliable Origin.original _ paid

theorem below : o theory < o fixed :=
  gap test paid (Increment.top _) (includes pure) well

theorem limits : o theory < o (S₀ Origin.original) ∧ o (S₀ Origin.original) < o T :=
  ⟨below,HC.strict_gap Origin.original⟩

end Heights

end IIR

/-! Extract a sequence of any prescribed finite length from one internal table. Each
domain internally satisfies KP and all the specified two-block reflection instances.
Consecutive domains are linked by membership. -/
namespace IIR

open SetLogic Seven.Graph Seven.Recode Formula
open SetLogic.Triple SetLogic.Increment SetLogic.Rank
namespace Heights
variable {D : Type} {M : Model D} {n : Nat} {S V d h a b x y w : D}

open PR

def Domain (M : Model D) (d : D) :=
  Interior M d Seven.table ∧ Within M d universal.rule

def Nested (M : Model D) : Nat → D → Prop
  | 0, d => Domain M d
  | n+1, d => Domain M d ∧ ∃ e, M.mem e d ∧ Nested M n e

theorem Domain.kp (v : Domain M d) (k : KPRules M) (e : Extensional M) :
    KPRules (onDomain M d) :=
  (kp_rules _).mp (Seven.all_KP k e v.1)

theorem Domain.reflect (v : Domain M d) (k : KPRules M) (e : Extensional M) (b : Basis) :
    TrueIn (onDomain M d) b.rule :=
  Seven.Version.single.asks Seven.supplies_table (v.kp k e)
    (ext_domain e v.1.trans) ((true_domain ..).mpr v.2) b

theorem Chart.get (c : Chart M S) (e : Extensional M) (r : row M.mem S d a) :
    Line M S d a := by
  obtain ⟨t,i,o⟩ := r
  obtain ⟨x,y,f,j⟩ := c t i
  obtain ⟨rfl,rfl⟩ := unpair e o f
  exact j

theorem Chart.down (f : Frame M w) (c : Chart M S) (n : Nat)
    (r : row M.mem S d (f.numeral n).val) : Nested M n d := by
  induction n generalizing d with
  | zero => exact ((cell_read ..).mp (c.get f.ext r).1).2
  | succ n ih =>
    obtain ⟨g,j⟩ := c.get f.ext r
    obtain ⟨x,i,v⟩ := j _ (f.correct.next (f.numeral n)).1
    exact ⟨((cell_read ..).mp g).2,x,i,ih v⟩

theorem layers (f : Frame M w) (u : TrueIn M sentence) (n : Nat) :
    ∃ d, Nested M n d := by
  obtain ⟨v,b,t,i⟩ := (meaning f.ext).mp u
  obtain rfl := Origin.omega_unique f.kp f.ext t ((Origin.natural_iff f.kp f.ext).mp f.nat)
  obtain ⟨y,_,d,_,S,_,c,r⟩ := i _ (f.numeral n).property
  exact ⟨d,c.down f n r⟩

theorem sameCode (q : PR 2) (n : Nat)
    (h : ∀ {D : Type} {M : Model D} {w d : D} (f : Frame M w), Nested M n d →
       SetInduction M w (f.arithmetic.rel q)) :
    Provable theory (PR.WF q) ∧ Provable fixed (PR.WF q) := by
  have g : Provable theory (PR.WF q) := by
    apply Increment.in_theory pure
    intro D M w f u
    obtain ⟨d,r⟩ := layers f u n
    exact h f r
  exact ⟨g,move g⟩

end Heights

end IIR

/-! Read progressive-set induction from the accessibility tree on the actual numeral
codes. Ranks decrease strictly in the membership relation of the current model. -/
namespace IIR

open SetLogic SetLogic.PR
namespace Descent
variable {D A : Type} {M : Model D} {w : D} {q : PR 2}

/-- W α x records a self-related node at x at stage α. The relation permits several
records for the same point. -/
def Readable (M : Model D) (w : D) (W : D → Digits M w → Prop) :=
  ∀ {X : Type} {s : Scope D X} {α : X → D} {x : X → Digits M w},
    s.available α → Named s x → Express M .unbounded s (fun t => W (α t) (x t))

def Drops (f : Frame M w) (q : PR 2) (W : D → Digits M w → Prop) :=
  ∀ α x, W α x → ∀ y, f.arithmetic.rel q y x → ∃ β, M.mem β α ∧ W β y

theorem transfer (f : Frame M w) {W : D → Digits M w → Prop}
    (e : Readable M w W) (d : Drops f q W) (l : ∀ x, ∃ α, W α x) :
    SetInduction M w (f.arithmetic.rel q) := by
  intro X _ step
  let P := fun α => ∀ x : Digits M w, W α x → M.mem x.val X
  have a : Express M .unbounded (Scope.one id) P := by
    unfold P
    apply Express.ball
    apply Express.imp
    · apply e
      · exact Scope.extend_prev _ (Scope.only _)
      exact Named.of_var f.ext (Scope.extend_last _ _)
    · exact Express.mem (Scope.extend_last _ _) (Scope.const _ _)
  have v : ∀ α, P α := by
    apply a.induction f.kp
    intro α ih x t
    apply step
    intro y r
    obtain ⟨β,b,u⟩ := d α x t y r
    exact ih β b y u
  intro x
  obtain ⟨α,t⟩ := l x
  exact v α x t

open Counting
def root := Write.run ℕᵢ
def target (q : PR 2) := atPoint q (Write.bound 0) 1

theorem goal (q : PR 2) : AccAll q = .pi root (target q) := rfl

theorem atNumbers {V : Space A} {t : Expr}
    (p : V.Equal [] t t (AccAll q)) {x : A}
    (n : V.has (V.eval root V.zero) (some x) (some x)) :
    ∃ z, V.has (V.eval (target q) (V.pair V.zero x)) (some z) (some z) := by
  rw [goal] at p
  have a := (Space.applyLast p).1 (Space.extend
    (show V.Env [] V.zero V.zero from ⟨rfl,rfl⟩) rfl n)
  obtain ⟨z,g⟩ := Space.found a
  rw [g] at a
  exact ⟨z,a⟩

end Descent

end IIR

/-! Define the proof-theoretic ordinal of IIR using the original primitive recursive
codes. The comparison below states explicitly the finite-level interpretation and the
reading of accessibility trees that it requires. -/
namespace IIR

open SetLogic SetLogic.PR
open SetLogic.Ordinal

def Linear (q : PR 2) := Line.Strict (PR.holds q) ∧ Proves q
abbrev Certified := {q : PR 2 // Linear q ∧ WellFounded (PR.holds q)}
def value (c : Certified) : Ord := lineType c.val c.property.1.1 c.property.2
noncomputable def ordinal := sup value

namespace Descent

variable {D A : Type} {M : Model D} {w : D} {q : PR 2}
variable {n : Nat} {V : Space A}

structure Reading (f : Frame M w) (V : Space A) (q : PR 2) where
  num : Digits M w → A
  node : D → Digits M w → Prop
  visible : Readable M w node
  next : Drops f q node
  number : ∀ x, V.has (V.eval root V.zero) (some (num x)) (some (num x))
  rank : ∀ x z, V.has (V.eval (target q) (V.pair V.zero (num x))) (some z) (some z) →
    ∃ α, node α x

theorem read {f : Frame M w} (r : Reading f V q) {t}
    (v : V.Equal [] t t (AccAll q)) : SetInduction M w (f.arithmetic.rel q) := by
  apply transfer f r.visible r.next
  intro x
  obtain ⟨z,h⟩ := atNumbers v (r.number x)
  exact r.rank _ z h

/-- The model may depend on the height of the derivation. Once chosen, it must work
for every q. -/
def Build := ∀ n : Nat, ∃ k : Nat, ∀ {D : Type} {M : Model D} {w d : D}
  (f : Frame M w), Heights.Nested M k d →
    ∃ V : Space (Digits M w), V.Laws n ∧ ∀ q, Nonempty (Reading f V q)

theorem same (h : Build) (v : Proves q) :
    Provable Heights.theory (PR.WF q) ∧ Provable (S₀ Origin.original) (PR.WF q) := by
  obtain ⟨t,r⟩ := v
  obtain ⟨n,s⟩ := r.sound
  obtain ⟨k,p⟩ := h n
  apply Heights.sameCode q k
  intro D M w d f a
  obtain ⟨V,z,b⟩ := p f a
  obtain ⟨g⟩ := b q
  exact read g (s V (Nat.le_refl _) z)

theorem bounded (h : Build) : ordinal ≤ o Heights.theory := by
  apply sup_le
  intro c
  exact line_le ⟨c.property.1.1,(same h c.property.1.2).1⟩ c.property.2

theorem strict (h : Build) : ordinal < o (S₀ Origin.original) ∧ ordinal < o T :=
  let v := le_lt (bounded h) Heights.below
  ⟨v,SetLogic.Ordinal.lt_trans v Heights.limits.2⟩

end Descent

end IIR

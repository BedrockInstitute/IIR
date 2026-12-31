module

public import IIR.Layers.Replay
public import IIR.Upper.Soundness
public import IIR.Layers.Cover
import all IIR.Upper.Accessibility
import all IIR.Upper.AccessibleSets
import all IIR.Upper.Booleans
import all IIR.Upper.Closure
import all IIR.Upper.Coherence
import all IIR.Upper.Computation
import all IIR.Upper.DependentPairs
import all IIR.Upper.Elimination
import all IIR.Upper.Eliminators
import all IIR.Upper.Equality
import all IIR.Upper.Extension
import all IIR.Upper.FoldEquations
import all IIR.Upper.Folds
import all IIR.Upper.Inputs
import all IIR.Upper.Methods
import all IIR.Upper.NumeralInduction
import all IIR.Upper.OutputEquations
import all IIR.Upper.Outputs
import all IIR.Upper.Payload
import all IIR.Upper.Predecessors
import all IIR.Upper.Relations
import all IIR.Upper.SignatureCases
import all IIR.Upper.SignatureFormation
import all IIR.Upper.Signatures
import all IIR.Upper.Soundness
import all IIR.Upper.Syntax

@[expose] public section

set_option autoImplicit false

/-! There are two ways to register a carrier from the given semantic levels. Either
the field domains lie below the data level or the output level is at most the data
level. Neither case assumes full reflection. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {A : Type} {μ : Machine A} {U T : Predicate A} {v : Levels}
    {I I' O O' x : A}

def LevelsAt (μ : Machine A) (T U : Predicate A) (n : Nat) :=
  ∀ j, j ≤ n → ∀ x y, Ordinary.Univ μ T j x y → TypeEq μ U x y

theorem lowOutput (r : Schema.Inputs μ T v I I' O O')
    (y : Has μ U I) (k : Extends μ U T) (s : Sound μ U)
    (b : LevelsAt μ T U v.data) (h : v.j ≤ v.data) :
    Ready μ U I (Schema.packet μ v I O).output := by
  refine Over.left (d := (Schema.packet μ v I' O').output) ?_ ⟨y,s y⟩
  intro i j z
  rcases v with ⟨_ | l,n,t⟩
  · have u := (r.plain rfl).2.2
    exact ⟨O,O',μ.kxy ..,μ.kxy ..,b t h _ _ u⟩
  obtain ⟨a,c,m,w,g⟩ := (r.indexed rfl).2 i j (k.grows z)
  exact ⟨a,c,m,w,b t h _ _ g⟩

variable {r₁ : Run M w (machine f)} {T₀ : Predicate (Digits M w)}
    {I₀ I₁ O₀ O₁ x₀ : Digits M w}

end Slice

end
end IIR.Reduce

/-! Use transitive KP domains with transitive KP subdomains covering each parameter.
Each level supplies collection and cofinality at limits, without general reflection of
two-block sentences. -/
namespace IIR.Table
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

variable {f : Frame M w} {p : Rules (Digits M w)} {T S P : Predicate (Digits M w)}
variable {x y z k : Digits M w}

structure Bench (r : Run M w m) (a : D) : Prop extends Limit r a where
  regular : Reduce.Slice.Regular r a
  ground : ∃ d, Place M w d ∧ Reduce.Slice.Ladder M w d ∧ Stored M d r.seed ∧
    a = height r.frame d

theorem Bench.ordinary (l : Bench r a) (g : r.rules = base m p) :
    Closed m (r.state a) := l.toLimit.ordinary g

theorem Bench.basedBefore {u : Params (Digits M w)} (l : Bench r a)
    (h : Based m (r.state a) u) : ∃ i, M.mem i a ∧ Limit r i ∧ Based m (r.state i) u := by
  obtain ⟨j,t,y⟩ := (l.based u).early h
  obtain ⟨i,v,e,z⟩ := l.regular j t
  exact ⟨_,e,z,Stable.based (r.keep z.ordinal v) y⟩

theorem bench (f : Frame M w) (r : Run M w (machine f))
    (q : FiniteRules (machine f) r.rules)
    (s : Stored M d r.seed) (u : Place M w d) (l : Reduce.Slice.Ladder M w d) :
    Bench r (height f d) := by
  refine ⟨localLimit f r q s u,?_,d,u,l,s,rfl⟩
  intro b v
  obtain ⟨m,o⟩ := (mem_height f).mp v
  obtain ⟨B,i,z⟩ := s
  obtain ⟨x,h,t⟩ := u.rules.pair ⟨b,m⟩ ⟨B,i⟩
  obtain ⟨y,r',a,e⟩ := l x.val x.property
  have w : M.mem (height f y) d :=
    sameHeight u.trans u.owner f u.rules ⟨y,r'⟩ ▸
      (height (localFrame u.trans u.owner f u.rules) ⟨y,r'⟩).property
  exact ⟨height f y,(mem_height f).mpr ⟨e.trans a h,o⟩,
    (mem_height f).mpr ⟨w,ordinal_height f e.trans⟩,
    localLimit f r q ⟨B,e.trans a t,z⟩ e⟩

inductive Track (m : Machine (Digits M w)) (p : Rules (Digits M w)) :
    Nat → Predicate (Digits M w) → Prop
  | first {r : Run M w m} {a : D}
      (g : r.rules = base m p) (l : Bench r a) (e : r.seed = Empty) :
      Track m p 0 (r.state a)
  | next {r : Run M w m} {a n T} (prev : Track m p n T)
      (g : r.rules = base m p) (l : Bench r a) (e : r.seed = raise m T n) :
      Track m p (n+1) (r.state a)

theorem Track.checks (v : Track m p n T) : Checks m p n T := by
  induction v with
  | @first r a g l e =>
    refine ⟨r.cleanAt l.ordinal,r.soundAt l.ordinal,r.witness g ?_ l.ordinal,l.ordinary g,?_⟩
    · rw [e]; exact fun _ _ h => False.elim h
    intro j
    rw [r.tower_iff g l.ordinal,e]
    exact ⟨fun h => False.elim h,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | @next r a n S t g l e ih =>
    refine ⟨r.cleanAt l.ordinal,r.soundAt l.ordinal,r.witness g ?_ l.ordinal,l.ordinary g,?_⟩
    · rw [e]; exact ih.origin.raise ih.fresh
    intro j
    rw [r.tower_iff g l.ordinal,e,hasRaise,ih.below,towerEq]
    omega

theorem extendsBase (e : r.seed = raise m T n) (l : Bench r a) (v : Checks m p n T) :
    Stable m T (r.state a) ∧ Q m (r.state a) (tower m n) = TypeEq m T := by
  have h : Stable m (raise m T n) (r.state a) := by rw [← e]; exact r.before l.ordinal
  exact ⟨Stable.chain (raiseStable v.fresh) h,
    (h ((hasRaise ..).mpr (Or.inr rfl))).2.symm.trans (raised v.clean v.fresh)⟩

theorem Track.lower (s : Track m p n T) (i : Nat) (h : i < n) :
    ∃ R, Track m p i R ∧ Extends m R T ∧ Q m T (tower m i) = TypeEq m R := by
  induction s with
  | first => omega
  | @next r a n S t g l e ih =>
    obtain ⟨k,z⟩ := extendsBase e l t.checks
    have v : Extends m S (r.state a) := by
      refine ⟨k,?_⟩
      intro u b
      apply Or.inl
      rw [e]
      exact Or.inl b
    by_cases x : i = n
    · subst i; exact ⟨_,t,v,z⟩
    have y : i < n := by omega
    obtain ⟨R,w,b,o⟩ := ih y
    exact ⟨_,w,b.chain v,(k ((t.checks.below i).mpr y)).2.symm.trans o⟩

theorem Track.subtype (s : Track m p n T) {i j : Nat} (l : i ≤ j) (h : j < n) :
    ∀ {x y}, Q m T (tower m i) x y → Q m T (tower m j) x y := by
  rcases Nat.eq_or_lt_of_le l with rfl|d
  · exact fun e => e
  obtain ⟨S,v,p,q⟩ := s.lower j h
  obtain ⟨R,_,a,b⟩ := v.lower i d
  rw [q,← (p.stable ((v.checks.below i).mpr d)).2,b]
  exact fun e => Stable.eq a.stable e

theorem Track.basic (s : Track (machine f) p n T) :
    Basic (actual f) T := by
  induction s with
  | first _ l e =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact Basic.empty _
  | next _ _ l e h =>
    apply Run.basic _ l.ordinal
    rw [e]
    exact h.raise _

theorem Track.derive (s : Track m p n T) (v : Epoch.Checks M w (validOn m P))
    (h : StepOn m p P T) : validOn m P T := by
  induction s with
  | first g l e =>
    refine Run.derive v g l.ordinal ?_ h
    rw [e]
    exact fun _ o => False.elim o
  | @next r a n S t g l e ih =>
    refine Run.derive v g l.ordinal ?_ h
    have b : Extends m S (r.state a) := by
      refine ⟨(extendsBase e l t.checks).1,?_⟩
      intro z x
      apply Or.inl
      rw [e]
      exact Or.inl x
    rw [e]
    exact fun z q => ih (StepOn.restrict h b) _ ((auxRaise ..).mp q)

theorem Track.induct (s : Track (machine f) p n T) (v : Basic (actual f) P)
    (h : StepOn (machine f) p P T) : validOn (machine f) P T :=
  s.derive (visibleAux f v) h

theorem Track.last (h : Track (machine f) p n T) :
    ∃ (r : Run M w (machine f)) (a : D), r.rules = base (machine f) p ∧
      Basic (actual f) r.seed ∧ Bench r a ∧ T = r.state a := by
  cases h with
  | first g l e => exact ⟨_,_,g,by rw [e]; exact Basic.empty _,l,rfl⟩
  | next s g l e => exact ⟨_,_,g,by rw [e]; exact s.basic.raise _,l,rfl⟩

theorem Track.retained (s : Track (machine f) p n T) (e : Additional (machine f) k)
    (h : Has (machine f) T k) :
    ∃ S, Basic (actual f) S ∧ Extends (machine f) S T ∧ p.valid S k ∧
      Q (machine f) T k = p.relation S k := by
  have l (r : Run M w (machine f)) (a : D) (g : r.rules = base (machine f) p)
      (u : Basic (actual f) r.seed) (o : Origin.Ordinal M a)
      (b : ∃ i, M.mem i a ∧ r.award i k) :
      ∃ S, Basic (actual f) S ∧ Extends (machine f) S (r.state a) ∧ p.valid S k ∧
        Q (machine f) (r.state a) k = p.relation S k := by
    obtain ⟨i,x,v⟩ := b
    have d := v.2.1
    have c := r.decode o x v
    rw [g,moreYes _ _ _ e] at d
    rw [g,moreRel _ _ _ e] at c
    exact ⟨_,Run.basic u (o.lower x),r.extendsAt o x,d,c⟩
  induction s with
  | @first r a g o y =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y] at b; exact False.elim b
    exact l r a g (by rw [y]; exact Basic.empty _) o.ordinal b
  | @next r a n B v g o y ih =>
    rcases (r.has o.ordinal _).mp h with b|b
    · rw [y,hasRaise] at b
      rcases b with b|rfl
      · obtain ⟨U,u,z,d,t⟩ := ih b
        have j : Extends (machine f) B (r.state a) := by
          refine ⟨(extendsBase y o v.checks).1,?_⟩
          intro z h
          apply Or.inl
          rw [y]
          exact Or.inl h
        exact ⟨_,u,z.chain j,d,(j.stable b).2.symm.trans t⟩
      simp [Additional,tower,markEq] at e
    exact l r a g (by rw [y]; exact v.basic.raise _) o.ordinal b

theorem Track.usable (s : Track m p n T) (i : Nat) (b : i < n) :
    Usable m T (tower m i) := by
  obtain ⟨R,h,q,e⟩ := s.lower i b
  refine ⟨(s.checks.below _).mpr b,?_⟩
  rw [e]
  exact fun _ _ h => Stable.eq q.stable h

end
end IIR.Table

/-! Register actual outputs of this level and the codes for finite domains. Keep the
permissions from higher levels as given. Deciding the full higher table inside the old
domain is unnecessary. -/
namespace IIR.Table
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

variable {f : Frame M w} {p : Rules (Digits M w)} {T S P : Predicate (Digits M w)}
variable {x y z k : Digits M w}

open Reduce.Slice
variable {key : Key (Digits M w)} {u : Params (Digits M w)}
    {r₁ : Run M w (machine f)}

theorem Track.present (s : Track (machine f) (rules (machine f)) n T) :
    ∃ (r : Run M w (machine f)) (d : D), r.rules = base (machine f) (rules (machine f)) ∧
      Place M w d ∧ Ladder M w d ∧ Stored M d r.seed ∧ Generated f r.seed ∧
      T = r.state (height f d) := by
  cases s with
  | @first r a g l e =>
    obtain ⟨d,h,y,z,t⟩ := l.ground
    exact ⟨r,d,g,h,y,z,by rw [e]; exact Generated.none _,congrArg r.state t⟩
  | @next r a k V t g l e =>
    obtain ⟨d,h,y,z,v⟩ := l.ground
    have b : Generated f V := fun _ q j => t.induct q j
    exact ⟨r,d,g,h,y,z,by rw [e]; exact b.up k t.checks.fresh,congrArg r.state v⟩

theorem menuBasic {A : Type} {μ : Machine A} (v : View μ M w) (L : List A) :
    Basic v (fun x => x ∈ L) := by
  induction L with
  | nil =>
    simp only [List.not_mem_nil]
    exact Basic.empty _
  | cons t L h =>
    simp only [List.mem_cons]
    apply Seen.lam
    intro X σ π _ x y
    exact (y.eq (Seen.fixed _ _)).or ((h.any σ).use y)

theorem Track.menu (s : Track (machine f) (rules (machine f)) n T)
    (L : List (Digits M w))
    (i : ∀ a, Need (machine f) key T a → a ∈ L)
    (v : ∀ a, a ∈ L → Has (machine f) T a) (z) :
    Has (machine f) T (key.type (machine f) z) := by
  obtain ⟨r,d,g,h,b,k,_,rfl⟩ := s.present
  exact byCover g h k (collection g h k b) (menuBasic _ L) i v z

theorem Track.issued (s : Track (machine f) (rules (machine f)) n T)
    (h : Sufficient (machine f) T key)
    (b : ∀ t a, Reached (machine f) T key t → Request (machine f) t a →
      a = two (machine f) ∨ a = pt (machine f)) (z) :
    Has (machine f) T (key.type (machine f) z) := by
  refine s.menu [key.index,two (machine f),pt (machine f)] ?_ ?_ z
  · rintro a (rfl|⟨t,a₀,e⟩)
    · exact List.Mem.head _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact .inr (b _ _ a₀ e)
  intro a i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl|rfl|rfl
  · exact h.1
  · exact s.checks.closed.bit
  exact s.checks.closed.unit

end
end IIR.Table

/-! In both ranges of levels, register a carrier at its data level along the finite
sequence. For strictly lower branching, the diagonal of the decoding relation at the
first appearance of the universe code covers the actual requests. -/
namespace IIR.Table
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

variable {f : Frame M w} {p : Rules (Digits M w)} {T S P : Predicate (Digits M w)}
variable {x y z k : Digits M w}

open Reduce.Slice
variable {key : Key (Digits M w)} {u : Params (Digits M w)}
    {r₁ : Run M w (machine f)}

theorem smallEarlier (g : r₁.rules = base (machine f) (rules (machine f)))
    (h : Place M w d) (l : Ladder M w d) (s : Stored M d r₁.seed)
    (gen : Generated f r₁.seed) (t : Basic (actual f) T)
    (ext : Extends (machine f) (r₁.state (height f d)) T)
    (q : Authorized (machine f) T u key)
    (y : Fits (machine f) T (r₁.state (height f d)) u key)
    (v : Has (machine f) (r₁.state (height f d)) u.small)
    (z) : Has (machine f) (r₁.state (height f d)) (key.type (machine f) z) := by
  let m := machine f
  have o := ordinal_height f h.trans
  have b := (gen.run g o).induct (t.decodingOK key u) (p := key)
    (fun _ w d => q.decodingStep d (w.chain ext))
  obtain ⟨i,w,e⟩ := ((localLimit f r₁ (alg g) s h).badge u.small).early v
  have eq := ((((r₁.extendsAt o w).chain ext).stable) e).2
  have v₀ : Basic (h.view f) (fun x => x = key.index ∨ Q m (r₁.state i) u.small x x) := by
    apply Seen.lam
    intro X σ π _ x c
    exact (c.eq (Seen.fixed _ _)).or (((here (alg g) h s w).any σ).rel (Seen.fixed _ _) c c)
  refine byCover g h s (collection g h s l) v₀ ?_ ?_ z
  · rintro x (rfl|⟨x,w,r⟩)
    · exact .inl rfl
    have k := q.look (b.1 _ w)
    right
    rw [eq]
    have m₀ := q.sound q.based.1.1
    rcases r with ⟨_,rfl⟩|⟨_,_,rfl⟩
    · obtain ⟨_,_,_,o,_⟩ := headArg k
      exact m₀.left o
    obtain ⟨_,_,_,_,o,_⟩ := headRec k
    exact m₀.left o
  rintro x (rfl|u₀)
  · exact y.1
  exact y.2 _ _ (eq ▸ u₀)

variable {v : Levels} {I I' O O' : Digits M w}

theorem Track.formed (s : Track (machine f) (rules (machine f)) n T)
    (l : v.top < n) (g : Schema.Inputs (machine f) T v I I' O O')
    (q : Authorized (machine f) T (Schema.packet (machine f) v I O) key)
    (idx : Ordinary.Univ (machine f) T v.data key.index k)
    (range : v.j ≤ v.data ∨ v.i < v.data) (z) :
    Ordinary.Univ (machine f) T v.data (key.type (machine f) z) (key.type (machine f) z) := by
  have hl := Nat.lt_of_le_of_lt (Nat.le_max_left v.data v.sig) l
  obtain ⟨S,t,ext,e⟩ := s.lower v.data hl
  have lv : LevelsAt (machine f) T S v.data := by
    intro j b x y h
    rw [← e]
    exact s.subtype b hl h
  have index : Has (machine f) S I := by
    cases x : v.shape with
    | plain =>
      rw [(g.plain x).1]
      exact t.checks.closed.unit
    | indexed k =>
      exact (lv k (by simp [Levels.data,x]; omega) _ _ (g.indexed x).1).1
  have fit : Fits (machine f) T S (Schema.packet (machine f) v I O) key :=
    ⟨(lv _ (Nat.le_refl _) _ _ idx).1,fun a b k => (lv _ (Carrier.data_le v) a b k).1⟩
  have paid : Has (machine f) S (key.type (machine f) z) := by
    obtain ⟨r,d,b,h,y,a,u,rfl⟩ := t.present
    rcases range with c|c
    · have o := lowOutput g index ext t.checks.sound lv c
      exact output b h a u s.basic ext q fit y o z
    exact smallEarlier b h y a u s.basic ext q fit ((t.checks.below _).mpr c) z
  unfold Ordinary.Univ
  rw [e]
  exact ⟨paid,paid,rfl⟩

end
end IIR.Table

/-! The second model cover supplies every required finite sequence of ordinary levels,
including in source models with nonstandard natural numbers. -/
namespace IIR

namespace Thin
open SetLogic SetLogic.PR SetLogic.Ordinal SetLogic.Triple SetLogic.Increment IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {i k : Nat} {C : F 0}

theorem havePlace (f : Frame M w) (a : TrueIn M (ax 2)) (x : D) :
    ∃ d, M.mem x d ∧ Table.Place M w d ∧ Reduce.Slice.Ladder M w d := by
  obtain ⟨d,h,k,v⟩ := (read M (ax 1)).mp a x
  exact ⟨d,h,Table.inside f k,ladder f k v⟩

open Numeric Table

end Thin

end IIR

/-! Recheck on ordinary levels the semantic arguments independent of reflection. The
first group uses only results already proved separately. -/
namespace IIR

namespace Table.Align
open SetLogic SetLogic.PR Numeric Arithmetic

theorem basedBefore {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
    {a : D} {r : Run M w m} {u : Table.Params (Digits M w)} :
    Bench r a → Based m (r.state a) u → ∃ i, M.mem i a ∧ Limit r i ∧ Based m (r.state i) u :=
  @IIR.Table.Bench.basedBefore D M a w m r u

theorem basic {D : Type} {M : Model D} {w : D} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    Track (machine f) p n T → Basic (actual f) T :=
  @IIR.Table.Track.basic D M w n f p T

theorem checks {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Track m p n T → Checks m p n T :=
  @IIR.Table.Track.checks D M w n m p T

theorem induct {D : Type} {M : Model D} {w : D} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    ∀ {P : Predicate (Digits M w)}, Track (machine f) p n T → Basic (actual f) P →
      StepOn (machine f) p P T → validOn (machine f) P T :=
  @IIR.Table.Track.induct D M w n f p T

theorem last {D : Type} {M : Model D} {w : D} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    Track (machine f) p n T → ∃ (r : Run M w (machine f)) (a : D),
      r.rules = base (machine f) p ∧ Basic (actual f) r.seed ∧ Bench r a ∧ T = r.state a :=
  @IIR.Table.Track.last D M w n f p T

theorem lower {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Track m p n T → ∀ i, i < n →
      ∃ R, Track m p i R ∧ Extends m R T ∧ Q m T (tower m i) = TypeEq m R :=
  @IIR.Table.Track.lower D M w n m p T

theorem retained {D : Type} {M : Model D} {w : D} {k : Digits M w} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} {f : Frame M w} :
    Track (machine f) p n T → Additional (machine f) k → Has (machine f) T k →
      ∃ S, Basic (actual f) S ∧ Extends (machine f) S T ∧ p.valid S k ∧
        Q (machine f) T k = p.relation S k :=
  @IIR.Table.Track.retained D M w n f p T k

theorem subtype {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Track m p n T → ∀ {i j : Nat}, i ≤ j → j < n → ∀ {x y},
      Q m T (tower m i) x y → Q m T (tower m j) x y :=
  @IIR.Table.Track.subtype D M w n m p T

theorem usable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)} {p : Rules (Digits M w)}
    {T : Predicate (Digits M w)} {n : Nat} :
    Track m p n T → ∀ i, i < n → Usable m T (tower m i) :=
  @IIR.Table.Track.usable D M w n m p T

end Table.Align

recheck_declarations [
  IIR.Table.Mahlo => IIR.Table.Bench,
  IIR.Table.Mahlo.basedBefore => IIR.Table.Align.basedBefore,
  IIR.Table.Mahlo.toLimit => IIR.Table.Bench.toLimit,
  IIR.Table.Series => IIR.Table.Track,
  IIR.Table.Series.basic => IIR.Table.Align.basic,
  IIR.Table.Series.checks => IIR.Table.Align.checks,
  IIR.Table.Series.induct => IIR.Table.Align.induct,
  IIR.Table.Series.last => IIR.Table.Align.last,
  IIR.Table.Series.lower => IIR.Table.Align.lower,
  IIR.Table.Series.retained => IIR.Table.Align.retained,
  IIR.Table.Series.subtype => IIR.Table.Align.subtype,
  IIR.Table.Series.usable => IIR.Table.Align.usable
] [
  IIR.Carrier.plain_zero => IIR.Stage.Carrier.plain_zero,
  IIR.Counting.root_step => IIR.Stage.Counting.root_step,
  IIR.Ordinary.decode => IIR.Stage.Ordinary.decode,
  IIR.Ordinary.encode_bool => IIR.Stage.Ordinary.encode_bool,
  IIR.Ordinary.encode_path => IIR.Stage.Ordinary.encode_path,
  IIR.Ordinary.encode_unit => IIR.Stage.Ordinary.encode_unit,
  IIR.Schema.index_unique => IIR.Stage.Schema.index_unique,
  IIR.Schema.index_zero => IIR.Stage.Schema.index_zero,
  IIR.Table.Series.agree => IIR.Table.Track.agree,
  IIR.Table.Series.align => IIR.Table.Track.align,
  IIR.Table.Series.level => IIR.Table.Track.level,
  IIR.Table.Series.world._proof_1 => IIR.Table.Track.world._proof_1,
  IIR.Table.Series.world._proof_2 => IIR.Table.Track.world._proof_2,
  IIR.Table.Series.world._proof_3 => IIR.Table.Track.world._proof_3,
  IIR.Table.Series.world._proof_4 => IIR.Table.Track.world._proof_4,
  IIR.Table.closedCarrier => IIR.Stage.Table.closedCarrier,
  IIR.Table.completeSig => IIR.Stage.Table.completeSig,
  IIR.Table.deriveSig => IIR.Stage.Table.deriveSig,
  IIR.Table.jointly => IIR.Stage.Table.jointly,
  IIR.Table.unroll => IIR.Stage.Table.unroll,
  IIR.Carrier.admissible => IIR.Stage.Carrier.admissible,
  IIR.Carrier.index_level => IIR.Stage.Carrier.index_level,
  IIR.Counting.full_recognition => IIR.Stage.Counting.full_recognition,
  IIR.Counting.pay_done => IIR.Stage.Counting.pay_done,
  IIR.Ordinary.at_point_form => IIR.Stage.Ordinary.at_point_form,
  IIR.Ordinary.decode_lift => IIR.Stage.Ordinary.decode_lift,
  IIR.Ordinary.encode_sum => IIR.Stage.Ordinary.encode_sum,
  IIR.Ordinary.ident_read => IIR.Stage.Ordinary.ident_read,
  IIR.Ordinary.sums_form => IIR.Stage.Ordinary.sums_form,
  IIR.Schema.compare_map => IIR.Stage.Schema.compare_map,
  IIR.Schema.default_map => IIR.Stage.Schema.default_map,
  IIR.Schema.form_at => IIR.Stage.Schema.form_at,
  IIR.Schema.index_form => IIR.Stage.Schema.index_form,
  IIR.Schema.index_related => IIR.Stage.Schema.index_related,
  IIR.Table.Series.world => IIR.Table.Track.world,
  IIR.Table.extensionDescribes => IIR.Stage.Table.extensionDescribes,
  IIR.Table.foldSig => IIR.Stage.Table.foldSig,
  IIR.Table.hypEquivalent => IIR.Stage.Table.hypEquivalent,
  IIR.Table.inspectCarrier => IIR.Stage.Table.inspectCarrier,
  IIR.Table.reads => IIR.Stage.Table.reads,
  IIR.Table.saveNode => IIR.Stage.Table.saveNode,
  IIR.Table.signatureMin => IIR.Stage.Table.signatureMin,
  IIR.Table.signaturePer => IIR.Stage.Table.signaturePer,
  IIR.Carrier.respects => IIR.Stage.Carrier.respects,
  IIR.Carrier.together => IIR.Stage.Carrier.together,
  IIR.Counting.node_next => IIR.Stage.Counting.node_next,
  IIR.Counting.node_zero => IIR.Stage.Counting.node_zero,
  IIR.Ordinary.motive_form => IIR.Stage.Ordinary.motive_form,
  IIR.Ordinary.motive_read => IIR.Stage.Ordinary.motive_read,
  IIR.Ordinary.target => IIR.Stage.Ordinary.target,
  IIR.Ordinary.tests_form => IIR.Stage.Ordinary.tests_form,
  IIR.Ordinary.use_family => IIR.Stage.Ordinary.use_family,
  IIR.Schema.bind_index => IIR.Stage.Schema.bind_index,
  IIR.Schema.goal_change => IIR.Stage.Schema.goal_change,
  IIR.Schema.map_form => IIR.Stage.Schema.map_form,
  IIR.Schema.map_related => IIR.Stage.Schema.map_related,
  IIR.Schema.parameters_form => IIR.Stage.Schema.parameters_form,
  IIR.Schema.return_form => IIR.Stage.Schema.return_form,
  IIR.Table.Series.piForm => IIR.Table.Track.piForm,
  IIR.Table.Series.piIntro => IIR.Table.Track.piIntro,
  IIR.Table.authorized => IIR.Stage.Table.authorized,
  IIR.Table.decodeNode => IIR.Stage.Table.decodeNode,
  IIR.Table.earlierSig => IIR.Stage.Table.earlierSig,
  IIR.Table.payIff => IIR.Stage.Table.payIff,
  IIR.Table.readCarrier => IIR.Stage.Table.readCarrier,
  IIR.Table.sameSig => IIR.Stage.Table.sameSig,
  IIR.Table.shifted => IIR.Stage.Table.shifted,
  IIR.Table.typedTail => IIR.Stage.Table.typedTail,
  IIR.Counting.as_node => IIR.Stage.Counting.as_node,
  IIR.Ordinary.boolean_form => IIR.Stage.Ordinary.boolean_form,
  IIR.Ordinary.cases_form => IIR.Stage.Ordinary.cases_form,
  IIR.Ordinary.form_equal => IIR.Stage.Ordinary.form_equal,
  IIR.Ordinary.motive_base => IIR.Stage.Ordinary.motive_base,
  IIR.Ordinary.pairs_form => IIR.Stage.Ordinary.pairs_form,
  IIR.Ordinary.sum_read => IIR.Stage.Ordinary.sum_read,
  IIR.Schema.Checked.index => IIR.Stage.Schema.Checked.index,
  IIR.Schema.bind_map => IIR.Stage.Schema.bind_map,
  IIR.Schema.output_form => IIR.Stage.Schema.output_form,
  IIR.Schema.over_form => IIR.Stage.Schema.over_form,
  IIR.Schema.section_form => IIR.Stage.Schema.section_form,
  IIR.Table.arrangement => IIR.Stage.Table.arrangement,
  IIR.Table.fill => IIR.Stage.Table.fill,
  IIR.Table.issueSig => IIR.Stage.Table.issueSig,
  IIR.Table.nodeEq => IIR.Stage.Table.nodeEq,
  IIR.Table.payEq => IIR.Stage.Table.payEq,
  IIR.Table.readSig => IIR.Stage.Table.readSig,
  IIR.Ordinary.at_proof_form => IIR.Stage.Ordinary.at_proof_form,
  IIR.Ordinary.constant => IIR.Stage.Ordinary.constant,
  IIR.Ordinary.equation => IIR.Stage.Ordinary.equation,
  IIR.Ordinary.motive_target => IIR.Stage.Ordinary.motive_target,
  IIR.Ordinary.projection_form => IIR.Stage.Ordinary.projection_form,
  IIR.Schema.Checked.map => IIR.Stage.Schema.Checked.map,
  IIR.Schema.checked_over => IIR.Stage.Schema.checked_over,
  IIR.Schema.results_form => IIR.Stage.Schema.results_form,
  IIR.Table.carrierEq => IIR.Stage.Table.carrierEq,
  IIR.Table.formSig => IIR.Stage.Table.formSig,
  IIR.Table.samePay => IIR.Stage.Table.samePay,
  IIR.Ordinary.bool_valid => IIR.Stage.Ordinary.bool_valid,
  IIR.Ordinary.boolean_valid => IIR.Stage.Ordinary.boolean_valid,
  IIR.Ordinary.cases_valid => IIR.Stage.Ordinary.cases_valid,
  IIR.Ordinary.eq_valid => IIR.Stage.Ordinary.eq_valid,
  IIR.Ordinary.fst_beta => IIR.Stage.Ordinary.fst_beta,
  IIR.Ordinary.fst_valid => IIR.Stage.Ordinary.fst_valid,
  IIR.Ordinary.no_valid => IIR.Stage.Ordinary.no_valid,
  IIR.Ordinary.pair_eta => IIR.Stage.Ordinary.pair_eta,
  IIR.Ordinary.pair_valid => IIR.Stage.Ordinary.pair_valid,
  IIR.Ordinary.path_beta => IIR.Stage.Ordinary.path_beta,
  IIR.Ordinary.path_form => IIR.Stage.Ordinary.path_form,
  IIR.Ordinary.refl_valid => IIR.Stage.Ordinary.refl_valid,
  IIR.Ordinary.sigma_valid => IIR.Stage.Ordinary.sigma_valid,
  IIR.Ordinary.snd_beta => IIR.Stage.Ordinary.snd_beta,
  IIR.Ordinary.snd_valid => IIR.Stage.Ordinary.snd_valid,
  IIR.Ordinary.sole_valid => IIR.Stage.Ordinary.sole_valid,
  IIR.Ordinary.star_valid => IIR.Stage.Ordinary.star_valid,
  IIR.Ordinary.unit_valid => IIR.Stage.Ordinary.unit_valid,
  IIR.Ordinary.yes_valid => IIR.Stage.Ordinary.yes_valid,
  IIR.Table.agreesPay => IIR.Stage.Table.agreesPay,
  IIR.Table.sigAt => IIR.Stage.Table.sigAt,
  IIR.Ordinary.equations => IIR.Stage.Ordinary.equations,
  IIR.Ordinary.path_valid => IIR.Stage.Ordinary.path_valid,
  IIR.Table.elimination => IIR.Stage.Table.elimination,
  IIR.Table.highSig => IIR.Stage.Table.highSig,
  IIR.Table.unpack => IIR.Stage.Table.unpack,
  IIR.Ordinary.symbols => IIR.Stage.Ordinary.symbols,
  IIR.Schema.high => IIR.Stage.Schema.high,
  IIR.Table.computation => IIR.Stage.Table.computation,
  IIR.Table.hypDescribes => IIR.Stage.Table.hypDescribes,
  IIR.Table.inputDescribes => IIR.Stage.Table.inputDescribes,
  IIR.Table.outputAgreement => IIR.Stage.Table.outputAgreement,
  IIR.Table.sections => IIR.Stage.Table.sections,
  IIR.Schema.read => IIR.Stage.Schema.read,
  IIR.Schema.sig_valid => IIR.Stage.Schema.sig_valid,
  IIR.Schema.solid => IIR.Stage.Schema.solid,
  IIR.Table.inputForm => IIR.Stage.Table.inputForm,
  IIR.Carrier.related => IIR.Stage.Carrier.related,
  IIR.Schema.arg_head => IIR.Stage.Schema.arg_head,
  IIR.Schema.rec_head => IIR.Stage.Schema.rec_head,
  IIR.Schema.sig_form => IIR.Stage.Schema.sig_form,
  IIR.Schema.stop_head => IIR.Stage.Schema.stop_head,
  IIR.Carrier.fam_form => IIR.Stage.Carrier.fam_form,
  IIR.Carrier.outputs => IIR.Stage.Carrier.outputs,
  IIR.Schema.at_stop => IIR.Stage.Schema.at_stop,
  IIR.Schema.goal_form => IIR.Stage.Schema.goal_form,
  IIR.Schema.later_form => IIR.Stage.Schema.later_form,
  IIR.Schema.ordinary_form => IIR.Stage.Schema.ordinary_form,
  IIR.Schema.plain_normal => IIR.Stage.Schema.plain_normal,
  IIR.Schema.stop_form => IIR.Stage.Schema.stop_form,
  IIR.Schema.arg_form => IIR.Stage.Schema.arg_form,
  IIR.Schema.at_arg_case => IIR.Stage.Schema.at_arg_case,
  IIR.Schema.at_rec => IIR.Stage.Schema.at_rec,
  IIR.Schema.branches => IIR.Stage.Schema.branches,
  IIR.Schema.rec_form => IIR.Stage.Schema.rec_form,
  IIR.Schema.stop_valid => IIR.Stage.Schema.stop_valid,
  IIR.Schema.arg_valid => IIR.Stage.Schema.arg_valid,
  IIR.Schema.check_stop => IIR.Stage.Schema.check_stop,
  IIR.Schema.checked_close => IIR.Stage.Schema.checked_close,
  IIR.Schema.four_form => IIR.Stage.Schema.four_form,
  IIR.Schema.rec_valid => IIR.Stage.Schema.rec_valid,
  IIR.Schema.result => IIR.Stage.Schema.result,
  IIR.Schema.check_arg => IIR.Stage.Schema.check_arg,
  IIR.Schema.check_law => IIR.Stage.Schema.check_law,
  IIR.Schema.check_rec => IIR.Stage.Schema.check_rec,
  IIR.Schema.fold_form => IIR.Stage.Schema.fold_form,
  IIR.Schema.arg_law => IIR.Stage.Schema.arg_law,
  IIR.Schema.fold_valid => IIR.Stage.Schema.fold_valid,
  IIR.Schema.rec_law => IIR.Stage.Schema.rec_law,
  IIR.Schema.stop_law => IIR.Stage.Schema.stop_law,
  IIR.Schema.equations => IIR.Stage.Schema.equations,
  IIR.Schema.symbols => IIR.Stage.Schema.symbols
]

end IIR

/-! On ordinary levels the numerical carrier uses just the Boolean and unit domains.
Any transitive KP domain containing the internal naturals suffices to recover the
original code. -/
namespace IIR

namespace Stage
open SetLogic SetLogic.PR Numeric Arithmetic IIR.Table IIR.Counting
variable {D : Type} {M : Model D} {w d : D} {f : Frame M w}
variable {T : Predicate (Digits M w)} {n : Nat}
  (s : Track (machine f) (rules (machine f)) n T)

include s in
theorem Counting.has_number (d : Nat) (e : Digits M w) :
    Has (machine f) T (numberCode (machine f) d e) := by
  rw [key_eq]
  apply s.issued
  · refine ⟨s.checks.closed.unit,?_⟩
    intro t a h k
    rcases asks ((Stage.Counting.full_recognition s d e).1 _ h) k with rfl|rfl
    · exact s.checks.closed.bit
    exact s.checks.closed.unit
  · intro t a h k
    exact asks ((Stage.Counting.full_recognition s d e).1 _ h) k

recheck_declarations [
  IIR.Counting.as_node => IIR.Stage.Counting.as_node,
  IIR.Counting.full_recognition => IIR.Stage.Counting.full_recognition,
  IIR.Counting.has_number => IIR.Stage.Counting.has_number,
  IIR.Ordinary.target => IIR.Stage.Ordinary.target,
  IIR.Table.Mahlo => IIR.Table.Bench,
  IIR.Table.Mahlo.toLimit => IIR.Table.Bench.toLimit,
  IIR.Table.Series => IIR.Table.Track,
  IIR.Table.Series.basic => IIR.Table.Align.basic,
  IIR.Table.Series.casesOn => IIR.Table.Track.casesOn,
  IIR.Table.Series.checks => IIR.Table.Align.checks,
  IIR.Table.Series.first => IIR.Table.Track.first,
  IIR.Table.Series.next => IIR.Table.Track.next,
  IIR.Table.jointly => IIR.Stage.Table.jointly,
  IIR.Table.readCarrier => IIR.Stage.Table.readCarrier
] [
  IIR.Counting.read_number => IIR.Stage.Counting.read_number,
  IIR.Counting.number_relation => IIR.Stage.Counting.number_relation,
  IIR.Counting.edge_form => IIR.Stage.Counting.edge_form,
  IIR.Counting.has_numeral => IIR.Stage.Counting.has_numeral,
  IIR.Counting.number_form => IIR.Stage.Counting.number_form,
  IIR.Counting.earlier_form => IIR.Stage.Counting.earlier_form,
  IIR.Counting.earlier_read => IIR.Stage.Counting.earlier_read,
  IIR.Access.fits => IIR.Stage.Access.fits,
  IIR.Access.cover => IIR.Stage.Access.cover,
  IIR.Access.represented => IIR.Stage.Access.represented
]

end Stage

end IIR

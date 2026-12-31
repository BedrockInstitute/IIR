module

public import IIR.Cuts.Columns

@[expose] public section

set_option autoImplicit false

/-! The comparator below a displayed endpoint is the original
comparator restricted on both sides. It does not decide a truncated
proof predicate. This identity holds on the full internal number object. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

def side (E : B 2) (c : Bool) (x : Tm 2) (n : Nat) : B 2 :=
  match c with
  | false => SetLogic.Line.Head (tree E) x (lit n)
  | true => .disj (SetLogic.Line.Head (tree E) x (lit n)) (.eq x (lit n))

def withinCut (R : N → N → Prop) (c : Bool) (x k : N) :=
  R x k ∨ c = true ∧ x = k

def restrictedTo (R : N → N → Prop) (c : Bool) (k v u : N) :=
  R v u ∧ withinCut R c v k ∧ withinCut R c u k

def test (E : B 2) (c : Bool) (n : Nat) : B 2 :=
  .both (tree E) (.both (side E c (.var 0) n) (side E c (.var 1) n))

def piece (H : B 2) (c : Bool) (n : Nat) := Algebra.compile (test (graph H) c n)

theorem decision (E : B 2) (c : Bool) (x : Tm 2) (n : Nat) (a : Ops N) (ρ : Fin 2 → N) :
    (side E c x n).eval a ρ ↔
      withinCut (prior E a) c (x.eval a ρ) ((lit n).eval a ρ) := by
  have e (y z : N) : header (tree E) a y z ↔ prior E a y z := readTree ..
  cases c <;> simp [side,B.eval,eval_Head,e,withinCut]

theorem readTest (E : B 2) (c : Bool) (n : Nat) (a : Ops N) (v u : N) :
    (test E c n).eval a (args v u) ↔
    restrictedTo (prior E a) c ((lit n).eval a (args v u)) v u := by
  simp only [test,B.eval,readTree,decision,Tm.eval,restrictedTo]
  rfl

theorem segmentOf (H : B 2) (c : Bool) (n v u : Nat) :
    PR.holds (piece H c n) v u ↔ restrictedTo (PR.holds (whole H)) c n v u := by
  have e : PR.holds (whole H) = prior (graph H) usual :=
    funext fun _ => funext fun _ => propext (Browse.actual ..)
  rw [e]
  exact (Algebra.eval_compile (test (graph H) c n) (args v u)).trans
    (by rw [readTest,plainLit])

theorem internalCut (f : Frame M w) (H : B 2) (c : Bool) (n : Nat) (v u : Digits M w) :
    f.arithmetic.rel (piece H c n) v u ↔
    restrictedTo (f.arithmetic.rel (whole H)) c (f.numeral n) v u := by
  have e : f.arithmetic.rel (whole H) = prior (graph H) f.ops :=
    funext fun _ => funext fun _ => propext ((f.test_ok (tree (graph H)) _).trans (readTree ..))
  rw [e]
  exact (f.test_ok (test (graph H) c n) (args v u)).trans (by rw [readTest,readLit])

theorem pieces (p : Issuer S H) (c : Bool) (n : Nat) :
    Provable S (PR.WF (piece H c n)) := by
  apply realizeWF p
  intro D M w f t X e g
  apply Browse.realize f (Ribbon.certify f (restricted f p t n)) X e
  intro u ih
  apply g
  intro v h
  have l := (readTest ..).mp ((f.test_ok (test (graph H) c n) _).mp h)
  rw [readLit] at l
  exact ih v ((f.test_ok (tree (partialGraph H n)) _).mpr ((readTree ..).mpr
    ((agrees f (l.2.1.imp_right And.right) (l.2.2.imp_right And.right)).mp l.1)))

end Stratification.FiniteBounds.Capped

/-! Using ordinary natural-number induction, the identical map
also embeds the closed cut into the paid linear comparison. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

theorem usualPath (h : prior (graph H) usual v n ∨ v = n) :
    path (graph H) usual v ↔ path (partialGraph H n) usual v := by
  refine ⟨fun g => ?_,larger⟩
  obtain ⟨x,b⟩ := beginning g
  have m : x < n := by
    rcases h with (⟨bad,_⟩|⟨_,w,c⟩)|rfl
    · exact (bad g).elim
    · obtain ⟨y,a⟩ := beginning w
      exact Nat.lt_of_le_of_lt (first_le g c b w a) a.1
    · exact b.1
  obtain ⟨r,_,t,_⟩ := (show path (graph H) usual v from g)
  apply smaller g
  intro i y k j d u p l
  rw [plainLit]
  induction i generalizing y j d with
  | zero =>
    rw [g.single b p] at l
    exact Nat.lt_trans l.key m
  | succ i ih =>
    obtain ⟨z,c⟩ := g.atIndex t (Nat.le_of_succ_le (t.index p))
    obtain ⟨k',x,t',l',x',t'',s',z',e,_⟩ := (readGraph ..).mp (g.edge c p)
    rw [← e,← (l.same s').1] at z'
    exact ih _ _ _ c z'

theorem overline (p : Issuer S H) (n : Nat) : supports S (whole H) n := by
  refine ⟨partialLine H n,⟨Browse.strict _,payable p n⟩,?_⟩
  intro u v h b
  have c : PR.holds (whole H) v n := b.elim ((linearity H).trans h) (fun e => e ▸ h)
  apply (Browse.actual ..).mpr
  unfold prior
  rw [← usualPath (n:=n) (v:=v) (H:=H) (.inl ((Browse.actual ..).mp c)),
    ← usualPath (n:=n) (v:=u) (H:=H) (b.imp_left (Browse.actual ..).mp)]
  exact (Browse.actual ..).mp h

theorem well (p : Issuer S H) (a : Reliable S) : WellFounded (PR.holds (whole H)) :=
  established (linearity H) a (overline p)

end Stratification.FiniteBounds.Capped

/-! No ordinal strength is lost by attaching the receipt.
The chosen column works for every genuine comparison of q. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

theorem sectionFor (a : Issuer S H) (p : Provable S (PR.WF q)) :
    ∃ k, ∀ y x, PR.holds q y x → ∃ z, header (graph H) usual (ref k y) z ∧
      header (graph H) usual z (ref k x) := by
  obtain ⟨d,g⟩ := a.grant p
  let k := ref (Action.compile q) d
  refine ⟨k,?_⟩
  intro y x e
  obtain ⟨b,h⟩ := (edge_iff q y x).mp e
  let i := b+1
  have nz : i ≠ 0 := Nat.succ_ne_zero _
  have s : header (stamped H) usual k i :=
    (stamp ..).mpr ⟨_,_,indexed ..,g d (Nat.le_refl _)⟩
  have r : edge dispatch usual k b y x := (deliver ..).mpr ⟨_,_,indexed ..,h⟩
  exact ⟨row k y i,
    (readGraph ..).mpr ⟨k,y,0,k,y,i,indexed ..,indexed ..,rfl,.inl ⟨rfl,nz,rfl⟩⟩,
    (readGraph ..).mpr ⟨k,y,i,k,x,0,indexed ..,indexed ..,rfl,
      .inr ⟨nz,s,b,Nat.lt_succ_self _,r⟩⟩⟩

theorem taller (a : Issuer S H) (w : WellFounded (PR.holds (whole H)))
    (p : Provable S (PR.WF q)) :
    ∃ f : Nat → Nat, ∀ y x, PR.holds q y x → PR.holds (whole H) (f y) (f x) := by
  obtain ⟨f,r⟩ := Browse.index (E:=graph H) w
  obtain ⟨k,s⟩ := sectionFor a p
  refine ⟨fun i => f (ref k i),?_⟩
  intro y x e
  obtain ⟨z,t,u⟩ := s _ _ e
  exact (linearity H).trans (r _ _ t) (r _ _ u)

theorem value (a : Issuer S H) (w : WellFounded (PR.holds (whole H))) :
    lineType (whole H) (linearity H) w = o S := by
  have r : Reliable S := by
    intro q h
    obtain ⟨f,l⟩ := taller a w h.2
    exact pull_wf w f (fun s => l _ _ s)
  apply le_antisymm (caps (linearity H) r w (overline a))
  apply o_le
  intro q h _
  obtain ⟨f,l⟩ := taller a w h.2
  exact le_type.mpr ⟨f,fun s => l _ _ s⟩

theorem exactReliability (a : Issuer S H) :
    WellFounded (PR.holds (whole H)) ↔ Reliable S := by
  refine ⟨fun w q p => ?_,well a⟩
  obtain ⟨f,l⟩ := taller a w p.2
  exact pull_wf w f (fun s => l _ _ s)

end Stratification.FiniteBounds.Capped

/-! A strict portion of an initial segment is an order in its
own right. Isolated points outside it do not affect its rank bound. -/
namespace Stratification.FiniteBounds.Capped
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR SetLogic.Uniform SetLogic.Ordinal
open Stratification.FiniteBounds.Ribbon Stratification.FiniteBounds.Browse Stratification.FiniteBounds.Scale
open Stratification.FiniteBounds.Series
variable {D N : Type} {M : Model D} {w : D} {S : AxSet} {L H : B 2}
  {i j k d t n x y u v : Nat} {q : PR 2} {a : Ops N}

variable {α β : Ord} {c : Bool}

theorem subBound (w : WellFounded (PR.holds (whole H)))
    (s : Short (PR.holds (piece H c k)) α) :
    rank (line _ (linearity H) w) k ≤ α := by
  obtain ⟨h,d,m⟩ := s
  obtain ⟨A,rfl⟩ := exists_type α
  let loc := fun i => SetLogic.Ordinal.realize (m i)
  let f := fun i => (loc i).choose
  have e : ∀ i, h i = rank A (f i) := fun i => (loc i).choose_spec
  refine le_type.mpr ⟨fun i => f i.val,?_⟩
  intro i j t
  apply rank_lt_rank.mp
  have a : PR.holds (piece H c k) i.val j.val :=
    (segmentOf ..).mpr ⟨t,.inl i.property,.inl j.property⟩
  exact (e i.val ▸ (e j.val ▸ (d a : h i.val < h j.val)))

def resists (H : B 2) (β : Ord) (z : Nat) :=
  ∀ k, PR.holds (whole H) z k ∨ z = k → ∀ c q,
    (∃ α, α < β ∧ Short (PR.holds q) α) → ¬Answers (PR.holds (piece H c k)) (PR.holds q)

theorem boundary (w : WellFounded (PR.holds (whole H)))
    (h : β < lineType (whole H) (linearity _) w) :
    ∃ z, β = rank (line _ (linearity H) w) z ∧ resists H β z := by
  let A := line _ (linearity H) w
  obtain ⟨z,e⟩ := SetLogic.Ordinal.realize (A:=A) h
  refine ⟨z,e,?_⟩
  rintro k b c q ⟨α,t,s⟩ a
  have u := subBound w (shrinks a s)
  have l : rank A z ≤ rank A k := by
    rcases b with b|rfl
    · exact lt_le (rank_lt_rank.mpr b)
    · exact le_refl _
  exact lt_not_ge.mp t (e ▸ le_trans l u)

end Stratification.FiniteBounds.Capped

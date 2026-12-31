module

public import IIR.AdmissibleModel.Realizers

@[expose] public section

set_option autoImplicit false

namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

/-! The motive at a fixed carrier is uniformly covered by one small
cut. The cut is chosen *after* seeing the pair of motive programs. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

open IIR.Realize GeneralIIR.LevelSemantics
namespace Instance
variable (t : Instance s H T k r I I' O x y)
include t

theorem zeroAt (a : Q (machine f) (s.room k) I z z') (sh : r.shape = .plain) :
    z = (machine f).zero := by
  have e := (t.basis.indexOf_eq (s.top k).checks (z := z) (z' := z') a).1
  rw [sh] at e
  exact e.symm

theorem track (m : Predicates (machine f) T r 0 I x u u')
    (p : Q (machine f) (s.room k) I i j)
    (c : Clan (machine f) (s.room k) r I x i a b) :
    values (machine f) s.result (handler (machine f) r.shape u)
      (handler (machine f) r.shape u') i j a b := by
  have h := readIndexed (r := r) (x := x) (T := T)
    (fun _ _ _ => TypeEq (machine f) s.result) (z := i) (z' := j) (I := I)
    (a := a) (b := b) (u := u) (u' := u')
    (by rw [← t.indexEq]; exact p) (by rw [t.clan];exact c)
    (t.zeroAt p) (by rw [← t.home.small];exact m)
  exact h

theorem singleIndex (m : Predicates (machine f) T r 0 I x u u')
    (p : Q (machine f) (s.room k) I i j) :
    ∃ n, allValues (machine f) (s.room k) (s.table n) (key (machine f) r I x)
      (handler (machine f) r.shape u) (handler (machine f) r.shape u') i j := by
  let P := handler (machine f) r.shape u
  let P' := handler (machine f) r.shape u'
  let d := key (machine f) r I x
  have v : Basic (actual f) (Node (machine f) (s.room k) d i) := by
    apply seen2
    intro X c a b h l
    exact ((s.top k).basic.any _).node (.address _ d) (.fixed _ _) h l
  have h (a b : Digits M w) (c : Node (machine f) (s.room k) d i a b) :
      ∃ l, values (machine f) (s.table l) P P' i j a b := by
    obtain ⟨i,j,o,e,v⟩ := t.track m p c
    obtain ⟨l,z⟩ := s.growth.reflectEq v
    exact ⟨l,i,j,o,e,z⟩
  obtain ⟨n,y⟩ := s.sat.cross v (fun n => valuesSeen (s.prime n).basic P P' i j) h
  refine ⟨n,?_⟩
  intro a b c
  obtain ⟨l,h,q⟩ := y _ _ c
  exact valuesGrow (s.growth.stable h) q

theorem acrossIndex (m : Predicates (machine f) T r 0 I x u u') :
    ∃ n, ∀ i j, Q (machine f) (s.room k) I i j →
      allValues (machine f) (s.room k) (s.table n) (key (machine f) r I x)
        (handler (machine f) r.shape u) (handler (machine f) r.shape u') i j := by
  have v := (s.top k).basic.onCode (.fixed _ I)
  have o := fun n => allSeen (s.prime n).basic (s.top k).basic (key (machine f) r I x)
    (handler (machine f) r.shape u) (handler (machine f) r.shape u')
  obtain ⟨n,y⟩ := s.sat.cross v o (fun _ _ => t.singleIndex m)
  refine ⟨n,?_⟩
  intro i j p a b c
  obtain ⟨l,h,q⟩ := y _ _ p
  exact valuesGrow (s.growth.stable h) (q a b c)

end Instance
end

/-! A later witness is allowed when an algebra has been supplied.
Both input and output equalities persist even though the *rooms*
themselves are unrelated. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

open IIR.Realize

structure Selected (s : Basement f) (H T : Terms M w) (k : Nat) (r : Levels)
    (I I' O x y u u' : Digits M w) : Prop extends Instance s H T k r I I' O x y where
  small : ∀ i j, Q (machine f) (s.room k) I i j →
    allValues (machine f) (s.room k) (s.table k) (key (machine f) r I x)
      (handler (machine f) r.shape u) (handler (machine f) r.shape u') i j

theorem Window.selectAt (g : Window s H T) (e : OnlyLow r) (h : r.top < 2)
    (p : Inputs (machine f) T r I I' O O') (d : Codes (machine f) T r I O x y)
    (m : Predicates (machine f) T r 0 I x u u') :
    ∃ k, Selected s H T k r I I' O x y u u' := by
  obtain ⟨i,b⟩ := g.available e h p d
  have first := b i (Nat.le_refl _)
  obtain ⟨j,z⟩ := first.acrossIndex m
  have next := b (max i j) (Nat.le_max_left ..)
  refine ⟨_,next,?_⟩
  intro a b p x y v
  change Clan (machine f) (s.room (max i j)) _ _ _ _ _ _ at v
  rw [next.indexEq,← first.indexEq] at p
  rw [← next.clan,first.clan] at v
  exact valuesGrow (s.growth.stable (Nat.le_max_right ..)) (z _ _ p _ _ v)

theorem Instance.widen (t : Instance s H T k r I I' O x y)
    {l d : Option (Digits M w)} {R}
    (z : Ordinary.Describes (machine f) (s.table k) l d R) :
    Ordinary.Describes (machine f) T l d R := by
  obtain ⟨i,j,a,b,h,w⟩ := z
  exact ⟨i,j,a,b,Stable.eq t.resident.stable h,(t.resident.stable h.1).2.symm.trans w⟩

namespace Selected
variable (t : Selected s H T k r I I' O x y u u')
include t

theorem respects : Table.Respects (machine f) (s.room k) (packet (machine f) r I O)
    (key (machine f) r I x) (handler (machine f) r.shape u)
    (handler (machine f) r.shape u') := by
  intro i j a b q v
  exact valuesGrow (s.up k).stable (t.small _ _ q _ _ v)

theorem instEq (q : Q (machine f) (s.room k) I i j)
    (v : Clan (machine f) (s.room k) r I x i a b) :
    IIR.Carrier.inst (machine f) T r u i a =
      IIR.Carrier.inst (machine f) (s.room k) r u i a := by
  obtain ⟨x,_,h,_,b⟩ := t.small i j q a b v
  unfold IIR.Carrier.inst At Ordinary.Through
  simp only [h,Option.some.injEq,exists_eq_left']
  rw [← (t.resident.stable b.1).2, ((s.up k).stable b.1).2]

end Selected
end

end UniverseLevels.Bottom

namespace GeneralIIR.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic IIR.Ordinary GeneralIIR.Joint

/-! Local data codes in the zeroth table. All actual comparisons of
signatures, nodes, payloads and indices are still made in the first
table. Nothing is assumed about membership of the whole low table
as a definable subset. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}

structure Window (f : Frame M w) (L R : Predicate (Digits M w))
    (c : Params (Digits M w)) (p q : Key (Digits M w)) (sh : Shape) : Prop where
  high : Prime (machine f) (rules (machine f)) 1 R
  low : Checks (machine f) (rules (machine f)) 0 L
  ext : Extends (machine f) L R
  small : Q (machine f) R c.small = TypeEq (machine f) L
  bridge : Bridge (machine f) R c p q sh
  index : TypeEq (machine f) L p.index q.index
  left : ∀ z, Q (machine f) R c.index z z → Has (machine f) L (p.type (machine f) z)
  right : ∀ z, Q (machine f) R c.index z z → Has (machine f) L (q.type (machine f) z)

def MotiveIn {A : Type} (m : Machine A) (L R : Predicate A)
    (c : Params A) (p : Key A) (P P' : A) :=
  ∀ i j x y, Q m R c.index i j → Node m R p i x y →
    LiftRel (TypeEq m L) (image m P i x) (image m P' j y)

variable {f : Frame M w} {L R : Predicate (Digits M w)}
  {c : Params (Digits M w)} {p q : Key (Digits M w)} {sh : Shape}
  {i i' j j' x x' y y' z z' a a' b b' u v g k : Digits M w}
local notation "μ" => machine f

namespace Window
variable (s : Window f L R c p q sh)

include s
theorem fieldType (z : Q μ R c.small a a') : TypeEq μ L a a' := by
  rwa [← s.small]

theorem inputIndex (z : Q μ R c.index i i') : Q μ L p.index i i' := by
  rw [(s.ext.stable s.index.1).2]
  exact s.bridge.fixed z

theorem specified (z : Q μ R c.index i i') :
    Describes μ L (some (p.type μ i)) (some (q.type μ i')) (Node μ R p i) := by
  obtain ⟨e,d⟩ := (s.bridge.domain i i' z).both
  have l := s.left i (s.bridge.positionPer.left z)
  have r := s.right i' (s.bridge.positionPer.right z)
  refine ⟨_,_,rfl,rfl,⟨l,r,?_⟩,?_⟩
  · rw [(s.ext.stable l).2, (s.ext.stable r).2, e.2.2]
  · rw [(s.ext.stable l).2, d]

end Window
end

/-! Two simultaneous tests stated with low outputs, but definable entirely from high data. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}

def LocalInput {A : Type} (m : Machine A) (L R : Predicate A)
    (c : Params A) (p : Key A) (sh : Shape) (E F : A) : Relation A :=
  fun s t => Sig m R c s t ∧ ∀ z k, Q m R c.index z k →
    Describes m L (fetch m sh E s z) (fetch m sh F t k) (Pay m R p s z)

def LocalHyp {A : Type} (m : Machine A) (L R : Predicate A)
    (c : Params A) (p : Key A) (sh : Shape) (E F : A) : Relation A :=
  fun s t => Sig m R c s t ∧ ∀ z k x y, Q m R c.index z k → Pay m R p s z x y →
    LiftRel (TypeEq m L) (runAt m sh E s z x) (runAt m sh F t k y)

variable {f : Frame M w} {L R : Predicate (Digits M w)}
  {c : Params (Digits M w)} {p q : Key (Digits M w)} {sh : Shape}
  {i i' j j' x x' y y' z z' a a' b b' u v g k : Digits M w}
local notation "μ" => machine f

section BasicRules
variable {A : Type} {m : Machine A} {v : View m M w}
  {L R : Predicate A} {c : Params A} (p : Key A) (sh : Shape)
  (s : Basic v R) (sm : Q m R c.small = TypeEq m L) (ext : Extends m L R)
include s sm

include ext in
theorem basicInput (E F : A) :
    Basic v (LocalInput m L R c p sh E F) := by
  have d : ∀ (l r : Option A) (B : Relation A), Describes m L l r B ↔
      ∃ a b, l = some a ∧ r = some b ∧ Q m R c.small a b ∧ Q m R a = B := by
    intro l r B
    rw [sm]
    constructor
    · rintro ⟨a,b,i,j,e,w⟩
      exact ⟨a,b,i,j,e,(ext.stable e.1).2.symm.trans w⟩
    rintro ⟨a,b,i,j,e,w⟩
    exact ⟨a,b,i,j,e,(ext.stable e.1).2.trans w⟩
  unfold LocalInput
  simp only [d]
  apply seen2
  intro X t a b h l
  have u := s.any t
  repeat' first | apply Seen.payment | eval_fact

theorem basicHyp (E F : A) :
    Basic v (LocalHyp m L R c p sh E F) := by
  unfold LocalHyp
  rw [← sm]
  apply seen2
  intro X t a b h l
  have u := s.any t
  unfold LiftRel
  repeat' eval_fact

end BasicRules
namespace Window
variable (s : Window f L R c p q sh)
include s

theorem seeInput (E F : Digits M w) :
    Basic (actual f) (LocalInput μ L R c p sh E F) :=
  basicInput p sh s.high.basic s.small s.ext E F

theorem seeHyp (E F : Digits M w) :
    Basic (actual f) (LocalHyp μ L R c p sh E F) :=
  basicHyp p sh s.high.basic s.small E F

end Window
end

/-! Typed terminal and recursive fields of the small extension. Related payloads remain in R. Adapted from IIR.ShowTerminal, IIR.ShowSum and IIR.PredicateMatch. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {f : Frame M w} {L R : Predicate (Digits M w)}
  {c : Params (Digits M w)} {p q : Key (Digits M w)} {sh : Shape}
  {i i' j j' x x' y y' z z' a a' b b' u v g k : Digits M w}
local notation "μ" => machine f

namespace Window
variable (s : Window f L R c p q sh)

open IIR.Realize
include s
theorem terminal {o o' : Digits M w} {l r : Option (Digits M w)}
    (q₀ : Q μ R c.index z z') (e : Ended μ R c i o i' o')
    (left : DoneType μ sh p i z l) (right : DoneType μ sh q i' z' r) :
    Describes μ L l r (Pay μ R p (stopAt μ i o) z) := by
  rw [s.bridge.arrangement.stop]
  have flag := s.bridge.mode
  have iz := s.inputIndex e.1
  have zz := s.inputIndex q₀
  cases sh with
  | plain =>
    have g := s.low.origin.correct.unit s.low.closed.unit
    rw [← (s.ext.stable s.index.1).2]
    rw [flag.2,g] at iz zz ⊢
    unfold DoneType at left right
    simp only [zeroLast flag.1,left,right,show Apart (μ).zero i z from ⟨iz.1,zz.1⟩,true_and]
    exact point μ s.low
  | indexed k =>
    obtain ⟨a,rfl,a'⟩ := left
    obtain ⟨b,rfl,b'⟩ := right
    simp only [pairLast flag]
    rw [← pairTag]
    have et := path_eq s.low s.index iz zz
    have d := Describes.known et
    rw [(s.low.origin.correct.identity _ _ _ et.1).2.2.2] at d
    have test : Identity μ L p.index i z = Identity μ R p.index i z := by
      unfold Identity
      rw [(s.ext.stable s.index.1).2]
    rw [test] at d
    apply describeSum s.low d
    intro x y _
    rw [a',b']
    exact point μ s.low

theorem domain
    (a₀ : Q μ R c.small a a') (k : Pairs μ R c a j j')
    (l : ∀ x i, (μ).ap j x = some i → (μ).ap b x = some (p.type μ (indexOf μ sh i)))
    (r : ∀ x i, (μ).ap j' x = some i → (μ).ap b' x = some (q.type μ (indexOf μ sh i))) :
    Describes μ L (some (arrow μ a b)) (some (arrow μ a' b'))
      (Many μ R (Node μ R p) a j) := by
  rw [many_tuple k]
  have e := s.fieldType a₀
  have h := Describes.known e
  rw [(s.ext.stable e.1).2] at h
  apply describePi s.low h
  intro x y t
  obtain ⟨i,i',u,v,g⟩ := k _ _ t
  obtain ⟨e,o⟩ := s.bridge.indexOf_eq s.high.checks g
  rw [l _ _ u,r _ _ v,e,o]
  simp only [u,Option.some.injEq,exists_eq_left']
  exact s.specified g

theorem branch {P P' : Digits M w}
    (a₀ : Q μ R c.small a a') (k : Pairs μ R c a j j')
    (v : Many μ R (Node μ R p) a j x y)
    (t : MotiveIn μ L R c p P P')
    (l : ResultMap μ j x P b) (r : ResultMap μ j' y P' b') :
    TypeEq μ L (arrow μ a b) (arrow μ a' b') := by
  apply s.low.arrowForm (s.fieldType a₀)
  intro x y e
  rw [(s.ext.stable (s.fieldType a₀).1).2] at e
  obtain ⟨i,i',u,w,d⟩ := k _ _ e
  obtain ⟨i₀,u₀,g,g',s,s',o⟩ := v _ _ e
  obtain rfl := Option.some.inj (u₀.symm.trans u)
  rw [l _ _ _ u s,r _ _ _ w s']
  exact t _ _ _ _ d o

end Window
end

/-! Signature steps. The low outputs work with the high continuation, even when that continuation depends on the entire branch. Adapted from IIR.OpenExtension and IIR.HypMatch. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {f : Frame M w} {L R : Predicate (Digits M w)}
  {c : Params (Digits M w)} {p q : Key (Digits M w)} {sh : Shape}
  {i i' j j' x x' y y' z z' a a' b b' u v g k : Digits M w}
local notation "μ" => machine f

namespace Window
variable (s : Window f L R c p q sh)

open IIR.Realize
variable {E F H₁ H₂ P P' : Digits M w} {u' : Digits M w}
include s

theorem extensionStep (l : ExtCode μ sh p E) (r : ExtCode μ sh q F)
    (w : Roll μ R c (LocalInput μ L R c p sh E F) u u')
    (q₀ : Q μ R c.index z z') :
    Describes μ L (fetch μ sh E u z) (fetch μ sh F u' z') (Pay μ R p u z) := by
  have r₀ := s.bridge
  rcases w with ⟨i,o,i',o',rfl,rfl,g⟩|⟨a,b,a',b',rfl,rfl,e,d⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,e,u,d⟩
  · exact s.terminal q₀ g (l.stop ..) (r.stop ..)
  · obtain ⟨k,i,k₀⟩ := l.arg a b z
    obtain ⟨k',i',k₁⟩ := r.arg a' b' z'
    rw [i,i',r₀.arrangement.argument (r₀.inPlace e).1]
    have h := Describes.known (s.fieldType e)
    rw [(s.ext.stable (s.fieldType e).1).2] at h
    apply describeSum s.low h
    intro x y v
    obtain ⟨s,t,g,w,h₁,h₂⟩ := d _ _ v
    rw [k₀ _ _ g,k₁ _ _ w,rest_eq (F := id) (x := x) g]
    exact h₂ _ _ q₀
  obtain ⟨a₀,k,i,g,k₀⟩ := l.recField a j b z
  obtain ⟨a₁,k',i',g',k₁⟩ := r.recField a' j' b' z'
  rw [i,i',r₀.arrangement.recursion (r₀.inPlace e).1]
  apply describeSum s.low (s.domain e u g g')
  intro x y v
  obtain ⟨vl,ui,w⟩ := k₀ x
  obtain ⟨vr,uj,w'⟩ := k₁ y
  obtain ⟨s,t,o,o',h₁,h₂⟩ := d _ _ (r₀.versions e u v ui uj)
  obtain ⟨t₀,i₀,r⟩ := r₀.realTail e u v uj (d.map fun _ _ => And.left) o'
  rw [w _ o,w' _ o',rest_eq (F := V μ p.root) (x := x) i₀,
    r₀.equivalent _ _ (r₀.first.signatures.comp r (r₀.first.signatures.rev h₁))]
  exact h₂ _ _ q₀

theorem hypStep (e : MotiveIn μ L R c p P P')
    (l : HypCode μ sh p P H₁) (r : HypCode μ sh q P' H₂)
    (w : Roll μ R c (LocalHyp μ L R c p sh H₁ H₂) u u')
    (k : Q μ R c.index z z') (v : Pay μ R p u z x y) :
    LiftRel (TypeEq μ L) (runAt μ sh H₁ u z x) (runAt μ sh H₂ u' z' y) := by
  have r₀ := s.bridge
  rcases w with ⟨i,o,i',o',rfl,rfl,g⟩|⟨a,b,a',b',rfl,rfl,g,d⟩|
    ⟨a,j,b,a',j',b',rfl,rfl,g,u,d⟩
  · rw [l.stop,r.stop,lifted]
    exact ⟨s.low.closed.unit,s.low.closed.unit,rfl⟩
  · rw [r₀.arrangement.argument (r₀.inPlace g).1] at v
    obtain ⟨f,g,v,w,rfl,rfl,a₁,t,k',l'⟩ := v
    obtain ⟨t₀,t₁,o,o',_,hs⟩ := d _ _ a₁
    obtain rfl := Option.some.inj (k'.symm.trans o)
    rw [l.arg _ _ _ _ _ _ o,r.arg _ _ _ _ _ _ o']
    exact hs _ _ _ _ k l'
  rw [r₀.arrangement.recursion (r₀.inPlace g).1] at v
  obtain ⟨f,y,v,w,rfl,rfl,a₁,t,k',l'⟩ := v
  obtain ⟨b₀,u₀,i,g₀,more₀⟩ := l.recField a j b z f v
  obtain ⟨b₁,u₁,i',g₁,more₁⟩ := r.recField a' j' b' z' y w
  rw [i,i',lifted]
  apply s.low.sigmaForm (s.branch g u a₁ e g₀ g₁)
  intro x y _
  obtain ⟨vl,ui,h₀⟩ := more₀ x
  obtain ⟨vr,uj,h₁⟩ := more₁ y
  obtain ⟨s₀,t,o,o',j,hs⟩ := d _ _ (r₀.versions g u a₁ ui uj)
  obtain ⟨t₀,i₀,r⟩ := r₀.realTail g u a₁ uj (d.map fun _ _ => And.left) o'
  obtain rfl := Option.some.inj (k'.symm.trans i₀)
  rw [h₀ _ o,h₁ _ o']
  rw [r₀.equivalent _ _ (r₀.first.signatures.comp r (r₀.first.signatures.rev j))] at l'
  exact hs _ _ _ _ k l'

end Window
end

/-! Local E and IH formation in L despite reading the signature in R. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {f : Frame M w} {L R : Predicate (Digits M w)}
  {c : Params (Digits M w)} {p q : Key (Digits M w)} {sh : Shape}
  {i i' j j' x x' y y' z z' a a' b b' u v g k : Digits M w}
local notation "μ" => machine f

namespace Window
variable (s : Window f L R c p q sh)

open IIR.Realize IIR.Evaluate IIR.Write
variable {E F H₀ H₁ H₂ P P' t t' : Digits M w}
variable {l : Nat} {a : IIR.Write.Params} {S Z : IIR.Write.Term}

include s
theorem extensionDescribes (l : ExtCode μ sh p E) (r : ExtCode μ sh q F)
    (d : Sig μ R c x y) (q₀ : Q μ R c.index z z') :
    Describes μ L (fetch μ sh E x z) (fetch μ sh F y z') (Pay μ R p x z) := by
  have g := supports μ (payloads μ)
  refine (Core.deriveSig s.high g (s.seeInput E F) ?_ d).2 _ _ q₀
  intro x y t e
  exact ⟨(Core.completeSig s.high g t).2 _ _ (e.map fun _ _ => And.left),
    fun _ _ k => s.extensionStep l r e k⟩

theorem inputDescribes (l : ExtCode μ sh p E) (r : ExtCode μ sh q F)
    (q₀ : Q μ R c.index z z') :
    Describes μ L (fetch μ sh E p.root z)
      (fetch μ sh F q.root z') (Node μ R p z) := by
  rw [Core.unpack s.high s.bridge.first]
  exact s.extensionDescribes l r s.bridge.pair.roots q₀

theorem inputForm (m₀ : a.r.shape = sh)
    (l₀ : Parameters μ l x a (a.family S) (a.out S) p)
    (r₀ : Parameters μ l y a (a.family S) (a.out S) q)
    (t : Eval μ l x S = some p.root)
    (t' : Eval μ l y S = some q.root)
    (e : sh ≠ .plain → Eval μ l x Z = some z)
    (e' : sh ≠ .plain → Eval μ l y Z = some z')
    (k : Q μ R c.index z z') :
    Form μ L l x y (a.input S Z) (Node μ R p z) := by
  subst sh
  obtain ⟨_,u,l'⟩ := extension (exactMachine f) l₀ t e
  obtain ⟨_,v,r'⟩ := extension (exactMachine f) r₀ t' e'
  apply Form.intro
  rw [Write.Params.input,u,v]
  exact s.inputDescribes l' r' k

theorem hypEquivalent (e : MotiveIn μ L R c p P P')
    (l : HypCode μ sh p P H₁) (r : HypCode μ sh q P' H₂)
    (d : Sig μ R c t t') (u : Q μ R c.index z z') (v : Pay μ R p t z x y) :
    LiftRel (TypeEq μ L) (runAt μ sh H₁ t z x) (runAt μ sh H₂ t' z' y) := by
  have g := supports μ (payloads μ)
  refine (Core.deriveSig s.high g (s.seeHyp H₁ H₂) ?_ d).2 _ _ _ _ u v
  intro a b t i
  exact ⟨(Core.completeSig s.high g t).2 _ _ (i.map fun _ _ => And.left),
    fun _ _ _ _ k j => s.hypStep e l r i k j⟩

theorem preserved {a b : Option (Digits M w)} (v : LiftRel (TypeEq μ L) a b) :
    Through μ R a = Through μ L a := by
  obtain ⟨x,_,rfl,_,t⟩ := v
  have k := (s.ext.stable t.1).2
  funext u v
  simp only [Through,Option.some.injEq,exists_eq_left',k]

theorem hypDescribes (e : MotiveIn μ L R c p P P')
    (l : HypCode μ sh p P H₁) (r : HypCode μ sh q P' H₂)
    (base : HypCode μ sh p P H₀) (u : Q μ R c.index z z') (v : Node μ R p z x y) :
    Describes μ L (runAt μ sh H₁ p.root z x)
      (runAt μ sh H₂ q.root z' y) (Hyp μ R sh H₀ p.root z x) := by
  rw [Core.unpack s.high s.bridge.first] at v
  have a := s.hypEquivalent e l r s.bridge.pair.roots u v
  have b := s.hypEquivalent e base r s.bridge.pair.roots u v
  rw [Hyp,s.preserved b,Through.equal b,← Through.equal a]
  exact interpreted a

end Window
end

end GeneralIIR.Bottom

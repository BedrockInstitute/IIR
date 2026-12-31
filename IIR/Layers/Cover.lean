module

public import IIR.Layers.Reduction

@[expose] public section

set_option autoImplicit false

/-! Compare the projection of the visited paths with the domain codes already recorded
in the original table. The KP limit lemma gives an initial segment closed under actual
visits. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {A : Type} {μ : Machine A} {v : View μ M w} {q : Key A}

def Invoice (μ : Machine A) (q : Key A) (T B : Predicate A) :=
  ∀ x, Orders μ q T x → Has μ B x

theorem invoiceSeen {σ : Scope D X} {T B : X → Predicate A} {q : Key A}
    (h : Seen v σ T) (e : Seen v σ B) :
    Seen v σ (fun x => Invoice μ q (T x) (B x)) := by
  unfold Invoice Orders
  repeat' first | apply Seen.ask | key_fact

def Fund (μ : Machine A) (q : Key A) (K S T : Predicate A) :=
  Invoice μ q (port μ 1 S) (join K (port μ 0 T))

theorem fundSeen {B : Predicate A} (h : Basic v B) : Dual v (Fund μ q B) :=
  fun y z => invoiceSeen (portView y 1) ((h.any _).unite (portView z 0))

def relay (r : Run M w m) (H : Relay (Digits M w)) :=
  tie m (step m r.rules r.seed) H

def path (r : Run M w m) (H : Relay (Digits M w)) (b : D) :=
  port m 1 (U M (relay r H) b)

variable {r₁ : Run M w (machine f)} {H : Relay (Digits M w)}
    (g : FiniteRules (machine f) r₁.rules) (u : Place M w d)
    (s : Stored M d r₁.seed)
    (t : Tame (u.view f) H)
    (t₀ : Tame (actual f) H)
include g u s t t₀

theorem payLater (h : Invoice (machine f) p (path r₁ H (height f d)) (r₁.state (height f d)))
    (y : M.mem i (height f d)) :
    ∃ j, M.mem j (height f d) ∧ M.mem i j ∧ Invoice (machine f) p (path r₁ H i) (r₁.state j) := by
  have q : Arithmetic.Check (u.view f) (relay r₁ H) :=
    tieView (Local.step (g _) (s.localize f u)) t
  have e := localAt u q y
  have a : Basic (u.view f) (Orders (machine f) p (path r₁ H i)) :=
    ordersSeen (portView e 1)
  have l := localLimit f r₁ g s u
  have big : Bounded M w (relay r₁ H) :=
    parent f (tieView (Local.step (g _) (s.actual f))
      t₀)
  obtain ⟨j,w,r⟩ := already g u s a (by
    rintro x (rfl|⟨z,b,v⟩)
    · exact h _ (.inl rfl)
    exact h _ (.inr ⟨z,Bounded.later f big l.ordinal y b,v⟩))
  rcases Origin.compare f.kp f.ext _ _ (l.ordinal.lower y) (l.ordinal.lower w) with b|rfl|b
  · exact ⟨j,w,b,r⟩
  · obtain ⟨j,v,c⟩ := l.rise y
    exact ⟨j,v,c,fun x k => r₁.later (l.ordinal.lower v) c (r x k)⟩
  obtain ⟨j,v,c⟩ := l.rise y
  exact ⟨j,v,c,fun x k => r₁.later (l.ordinal.lower v) ((l.ordinal.lower v).1 _ c _ b) (r x k)⟩

theorem subsume (h : Invoice (machine f) p (path r₁ H (height f d)) (r₁.state (height f d)))
    (x : M.mem b (height f d)) :
    ∃ c, M.mem c (height f d) ∧ M.mem b c ∧ Origin.Limit M c ∧
      Invoice (machine f) p (path r₁ H c) (r₁.state c) := by
  let m := machine f
  let R := Fund m p r₁.seed
  let F := relay r₁ H
  let k := localFrame u.trans u.owner f u.rules
  have q := s.localize f u
  have e : Bounded (onDomain M d) ⟨w,u.owner⟩ (toInner u.trans u.owner F) :=
    child f u.trans u.owner k (tieView (Local.step (g _) q) t)
  have v : Condition (onDomain M d) ⟨w,u.owner⟩ (inCondition u.trans u.owner R) :=
    Arithmetic.request f u.trans u.owner k (fundSeen q)
  have big : Bounded M w F :=
    parent f (tieView (Local.step (g _) (s.actual f)) t₀)
  have W (i j) (o : Origin.Ordinal M j) :
      R (U M F i) (U M F j) ↔ Invoice m p (path r₁ H i) (r₁.state j) := by
    unfold R Fund F relay m
    rw [unchanged r₁.shown big o]
    rfl
  have y : Later (onDomain M d) (toInner u.trans u.owner F) (inCondition u.trans u.owner R) := by
    intro i a
    have o := (ord_inside f.ext u.trans i).mp a
    obtain ⟨j,n,h₀,z⟩ := payLater g u s t t₀ h ((mem_height f).mpr ⟨i.property,o⟩)
    obtain ⟨p,b⟩ := (mem_height f).mp n
    refine ⟨⟨j,p⟩,h₀,(ord_inside f.ext u.trans _).mpr b,?_⟩
    unfold inCondition
    rw [sameStage u.trans u.owner f u.rules e i o,sameStage u.trans u.owner f u.rules e _ b]
    exact (W _ _ b).mpr z
  obtain ⟨m₀,o⟩ := (mem_height f).mp x
  obtain ⟨c,l₀,t₁,z⟩ := closure k e v y ((ord_inside f.ext u.trans ⟨b,m₀⟩).mpr o)
  have co := (ord_inside f.ext u.trans c).mp l₀
  have block (i) (n : M.mem i c.val) : ∃ j, M.mem j c.val ∧ M.mem i j ∧
      Invoice m p (path r₁ H j) (r₁.state c.val) := by
    obtain ⟨i',q',j,h',n',a⟩ := z ⟨i,u.trans c.property n⟩ n
    have ij := co.1 _ n' _ h'
    unfold inCondition at a
    rw [sameStage u.trans u.owner f u.rules e i' (co.lower ij),
      sameStage u.trans u.owner f u.rules e j (co.lower n')] at a
    exact ⟨i',ij,q',fun x u => r₁.later co n' ((W _ _ (co.lower n')).mp a x u)⟩
  refine ⟨c,(mem_height f).mpr ⟨c.property,co⟩,t₁,⟨co,⟨b,t₁⟩,?_⟩,?_⟩
  · intro i z
    obtain ⟨j,m,e,_⟩ := block i z
    exact ⟨j,m,e⟩
  rintro a (rfl|⟨r,o,v⟩)
  · obtain ⟨_,_,_,l⟩ := block b t₁
    exact l _ (.inl rfl)
  obtain ⟨i,y,q⟩ := (Bounded.stage f big co _).mp o
  obtain ⟨j,m,n,E⟩ := block i y
  exact E a (.inr ⟨r,(Bounded.stage f big (co.lower m) _).mpr ⟨i,n,q⟩,v⟩)

end Slice

end
end IIR.Reduce

/-! For auxiliary visits use a fixed table of outputs. At a recursive field admit
every output function valid for this table, including ones with no given witness among
the carrier nodes. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {A : Type} {μ : Machine A} {v : View μ M w}
    {q : Key A} {U T B E : Predicate A} {g : Params A}
    {i₀ j₀ x y z t a₀ b₀ : A}

def Inputs (μ : Machine A) (g : Params A) (E : Predicate A) (R : Relation A)
    (j x y : A) :=
  ∀ i k, R i k → ∃ b, μ.ap j i = some b ∧
    LiftRel (Fiber μ E g.output b) (μ.ap x i) (μ.ap y k)

def Touch (μ : Machine A) (g : Params A) (E T : Predicate A) (s t : A) :=
  (∃ a b x y, s = argAt μ a b ∧ Has μ T a ∧ Q μ T a x y ∧ μ.ap b x = some t) ∨
  (∃ a j b x y, s = recAt μ a j b ∧ Has μ T a ∧
    Inputs μ g E (Q μ T a) j x y ∧ μ.ap b x = some t)

def Open (μ : Machine A) (q : Key A) (g : Params A) (E S : Predicate A) :
    Relay A := fun T R x => x = q.root ∨ ∃ s, R s ∧ Touch μ g E (join S T) s x

theorem seeOpen (h : Basic v E) (k : Basic v B) :
    Tame v (Open μ q g E B) := by
  intro X σ S T x s t u
  have r := (k.any σ).unite s
  have d := h.any σ
  have o : Seen v σ (fun _ => g.output) := Seen.fixed _ _
  unfold Open Touch Inputs LiftRel argAt recAt mark
  repeat' first | apply Seen.fiber | key_fact

theorem Touch.frozen {s : A} (r : Touch μ g E U s t)
    (z : ∀ a, Request μ s a → Has μ T a)
    (e : Stable μ T U) : Touch μ g E T s t := by
  rcases r with ⟨a,b,x,y,rfl,_,l,w⟩|⟨a,j,b,x,y,rfl,_,l,w⟩
  · have h := z _ (.inl ⟨b,rfl⟩)
    exact .inl ⟨a,b,x,y,rfl,h,(e h).2.symm ▸ l,w⟩
  have h := z _ (.inr ⟨j,b,rfl⟩)
  exact .inr ⟨a,j,b,x,y,rfl,h,(e h).2.symm ▸ l,w⟩

theorem Touch.future (r : Touch μ g E T x t) (e : Stable μ T U) :
    Touch μ g E U x t := by
  rcases r with ⟨a,b,x,y,rfl,h,l,w⟩|⟨a,j,b,x,y,rfl,h,l,w⟩
  · exact .inl ⟨a,b,x,y,rfl,(e h).1,(e h).2 ▸ l,w⟩
  exact .inr ⟨a,j,b,x,y,rfl,(e h).1,(e h).2 ▸ l,w⟩

theorem atField (o : Origin.Limit M c) {E : Predicate (Digits M w)}
    {g : Params (Digits M w)} {x y : Digits M w} :
    Compact r c (fun T => Touch m g E T x y) where
  up i j t := t.future (r.keep (o.1.lower i) j)
  early t := by
    rcases t with ⟨a,b,x,y,rfl,h,l,w⟩|⟨a,j,b,x,y,rfl,h,l,w⟩
    · obtain ⟨i,r',u⟩ := (digit o r _).early h
      exact ⟨i,r',.inl ⟨a,b,x,y,rfl,u,(r.keep o.1 r' u).2.symm ▸ l,w⟩⟩
    obtain ⟨i,r',u⟩ := (digit o r _).early h
    exact ⟨i,r',.inr ⟨a,j,b,x,y,rfl,u,(r.keep o.1 r' u).2.symm ▸ l,w⟩⟩

end Slice

end
end IIR.Reduce

/-! Auxiliary visits may go further. If the fixed table agrees with the actual output
relation at each valid index, every auxiliary visit still has a signature. Conversely,
each actual recursive field permits an auxiliary step. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {A : Type} {μ : Machine A}
    {q : Key A} {U T B E : Predicate A} {g : Params A}
    {s t x y z a₀ j₀ : A}

def SameOut (μ : Machine A) (g : Params A) (E T : Predicate A) :=
  ∀ i, Q μ T g.index i i → Fiber μ E g.output i = Fiber μ T g.output i

theorem align (e : SameOut μ g E T) (h : Authorized μ T g q)
    (u : Sig μ T g (recAt μ a₀ j₀ z) (recAt μ a₀ j₀ z)) (X Y) :
    Inputs μ g E (Q μ T a₀) j₀ X Y ↔ Vals μ T g a₀ j₀ X Y := by
  obtain ⟨_,_,_,_,_,indices,_⟩ := headRec (h.look u)
  have same (x y i) (a : Q μ T a₀ x y) (b : μ.ap j₀ x = some i) :
      Fiber μ E g.output i = Fiber μ T g.output i := by
    obtain ⟨i',_,v,_,k⟩ := indices x y a
    obtain rfl := Option.some.inj (v.symm.trans b)
    exact e _ (h.based.2.1.2.left k)
  exact ⟨fun v a b l => by
    obtain ⟨i,k,t⟩ := v a b l
    exact ⟨_,k,same a b i l k ▸ t⟩,fun v a b l => by
    obtain ⟨i,k,t⟩ := v a b l
    exact ⟨_,k,(same a b i l k).symm ▸ t⟩⟩

theorem advanceType (e : SameOut μ g E T) (h : Authorized μ T g q)
    (u : Sig μ T g s s) (v : Touch μ g E T s t) :
    Sig μ T g t t := by
  rcases v with ⟨a,b,x,y,rfl,_,k,p⟩|⟨a,j,b,x,y,rfl,_,k,p⟩
  · obtain ⟨_,_,_,_,r⟩ := headArg (h.look u)
    obtain ⟨_,_,v,_,d⟩ := r _ _ k
    obtain rfl := Option.some.inj (p.symm.trans v)
    exact h.signatures.left d
  obtain ⟨_,_,_,_,_,_,r⟩ := headRec (h.look u)
  obtain ⟨_,_,v,_,d⟩ := r _ _ ((align e h u x y).mp k)
  obtain rfl := Option.some.inj (p.symm.trans v)
  exact h.signatures.left d

theorem real (e : SameOut μ g E T) (h : Authorized μ T g q)
    (u : Sig μ T g s s) (a : Covers μ U q (decoding μ T g q))
    (b : Extends μ U T) (v : Field μ U q s x y t) :
    Touch μ g E T s t := by
  rcases v with ⟨k,l,rfl,d,w,r⟩|⟨k,j,l,rfl,d,w,r⟩
  · exact .inl ⟨_,_,_,_,rfl,b.grows d,b.grows w,r⟩
  exact .inr ⟨_,_,_,_,_,rfl,b.grows d,(align e h u _ _).mpr
    (h.children a b d w h.root h.root),r⟩

end Slice

end
end IIR.Reduce

/-! The joint induction on auxiliary visits uses only stages preceding the given
table. At an ordinary limit the output relation is fixed, so each step can be taken
strictly earlier. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)}
    {E T : Predicate (Digits M w)} {h : Params (Digits M w)}
    {z x y : Digits M w}

def Side (r : Run M w m) (p : Key (Digits M w)) (h : Params (Digits M w))
    (E : Predicate (Digits M w)) := path r (Open m p h E r.seed)

variable (g : FiniteRules (machine f) r₁.rules)
    (s : Basic (actual f) r₁.seed) (v : Basic (actual f) E)
include g s v

theorem forward (o : Origin.Ordinal M a) (j : M.mem i a) (n : Side r₁ p h E i x) :
    Side r₁ p h E a x :=
  Bounded.later f
    (parent f (tieView (Local.step (g _) s) (seeOpen (q := p) (g := h) v s))) o j n

theorem opened (o : Origin.Ordinal M a) :
    Side r₁ p h E a x ↔
      ∃ i, M.mem i a ∧
        (x = p.root ∨ ∃ u, Side r₁ p h E i u ∧ Touch (machine f) h E (r₁.state i) u x) :=
  visited r₁.shown (parent f (tieView (Local.step (g _) s)
    (seeOpen (q := p) (g := h) v s))) o x

theorem beginAt (l : Origin.Limit M c) : Side r₁ p h E c p.root := by
  obtain ⟨i,w⟩ := l.2.1
  exact (opened g s v l.1).mpr ⟨i,w,.inl rfl⟩

theorem leap (l : Origin.Limit M c) (b : Side r₁ p h E c x)
    (t : Touch (machine f) h E (r₁.state c) x y) : Side r₁ p h E c y := by
  obtain ⟨i,m,r⟩ := (opened g s v l.1).mp b
  obtain ⟨i',k,n⟩ := l.2.2 _ m
  have d := (opened g s v (p := p) (h := h) (x := x) (l.1.lower k)).mpr ⟨i,n,r⟩
  obtain ⟨j,e,T⟩ := (atField l).early t
  apply (opened g s v l.1).mpr
  rcases Origin.compare f.kp f.ext _ _ (l.1.lower k) (l.1.lower e) with q|rfl|q
  · exact ⟨j,e,.inr ⟨x,forward g s v (l.1.lower e) q d,T⟩⟩
  · exact ⟨i',k,.inr ⟨x,d,T⟩⟩
  exact ⟨i',k,.inr ⟨x,d,T.future (r₁.keep (l.1.lower k) q)⟩⟩

theorem sideType (o : Origin.Ordinal M a) (b : Extends (machine f) (r₁.state a) T)
    (e : SameOut (machine f) h E T) (t : Basic (actual f) T)
    (q : Authorized (machine f) T h p) :
    ∀ y, Side r₁ p h E a y → Sig (machine f) T h y y := by
  let F := relay r₁ (Open (machine f) p h E r₁.seed)
  let P i S := M.mem i a ∨ i = a → ∀ y, port (machine f) 1 S y → Sig (machine f) T h y y
  have d : Bounded M w F :=
    parent f (tieView (Local.step (g _) s) (seeOpen v s))
  suffices P a (U M F a) from this (.inr rfl)
  apply Bounded.induction f d P _ _ _ o
  · intro X σ i S u n
    unfold P
    apply Express.pure
    apply Express.imp ((Express.mem u (σ.const _)).or (Express.eq f.ext u (σ.const _)))
    have k : Seen (actual f) σ S := Seen.table _ n
    have H : Seen (actual f) σ (fun _ => T) := t.any _
    have Y := portView k 1
    apply Seen.atFact (v := actual f)
    apply Seen.all
    exact (Y.down.use (Seen.new _ _)).imp
      (H.down.sig (Seen.packet _ _) (Seen.new _ _) (Seen.new _ _))
  intro i c ih step y z
  obtain ⟨j,m,t⟩ := (opened g s v (p := p) (h := h) (x := y) c).mp z
  have l : M.mem j a := step.elim (fun n => o.1 _ n _ m) (fun v => v ▸ m)
  rcases t with rfl|⟨x,x',w⟩
  · exact q.root
  exact advanceType e q (ih j m (.inl l) _ x')
    (w.future ((r₁.extendsAt o l).chain b).stable)

end Slice

end
end IIR.Reduce

/-! Induct on actual auxiliary entries only for bounded predicates. This property
starts at the empty table and persists through universe lifting and runs of arbitrary
ordinal length. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)} {T S : Predicate (Digits M w)}
    {A : Type} {μ : Machine A} {B : Predicate A} {v : View μ M w}

def Generated (f : Frame M w) (T : Predicate (Digits M w)) :=
  ∀ P, Basic (actual f) P → StepOn (machine f) (rules (machine f)) P T →
    validOn (machine f) P T

theorem Generated.none (f : Frame M w) : Generated f Empty :=
  fun _ _ _ _ h => False.elim h

theorem Generated.up (h : Generated f T) (n : Nat)
    (y : ¬Has (machine f) T (tower (machine f) n)) :
    Generated f (raise (machine f) T n) :=
  fun p b k _ e => h p b (k.restrict ⟨raiseStable y,fun {_} h => .inl h⟩) _ ((auxRaise ..).mp e)

theorem Generated.run (h : Generated f r₁.seed)
    (g : r₁.rules = base (machine f) (rules (machine f))) (o : Origin.Ordinal M a) :
    Generated f (r₁.state a) := by
  intro P b k
  exact Run.derive (visibleAux f b) g o
    (h P b (k.restrict ⟨r₁.before o,fun {_} y => .inl y⟩)) k

theorem Generated.induct (h : Generated f S) {L : Table.Motive (Digits M w)}
    (v : MotiveOK (actual f) L)
    (k : ∀ U, Extends (machine f) U S → Covers (machine f) U p L → Needed (machine f) U p L) :
    Covers (machine f) S p L :=
  Table.tracks.mp (h _ (v.shape p) (progress k))

def guarded (B : Predicate A) : Table.Motive A :=
  ⟨B,fun _ _ _ _ => True,fun _ _ _ => True⟩

theorem seenGuard (b : Basic v B) : MotiveOK v (guarded B) :=
  ⟨b,seen4 fun _ _ _ _ => Seen.truth _ True,seen3 fun _ _ _ => Seen.truth _ True⟩

variable {h : Params (Digits M w)}

theorem Generated.proceed (n : Generated f S) (t : Basic (actual f) T)
    (h₀ : Extends (machine f) S T) (q : Authorized (machine f) T h p)
    {B E : Predicate (Digits M w)} (b : Basic (actual f) B)
    (e : SameOut (machine f) h E T) (i : B p.root)
    (l : ∀ x y, B x → Touch (machine f) h E T x y → B y) :
    ∀ x, Reached (machine f) S p x → B x := by
  have a := n.induct (t.decodingOK p h) (p := p)
    (fun _ w d => q.decodingStep d (w.chain h₀))
  suffices Covers (machine f) S p (guarded B) from this.1
  apply n.induct (seenGuard b)
  intro U w d
  refine ⟨?_,fun _ _ _ _ _ => trivial,fun _ _ _ _ => trivial⟩
  rintro x (rfl|⟨y,z,v,r,u⟩)
  · exact i
  exact l _ _ (d.1 _ r) (Slice.real e q (a.1 _ (w.grows r)) a h₀ (w.field u))

end Slice

end
end IIR.Reduce

/-! When d contains a table for the fixed output relation, bounded auxiliary visits in
d suffice without reflection. They cover even the domains of later signatures first
reached by decoding actual recursive arguments. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a c i j w : D}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)}
    {E T : Predicate (Digits M w)} {h : Params (Digits M w)}
    (g : r₁.rules = base (machine f) (rules (machine f)))
    (u : Place M w d) (s : Stored M d r₁.seed)
    (n : Generated f r₁.seed)
    (v : Stored M d E) (e : SameOut (machine f) h E T)
    (t : Basic (actual f) T) (b : Extends (machine f) (r₁.state (height f d)) T)
    (q : Authorized (machine f) T h p) (y : Fits (machine f) T (r₁.state (height f d)) h p)
include g u s v e t b q y

theorem wide :
    Invoice (machine f) p (Side r₁ p h E (height f d)) (r₁.state (height f d)) := by
  rintro i (rfl|⟨x,l,m⟩)
  · exact y.1
  have a := q.look (sideType (alg g) (s.actual f) (v.actual f)
    (ordinal_height f u.trans) b e t q x l)
  rcases m with ⟨z,rfl⟩|⟨j,z,rfl⟩
  · obtain ⟨_,_,_,k,_⟩ := headArg a
    exact y.2 _ _ k
  obtain ⟨_,_,_,_,k,_⟩ := headRec a
  exact y.2 _ _ k

include n
theorem spread :
    ∃ c, M.mem c (height f d) ∧
      ∀ x, Need (machine f) p (r₁.state (height f d)) x → Has (machine f) (r₁.state c) x := by
  let m := machine f
  have big := ordinal_height f u.trans
  have v₀ := v.localize f u
  have j := s.localize f u
  have a₀ := v.actual f
  have k := s.actual f
  obtain ⟨j₀,w₀⟩ := (localLimit f r₁ (alg g) s u).some
  obtain ⟨c,z,_,l,money⟩ :=
    subsume (alg g) u s (seeOpen v₀ j) (seeOpen a₀ k) (wide g u s v e t b q y) w₀
  have value : Basic (actual f) (Side r₁ p h E c) := by
    let F := relay r₁ (Open m p h E r₁.seed)
    have M₀ : Bounded M w F :=
      parent f (tieView (Local.step ((alg g) _) k) (seeOpen a₀ k))
    have H : Basic (actual f) (U M F c) :=
      Seen.table (actual f) (Bounded.within f M₀ l.1 (Scope.const _ c) (fun _ => .inr rfl))
    exact portView H 1
  have d₀ := Generated.run n g big
  have route : ∀ x y, Side r₁ p h E c x → Touch m h E T x y → Side r₁ p h E c y :=
    fun x y h t => leap (alg g) k a₀ l h
      (t.frozen (fun a z => money a (.inr ⟨x,h,z⟩)) ((r₁.extendsAt big z).chain b).stable)
  have R := d₀.proceed t b q value e (beginAt (alg g) k a₀ l) route
  refine ⟨c,z,?_⟩
  rintro x (rfl|⟨s,h,v⟩)
  · exact money _ (.inl rfl)
  exact money _ (.inr ⟨s,R _ h,v⟩)

theorem fromOutput (l : Ladder M w d) (z) :
    Has (machine f) (r₁.state (height f d)) (p.type (machine f) z) := by
  have r := collection g u s l
  obtain ⟨i,y,H⟩ := spread g u s n v e t b q y
  obtain ⟨c,w,h,a⟩ := r i y
  have m := ordinal_height f u.trans
  have enough : Sufficient (machine f) (r₁.state c) p :=
    ⟨r₁.later a.ordinal w (H _ (.inl rfl)),fun x j u₀ t₀ =>
      r₁.later a.ordinal w (H _ (.inr ⟨x,r₁.later m h u₀,t₀⟩))⟩
  exact keyRelease g m h ⟨enough,a.full g _⟩ z

end Slice

end
end IIR.Reduce

/-! If the output family is readable at the lower level, d supplies an adequate fixed
table. Independently, all possible field domains may belong to the old universe. The
two cases use different level conditions. -/
namespace IIR.Reduce
open SetLogic SetLogic.PR Numeric Arithmetic Epoch Table
noncomputable section
variable {D X : Type} {M : Model D} {d a b c i j w : D} {n : Nat}
variable {m : Machine (Digits M w)} {r : Run M w m}

namespace Slice
variable {f : Frame M w} {p : Key (Digits M w)}

variable {r₁ : Run M w (machine f)}
    {E T : Predicate (Digits M w)} {h : Params (Digits M w)}
    (g : r₁.rules = base (machine f) (rules (machine f)))
    (u : Place M w d) (s : Stored M d r₁.seed)
    (gen : Generated f r₁.seed)
    (t : Basic (actual f) T) (ext : Extends (machine f) (r₁.state (height f d)) T)
    (q : Authorized (machine f) T h p) (y : Fits (machine f) T (r₁.state (height f d)) h p)
include g u s ext

theorem fixedOutput (l : Ready (machine f) (r₁.state (height f d)) h.index h.output) :
    ∃ E, Stored M d E ∧ SameOut (machine f) h E T := by
  have v := localLimit f r₁ (alg g) s u
  obtain ⟨i,m,w⟩ := (v.ready h.index h.output).early l
  have a : Stable (machine f) (r₁.state i) T := ((r₁.extendsAt v.ordinal m).chain ext).stable
  exact ⟨_,u.store f (here (alg g) u s m),fun _ y =>
    a.fiber w ((a w.1.1).2.symm ▸ y)⟩

include gen t q y

theorem output (l : Ladder M w d) (k : Ready (machine f) (r₁.state (height f d))
    h.index h.output) (z) :
    Has (machine f) (r₁.state (height f d)) (p.type (machine f) z) := by
  obtain ⟨_,v,e⟩ := fixedOutput g u s ext k
  exact fromOutput g u s gen v e t ext q y l z

end Slice

end
end IIR.Reduce

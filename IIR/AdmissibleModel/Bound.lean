module

public import IIR.LeastHeight.ProgramGraphs

@[expose] public section

set_option autoImplicit false

namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch

section
/-! Transfer of the whole accessibility judgment. No restriction to the
standard numerals is made. The only well-foundedness test used by cover
is the predicate of membership in the given progressive set. -/
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}
namespace Bottom
open GeneralIIR GeneralIIR.LevelSemantics GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open MahloDomains Stratification.Finite IIR.RecursiveMahlo
open IIR.Counting IIR.Access IIR.Write

noncomputable section
variable {f : Frame M w} {T S : Terms M w} {n₀ : Nat}
variable {G : Predicate (Digits M w)} {i x z : Digits M w}
variable (s : Numbered (machine f) (rules (machine f)) n₀ T)

def reading {D : Type} {M : Model D} {w : D} {f : Frame M w} {n₀ : Nat}
    {T : Terms M w} (r : Numbered (machine f) (rules (machine f)) n₀ T) :=
  Base.target (Spine.ofPrime r.prime) (exactMachine f)

theorem numeral (p : Num f i x) :
    (reading s).has ((reading s).eval Descent.root (machine f).zero) (some x) (some x) := by
  refine ⟨_,eval_numbers (exactMachine f) 0 (machine f).zero,lifted.mpr ?_⟩
  change Q (machine f) T (numberCode (machine f) 0 (machine f).zero) x x
  rw [relation s]
  exact ⟨_,p,p⟩

set_option maxHeartbeats 500000 in
theorem represented (q : PR 2) (v : Basic (Arithmetic.actual f) G)
    (u : Settled (f.arithmetic.rel q) G) (p : Num f i x)
    (a : (reading s).has ((reading s).eval (Descent.target q)
      ((machine f).pair (machine f).zero x)) (some z) (some z)) : G i := by
  obtain ⟨c,k,l⟩ := a
  let e := (machine f).pair (machine f).zero x
  let t := Access.origin (machine f) 1 e q
  have g : Ordinary.Eval (machine f) 1 e (atPoint q (Write.bound 0)) = some c := k
  have j : c = t.type (machine f) x :=
    Option.some.inj (g.symm.trans
      (eval_point (exactMachine f) q (Ordinary.eval_bound _ _ _)))
  obtain rfl := j
  have a₀ : Q (machine f) T (t.type (machine f) x) z z := lifted.mp l
  rw [Core.readCarrier s.prime (s.prime.checks.clean a₀)] at a₀
  have h := Access.visible s.prime.basic (num_basic f) (real f q) v t
  have r := fits s q 1 e
  have y := Core.jointly s.prime h (fun _ a b => r.step a b u)
  exact y.2.2 _ _ _ a₀ i p

variable {a t : IIR.Expr} {p : Rules (Digits M w)}

include s in
theorem reclaim (r : Spine (machine f) p n S)
    (h : Extends (machine f) T S)
    (v : Has (machine f) T i)
    (a₀ : (Base.target r (exactMachine f)).eval a (machine f).zero = some i)
    (u : (Base.target r (exactMachine f)).Equal [] t t a) :
    (reading s).Equal [] t t a := by
  let V := Base.target r (exactMachine f)
  have env : V.Env [] V.zero V.zero := ⟨rfl,rfl⟩
  obtain ⟨j,d,c⟩ := u.1 env
  have eq := Option.some.inj (a₀.symm.trans d)
  subst j
  change LiftRel (Q (machine f) S i) _ _ at c
  rw [← (h.stable v).2] at c
  apply Space.unit
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨i,a₀,c⟩

include s in
theorem descend (v : (reading s).Equal [] t t (IIR.AccAll q)) :
    SetInduction M w (f.arithmetic.rel q) := by
  intro X _ progress a
  obtain ⟨x,r⟩ := Counting.num_total f a
  obtain ⟨z,g⟩ := Descent.atNumbers v (numeral s r)
  have basic : Basic (Arithmetic.actual f) (Lookup M X) :=
    Seen.table (Arithmetic.actual f) (Epoch.E.fixed X)
  exact represented s q basic progress r g

end

end Bottom

end

section
variable {D : Type} {M : Model D} {w d : D} {q : PR 2}
namespace Bottom
open GeneralIIR GeneralIIR.LevelSemantics GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open MahloDomains Stratification.Finite IIR.RecursiveMahlo
open IIR.Counting

/-! An increasing sequence of admissible cuts of one run at level zero.
The outer universe of the n-th cut is local. No comparison map between
different outer universes and no jointly closed admissible set is used. -/
noncomputable section
variable {f : Frame M w} {T S : Terms M w} {n i j k : Nat}
variable {a x y z : Digits M w} {m : Machine (Digits M w)}

structure Roof (f : Frame M w) (T : Terms M w) (H : Terms M w) : Prop where
  active : Prime (machine f) (rules (machine f)) 1 H
  kept : Extends (machine f) T H
  decode : Q (machine f) H (tower (machine f) 0) = TypeEq (machine f) T

structure Basement (f : Frame M w) where
  r : Run M w (machine f)
  rule : r.rules = Table.base (machine f) (rules (machine f))
  seed : r.seed = Table.Empty
  key : Nat → D
  limits (k : Nat) : Limit r (key k)
  later (k : Nat) : M.mem (key k) (key (k+1))
  roof (k : Nat) : ∃ H, Roof f (r.state (key k)) H
  sat : Saturated M

namespace Basement
variable (s : Basement f)
def table (j : Nat) := s.r.state (s.key j)
def result := entries s.table

theorem prime (j : Nat) : Prime (machine f) (rules (machine f)) 0 (s.table j) :=
  .first s.rule (s.limits j) s.seed

theorem checked (j : Nat) : Table.Checks (machine f) (rules (machine f)) 0 (s.table j) :=
  (s.prime j).checks

theorem below {j k : Nat} (e : j < k) : M.mem (s.key j) (s.key k) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ e)
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|l
    · exact s.later _
    exact (s.limits _).ordinal.1 _ (s.later k) _ (ih l)

theorem growth : Growth f s.table where
  readable j := (s.prime j).basic
  expand {j k} e {_} v := by
    rcases Nat.eq_or_lt_of_le e with rfl|h
    · exact v
    exact s.r.later (s.limits _).ordinal (s.below h) v
  stable {j k} e {_} v := by
    rcases Nat.eq_or_lt_of_le e with rfl|h
    · exact ⟨v,rfl⟩
    exact s.r.keep (s.limits _).ordinal (s.below h) v

theorem child (j : Nat) : Extends (machine f) (s.table j) s.result :=
  ⟨s.growth.holds j,fun {_} p => ⟨j,p⟩⟩

theorem clean : Clean (machine f) s.result := by
  rintro a x y ⟨i,l⟩
  exact ⟨i,(s.checked i).clean (a := a) (x := x) (y := y) l⟩

theorem sound : Sound (machine f) s.result := by
  rintro a ⟨i,l⟩
  have h : Has (machine f) (s.table i) a := l
  rw [← ((s.child i).stable h).2]
  exact (s.checked i).sound h

theorem witness : Witness (machine f) s.result (rules (machine f)) := by
  rintro a b ⟨i,l⟩
  have h : Has (machine f) (s.table i) a := l
  obtain ⟨r,t,g,j⟩ := (s.checked i).origin _ b h
  exact ⟨_,Stable.chain t (s.child i).stable,g,((s.child i).stable h).2.symm.trans j⟩

theorem belowAll (j : Nat) : Has (machine f) s.result (tower (machine f) j) ↔ j < 0 := by
  constructor
  · rintro ⟨i,l⟩
    exact ((s.checked i).below _).mp l
  exact fun h => ⟨0,((s.checked 0).below _).mpr h⟩

theorem closed (u : Saturated M) : Table.Closed (machine f) s.result where
  unit := ⟨0,(s.checked 0).closed.unit⟩
  bit := ⟨0,(s.checked 0).closed.bit⟩
  product e := by
    obtain ⟨j,t⟩ := s.growth.ready u e
    exact ⟨j,(s.checked j).closed.product t⟩
  sum e := by
    obtain ⟨j,t⟩ := s.growth.ready u e
    exact ⟨j,(s.checked j).closed.sum t⟩
  path {a x y} e l r := by
    obtain ⟨i,h⟩ := e
    have t : Has (machine f) (s.table i) a := h
    rw [← ((s.child i).stable t).2] at l r
    exact ⟨i,(s.checked i).closed.path t l r⟩

theorem complete : Table.Checks (machine f) (rules (machine f)) 0 s.result :=
  ⟨s.clean,s.sound,s.witness,s.closed s.sat,s.belowAll⟩

end Basement

theorem build (f : Frame M w) {d : Nat → D} (c : Chain M d) (e : Saturated M) :
    Nonempty (Basement f) := by
  have v (j : Nat) : Place M w (d j) := Table.inside f ((c.adm j).interior _)
  have q : FiniteRules (machine f) (rules (machine f)) := Arithmetic.finite (machine f)
  let s := Table.start f q ((v 0).zero f)
    (fun {_ _ _} h => False.elim h) (fun {_} h => False.elim h)
  have reg (j : Nat) : Stored M (d j) s.seed := (v j).zero f
  have lim (j : Nat) := localLimit f s q.base (reg j) (v j)
  refine ⟨⟨s,rfl,rfl,fun j => height f (d j),lim,?_,?_,e⟩⟩
  · intro i
    have a : M.mem (height f (d i)) (d (i+1)) :=
      sameHeight (v (i+1)).trans (v (i+1)).owner f (v (i+1)).rules ⟨_,c.mem i⟩ ▸
        (height (localFrame (v (i+1)).trans (v (i+1)).owner f (v (i+1)).rules) ⟨_,c.mem i⟩).property
    exact (mem_height f).mpr ⟨a,ordinal_height f (v i).trans⟩
  intro j
  let Z := s.state (height f (d j))
  have h : Prime (machine f) (rules (machine f)) 0 Z := .first rfl (lim j) rfl
  have t := h.checks
  have g := exportTable f s q.base (reg j) (v j).trans (v _) (c.mem j)
  have l := g.raise f (v _) 0
  let r := Table.start f q l (Clean.raise t.clean 0) (raiseSound t.clean t.sound t.fresh)
  have m := localLimit f r q.base l (v _)
  have u := extendsPrime (r := r) rfl m t
  exact ⟨_,.next h rfl m rfl,⟨u.1,fun a => .inl (.inl a)⟩,u.2⟩

end

/-! One later admissible cut issues every numerical carrier, uniformly
in the environment. A closed accessibility inhabitant is then read at
any cut containing the entire goal code, with no source syntax required. -/
noncomputable section
variable {f : Frame M w} {T S : Terms M w} {n i j k : Nat}
variable {a x y z : Digits M w} {m : Machine (Digits M w)}

namespace Basement
variable (s : Basement f)

theorem register {p : Key (Digits M w)}
    (h : Sufficient (machine f) (s.table i) p) (z : Digits M w) :
    Has (machine f) (s.table (i+1)) (p.type (machine f) z) := by
  have v := (s.limits i).full s.rule p
  have d : Additional (machine f) (p.type (machine f) z) := Or.inr ⟨_,rfl⟩
  apply s.r.accept (s.limits _).ordinal (s.later i)
  rw [s.rule,Grants,moreYes _ _ _ d,moreRel _ _ _ d,keyValid,keyRelation]
  exact ⟨⟨h,v⟩,v.per z⟩

theorem numbered (i : Nat) :
    Numbered (machine f) (rules (machine f)) 0 (s.table (i+1)) := by
  refine ⟨s.prime _,?_⟩
  intro d e
  rw [key_eq]
  apply s.register
  refine ⟨(s.checked _).closed.unit,?_⟩
  intro t a h k
  rcases Counting.asks ((recognition (s.prime i) d e).1 _ h) k with rfl|rfl
  · exact (s.checked _).closed.bit
  exact (s.checked _).closed.unit

theorem use {A : Type} {V : Space A} {t x : A}
    (p : V.has (V.eval (IIR.AccAll q) V.zero) (some t) (some t))
    (h : V.has (V.eval Descent.root V.zero) (some x) (some x)) :
    ∃ z, V.has (V.eval (Descent.target q) (V.pair V.zero x)) (some z) (some z) := by
  obtain ⟨c,g,l⟩ := h
  rw [Descent.goal,Language.prod V.exactApp,g] at p
  obtain ⟨k,r,u⟩ := V.act (V.has_ok.mp p) (lifted.mp l)
  rw [Machine.Exact.curried V.exactApp] at r
  obtain ⟨a,b,h,l,v⟩ := u
  obtain rfl := Option.some.inj (h.symm.trans l)
  exact ⟨a,k,r,lifted.mpr v⟩

variable {p : Rules (Digits M w)}

include s in
theorem readOut (r : Spine (machine f) p n T)
    (widen : Extends (machine f) s.result T)
    (u : Q (machine f) T (tower (machine f) 0) = TypeEq (machine f) s.result)
    (a : (Base.target r (exactMachine f)).Equal [] (IIR.AccAll q) (IIR.AccAll q) (.U 0))
    (v : (Base.target r (exactMachine f)).has
      ((Base.target r (exactMachine f)).eval (IIR.AccAll q) (machine f).zero) (some z) (some z)) :
    SetInduction M w (f.arithmetic.rel q) := by
  let V := Base.target r (exactMachine f)
  have env : V.Env [] V.zero V.zero := ⟨rfl,rfl⟩
  obtain ⟨i,o,x,_,h,_,l⟩ := a.1 env
  rw [Language.level] at o
  have e : some (tower (machine f) 0) = some i := o
  obtain rfl := Option.some.inj e
  change Q (machine f) T _ _ _ at l
  rw [u] at l
  obtain ⟨j,b⟩ := l.1
  have r₀ : Has (machine f) (s.table (j+1)) x :=
    s.growth.expand (Nat.le_succ j) b
  have y := (s.child (j+1)).chain widen
  obtain ⟨c,d,t⟩ := v
  obtain rfl := Option.some.inj (h.symm.trans d)
  change LiftRel (Q (machine f) T x) _ _ at t
  rw [← (y.stable r₀).2] at t
  let W := reading (s.numbered j)
  have b₀ : W.has (W.eval (IIR.AccAll q) W.zero) (some z) (some z) := ⟨x,h,t⟩
  intro X _ progress i
  obtain ⟨x,r⟩ := Counting.num_total f i
  obtain ⟨z,g⟩ := use b₀ (numeral (s.numbered j) r)
  have basic : Basic (Arithmetic.actual f) (Lookup M X) :=
    Seen.table (Arithmetic.actual f) (Epoch.E.fixed X)
  exact represented (s.numbered j) q basic progress r g

end Basement
end

end Bottom

end

end UniverseLevels

namespace UniverseLevels.Bottom
open IIR IIR.Table GeneralIIR.Joint GeneralIIR.Joint.Expansion

/-! A signature whose field universe is fresh has *external* induction
on the upper floor. No such induction is asserted for old signatures.
The two properties below survive all further additions and unions. -/
noncomputable section
variable {A : Type} {m : Machine A} {T S U : Predicate A} {c d : Params A}
variable {x y z : A} {p : Rules A} {R : Relation A}

def Initial (m : Machine A) (T : Predicate A) (c : Params A) :=
  ∀ (R : Relation A), (∀ x y, Based m T c → Roll m T c R x y → R x y) →
  ∀ {x y}, Sig m T c x y → R x y

def Faithful (m : Machine A) (T : Predicate A) (c : Params A) :=
  Has m T (c.code m) → Solid m T c ∧ Q m T (c.code m) = Sig m T c

structure Generated (m : Machine A) (T : Predicate A) (c : Params A) : Prop where
  least : Initial m T c
  reads : Faithful m T c

theorem Initial.unroll (a : Initial m T c) (v : Solid m T c)
    (h : Sig m T c x y) : Roll m T c (Sig m T c) x y := by
  apply a (Roll m T c (Sig m T c)) _ h
  exact fun _ _ _ t => t.map v.2

theorem Initial.back (a : Initial m T c) (e : Extends m T S)
    (g : ∀ x y, Based m S c → Roll m S c R x y → R x y)
    (v : Sig m T c x y) : R x y :=
  a R (fun i j b t => g i j (Stable.based e.stable b) ((Stable.align e.stable b).roll t)) v

theorem Initial.into (a : Initial m S c) (h : Align m S U c d)
    (v : Solid m U d) (z : Sig m S c x y) : Sig m U d x y :=
  a _ (fun i j _ q => v.2 i j (h.roll q)) z

theorem transfer (a : Initial m S c) (e : Extends m T S) (v : Solid m T c) :
    Solid m S c ∧ Sig m T c = Sig m S c := by
  have h := Stable.align e.stable v.1
  have q : Sig m T c = Sig m S c := by
    funext x y
    exact propext ⟨e.sig, a.into h.rev v⟩
  refine ⟨⟨Stable.based e.stable v.1,fun x y g => ?_⟩,q⟩
  rw [← q] at g ⊢
  exact v.2 x y (h.rev.roll g)

theorem Generated.later (g : Generated m T c) (e : Extends m T S)
    (a : Initial m S c) (v : Has m T (c.code m)) :
    Solid m S c ∧ Q m S (c.code m) = Sig m S c := by
  obtain ⟨b,j⟩ := g.reads v
  obtain ⟨u,k⟩ := transfer a e b
  exact ⟨u,(e.stable v).2.symm.trans (j.trans k)⟩

end

/-! Invariance of the external signature semantics along the ordinary
registration chain. Reading a registered signature uses the stage of
actual registration and the exact binary relation stored there. -/
noncomputable section
variable {A : Type} {m : Machine A} {T S U : Predicate A} {c d : Params A}
variable {x y z : A} {p : Rules A} {R : Relation A}

theorem Generated.next (law : SupportsSig m p) (g : Generated m T c)
    {n : Nat} (v : Legal m p n T) : Generated m (add m p T) c := by
  have e := grow m p T
  have h : Initial m (add m p T) c := by
    rintro R b x y (z|z)
    · exact g.least.back e b z
    have t := (law.step T c x y).mp ((auxNew m (Table.base m p) T).mp z)
    have w := Stable.align e.stable t.1
    exact b x y (Stable.based e.stable t.1)
      (w.roll (t.2.map fun _ _ q => g.least.back e b q))
  refine ⟨h,?_⟩
  rintro (l|l)
  · exact g.later e h l
  have k : Has m (new m (Table.base m p) T) (c.code m) := l
  have q := ((badgeNew ..).mp k).2.1
  have r := now v k
  rw [moreYes _ _ _ (Params.additional ..),law.valid] at q
  rw [moreRel _ _ _ (Params.additional ..),law.relation] at r
  obtain ⟨u,t⟩ := transfer h e q
  exact ⟨u,r.trans t⟩

theorem Generated.stages (law : SupportsSig m p) (g : Generated m T c)
    {n : Nat} (b : Legal m p n T) (k : Expansion.Chain m T (add m p) S) :
    Generated m S c := by
  induction k with
  | first => exact g
  | next t ih => exact ih.next law (b.keep t)
  | limit u _ _ l ih =>
    have h : Initial m (blend u) c := by
      rintro R step x y ⟨V,v,r⟩
      exact (ih V v).least.back (l _ v) step r
    refine ⟨h,?_⟩
    rintro ⟨V,v,r⟩
    exact (ih V v).later (l _ v) h r

theorem Generated.closed (law : SupportsSig m p)
    (e : add m p T = T) (v : Based m T c) : Solid m T c := by
  refine ⟨v,?_⟩
  intro i j h
  rw [← e]
  exact Or.inr ((auxNew ..).mpr ((law.step ..).mpr ⟨v,h⟩))

end

/-! PER closure, registration and unrestricted external signature
elimination follow from genuine induction for the new parameter.
This does not make the table of all old value types externally inductive. -/
noncomputable section
variable {A : Type} {m : Machine A} {T S U : Predicate A} {c d : Params A}
variable {x y z : A} {p : Rules A} {R : Relation A}

theorem Initial.per (i : Initial m T c) (s : Sound m T) (q : Solid m T c) :
    Per (Sig m T c) := by
  constructor
  · intro x y g
    refine (i (Table.Back (Sig m T c)) ?_ g).2
    exact fun _ _ t p => ⟨q.2 _ _ (p.map fun _ _ => And.left),q.2 _ _ (p.rev s t)⟩
  intro x y z g r
  refine (i (Follow (Sig m T c)) ?_ g).2 z r
  exact fun _ _ t p => ⟨q.2 _ _ (p.map fun _ _ => And.left),
    fun _ h => q.2 _ _ (p.comp s t (i.unroll q h))⟩

theorem Generated.issue (law : SupportsSig m p) (e : add m p T = T)
    (g : Generated m T c) (s : Sound m T) (h : Based m T c) : Has m T (c.code m) := by
  have v := Generated.closed law e h
  apply fixedHas e
  rw [Grants,moreYes _ _ _ (Params.additional ..),moreRel _ _ _ (Params.additional ..),
    law.valid,law.relation]
  exact ⟨v,g.least.per s v⟩

theorem Generated.same (law : SupportsSig m p) (e : add m p T = T)
    (g : Generated m T c) (g' : Generated m T d) (s : Sound m T)
    (v : Based m T c) (w : Based m T d) (h : Align m T T c d) :
    TypeEq m T (c.code m) (d.code m) := by
  have l := g.issue law e s v
  have r := g'.issue law e s w
  refine ⟨l,r,(g.reads l).2.trans (Eq.trans ?_ (g'.reads r).2.symm)⟩
  funext a b
  exact propext ⟨g.least.into h (g'.reads r).1,g'.least.into h.rev (g.reads l).1⟩

open Realize

theorem Initial.fold (e : m.Exact) (v : Initial m T c) (q : Solid m T c)
    {shape : Shape} {P i s d i' s' d' : A}
    (b : Branches m T c P shape i s d i' s' d') (a : Sig m T c x y) :
    FoldRel m T P (foldAt m shape i s d) (foldAt m shape i' s' d') x y := by
  refine (v (fun x y => Sig m T c x y ∧ FoldRel m T P
    (foldAt m shape i s d) (foldAt m shape i' s' d') x y) ?_ a).2
  intro x y _ t
  exact ⟨q.2 _ _ (t.map fun _ _ => And.left),foldStep e b t⟩

end

end UniverseLevels.Bottom

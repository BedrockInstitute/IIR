module

public import IIR.MahloStep.Infinity

@[expose] public section

set_option autoImplicit false

section
/-! The reflected name itself witnesses the original parameters,
the original matrix and the seven sentences of the fixed table. -/
set_option maxRecDepth 3600
namespace Annotated.Layered.StableTest.Rise
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (F Matrix cons ren restrict up)
open Annotated.Layered.Mahlo.VTree.Guard.Outer.Relativized (renRestrict)
variable {M : Frame} {d : Diagram M} {w v : M.World} {z x : M.D w}
    {n k : Nat} {σ : M.Env n w} {ρ : M.Env k w} {A : F (k+2)} {j : Fin n}

theorem shiftInside {k} (f : SetLogic.Ren k n) (i : Fin k) (L : SetLogic.Fragment) :
    ren f (SetLogic.inside i L) = SetLogic.inside (f i) L := by
  induction L with
  | nil => rfl
  | cons h u t => rw [SetLogic.inside,SetLogic.inside,SetLogic.ren,renRestrict,SetLogic.ren_embed,t]

theorem addInside (L : SetLogic.Fragment) (h : Here d z (SetLogic.inside 0 L)) (ρ : M.Env k w) :
    d.Holds (cons z ρ) (SetLogic.inside 0 L) := by
  let a : Fin 1 → Fin (k+1) := fun _ => 0
  have e : cons z ρ ∘ a = cons z Fin.elim0 := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact Fin.elim0 j
  change d.Holds (cons z ρ) (SetLogic.inside (a 0) L)
  unfold Holds
  rw [← shiftInside,renamed]
  change d.Holds (cons z ρ ∘ a) (SetLogic.inside 0 L)
  rw [e]
  exact h

theorem Columns.wrap {f : Fin k → Fin n} {R : F n}
    (c : Columns d σ j f) (h : d.Holds σ R) : d.Holds σ (SetLogic.parameters f j R) := by
  induction k with
  | zero => exact h
  | succ l ih =>
    refine ⟨(lookup _ _ _).mpr (c.entry 0),?_⟩
    exact ih ⟨c.deep,fun i => c.entry i.succ⟩

theorem Columns.matrixAnswer {f : Fin k → Fin n} (c : Columns d σ j f)
    {x y : M.D w} (r : d.Has x (σ j)) (t : d.Has y (σ j))
    (b : Matrix A) (h : Reply d A (σ ∘ f) x y) :
    d.Holds (cons y (cons x σ)) (restrict j.succ.succ (ren (up (up f)) A)) := by
  refine (absolute b ((c.add r).add t)).mpr ?_
  rw [apart]
  have e : cons x σ ∘ up f = cons x (σ ∘ f) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e]
  exact h

theorem Bound.localize {L : SetLogic.Fragment} (table : Here d z (SetLogic.inside 0 L))
    (c : Columns d (cons z ρ) 0 Fin.succ)
    (h : Bound d A ρ z z) (b : Matrix A) :
    d.Holds (cons z ρ) (IIR.RecursiveMahlo.localAsk L A) := by
  refine ⟨addInside L table ρ,c.wrap ?_⟩
  change d.Holds (cons z ρ) (SetLogic.ball 0 (SetLogic.bex (Fin.succ 0)
    (restrict (Fin.succ (Fin.succ 0)) (ren (up (up Fin.succ)) A))))
  apply Diagram.bounded
  intro v a i p u j n
  rw [insert] at n
  refine h (M.comp a j) (M.send j i) (by rw [M.path]; exact ship j p) ?_
  intro t g y m q
  rw [past] at q
  rw [M.path a j] at m
  apply Frame.Truth.clash (P:=d.val (.and (.mem 0 (Fin.succ (Fin.succ 0)))
    (restrict (Fin.succ (Fin.succ 0)) (ren (up (up Fin.succ)) A)))) (n g y)
  rw [insert]
  refine ⟨(lookup _ _ _).mpr m,?_⟩
  exact (((c.next a).next j).next g).matrixAnswer (ship g (ship j p)) m b q

theorem Common.satisfies (h : Common d A ρ z) (b : Matrix A) :
    d.Holds (cons z ρ) (IIR.RecursiveMahlo.localAsk SetLogic.Seven.table A) :=
  Bound.localize (L:=SetLogic.Seven.table) (ρ:=ρ) (z:=z) (d:=d) h.table
    ⟨h.closed,h.params⟩ h.response b

theorem install {L : SetLogic.Fragment}
    (h : ∀ ⦃v⦄ (_ : M.Map w v) (ρ : M.Env k v), d.Holds ρ (IIR.RecursiveMahlo.ask A) →
      (∀ ⦃u⦄ (e : M.Map v u) (z : M.D u), d.Holds (cons z (M.move e ρ))
         (IIR.RecursiveMahlo.localAsk L A) → M.stop u) → M.stop v) :
    Present d w (IIR.RecursiveMahlo.principle L A) := by
  apply withParams
  intro v a ρ
  apply Diagram.imply
  intro t g p u e n
  refine h (M.comp a (M.comp g e)) (M.move e (M.move g ρ))
    (stronger (A:=IIR.RecursiveMahlo.ask A) e p) ?_
  intro j i y q
  exact Truth.clash (P:=d.val (IIR.RecursiveMahlo.localAsk L A)) (n i y) q

theorem Reflects.principle (h : Reflects d w) (b : Matrix A) :
    Present d w (IIR.RecursiveMahlo.principle SetLogic.Seven.table A) := by
  apply install (L:=SetLogic.Seven.table) (A:=A)
  intro v a ρ u r
  exact h a A b ρ u fun {_} e x p => r e x (p.satisfies b)

end Annotated.Layered.StableTest.Rise

end

namespace Annotated.Layered.StableTest.Rise
open IIR.Beth IIR.Beth.Frame IIR.Beth.Frame.Truth IIR.Beth.Diagram
open SetLogic (F Matrix ren cons imp)
variable {M : Frame} {d : Diagram M} {w v u : M.World}
variable {x y z : M.D w} {k n : Nat} {ρ : M.Env k w} {C : F (k+2)}

section
/-! Under a challenge to a total witness, failure off the given set
is impossible. The dummy name is required only at such a challenge. -/
theorem conditionalWitness {e : M.Env n w} {i j : Fin n} {B : F (n+1)}
    (h : ∀ ⦃v⦄ (a : M.Map w v), d.Holds (M.move a e) (.mem i j) →
      d.Holds (M.move a e) (.ex B)) :
    d.Holds e (.ex (imp (.mem i.succ j.succ) B)) := by
  intro v a r
  have p : d.Holds (M.move a e) (.mem i j) := by
    apply (d.val (.mem i j)).stable
    intro u b s
    let t := M.seed u
    refine Truth.clash (P:=d.val (imp (.mem i.succ j.succ) B)) (r b t) ?_
    apply Diagram.imply (A:=.mem i.succ j.succ) (B:=B)
    intro l c g
    rw [insert] at g
    refine boom _ _ (s c ?_)
    exact (lookup _ i j).mpr ((lookup _ i.succ j.succ).mp g)
  refine Truth.clash (P:=(d.val B).deny.each) (h a p) ?_
  intro u b t l c g
  refine r b t c ?_
  apply Diagram.imply (A:=.mem i.succ j.succ) (B:=B)
  intro _ f _
  exact (d.val B).push f g

def guardMatrix (C : F (k+2)) : F (k+1+2) :=
  imp (.mem 1 2) (ren (SetLogic.up (SetLogic.up Fin.succ)) C)

theorem guardBounded (b : Matrix C) : Matrix (guardMatrix C) :=
  .either .negated (b.rename _)

theorem Ready.global (h : Ready d C ρ x) :
    d.Holds (cons x ρ) (IIR.RecursiveMahlo.ask (guardMatrix C)) := by
  intro v a i v₀ no
  rw [insert a]
  refine conditionalWitness (d:=d) (e:=cons i (cons (M.send a x) (M.move a ρ))) (i:=0) (j:=1) (B:=ren (SetLogic.up (SetLogic.up Fin.succ)) C) ?_ no
  intro u b p
  rw [insert,insert] at p ⊢
  have l : d.Has (M.send b i) (M.send b (M.send a x)) := (lookup _ 0 1).mp p
  have g : d.Holds (cons (M.send b i) (M.move (M.comp a b) ρ)) (.ex C) :=
    h (M.comp a b) (M.send b i) (by rw [M.path]; exact l)
  rw [past] at g
  change d.Holds (cons (M.send b i) (cons (M.send b (M.send a x)) (M.move b (M.move a ρ)))) (ren (SetLogic.up Fin.succ) (.ex C))
  unfold Diagram.Holds
  rw [renamed]
  change d.Holds (cons (M.send b i) (cons (M.send b (M.send a x)) (M.move b (M.move a ρ))) ∘ SetLogic.up Fin.succ) (.ex C)
  rw [SetLogic.cons_up]
  exact @g

end

section
/-! The parameter x is sent to the same set as every old parameter.
Closure places all actual members of x there, including at later worlds. -/
theorem Reply.discharge (h : Reply d (guardMatrix C) (cons x ρ) y z) (p : d.Has y x) :
    Reply d C ρ y z := by
  let τ := cons z (cons y (cons x ρ))
  have t : d.Holds τ (ren (SetLogic.up (SetLogic.up Fin.succ)) C) :=
    applyAt (d:=d) (ρ:=τ) (A:=.mem 1 2) h ((lookup τ 1 2).mpr p)
  unfold Diagram.Holds at t
  rw [renamed] at t
  change d.Holds (τ ∘ SetLogic.up (SetLogic.up Fin.succ)) C at t
  dsimp only [τ] at t
  rw [SetLogic.cons_up,SetLogic.cons_up] at t
  exact t

theorem Common.boundFromGuard (h : Common d (guardMatrix C) (cons x ρ) z) :
    Bound d C ρ x z := by
  intro v a i l goal
  have g : d.Has i (M.send a z) :=
    (h.closed a (M.send a x) (ship a (h.params 0))).here l
  refine h.response a i g ?_
  intro u b y m n
  rw [insert,insert] at n
  exact goal b y m (n.discharge (ship b l))

theorem Reflects.solves (h : Reflects d w) {e : M.Env k v} {x : M.D v}
    (f : M.Map w v) (b : Matrix C) (p : Ready d C e x) :
    d.Holds (cons x e) (.ex (result C)) := by
  intro t m n
  have a : d.Holds (M.move m (cons x e)) (IIR.RecursiveMahlo.ask (guardMatrix C)) :=
    stronger (d:=d) (A:=IIR.RecursiveMahlo.ask (guardMatrix C)) m p.global
  refine h (M.comp f m) (guardMatrix C) (guardBounded b) _ a ?_
  intro u j z r
  rw [insert,insert] at r
  refine Truth.clash (P:=d.val (result C)) (n j z) ?_
  rw [insert,insert]
  exact r.boundFromGuard.answer

theorem Reflects.collect (h : Reflects d w) (b : Matrix C) :
    Present d w (SetLogic.close (SetLogic.collect C)) := by
  apply withParams
  intro v f ρ u a x
  apply Diagram.imply (A:=query C) (B:=.ex (result C))
  intro t m r
  rw [insert] at r ⊢
  exact h.solves (M.comp f (M.comp a m)) b (ask r)

theorem Reflects.sevenCollection (h : Reflects d w) :
    Present d w (SetLogic.close (SetLogic.collect SetLogic.Seven.C)) :=
  h.collect SetLogic.Seven.bounded

end

end Annotated.Layered.StableTest.Rise

namespace GeneralIIR.LevelSemantics

section
/-! Compactness on the entire numeral domain, including nonstandard elements.
Each test can have its own parameters, and can inspect several inputs at once. -/
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic
variable {D J : Type} {M : Model D} {w : D}

abbrev Nums (M : Model D) (w : D) := Digits M w

def numKeys (M : Model D) (w : D) : Scope D (Nat → Nums M w) where
  available p := (∃ j, p = fun x => (x j).val) ∨ ∃ d, p = fun _ => d
  const d := .inr ⟨d,rfl⟩

def forget (x : Nat → Nums M w) (j : Nat) : D := (x j).val

theorem numLift {P : (Nat → Nums M w) → Prop}
    (e : Express M .bounded (numKeys M w) P) :
    ∃ Q : (Nat → D) → Prop, Express M .unbounded (keys D Nat) Q ∧
      ∀ x, Q (forget x) ↔ P x := by
  obtain ⟨n,ρ,r,A,a,t⟩ := e.pure
  have z (j : Fin n) : ∃ g : (Nat → D) → D, (keys D Nat).available g ∧
      ∀ x : Nat → Nums M w, g (forget x) = ρ j x := by
    rcases r j with ⟨k,h⟩|⟨d,h⟩
    · rw [h]; exact ⟨_,.inl ⟨k,rfl⟩,fun _ => rfl⟩
    rw [h]; exact ⟨_,.inr ⟨d,rfl⟩,fun _ => rfl⟩
  obtain ⟨g,h⟩ := Classical.axiomOfChoice z
  refine ⟨fun y => Sat M (fun j => g j y) A, ⟨_,g,fun j => (h j).1,A,a,fun _ => Iff.rfl⟩,?_⟩
  intro x
  dsimp only
  rw [show (fun j => g j (forget x)) = (fun j => ρ j x) from funext fun j => (h j).2 x]
  exact t _

theorem Saturated.nums (e : Saturated M) (w : D) :
    Realizes (Nat → Nums M w) (Express M .bounded (numKeys M w)) := by
  intro P h t
  obtain ⟨Q,q⟩ := Classical.axiomOfChoice (fun n => numLift (h n))
  let R (j : Nat) (x : Nat → D) := M.mem (x j) w ∧ Q j x
  have a (j : Nat) : Express M .unbounded (keys D Nat) (R j) :=
    (Express.mem (s := keys D Nat) (u := fun x => x j) (M := M) (.inl ⟨j,rfl⟩) ((keys D Nat).const w)).and (q j).1
  have b (n : Nat) : ∃ x, ∀ k, k ≤ n → R k x := by
    obtain ⟨x,xp⟩ := t n
    exact ⟨forget x,fun j y => ⟨(x j).property,(q j).2 x |>.mpr (xp j y)⟩⟩
  obtain ⟨x,v⟩ := e Nat R a b
  let y (n : Nat) : Nums M w := ⟨x n,(v n).1⟩
  exact ⟨y,fun k => ((q k).2 y).mp (v k).2⟩

theorem Realizes.finite {X : Type} {internal : (X → Prop) → Prop}
    (r : Realizes X internal) (P : Nat → X → Prop)
    (h : ∀ n, internal fun x => ¬P n x) (t : ∀ x, ∃ n, P n x) :
    ∃ n, ∀ x, ∃ k, k ≤ n ∧ P k x := by
  apply Classical.byContradiction
  intro e
  have z (n : Nat) : ∃ x, ∀ k, k ≤ n → ¬ P k x := by
    obtain ⟨x,p⟩ := Classical.not_forall.mp (fun q => e ⟨n,q⟩)
    exact ⟨x,fun k u v => p ⟨k,u,v⟩⟩
  obtain ⟨x,k⟩ := r _ h z
  obtain ⟨j,v⟩ := t x
  exact k j v

noncomputable section
variable {f : Frame M w}

theorem coord (f : Frame M w) (k : Nat) :
    Seen (actual f) (numKeys M w) (fun x => x k) :=
  ⟨Named.of_var (s := numKeys M w) (p := fun x : Nat → Nums M w => x k) f.ext (.inl ⟨k,rfl⟩)⟩

theorem Saturated.cover (e : Saturated M) {P : (Nat → Nums M w) → Prop}
    {R : Nat → (Nat → Nums M w) → Prop} (p : Seen (actual f) (numKeys M w) P)
    (r : ∀ n, Seen (actual f) (numKeys M w) (R n)) (t : ∀ x, P x → ∃ n, R n x) :
    ∃ n, ∀ x, P x → ∃ k, k ≤ n ∧ R k x := by
  have all (x) : ∃ j, P x → R j x := by
    by_cases v : P x
    · obtain ⟨k,q⟩ := t x v
      exact ⟨k,fun _ => q⟩
    exact ⟨0,fun s => False.elim (v s)⟩
  obtain ⟨n,q⟩ := (e.nums w).finite (fun j x => P x → R j x)
    (fun j => (p.imp (r j)).not.atFact) all
  refine ⟨n,fun x v => ?_⟩
  obtain ⟨k,l,u⟩ := q x
  exact ⟨k,l,u v⟩

theorem Saturated.cross (e : Saturated M) {P : Nums M w → Nums M w → Prop}
    {R : Nat → Nums M w → Nums M w → Prop} (p : Basic (actual f) P)
    (r : ∀ n, Basic (actual f) (R n)) (t : ∀ x y, P x y → ∃ n, R n x y) :
    ∃ n, ∀ x y, P x y → ∃ k, k ≤ n ∧ R k x y := by
  obtain ⟨n,v⟩ := e.cover (((p.any _).use (coord f 0)).use (coord f 1))
    (fun j => (((r j).any _).use (coord f 0)).use (coord f 1)) (fun x => t _ _)
  exact ⟨n,fun x y => v (fun i => if i = 0 then x else y)⟩

end

end

section
/-! The union is an external predicate. Fixed stages are allowed unrelated
bounded descriptions with parameters in the enlarged model. -/
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table

noncomputable section
variable {D : Type} {M : Model D} {w : D} {f : Frame M w}

def entries (T : Nat → (Digits M w) → Prop) (x : (Digits M w)) := ∃ n, T n x

structure Growth (f : Frame M w) (T : Nat → (Digits M w) → Prop) : Prop where
  readable (n : Nat) : Basic (actual f) (T n)
  expand {i j : Nat} : i ≤ j → ∀ {x}, T i x → T j x
  stable {i j : Nat} : i ≤ j → Stable (machine f) (T i) (T j)

namespace Growth
variable {T : Nat → (Digits M w) → Prop} (g : Growth f T)
variable {a b d : (Digits M w)} {c : Params (Digits M w)} {i j : Nat}
include g

theorem holds (i : Nat) : Stable (machine f) (T i) (entries T) := by
  intro a t
  refine ⟨⟨i,t⟩,?_⟩
  funext x y
  apply propext
  constructor
  · exact fun p => ⟨i,p⟩
  rintro ⟨j,p⟩
  rw [(g.stable (Nat.le_max_left i j) t).2]
  exact g.expand (Nat.le_max_right i j) p

theorem reflectEq (e : TypeEq (machine f) (entries T) a b) :
    ∃ k, TypeEq (machine f) (T k) a b := by
  obtain ⟨⟨x,h⟩,⟨y,j⟩,v⟩ := e
  have p : Has (machine f) (T (max x y)) a := g.expand (Nat.le_max_left _ _) h
  have q : Has (machine f) (T (max x y)) b := g.expand (Nat.le_max_right _ _) j
  exact ⟨_,p,q,(g.holds _ p).2.trans (v.trans (g.holds _ q).2.symm)⟩

variable (s : Saturated M)
include s

theorem capture (d : Has (machine f) (T i) a) {P : Nat → (Digits M w) → (Digits M w) → Prop}
    (r : ∀ k, Basic (actual f) (P k)) (up : ∀ {k l}, k ≤ l → ∀ {x y}, P k x y → P l x y)
    (t : ∀ x y, Q (machine f) (entries T) a x y → ∃ k, P k x y) :
    ∃ j, i ≤ j ∧ ∀ x y, Q (machine f) (entries T) a x y → P j x y := by
  rw [← (g.holds i d).2] at t ⊢
  have q : Basic (actual f) (Q (machine f) (T i) a) :=
    (g.readable i).onCode (.fixed _ a)
  obtain ⟨n,x⟩ := s.cross q r t
  refine ⟨max i n,Nat.le_max_left _ _,fun a b e => ?_⟩
  obtain ⟨k,l,h⟩ := x a b e
  exact up (Nat.le_trans l (Nat.le_max_right _ _)) h

theorem usable (e : Usable (machine f) (entries T) a) : ∃ k, Usable (machine f) (T k) a := by
  obtain ⟨⟨i,h⟩,b⟩ := e
  have u (k) : Basic (actual f) (TypeEq (machine f) (T k)) := by
    apply Seen.lam
    intro X t π _ x r
    apply Seen.lam
    intro Y v σ e y z
    exact ((g.readable k).any _).types (r.map e) z
  obtain ⟨n,l,v⟩ := g.capture (a := a) (i := i) s h u
    (fun {_ _} r {_ _} p => Stable.eq (g.stable r) p) (fun x y t => g.reflectEq (b x y t))
  have hh : Has (machine f) (T n) a := g.expand l h
  exact ⟨n,hh,fun x y t => v x y (by rw [← (g.holds n hh).2]; exact t)⟩

def atArgs (f : Frame M w) (T : (Digits M w) → Prop) (b d x y : (Digits M w)) :=
  ∃ u v, (machine f).ap b x = some u ∧ (machine f).ap d y = some v ∧
    TypeEq (machine f) T u v

omit g s in
theorem atArgsVisible {V : (Digits M w) → Prop} (e : Basic (actual f) V) (b d : (Digits M w)) :
    Basic (actual f) (atArgs f V b d) := by
  unfold atArgs
  apply Seen.lam
  intro X t π _ x r
  apply Seen.lam
  intro Y v σ z y a
  have j := r.map z
  have ht := e.any v
  repeat' first | apply Seen.types | arithmetic_fact

theorem over (v : Has (machine f) (entries T) a) (e : Over (machine f) (entries T) a b d) :
    ∃ k, Has (machine f) (T k) a ∧ Over (machine f) (T k) a b d := by
  obtain ⟨i,h⟩ := v
  have up {k l} (r : k ≤ l) {x y} (p : atArgs f (T k) b d x y) :
      atArgs f (T l) b d x y := by
    obtain ⟨u,v,t,j,q⟩ := p
    exact ⟨u,v,t,j,Stable.eq (g.stable r) q⟩
  have t (x y) (v : Q (machine f) (entries T) a x y) : ∃ k, atArgs f (T k) b d x y := by
    obtain ⟨u,v',o,n,q⟩ := e _ _ v
    obtain ⟨k,l⟩ := g.reflectEq q
    exact ⟨k,u,v',o,n,l⟩
  obtain ⟨n,l,z⟩ := g.capture (a := a) (i := i) s h
    (fun k => atArgsVisible (g.readable k) b d) up t
  have hh : Has (machine f) (T n) a := g.expand l h
  exact ⟨n,hh,fun x y t => z x y (by rw [← (g.holds n hh).2]; exact t)⟩

theorem ready (e : Ready (machine f) (entries T) a b) : ∃ k, Ready (machine f) (T k) a b := by
  obtain ⟨k,h,p⟩ := g.over s e.1.1 e.2
  exact ⟨k,⟨h,by rw [(g.holds k h).2]; exact e.1.2⟩,p⟩

theorem based (e : Based (machine f) (entries T) c) : ∃ k, Based (machine f) (T k) c := by
  obtain ⟨u,v⟩ := g.usable s e.1
  obtain ⟨x,y⟩ := g.ready s e.2
  exact ⟨max u x,Stable.usable (g.stable (Nat.le_max_left _ _)) v,
    Stable.ready (g.stable (Nat.le_max_right _ _)) y⟩

end Growth
end

end

end GeneralIIR.LevelSemantics

/-! A single run with countably many successive, genuinely admissible cuts.
Below this run the track can have both ordinary and reflection cuts. -/
open GeneralIIR.LevelSemantics
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch

noncomputable section

variable {D : Type} {M : Model D} {w : D} {f : Frame M w} {n : Nat}
variable {p : Rules (Digits M w)} {d : Nat → D}
abbrev Numbers (M : Model D) (w : D) := Digits M w
abbrev Terms (M : Model D) (w : D) := Predicate (Digits M w)

structure Shelf (f : Frame M w) (p : Rules (Digits M w)) (n : Nat) where
  lower : Terms M w
  series : Track (machine f) p n lower
  r : Run M w (machine f)
  rule : r.rules = Table.base (machine f) p
  seed : r.seed = raise (machine f) lower n
  key : Nat → D
  limits (k : Nat) : Limit r (key k)
  later (k : Nat) : M.mem (key k) (key (k+1))

namespace Shelf
variable (s : Shelf f p n)
def table (j : Nat) := s.r.state (s.key j)
def result := entries s.table

theorem seedSeen : Basic (actual f) s.r.seed := by
  rw [s.seed]; exact s.series.basic.raise _

theorem below {j k : Nat} (e : j < k) : M.mem (s.key j) (s.key k) := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ e)
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|l
    · exact s.later _
    exact (s.limits _).ordinal.1 _ (s.later k) _ (ih l)

theorem growth : Growth f s.table where
  readable j := Run.basic s.seedSeen (s.limits j).ordinal
  expand {j k} e {_} v := by
    rcases Nat.eq_or_lt_of_le e with rfl|h
    · exact v
    exact s.r.later (s.limits _).ordinal (s.below h) v
  stable {j k} e {_} v := by
    rcases Nat.eq_or_lt_of_le e with rfl|h
    · exact ⟨v,rfl⟩
    exact s.r.keep (s.limits _).ordinal (s.below h) v

theorem checked (j : Nat) : Checks (machine f) p (n+1) (s.table j) := by
  have l := s.limits j
  have h := s.series.checks
  unfold table
  refine ⟨s.r.cleanAt l.ordinal,s.r.soundAt l.ordinal,s.r.witness s.rule ?_ l.ordinal,
    l.ordinary s.rule,?_⟩
  · rw [s.seed]; exact h.origin.raise h.fresh
  intro i
  rw [s.r.tower_iff s.rule l.ordinal,s.seed,hasRaise,h.below,towerEq]
  omega

theorem child (j : Nat) : Extends (machine f) (s.table j) s.result :=
  ⟨s.growth.holds j,fun {_} p => ⟨j,p⟩⟩

theorem seedAt (j : Nat) : Extends (machine f) s.lower (s.table j) ∧
    Q (machine f) (s.table j) (tower (machine f) n) = TypeEq (machine f) s.lower := by
  have v := s.series.checks
  have h : Stable (machine f) (raise (machine f) s.lower n) (s.table j) := by
    rw [← s.seed]; exact s.r.before (s.limits j).ordinal
  refine ⟨⟨Stable.chain (raiseStable v.fresh) h,?_⟩,
    (h ((hasRaise ..).mpr (Or.inr rfl))).2.symm.trans (raised v.clean v.fresh)⟩
  intro z x
  apply Or.inl
  rw [s.seed]; exact .inl x

theorem previous : Extends (machine f) s.lower s.result ∧
    Q (machine f) s.result (tower (machine f) n) = TypeEq (machine f) s.lower := by
  obtain ⟨a,b⟩ := s.seedAt 0
  have t := (s.checked 0).below n |>.mpr (Nat.lt_succ_self _)
  exact ⟨a.chain (s.child 0),((s.child 0).stable t).2.symm.trans b⟩

end Shelf
end

end GeneralIIR.Joint

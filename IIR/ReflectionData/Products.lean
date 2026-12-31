module

public import IIR.ReflectionData.IndexedOutput

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Hull
open Annotated.Write hiding U
open Annotated.Layered.Script
open _root_.Annotated.Layered.Mahlo (level hold line trivialMap flag flagType key keyType along)
variable [Book] [WithComputation] {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable [Deep i] [Charged i]
variable {O W D S R A B x y u v a b f g z t k : Obj X} {Q : Family X}

section
/-! Argument and recursive fields with their dependent continuations. -/
def add (i : Nat) (O A S : Obj X) : Obj X :=
  fun q => (wire i (O q)).arg (A q) (S q)
def ask (i : Nat) (O A S : Obj X) : Obj X :=
  fun q => (wire i (O q)).recField (A q) (fn (A q) (unit 0) fun _ => star 0) (S q)
def applied (i : Nat) (O W D A S t x : Obj X) : Obj X :=
  let T := call A (sig i O) S t
  call (payload i O W D T) O (read i O W D T) x

omit [Charged i] in
theorem argument (o : Form E O (i+1)) (h : Form E A i) (s : TermAt E S (line A (sig i O))) :
    Sig E i O (add i O A S) :=
  (core o).arg h s
omit [Charged i] in
theorem recursive (o : Form E O (i+1)) (h : Form E A i)
    (s : TermAt E S (line (line A O) (sig i O))) : Sig E i O (ask i O A S) :=
  (core o).recField h (trivialMap h) s

section
variable (p : Marked E i O W D)
include p

omit [Charged i] in
theorem resume (h : Form E A j) (s : TermAt E S (line A (sig i O))) (t₀ : TermAt E t A)
    (e : EqAt E t a A) (_k₀ : TermAt E x (payload i O W D (call A (sig i O) S t)))
    (q : EqAt E (applied i O W D A S t x) u O)
    (b₀ : EqAt E x b (payload i O W D (call A (sig i O) S t))) :
    EqAt E (applied i O W D A S a b) u O := by
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  let z := use (h.wk h.drop) ((typed o).wk h.drop) (s.pull h.drop) h.var
  let m := funSpace (shape d z) (o.wk h.drop)
  let c := sameFill h (shape d z) t₀ e.second e
  let l := sameBody h m (value d z) t₀ e.second e
  exact (arrowAlong c o.same l b₀).rev.thenEq q

omit [Charged i] in
theorem sendAt (h : Form E A i) (s : TermAt E S (line A (sig i O)))
    (t₀ : TermAt E t A) (q : Yields E i O W D (call A (sig i O) S t) u) :
    Yields E i O W D (add i O A S) u := by
  obtain ⟨_,x₀,e⟩ := q
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  let j := Script.sole E 0
  let k := use (h.wk h.drop) ((typed o).wk h.drop) (s.pull h.drop) h.var
  let r := shape d k
  let m := chooseType h r
  let c := letType h r t₀
  let v := x₀.conv c.rev
  let node := (pack h m t₀ v).conv (p.argEq h s j).rev
  let f₁ := (firstBeta h m t₀ v).rev
  let f₂ := ((secondBeta h m t₀ v).conv c).rev
  exact ⟨_,node,(p.evalArg j h s node).thenEq
    (resume p h s t₀ f₁ x₀ e f₂)⟩

omit [Charged i] [WithComputation] in
theorem answersEqual (h : Form E A i) (t₀ : TermAt E t (line A W)) (u₀ : EqAt E t a (line A W)) :
    EqAt E (Mahlo.Canopy.chain A W O D t) (Mahlo.Canopy.chain A W O D a) (line A O) := by
  have o : Form E O (i+1) := p.outputs
  let d := p.pull h.drop
  let j := Script.sole h.bind 0
  let e := arrowEq (h.wk h.drop) (d.fiber j) (u₀.pull h.drop) h.var h.var.same
  let w := use (h.wk h.drop) (d.fiber j) (t₀.pull h.drop) h.var
  exact lamEq h (o.wk h.drop) (arrowEq (d.fiber j) (o.wk h.drop) (d.inspect j).same w e)

omit [Charged i] in
theorem postAt (h : Form E A i) (s : TermAt E S (line (line A O) (sig i O)))
    (t₀ : TermAt E t (line A W)) (q : Yields E i O W D (call (line A O) (sig i O) S (Mahlo.Canopy.chain A W O D t)) u) :
    Yields E i O W D (ask i O A S) u := by
  obtain ⟨_,x₀,e⟩ := q
  have o : Form E O (i+1) := p.outputs
  let j := Script.sole E 0
  let m := trivialMap h
  let l := p.fields h m
  let d := p.pull l.drop
  let w := d.values (h.wk l.drop) (m.pull l.drop) l.var
  let r := shape d (use ((p.results h m).wk l.drop) ((typed o).wk l.drop) (s.pull l.drop) w)
  let k := chooseType l r
  let c := letType l r t₀
  let v := x₀.conv c.rev
  let node := (pack l k t₀ v).conv (p.recEq h m s j).rev
  let f₁ := answersEqual p h t₀ (firstBeta l k t₀ v).rev
  let f₂ := ((secondBeta l k t₀ v).conv c).rev
  exact ⟨_,node,(p.evalRec j h m s node).thenEq
    (resume p (p.results h m) s (p.values h m t₀) f₁ x₀ e f₂)⟩

end

end

section
/-! Request a single decoded value or an entire small family before continuing. -/
omit [Deep i] [Charged i] [WithComputation] in
theorem famTy (o : Form E O (i+1)) (h : Form E A i) : Form E (line A O) (i+1) :=
  (funSpace h o).level (Nat.max_eq_right (Nat.le_succ _))

omit [Charged i] in
theorem addLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig h.bind i (O ∘ Prod.fst) Q) : Sig E i O (add i O A (funOf A (sig i O) Q)) :=
  argument o h (funLam h (typed o) s)
omit [Charged i] in
theorem askLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig (famTy o h).bind i (O ∘ Prod.fst) Q) : Sig E i O (ask i O A (funOf (line A O) (sig i O) Q)) :=
  recursive o h (funLam (famTy o h) (typed o) s)

section
variable (p : Marked E i O W D)
include p

omit [Charged i] in
theorem sendLam (h : Form E A i) (s : Sig h.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t A)
    (q : Yields E i O W D (fill Q t) u) : Yields E i O W D (add i O A (funOf A (sig i O) Q)) u := by
  have o : Form E O (i+1) := p.outputs
  let v := typed o
  let k := funLam h v s
  exact sendAt p h k t₀ (recast p (use h v k t₀) (s.pull (t₀.insert h))
    (beta h (v.wk h.drop) s t₀) q)

omit [Charged i] [WithComputation] in
theorem readAll (h : Form E A i) (t₀ : TermAt E t (line A W)) :
    TermAt E (Mahlo.Canopy.chain A W O D t) (line A O) :=
  p.values h (trivialMap h) t₀

omit [Charged i] in
theorem postLam (o : Form E O (i+1)) (h : Form E A i)
    (s : Sig (famTy o h).bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t (line A W))
    (q : Yields E i O W D (fill Q (Mahlo.Canopy.chain A W O D t)) u) :
    Yields E i O W D (ask i O A (funOf (line A O) (sig i O) Q)) u := by
  let h₀ := famTy o h
  let v := typed o
  let k := funLam h₀ v s
  let z := readAll p h t₀
  exact postAt p h k t₀ (recast p (use h₀ v k z) (s.pull (z.insert h₀))
    (beta h₀ (v.wk h₀.drop) s z) q)

end

def only (i : Nat) (O : Obj X) (Q : Family X) : Family X :=
  fun q => Q (q.1,val (unit i) (O q.1) q.2 (star i))

def askOne (i : Nat) (O : Obj X) (Q : Family X) : Obj X :=
  ask i O (hold (unit i)) (funOf (line (hold (unit i)) O) (sig i O) (only i O Q))

omit [Charged i] [WithComputation] in
theorem atOne (o : Form E O (i+1)) (q : Sig o.bind i (O ∘ Prod.fst) Q) :
    Sig (famTy o (one E i)).bind i (O ∘ Prod.fst) (only i O Q) := by
  let z := famTy o (one E i)
  let y := use (one z.bind i) (o.wk z.drop) z.var (Script.sole _ i)
  exact q.pull (along z.drop o y)

omit [Charged i] in
theorem request (o : Form E O (i+1)) (q : Sig o.bind i (O ∘ Prod.fst) Q) :
    Sig E i O (askOne i O Q) :=
  askLam o (one E i) (atOne o q)

omit [Charged i] in
theorem respond (p : Marked E i O W D) (o : Form E O (i+1))
    (s : Sig o.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t W)
    (q : Yields E i O W D (fill Q (call W O D t)) u) :
    Yields E i O W D (askOne i O Q) u := by
  let h := one E i
  let m := p.fiber (Script.sole E 0)
  let n := p.inspect (Script.sole E 0)
  let l : TermAt E (funOf (hold (unit i)) W (t ∘ Prod.fst)) (line (hold (unit i)) W) := funLam h m (t₀.pull h.drop)
  let v := Script.sole E i
  let w := readAll p h l
  let z := use h o w v
  let e₁ := beta h (m.wk h.drop) (t₀.pull h.drop) v
  let e₂ := arrowEq m o n.same (use h m l v) e₁
  let d := use (m.wk h.drop) (o.wk h.drop) (n.pull h.drop)
    (use (h.wk h.drop) (m.wk h.drop) (l.pull h.drop) h.var)
  let e₃ := (beta h (o.wk h.drop) d v).thenEq e₂
  let b := point p t₀
  let e := sameBody o ((typed o).wk o.drop) s z b e₃
  let f := recast p (s.pull (z.insert o)) (s.pull (b.insert o)) e q
  exact postLam (Q := only i O Q) p o h (atOne o s) l f

end

section
/-! Combine two commands sharing a decoder. The choice is an object-language bit. -/
def select (i : Nat) (O S R : Obj X) : Obj X := fun q => fn (flag i q) (wire i (O q)).sig fun k =>
  choose (i+1) (fn bool (U (i+1)) fun _ => (wire i (O q)).sig) (S q) (R q) ((Write.lift 0 i Write.bool).fst k)
def join (i : Nat) (O S R : Obj X) : Obj X := add i O (flag i) (select i O S R)
section
variable (o : Form E O (i+1)) (s : Sig E i O S) (r : Sig E i O R)
include o s r

def choice (i : Nat) (O S R k : Obj X) : Obj X :=
  fun q => choose (i+1) (fn bool (U (i+1)) fun _ => (wire i (O q)).sig) (S q) (R q)
    ((Write.lift 0 i Write.bool).fst (k q))

omit [Charged i] in
theorem pick (t : TermAt E k (flag i)) : Sig E i O (choice i O S R k) := by
  let h := typed o
  let o := project (bit E) (one E i) t
  exact (byBit (constant (bit E) h) (s.conv (constBeta (bit E) (trueBit E) h).rev)
    (r.conv (constBeta (bit E) (falseBit E) h).rev) o).conv (constBeta (bit E) o h)

omit [Charged i] in
theorem selectType : TermAt E (select i O S R) (line (flag i) (sig i O)) := by
  let h := flagType E i
  exact funLam h (typed o) (pick (o.wk h.drop) (s.pull h.drop) (r.pull h.drop) h.var)

omit [Charged i] in
theorem combine : Sig E i O (join i O S R) :=
  argument o (flagType E i) (selectType o s r)

omit [Charged i] in
theorem chosen (b₀ : Bool) :
    EqAt E (call (flag i) (sig i O) (select i O S R) (key i b₀)) (if b₀ then S else R) (sig i O) := by
  let h := flagType E i
  let p := bit E
  let d := typed o
  let l := beta h (d.wk h.drop) (pick (o.wk h.drop) (s.pull h.drop) (r.pull h.drop) h.var) (keyType E i b₀)
  apply l.thenEq
  have e : TermAt E (hold (if b₀ then yes else no)) (hold Write.bool) := by
    cases b₀
    · exact falseBit E
    · exact trueBit E
  let split := constant p d
  let y₁ := s.conv (constBeta p (trueBit E) d).rev
  let y₂ := r.conv (constBeta p (falseBit E) d).rev
  let y := bitFn split y₁ y₂
  let proj := firstBeta p (constant p (one E i)) e
    ((Script.sole E i).conv (constBeta p e (one E i)).rev)
  let v := (applyEq p (mapType (bit _) (split.pull p.drop) p.var) y.same e proj.rev).rev
  let w := v.conv (constBeta p e d)
  apply w.thenEq
  exact (bitBeta split y₁ y₂ b₀).conv (constBeta p e d)

omit [Charged i] in
theorem inject (p : Marked E i O W D) (b₀ : Bool)
    (q : Yields E i O W D (if b₀ then S else R) u) :
    Yields E i O W D (join i O S R) u := by
  let k := keyType E i b₀
  let v := selectType o s r
  have y : Sig E i O (if b₀ then S else R) := by cases b₀ <;> assumption
  exact sendAt p (flagType E i) v k (recast p (use (flagType E i) (typed o) v k) y
    (chosen o s r b₀) q)
end

end

section
/-! All branches use one carrier and one decoding map, preserved along substitutions. -/
structure Active (E : Base X) (i : Nat) (O W D S : Obj X) : Prop where
  carrier : Marked E i O W D
  deliver : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y}, Arrow L E m →
    Yields L i (O ∘ m) (W ∘ m) (D ∘ m) (S ∘ m) y → Has L (O ∘ m) (W ∘ m) (D ∘ m) y

theorem root (o : Form E O (i+1)) (s : Sig E i O S) :
    Active E i O (box i O S) (output i O S) S :=
  ⟨marked o s,fun m q => grant (o.wk m) (s.pull m) q⟩

omit [Deep i] [Charged i] [WithComputation] in
theorem Active.pull {m : Y → X} (c : Active E i O W D S) (a : Arrow L E m) :
    Active L i (O ∘ m) (W ∘ m) (D ∘ m) (S ∘ m) :=
  ⟨c.carrier.pull a,fun d => c.deliver (a.comp d)⟩

omit [Deep i] [Charged i] [WithComputation] in
theorem Active.result (c : Active E i O W D S) : Form E O (i+1) := c.carrier.outputs
omit [Deep i] [Charged i] [WithComputation] in
theorem Active.small (c : Active E i O W D S) : Form E W i := c.carrier.carrier
omit [Deep i] [Charged i] [WithComputation] in
theorem Active.decode (c : Active E i O W D S) : TermAt E D (line W O) := c.carrier.readout

omit [Charged i] in
theorem split (c : Active E i O W D (join i O S R)) (s : Sig E i O S) (r : Sig E i O R) :
    Active E i O W D S ∧ Active E i O W D R := by
  constructor
  · exact ⟨c.carrier,fun m q => c.deliver m (inject (c.result.wk m) (s.pull m) (r.pull m)
      (c.carrier.pull m) true q)⟩
  · exact ⟨c.carrier,fun m q => c.deliver m (inject (c.result.wk m) (s.pull m) (r.pull m)
      (c.carrier.pull m) false q)⟩

omit [Charged i] in
theorem input (c : Active E i O W D (add i O A (funOf A (sig i O) Q))) (h : Form E A i)
    (s : Sig h.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t A) :
    Active E i O W D (fill Q t) := by
  refine ⟨c.carrier,?_⟩
  intro Y L m y a q
  exact c.deliver a (sendLam (c.carrier.pull a) (h.wk a)
    (s.pull (a.pair h)) (t₀.pull a) q)

omit [Charged i] in
theorem batch (c : Active E i O W D (ask i O A (funOf (line A O) (sig i O) Q))) (h : Form E A i)
    (s : Sig (famTy c.result h).bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t (line A W)) :
    Active E i O W D (fill Q (Mahlo.Canopy.chain A W O D t)) := by
  refine ⟨c.carrier,?_⟩
  intro Y L m y a q
  exact c.deliver a (postLam (c.carrier.pull a) (c.result.wk a) (h.wk a)
    (s.pull (a.pair (famTy c.result h))) (t₀.pull a) q)

omit [Charged i] in
theorem single (c : Active E i O W D (askOne i O Q))
    (s : Sig c.result.bind i (O ∘ Prod.fst) Q) (t₀ : TermAt E t W) :
    Active E i O W D (fill Q (call W O D t)) := by
  refine ⟨c.carrier,?_⟩
  intro Y L m y a q
  exact c.deliver a (respond (c.carrier.pull a) (c.result.wk a)
    (s.pull (a.pair c.result)) (t₀.pull a) q)

omit [Charged i] in
theorem finish (c : Active E i O W D (endSig i O u)) (v : TermAt E u O) :
    Has E O W D u :=
  c.deliver (GeneralIIR.Tight.Section.Arrow.refl E) (leaf c.carrier v)

end

section
/-! Abstract a witness in the extended context and compare the resulting family by object-level beta and eta. -/
omit [Charged i] in
theorem Active.rewrite (c : Active E i O W D S) (s : Sig E i O S) (r : Sig E i O R)
    (e : EqAt E S R (sig i O)) : Active E i O W D R :=
  ⟨c.carrier,fun h q => c.deliver h
    (recast (c.carrier.pull h) (s.pull h) (r.pull h) (e.pull h) q)⟩

omit [Charged i] in
theorem replaceAt (c : Active E i O W D (fill Q u)) (h : Form E A j)
    (s : Sig h.bind i (O ∘ Prod.fst) Q) (a₀ : TermAt E u A) (b₀ : TermAt E v A)
    (e : EqAt E u v A) : Active E i O W D (fill Q v) :=
  c.rewrite (s.pull (a₀.insert h)) (s.pull (b₀.insert h))
    (sameBody h ((typed c.result).wk h.drop) s a₀ b₀ e)

omit [Charged i] in
theorem named (c : Active E i O W D (askOne i O Q))
    (s : Sig c.result.bind i (O ∘ Prod.fst) Q) (v : Has E O W D u) :
    Active E i O W D (fill Q u) := by
  obtain ⟨_,t₀,e⟩ := v
  let a₀ := point c.carrier t₀
  exact replaceAt (single c s t₀) c.result s a₀ (e.right c.result a₀) e

def Each (h : Form E A i) (O W D f : Obj X) : Prop :=
  Has h.bind (O ∘ Prod.fst) (W ∘ Prod.fst) (D ∘ Prod.fst) (call (A ∘ Prod.fst) (O ∘ Prod.fst) (f ∘ Prod.fst) Prod.snd)

omit [Deep i] [Charged i] [WithComputation] in
theorem gather (p : Marked E i O W D) (h : Form E A i)
    (v : TermAt E f (line A O)) (k : Each h O W D f) :
    ∃ t, TermAt E t (line A W) ∧ EqAt E (Mahlo.Canopy.chain A W O D t) f (line A O) := by
  obtain ⟨g,l,e⟩ := k
  have o : Form E O (i+1) := p.outputs
  have w : Form E W i := p.carrier
  have b : TermAt E D (line W O) := p.readout
  let a := funLam h w l
  let t := use (h.wk h.drop) (w.wk h.drop) (a.pull h.drop) h.var
  let q := beta (X := X × Term) (D := fun z => g (z.1.1,z.2)) (h.wk h.drop) ((w.wk h.drop).wk (h.wk h.drop).drop)
    (l.pull (h.drop.pair h)) h.var
  let j := (arrowEq (w.wk h.drop) (o.wk h.drop) (b.pull h.drop).same t q).thenEq e
  exact ⟨_,a,(lamEq h (o.wk h.drop) j).thenEq (arrowEta h o v)⟩

omit [Charged i] in
theorem together (c : Active E i O W D (ask i O A (funOf (line A O) (sig i O) Q))) (h : Form E A i)
    (s : Sig (famTy c.result h).bind i (O ∘ Prod.fst) Q)
    (v : TermAt E f (line A O)) (k : Each h O W D f) :
    Active E i O W D (fill Q f) := by
  obtain ⟨_,a,e⟩ := gather c.carrier h v k
  exact replaceAt (batch c h s a) (famTy c.result h) s (readAll c.carrier h a) v e

end

section
/-! Compile legal external commands to the annotated IIR syntax. A later input can depend on an earlier decoded family. -/
inductive Rule : Type → Type 1 where
  | done {X : Type} (u : Obj X) : Rule X
  | both {X : Type} (r s : Rule X) : Rule X
  | take {X : Type} (A : Obj X) (r : Rule (X × Term)) : Rule X
  | prev {X : Type} (r : Rule (X × Term)) : Rule X
  | many {X : Type} (A : Obj X) (r : Rule (X × Term)) : Rule X

def Rule.compile (i : Nat) {X : Type} (O : Obj X) : Rule X → Obj X
  | .done u => endSig i O u
  | .both r s => join i O (r.compile i O) (s.compile i O)
  | .take A r => add i O A (funOf A (sig i O) (r.compile i (O ∘ Prod.fst)))
  | .prev r => askOne i O (r.compile i (O ∘ Prod.fst))
  | .many A r => ask i O A (funOf (line A O) (sig i O) (r.compile i (O ∘ Prod.fst)))

inductive Legal (i : Nat) : {X : Type} → Base X → Obj X → Rule X → Prop where
  | done {X : Type} {E : Base X} {O u : Obj X} (v : TermAt E u O) : Legal i E O (.done u)
  | both {X : Type} {E : Base X} {O : Obj X} {r s : Rule X} (a : Legal i E O r) (b : Legal i E O s) :
      Legal i E O (.both r s)
  | take {X : Type} {E : Base X} {O A : Obj X} {r : Rule (X × Term)}
      (h : Form E A i) (a : Legal i h.bind (O ∘ Prod.fst) r) : Legal i E O (.take A r)
  | prev {X : Type} {E : Base X} {O : Obj X} {r : Rule (X × Term)}
      (o : Form E O (i+1)) (a : Legal i o.bind (O ∘ Prod.fst) r) : Legal i E O (.prev r)
  | many {X : Type} {E : Base X} {O A : Obj X} {r : Rule (X × Term)}
      (o : Form E O (i+1)) (h : Form E A i)
      (a : Legal i (famTy o h).bind (O ∘ Prod.fst) r) : Legal i E O (.many A r)

omit [Charged i] in
theorem Legal.compile {r : Rule X} (a : Legal i E O r) (o : Form E O (i+1)) :
    Sig E i O (r.compile i O) := by
  induction a with
  | done v => exact stop o v
  | both _ _ c d => exact combine o (c o) (d o)
  | take h _ c => exact addLam o h (c (o.wk h.drop))
  | prev _ _ c => exact request o (c (o.wk o.drop))
  | many _ h _ c => exact askLam o h (c (o.wk (famTy o h).drop))

/-- Calls in the target context pass either a code, or a displayed output with its witness.
For a whole family the second option requires one open witness in the extended context. -/
inductive Call (i : Nat) (L : Base Y) (O W D : Obj Y) : {X : Type} → (Y → X) → Rule X → Obj Y → Prop where
  | done {X : Type} {m : Y → X} {u : Obj X} : Call i L O W D m (.done u) (u ∘ m)
  | left {X : Type} {m : Y → X} {r s : Rule X} {v : Obj Y}
      (a : Call i L O W D m r v) : Call i L O W D m (.both r s) v
  | right {X : Type} {m : Y → X} {r s : Rule X} {v : Obj Y}
      (a : Call i L O W D m s v) : Call i L O W D m (.both r s) v
  | take {X : Type} {m : Y → X} {A : Obj X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : TermAt L t (A ∘ m)) (a : Call i L O W D (fun z => (m z,t z)) r v) :
      Call i L O W D m (.take A r) v
  | prev {X : Type} {m : Y → X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : TermAt L t W) (a : Call i L O W D (fun z => (m z,call W O D t z)) r v) :
      Call i L O W D m (.prev r) v
  | many {X : Type} {m : Y → X} {A : Obj X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : TermAt L t (line (A ∘ m) W)) (a : Call i L O W D (fun z => (m z,Mahlo.Canopy.chain (A ∘ m) W O D t z)) r v) :
      Call i L O W D m (.many A r) v

  | named {X : Type} {m : Y → X} {r : Rule (X × Term)} {v t : Obj Y}
      (k : Has L O W D t) (a : Call i L O W D (fun z => (m z,t z)) r v) :
      Call i L O W D m (.prev r) v
  | together {X : Type} {m : Y → X} {A : Obj X} {r : Rule (X × Term)} {v t : Obj Y}
      (h : Form L (A ∘ m) i) (b : TermAt L t (line (A ∘ m) O)) (k : Each h O W D t)
      (a : Call i L O W D (fun z => (m z,t z)) r v) :
      Call i L O W D m (.many A r) v

end

section
/-! Simultaneous closure under all calls on one small carrier and one decoding map. -/
variable {r : Rule X} {m : Y → X} {w d y : Obj Y}

omit [Charged i] in
theorem execute (a : Legal i E O r) (o : Form E O (i+1)) (h : Arrow L E m)
    (c : Active L i (O ∘ m) w d (r.compile i O ∘ m)) (q : Call i L (O ∘ m) w d m r y) :
    Has L (O ∘ m) w d y := by
  induction a generalizing y with
  | done v =>
    cases q
    exact finish c (v.pull h)
  | both u v s t =>
    let k := split c ((u.compile o).pull h) ((v.compile o).pull h)
    cases q with
    | left p => exact s o h k.1 p
    | right p => exact t o h k.2 p
  | @take X E O A r k b f =>
    cases q with
    | take v p =>
      let z := o.wk k.drop
      let l := input (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c (k.wk h) ((b.compile z).pull (h.pair k)) v
      exact f z (along h k v) l p
  | @prev X E O r _ b f =>
    cases q with
    | prev v p =>
      let z := o.wk o.drop
      let l := single (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c ((b.compile z).pull (h.pair o)) v
      exact f z (along h o (point c.carrier v)) l p
    | named v p =>
      let z := o.wk o.drop
      let l := named (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c
        ((b.compile z).pull (h.pair o)) v
      obtain ⟨_,t₀,e⟩ := v
      exact f z (along h o (e.right c.result (point c.carrier t₀))) l p
  | @many X E O A r _ k b f =>
    cases q with
    | many v p =>
      let t := famTy o k
      let z := o.wk t.drop
      let l := batch (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2)) c (k.wk h) ((b.compile z).pull (h.pair t)) v
      exact f z (along h t (readAll c.carrier (k.wk h) v)) l p
    | together _ v d₀ p =>
      let t := famTy o k
      let z := o.wk t.drop
      let l := together (O := O ∘ m) (Q := fun p => r.compile i (O ∘ Prod.fst) (m p.1,p.2))
        c (k.wk h) ((b.compile z).pull (h.pair t)) v d₀
      exact f z (along h t v) l p

structure Closed (E : Base X) (i : Nat) (O W D : Obj X) (r : Rule X) : Prop where
  small : Form E W i
  display : TermAt E D (line W O)
  closed : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Call i L (O ∘ m) (W ∘ m) (D ∘ m) m r u → Has L (O ∘ m) (W ∘ m) (D ∘ m) u

theorem generate (o : Form E O (i+1)) (a : Legal i E O r) :
    Closed E i O (box i O (r.compile i O)) (output i O (r.compile i O)) r := by
  let b := root o (a.compile o)
  exact ⟨b.small,b.decode,fun h => execute a o h (b.pull h)⟩

theorem simultaneous (o : Form E O (i+1)) (a : Legal i E O r) :
    ∃ W D, Closed E i O W D r :=
  ⟨_,_,generate o a⟩

end

end Annotated.Layered.Hull

namespace Annotated.Layered.Mahlo
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
variable {a : Field X} {R : Rate X} {W I : Obj X}
  {d : Field (X × Word)} {l : Obj (X × Word)}

theorem land [Charged i] [Deep i] (s : Ground E i a) (h : Form E I i) (q : Team E i a A I R) :
    ∃ W d l, Office E i a W d l ∧ Prescribes E i a A I R W d l := by
  obtain ⟨T,b,o,p⟩ := display s.toInOrder
  obtain ⟨w,w₀,o₀⟩ := p.embed (.refl _) s (.unit s.toInOrder)
  obtain ⟨t,u,v,y,z,e⟩ := serve p h q
  obtain ⟨W,D,c⟩ := Hull.simultaneous p.form
    (.both (.done w₀) (.prev p.form (.take (h.wk p.form.drop) (.done z))))
  let a₀ := along c.small.drop p.form
    (use (c.small.wk c.small.drop) (p.form.wk c.small.drop)
      (c.display.pull c.small.drop) c.small.var)
  let ν : X × Word → X × Word := fun x => (x.1,val (W x.1) (T x.1) (D x.1) x.2)
  refine ⟨W,b.to ν,o ∘ ν,⟨s,c.small,?_,p.read.pull a₀,p.over.pull a₀⟩,?_⟩
  · obtain ⟨ξ,k,t₀⟩ := c.closed (.refl _) (.left .done)
    exact ⟨ξ,k,o₀ (.refl _) (use c.small p.form c.display k) t₀.rev⟩
  · intro Y L m x j r x₀ j₀
    obtain ⟨s₁,s₂,s₃⟩ := c.closed r (.right (.prev x₀ (.take j₀ .done)))
    have typed := fun {k} (g : TermAt L k (W ∘ m)) =>
      use (c.small.wk r) (p.form.wk r) (c.display.pull r) g
    exact ⟨s₁,_,_,_,s₂,e r (typed x₀) j₀ (typed s₂) s₃.rev⟩

end AddressClosure
end Place
end Annotated.Layered.Mahlo

namespace Annotated.Layered.Mahlo
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a : Field X} {R : Rate X} {W I : Obj X}
  {d : Field (X × Word)} {l : Obj (X × Word)} {y : Twin X} {q : Obj X}

theorem gather [Charged i] [Deep i] (s : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (t : Team E i a A I R) :
    ∃ W d l y q, Running E i a A I R W d l y q := by
  obtain ⟨W,d,l,c,u⟩ := land s h t
  let j := h.wk c.small.drop
  let r := c.small.drop.comp j.drop
  obtain ⟨y,f,g,v,y₀,p⟩ := u r (c.small.var.pull j.drop) j.var
  let m₁ := merged (k.wk c.small.drop) j p.menu
  let m₂ := merged k c.small m₁
  refine ⟨W,d,l,y,_,⟨c,h,k,m₂,y₀,?_⟩⟩
  intro Y L m x j₀ b x₀ j₁
  let b₁ := along b c.small x₀
  let b₂ := along b₁ j j₁
  let e₁ := partOf (k.wk c.small.drop) j p.menu b₁ j₁
  let e₂ := partOf k c.small m₁ b x₀
  exact ⟨y₀.pull b₂,_,_,_,p.pull b₂,e₁.chain e₂⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

namespace Annotated.Layered.Mahlo
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

variable {R : Rate X} {y : Twin X} {q J : Obj X} {c : Cases X}

theorem schedule [Charged i] [Deep i] (p : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (t : Team E i a A I R) :
    ∃ W d l y q r s c J w, Schedule E i a A I R W d l y q r s c J w := by
  obtain ⟨W,d,l,y,q,r⟩ := gather p h k t
  exact ⟨_,_,_,_,_,arrange r⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

namespace Annotated.Layered.Mahlo
variable [Book] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open Office
variable {a : Field X} {W I o₀ r s : Obj X} {d : Field (X × Word)} {o : Obj (X × Word)}

open VTree Menu
variable {R : Rate X} {e : Field X} {q t : Obj X}

theorem batch [Charged i] [Deep i] (b : Ground E i a) (h : Form E I i) (k : Form E A (i+1))
    (u : Team E i a A I R) (v : Reusable E i a A I R) :
    ∃ e π σ q, Ground E i e ∧ Enlarges E i a e π σ ∧
      Ready E i A q ∧ Wages E i e I R π q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := schedule b h k u
  exact ⟨_,_,_,_,p.complete,p.start,p.work.whole,p.wages v⟩

end AddressClosure
end Place

end Annotated.Layered.Mahlo

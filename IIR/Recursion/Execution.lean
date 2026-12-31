module

public import IIR.Recursion.Compiling

@[expose] public section

set_option autoImplicit false

/-! The three pairing equations compute each compiled external tag as its standard
numeral. The input vector is unrestricted. -/
namespace SetLogic.Action
open PR Test

variable {D : Type} {M : Model D} {w G : D} {f : Frame M w}
    {a : Ops (Digits M w)} {n : Nat}

theorem digit_usual (n : Nat) : digit usual n = n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [digit, ih]; rfl

theorem join_code (h : Given f a G) (j : Law a) {x y : Digits M w} {i k : Nat}
    (p : x = f.numeral i) (q : y = f.numeral k) :
    a.join x y = f.numeral (usual.join i k) := by
  rw [p, q]
  exact f.join_numeral a h.zero h.succ j i k

theorem tag_code (h : Given f a G) (j : Law a) (d : Nat) {x y : Digits M w} {i k : Nat}
    (p : x = f.numeral i) (q : y = f.numeral k) :
    tag a d x y = f.numeral (tag usual d i k) := by
  unfold tag cell
  rw [digit_usual]
  exact join_code h j (digit_numeral h _) (join_code h j p q)

theorem basic_code (h : Given f a G) (j : Law a) (d : Nat) :
    basic a d = f.numeral (basic usual d) :=
  tag_code h j d (i := 0) (k := 0) h.zero h.zero

theorem position_code (h : Given f a G) (j : Law a) (i : Fin n) :
    position a i = f.numeral (position usual i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact basic_code h j 3
    | succ k => exact tag_code h j 6 (ih k) (basic_code h j 4)

theorem vector_code (h : Given f a G) (j : Law a) {p : Fin n → Digits M w} {q : Fin n → Nat}
    (e : ∀ i, p i = f.numeral (q i)) : vectorOp a p = f.numeral (vectorOp usual q) := by
  induction n with
  | zero => exact basic_code h j 0
  | succ n ih =>
    rw [vectorOp, vectorOp]
    exact tag_code h j 5 (e 0) (ih fun i => e i.succ)

theorem emit_numeral (h : Given f a G) (j : Law a) (q : PR n) :
    emit a q = f.numeral (compile q) := by
  unfold compile
  induction q with
  | null => exact basic_code h j 0
  | next => exact tag_code h j 6 (basic_code h j 2) (basic_code h j 3)
  | var i => exact position_code h j i
  | comp p gs hp hs =>
    rw [emit, emit]
    exact tag_code h j 6 hp (vector_code h j hs)
  | prec z s hz hs => exact tag_code h j 7 hz hs

end SetLogic.Action

/-! Each external constraint on the table quantifies only over internal vectors of
fixed length. Reading values through bounded graphs avoids an unbounded quantifier
over pattern codes when combining constraints. -/
namespace SetLogic.Action
open PR Test
variable {D : Type} {M : Model D} {w G : D} {f : Frame M w} {n m : Nat}
    {a : Ops (Digits M w)}

abbrev Vec (M : Model D) (w : D) (n : Nat) := Fin n → Digits M w
abbrev Small (M : Model D) (w : D) (P : Digits M w → Prop) :=
  Express M .bounded (Scope.one Subtype.val) P

theorem numConst (f : Frame M w) (x : Digits M w) :
    Frame.Numeric M w (fun _ : Vec M w n => x) := by
  intro X s v b _ t
  exact (Express.eq f.ext (s.const x.val) t).transport fun _ => Subtype.ext_iff.symm

theorem numIndex (f : Frame M w) (i : Fin n) :
    Frame.Numeric M w (fun v : Vec M w n => v i) :=
  (f.calculate (.var i)).spec

theorem numTail {r : Vec M w n → Digits M w} (h : Frame.Numeric M w r) :
    Frame.Numeric M w (fun v : Vec M w (n+1) => r (fun i => v i.succ)) := by
  intro X s v b p q
  exact h (fun x i => v x i.succ) b (fun i => p i.succ) q

theorem numJoin (d : Given f a G) {r t : Vec M w n → Digits M w}
    (u : Frame.Numeric M w r) (v : Frame.Numeric M w t) :
    Frame.Numeric M w (fun x => a.join (r x) (t x)) := by
  have h : Frame.Numeric M w (fun x : Vec M w 2 => a.join (x 0) (x 1)) := by
    apply f.numeric_iff.mpr
    refine ⟨G, fun x y => ?_⟩
    rw [← args_eta x]
    exact d.represents _ _ _
  apply Frame.numeric_comp (r := fun x : Vec M w 2 => a.join (x 0) (x 1)) (g := args r t) h
  intro i
  cases i using Fin.cases with
  | zero => exact u
  | succ j =>
    cases j using Fin.cases with
    | zero => exact v
    | succ k => exact Fin.elim0 k

theorem numValues (d : Given f a G) {g : Fin m → Vec M w n → Digits M w}
    (u : ∀ i, Frame.Numeric M w (g i)) :
    Frame.Numeric M w (fun v => pack a (fun i => g i v)) := by
  induction m with
  | zero => exact numConst f a.zero
  | succ m ih =>
    exact numJoin d (t := fun v => pack a (n := m) (fun i => g i.succ v)) (u 0) (ih (g := fun i => g i.succ) fun i => u i.succ)

theorem numPack (d : Given f a G) : Frame.Numeric M w (pack a (n := n)) :=
  numValues d (g := fun i v => v i) (numIndex f)

def Constraint (a : Ops (Digits M w)) (k : Digits M w)
    (src out : Vec M w n → Digits M w) (b : Digits M w) :=
  ∀ v : Vec M w (n+1),
    cell a k (src (fun i => v i.succ)) (v 0) = b → out (fun i => v i.succ) = v 0

theorem numConstraint (d : Given f a G) (k : Digits M w) {src out : Vec M w n → Digits M w}
    (s : Frame.Numeric M w src) (r : Frame.Numeric M w out) :
    Small M w (Constraint a k src out) := by
  let c : Scope D (Digits M w) := Scope.one Subtype.val
  apply Express.everyVec
  apply Express.imp
  · have t : Frame.Numeric M w
        (fun v : Vec M w (n+1) => a.join (src (fun i => v i.succ)) (v 0)) :=
      numJoin d (r := fun v => src (fun i => v i.succ)) (t := fun v => v 0)
        (numTail s) (numIndex f 0)
    exact numJoin d (r := fun _ => k)
      (t := fun v : Vec M w (n+1) => a.join (src (fun i => v i.succ)) (v 0)) (numConst f k) t
      (s := c.vector w M (n+1)) Prod.snd Prod.fst c.coordinate
      (c.before _ _ _ (a := Subtype.val) (.inl rfl))
  · exact numTail r Prod.snd (fun x => x.2 0) c.coordinate (c.coordinate 0)

end SetLogic.Action

/-! Intersect the premise tables and add the constraint for this operation. A rule
producing this operation can read the same constraint on a preceding row. -/
namespace SetLogic.Action
open PR Test

variable {D : Type} {M : Model D} {w G : D} {f : Frame M w} {n : Nat}
    {a : Ops (Digits M w)} {P Q : Digits M w → Prop} {k : Digits M w}
    {src out : Vec M w n → Digits M w}

def Records (a : Ops (Digits M w)) (P : Digits M w → Prop) (k : Digits M w)
    (src out : Vec M w n → Digits M w) :=
  ∀ v y, P (cell a k (src v) y) → out v = y

def Safe (a : Ops (Digits M w)) (k : Digits M w) (src out : Vec M w n → Digits M w) :=
  ∃ P, Small M w P ∧ Closed a action P ∧ Records a P k src out

theorem intersect (p : Closed a action P) (q : Closed a action Q) :
    Closed a action (fun x => P x ∧ Q x) :=
  shut fun r =>
    ⟨discharge p (r.weaken fun _ t => t.1), discharge q (r.weaken fun _ t => t.2)⟩

theorem impose (d : Given f a G) (s : Frame.Numeric M w src) (r : Frame.Numeric M w out)
    (p : Small M w P) (c : Closed a action P)
    (step : ∀ v y, Fire a (fun x => P x ∧ Constraint a k src out x) (cell a k (src v) y) →
      out v = y) : Safe a k src out := by
  refine ⟨_, p.and (numConstraint d k s r), shut ?_, ?_⟩
  · intro b h
    refine ⟨discharge c (h.weaken fun _ t => t.1), ?_⟩
    intro v e
    subst b
    exact step _ _ h
  · intro v y h
    exact h.2 (cons y v) rfl

theorem standalone (d : Given f a G) (s : Frame.Numeric M w src) (r : Frame.Numeric M w out)
    (step : ∀ v y, Fire a (fun _ => True) (cell a k (src v) y) → out v = y) :
    Safe a k src out := by
  have u : Small M w (fun _ => True) := by
    let z : Scope D (Digits M w) := Scope.one Subtype.val
    exact (Express.eq f.ext (z.const w) (z.const w)).transport fun _ => by simp
  refine impose d s r u (shut fun _ => trivial) (fun v y h => ?_)
  exact step v y (h.weaken fun _ _ => trivial)

theorem safeNull (d : Given f a G) (j : Law a) :
    Safe a (basic a 0) (pack a (n := n)) (fun _ => f.zero) := by
  apply standalone d (numPack d) (numConst f _)
  intro v y h
  have e : y = a.zero := view d j h
  exact d.zero.symm.trans e.symm

theorem safeNext (d : Given f a G) (j : Law a) :
    Safe a (basic a 2) (fun v : Vec M w 1 => v 0) (fun v => f.succ (v 0)) := by
  apply standalone d (numIndex f 0) (f.calculate .next).spec
  intro v y h
  have e : y = a.succ (v 0) := view d j h
  rw [e, d.succ]
  rfl

theorem safeLeft (d : Given f a G) (j : Law a) :
    Safe a (basic a 3) (pack a (n := n+1)) (fun v => v 0) := by
  apply standalone d (numPack d) (numIndex f 0)
  intro v y h
  obtain ⟨z, e⟩ := view d j h
  exact (j.inject e).1

theorem safeRight (d : Given f a G) (j : Law a) :
    Safe a (basic a 4) (pack a (n := n+1)) (fun v => pack a (fun i => v i.succ)) := by
  apply standalone d (numPack d) (numTail (r := pack a (n := n)) (numPack d))
  intro v y h
  obtain ⟨z, e⟩ := view d j h
  exact (j.inject e).2

end SetLogic.Action

/-! Keep each constraint when one operation occurs at several input shapes. In
composition, pass only the verified inner values to the outer operation. -/
namespace SetLogic.Action
open PR Test

variable {D : Type} {M : Model D} {w G : D} {f : Frame M w} {n m : Nat}
    {a : Ops (Digits M w)} {p q : Digits M w}

theorem safeCompose (d : Given f a G) (j : Law a) (g : Vec M w n → Vec M w m)
    {src mid : Vec M w n → Digits M w} {input out : Vec M w m → Digits M w}
    (hp : Safe a p input out) (hq : Safe a q src mid)
    (matchInput : ∀ v, mid v = input (g v)) (s : Frame.Numeric M w src)
    (r : Frame.Numeric M w (fun v => out (g v))) :
    Safe a (tag a 6 p q) src (fun v => out (g v)) := by
  obtain ⟨P, bp, cp, ep⟩ := hp
  obtain ⟨Q, bq, cq, eq⟩ := hq
  refine impose d s r (bp.and bq) (intersect cp cq) ?_
  intro v y h
  obtain ⟨z, hz, hy⟩ := view d j h
  have he : z = input (g v) := (eq v z hz.1.2).symm.trans (matchInput v)
  rw [he] at hy
  exact ep _ _ hy.1.1

theorem safePair (d : Given f a G) (j : Law a)
    {src u v : Vec M w n → Digits M w} (hp : Safe a p src u) (hq : Safe a q src v)
    (s : Frame.Numeric M w src) (t : Frame.Numeric M w u) (r : Frame.Numeric M w v) :
    Safe a (tag a 5 p q) src (fun x => a.join (u x) (v x)) := by
  obtain ⟨P, bp, cp, ep⟩ := hp
  obtain ⟨Q, bq, cq, eq⟩ := hq
  refine impose d s (numJoin d (r := u) (t := v) t r) (bp.and bq) (intersect cp cq) ?_
  intro x y h
  obtain ⟨i, z, hy, hi, hz⟩ := view d j h
  rw [ep _ _ hi.1.1, eq _ _ hz.1.2, hy]

theorem safePosition (d : Given f a G) (j : Law a) (i : Fin n) :
    Safe a (position a i) (pack a) (fun v => v i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact safeLeft d j
    | succ i =>
      exact safeCompose d j (fun (v : Vec M w (n+1)) k => v k.succ)
        (ih i) (safeRight d j) (fun _ => rfl) (numPack d) (numIndex f i.succ)

theorem safeVector (d : Given f a G) (j : Law a)
    {keys : Fin m → Digits M w} {g : Fin m → Vec M w n → Digits M w}
    (u : ∀ i, Safe a (keys i) (pack a) (g i)) (r : ∀ i, Frame.Numeric M w (g i)) :
    Safe a (vectorOp a keys) (pack a) (fun v => pack a (fun i => g i v)) := by
  induction m with
  | zero =>
    rw [vectorOp]
    simpa only [pack, d.zero] using safeNull (n := n) d j
  | succ m ih =>
    have h := ih (keys := fun i => keys i.succ) (g := fun i => g i.succ)
      (fun i => u i.succ) (fun i => r i.succ)
    exact safePair d j (u 0) h (numPack d) (r 0)
      (numValues d (g := fun i => g i.succ) (fun i => r i.succ))

end SetLogic.Action

/-! The recursion step reads the same constraint in a premise. The number domain may
be nonstandard. The external induction runs only over the finite program before
compilation. -/
namespace SetLogic.Action
open PR Test

variable {D : Type} {M : Model D} {w G : D} {f : Frame M w} {n : Nat}
    {a : Ops (Digits M w)}

theorem safeRec (d : Given f a G) (j : Law a) {z : PR n} {s : PR (n+2)}
    (base : Safe a (emit a z) (pack a) (f.arithmetic.run z))
    (step : Safe a (emit a s) (pack a) (f.arithmetic.run s)) :
    Safe a (emit a (.prec z s)) (pack a) (f.arithmetic.run (.prec z s)) := by
  obtain ⟨P, bp, cp, ep⟩ := base
  obtain ⟨Q, bq, cq, eq⟩ := step
  refine impose d (numPack d) (f.calculate (.prec z s)).spec (bp.and bq) (intersect cp cq) ?_
  intro v y h
  change f.arithmetic.run (.prec z s) v = y
  let xs : Vec M w n := fun i => v i.succ
  have r : cons (v 0) xs = v := PR.Arith.uncons v
  rcases view d j h with ⟨t, e, e₀⟩ | ⟨i,t,u,e,e₁,e₂⟩
  · change a.join (v 0) (pack a xs) = a.join a.zero t at e
    obtain ⟨g, rfl⟩ := j.inject e
    have k : v 0 = f.arithmetic.zero := g.trans d.zero
    rw [← r, k, f.arithmetic.base]
    exact ep xs _ e₀.1.1
  · change a.join (v 0) (pack a xs) = a.join (a.succ i) t at e
    obtain ⟨g, rfl⟩ := j.inject e
    have k : v 0 = f.arithmetic.succ i := g.trans (congrFun d.succ i)
    have old : f.arithmetic.run (.prec z s) (cons i xs) = u :=
      e₁.2 (cons u (cons i xs)) rfl
    rw [← r, k, f.arithmetic.step, old]
    exact eq (cons i (cons u xs)) y e₂.1.2

theorem safeEmit (d : Given f a G) (j : Law a) (q : PR n) :
    Safe a (emit a q) (pack a) (f.arithmetic.run q) := by
  induction q with
  | null => exact safeNull d j
  | next =>
    exact safeCompose d j (fun v : Vec M w 1 => v) (safeNext d j) (safeLeft d j)
      (fun _ => rfl) (numPack d) (f.calculate .next).spec
  | var i => exact safePosition d j i
  | comp p gs hp hg =>
    have hs := safeVector d j hg (fun i => (f.calculate (gs i)).spec)
    exact safeCompose d j (fun v i => f.arithmetic.run (gs i) v) hp hs
      (fun _ => rfl) (numPack d) (f.calculate (.comp p gs)).spec
  | prec _ _ hz hs => exact safeRec d j hz hs

end SetLogic.Action

/-! For a fixed standard q use bounded separation to obtain a set in any KP model. It
suffices that every zero-output edge for q in this closed table belongs to the
original relation. -/
namespace SetLogic.Action
open PR Test

variable {D : Type} {M : Model D} {w G : D} {f : Frame M w} {n : Nat}
    {a : Ops (Digits M w)}

theorem closed_witness (d : Given f a G) (j : Law a) (q : PR n) :
    ∃ B, Seven.Graph.sub M.mem B w ∧ Closed a action (fun x => M.mem x.val B) ∧
      ∀ v y, M.mem (cell a (f.numeral (compile q)) (pack a v) y).val B →
        f.arithmetic.run q v = y := by
  obtain ⟨P, p, c, r⟩ := safeEmit d j q
  obtain ⟨B, sub, hit⟩ := p.sep f.kp
  refine ⟨B, sub, shut ?_, ?_⟩
  · intro x h
    exact (hit x).mpr (discharge c (h.weaken fun i u => (hit i).mp u))
  · intro v y m
    rw [← emit_numeral d j] at m
    exact r v y ((hit _).mp m)

theorem serves_of_induction (d : Given f a G) (j : Law a) (q : PR 2)
    (h : SetInduction M w (f.arithmetic.rel q)) :
    Serves a (f.numeral (compile q)) := by
  obtain ⟨B, _, c, r⟩ := closed_witness d j q
  refine ⟨B, c, ?_⟩
  intro X s prog
  apply h X s
  intro x ih
  apply prog x
  intro y m
  exact ih y ((r (args y x) a.zero m).trans d.zero)

theorem wf_L (k : KPRules M) (e : Extensional M) (q : PR 2) (h : TrueIn M (PR.WF q))
    (ρ : Fin 1 → D)
    (num : ∀ w, ∀ f : Frame M w, ∀ m : M.mem (ρ 0) w,
      (⟨ρ 0,m⟩ : Digits M w) = f.numeral (compile q)) : Sat M ρ L := by
  apply make_L k e
  intro w f a G d j m
  rw [num w f m]
  exact serves_of_induction d j q (use_wf f.correct h)

end SetLogic.Action

/-! For standard programs and inputs construct finite derivations directly from the
numerical rules. -/
namespace SetLogic.Action
open Test
variable {n m : Nat}

theorem derive {z : Nat} (r : Fire usual (Produces action) z) : Produces action z :=
  discharge (fun c hc v d => .step c hc v d) r

theorem projection (v : Fin n → Nat) (i : Fin n) :
    Produces action (cell usual (position usual i) (pack usual v) (v i)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact derive (.left _ _)
    | succ i => exact derive (.apply (derive (.right _ _)) (ih (fun j => v j.succ) i))

theorem vector_intro (x : Nat) (g y : Fin m → Nat)
    (h : ∀ i, Produces action (cell usual (g i) x (y i))) :
    Produces action (cell usual (vectorOp usual g) x (pack usual y)) := by
  induction m with
  | zero => exact derive (.nil _)
  | succ m ih => exact derive (.pair (h 0)
      (ih (fun i => g i.succ) (fun i => y i.succ) (fun i => h i.succ)))

theorem evaluated (q : PR n) (v : Fin n → Nat) :
    Produces action (cell usual (compile q) (pack usual v) (PR.eval q v)) := by
  induction q with
  | null => exact derive (.nil _)
  | next => exact derive (.apply (derive (.left _ _)) (derive (.next _)))
  | var i => exact projection v i
  | comp p gs hp hgs =>
    exact derive (.apply
      (vector_intro (pack usual v) (fun i => compile (gs i)) (fun i => PR.eval (gs i) v)
        (fun i => hgs i v))
      (hp (fun i => PR.eval (gs i) v)))
  | @prec k z s hz hs =>
    have h (i : Nat) (x : Fin k → Nat) :
        Produces action (cell usual (compile (.prec z s)) (pack usual (cons i x))
          (PR.eval (.prec z s) (cons i x))) := by
      induction i with
      | zero => exact derive (.base (q := compile s) (hz x))
      | succ i ih =>
        exact derive (.step (p := compile z) (q := compile s) (i := i) (x := pack usual x)
          (y := PR.eval (.prec z s) (cons i x)) ih
          (hs (cons i (cons (PR.eval (.prec z s) (cons i x)) x))))
    rw [← PR.Arith.uncons v]
    exact h _ _

theorem forward (q : PR n) (v : Fin n → Nat) {y : Nat} (h : PR.eval q v = y) :
    Produces action (cell usual (compile q) (pack usual v) y) :=
  h ▸ evaluated q v

end SetLogic.Action

/-! Induct on actual finite derivations to prove uniqueness on standard numbers, even
for operation codes and inputs outside the compiler image. The last theorem combines
uniqueness with the forward derivation. -/
namespace SetLogic.Action
open Test
variable {b n p q x y : Nat}

theorem least {P : Nat → Prop} (c : Closed usual action P) (d : Produces action b) : P b := by
  induction d with
  | step r m v _ ih => exact c r m v ih

theorem final_rule (d : Produces action b) : Fire usual (Produces action) b := by
  refine (least (P := fun z => Produces action z ∧ Fire usual (Produces action) z)
    (shut ?_) d).2
  intro z h
  have r := h.weaken (Q := Produces action) (fun _ u => u.1)
  exact ⟨derive r, r⟩

theorem read_final (r : Produces action (cell usual (tag usual n p q) x y)) :
    Part usual (Produces action) n p q x y := by
  obtain ⟨i, u, v, z, t, e, k⟩ := (final_rule r).part
  obtain ⟨tags, rfl, rfl⟩ := cell_inj familiar e
  obtain ⟨d, rfl, rfl⟩ := cell_inj familiar tags
  rw [digit_usual, digit_usual] at d
  subst i
  exact k

def UniqueOutput (b : Nat) : Prop :=
  ∀ {p x y}, b = cell usual p x y →
    ∀ {z}, Produces action (cell usual p x z) → y = z

theorem unique_step (h : Fire usual UniqueOutput b) : UniqueOutput b := by
  intro p x y e z other
  cases h with
  | nil u =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    have r : z = usual.zero := read_final other
    exact r.symm
  | ident u =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    have r : z = u := read_final other
    exact r.symm
  | next u =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    have r : z = usual.succ u := read_final other
    exact r.symm
  | left u v =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    obtain ⟨t, h⟩ := read_final other
    exact (familiar.inject h).1
  | right u v =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    obtain ⟨t, h⟩ := read_final other
    exact (familiar.inject h).2
  | @pair t s u v w hv hw =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    obtain ⟨a, b, rfl, ha, hb⟩ := read_final other
    rw [hv rfl ha, hw rfl hb]
  | @apply t s u v w hv hw =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    obtain ⟨a, ha, hz⟩ := read_final other
    rw [← hv rfl ha] at hz
    exact hw rfl hz
  | @base t s u v hv =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    rcases read_final other with ⟨a, ha, hz⟩ | ⟨i,a,b,hb,_⟩
    · obtain rfl := (familiar.inject ha).2
      exact hv rfl hz
    · exact (Nat.succ_ne_zero i (familiar.inject hb).1.symm).elim
  | @step t s i u v w hv hw =>
    obtain ⟨rfl, rfl, rfl⟩ := cell_inj familiar e
    rcases read_final other with ⟨a, ha, hz⟩ | ⟨k,a,b,hb,h₁,h₂⟩
    · exact (Nat.succ_ne_zero i (familiar.inject ha).1).elim
    · obtain ⟨g,rfl⟩ := familiar.inject hb
      obtain rfl := Nat.succ.inj g
      rw [← hv rfl h₁] at h₂
      exact hw rfl h₂

theorem unique_output {z : Nat} (r : Produces action (cell usual p x y))
    (s : Produces action (cell usual p x z)) : y = z :=
  least (P := UniqueOutput) (shut unique_step) r rfl s

theorem backward (q : PR n) (v : Fin n → Nat) {y : Nat} :
    Produces action (cell usual (compile q) (pack usual v) y) → PR.eval q v = y :=
  unique_output (evaluated q v)

end SetLogic.Action

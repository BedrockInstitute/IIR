module

public import IIR.Tight.Images

@[expose] public section

set_option autoImplicit false

/-! A single template for all occurrences of a shape. Substitution
therefore changes just the four words supplied to the template. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

open GeneralIIR.Section

namespace Algebra

def folded (r : Rank) [Fits (r.data+1)] (I O A v : Word) : Word :=
  (sample r).shapeProgram.methods.fold.code (((((),I),O),A),v)

def run (q : Algebra E r) : Obj X :=
  fun x => folded r (q.p.I.code x) (q.p.O.code x) (q.D.x.code x) (q.out.code x)

theorem readFold (q : Algebra E r) : q.shapeProgram.methods.fold.code = q.run := by
  funext x
  have e := (sample r).unshift q.frame x
  rw [rebound] at e
  exact e

def runner (q : Algebra E r) : Value q.inputTarget.motive.replies :=
  ⟨q.run,fun h => by rw [← q.readFold]; exact q.shapeProgram.methods.fold.ok h⟩

def pack (q : Algebra E r) (S : Value q.sig) : Value q.p.universe :=
  (q.inputTarget.receive S (q.sig.cut q.inputTarget.motive.endpoint q.runner S)).retype _
    (fun _ => rfl)

def input (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :=
  q.p.I.fibre r.data (q.pack S) z

theorem packed (q : Algebra E r) (S : Value q.sig) : (q.extension S).code = (q.pack S).code := by
  exact congrArg (fun f => act q.sig.code q.inputTarget.motive.endpoint.code f S.code) q.readFold

theorem inputWords (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :
    (q.shape S z).code = (q.input S z).code :=
  congrArg (fun f => act q.p.I.code ((TypeAt.U E r.data).pull q.p.I.drop).code f z.code)
    (q.packed S)

theorem toInput (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :
    (q.shape S z).Path (q.input S z) := by
  intro d u
  change GeneralIIR.Tight.Section.EqAt _ (q.shape S z).code (q.input S z).code _
  rw [q.inputWords]
  exact ((q.input S z).ok u).same

end Algebra
end GeneralIIR.Tight.Builder.Indexed

/-! Expose the application of the recursive fold in either branch. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

omit [Fits 0] in
theorem marked {k} {a : TypeAt E k} {x y : Value a} (e : x.code = y.code) : x = y := by
  cases x
  cases y
  cases e
  rfl

namespace Algebra
variable {k : Nat}

/-- The hypothesis whose head is the common displayed template. -/
def recurse (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) :
    Value (q.inputTarget.motive.hypothesis A R) :=
  let a := A.pull A.drop
  let v := q.up A
  let t := a.call v.sig (R.pull A.drop) A.var
  A.lam (v.sig.cut v.inputTarget.motive.endpoint v.runner t)

theorem recurseAt (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) (x : X) :
    (q.shapeProgram.methods.descend A R).code x = (q.recurse A R).code x := by
  let a := A.pull A.drop
  let v := q.up A
  let t := a.call v.sig (R.pull A.drop) A.var
  let b := v.inputTarget.motive.endpoint
  let f := v.sig.cut b (q.shapeProgram.methods.fold.pull A.drop) t
  let g := v.sig.cut b v.runner t
  exact spellLambda (x := x) (y := x) (A := A) (B := A) (v := f) (w := g) rfl
    (fun _ => rfl) fun s =>
      congrArg (fun F => GeneralIIR.Section.act v.sig.code b.code F t.code (x,s))
        (show (q.shapeProgram.methods.fold.pull A.drop).code = v.runner.code from
          congrArg (fun G => G ∘ A.drop.fn) q.readFold)

theorem recurseEq (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) :
    q.shapeProgram.methods.descend A R = q.recurse A R := by
  have e := funext (q.recurseAt A R)
  exact marked e

theorem descendEquation (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig))
    (x : Value A) (z : Value q.p.I) :
    (q.p.I.fibre r.data ((q.inputTarget.assume A R (q.recurse A R) x).retype
      q.p.universe (fun _ => rfl)) z).Path (q.input (A.call q.sig R x) z) := by
  let g := q.inputTarget.assume A R (q.recurse A R) x
  let y := g.retype q.p.universe (fun _ => rfl)
  have hv : y.Path (q.pack (A.call q.sig R x)) := by
    let v := q.up A
    let t := (A.pull A.drop).call v.sig (R.pull A.drop) A.var
    intro d u Γ b w
    obtain ⟨a⟩ := A.beta (v.sig.cut v.inputTarget.motive.endpoint v.runner t) x u w
    obtain ⟨e⟩ := q.inputTarget.compute (A.call q.sig R x) u w
    exact ⟨a.convert e⟩
  intro d u Γ b w
  exact Value.Path.atArg (a := q.p.I) (b := (TypeAt.U E r.data).pull q.p.I.drop)
    (f := y) (g := q.pack (A.call q.sig R x)) hv z u w

end Algebra
end GeneralIIR.Tight.Builder.Indexed

section
/-! Reducing the recursive hypothesis under the binder of the sum.
The displayed dependent family has to agree at every open argument. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
theorem TypeAt.Path.grade {H : Requirement} {X : Type} {E : Stage H X} {i j}
    {a b : TypeAt E i} (p : i = j) (e : a.Path b) : (a.grade p).Path (b.grade p) := by
  cases p
  exact e
end GeneralIIR.Tight.Builder
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

namespace Algebra

def argTail (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) :=
  let u := q.up A
  let t := (A.pull A.drop).call u.sig (R.pull A.drop) A.var
  u.input t (z.pull A.drop)

def normalPair (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) : TypeAt E r.data :=
  (A.pairing (q.argTail A R z) q.pairs).grade (Nat.max_eq_right (Nat.le_max_left _ _))

def recTail (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) :=
  let C := q.field A idx
  let a := A.pull C.drop
  let b := idx.pull C.drop
  let u := q.up C
  let t := (u.p.outputs a b).call u.sig (R.pull C.drop) (u.values a b C.var)
  u.input t (z.pull C.drop)

def recPair (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) : TypeAt E r.data :=
  ((q.field A idx).pairing (q.recTail A idx R z) q.pairs).grade
    (Nat.max_self _)

theorem argTailEq (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) :
    (q.argFamily A R (q.recurse A R) z).Path (q.argTail A R z) := by
  intro d u Γ b w
  exact (q.up A).descendEquation (A.pull A.drop) (R.pull A.drop) A.var (z.pull A.drop) u w

theorem recTailEq (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) :
    (q.recFamily A idx R (q.recurse (q.p.outputs A idx) R) z).Path (q.recTail A idx R z) := by
  let C := q.field A idx
  let a := A.pull C.drop
  let b := idx.pull C.drop
  let u := q.up C
  intro d y Γ x w
  exact u.descendEquation (u.p.outputs a b) (R.pull C.drop) (u.values a b C.var)
    (z.pull C.drop) y w

theorem inputEnd (q : Algebra E r) (z : Value q.p.I) (o : Value (q.p.out z))
    (y : Value q.p.I) :
    (q.input (q.p.stop (CoreFields q.rules) z o) y).Path (q.lastTy z y) :=
  TypeAt.Path.trans (TypeAt.Path.swap (q.toInput _ _)) (q.shapeEnd z o y)

theorem inputArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig))
    (z : Value q.p.I) :
    (q.input (q.p.arg (CoreFields q.rules) A R) z).Path (q.normalPair A R z) := by
  have a := @shapeArgIn room _ H X E r _ q A R z
  erw [q.recurseEq A R] at a
  apply TypeAt.Path.trans (TypeAt.Path.swap (q.toInput _ _))
  apply TypeAt.Path.trans a
  exact TypeAt.Path.grade _ (A.pairingCongr q.pairs (q.argTailEq A R z))

theorem inputRec (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (R : Value ((q.p.outputs A idx).arrow q.sig)) (z : Value q.p.I) :
    (q.input (q.p.recField (CoreFields q.rules) A idx R) z).Path (q.recPair A idx R z) := by
  have a := @shapeRecIn room _ H X E r _ q A idx R z
  erw [q.recurseEq (q.p.outputs A idx) R] at a
  apply TypeAt.Path.trans (TypeAt.Path.swap (q.toInput _ _))
  apply TypeAt.Path.trans a
  exact TypeAt.Path.grade _ ((q.field A idx).pairingCongr q.pairs (q.recTailEq A idx R z))

end Algebra
end GeneralIIR.Tight.Builder.Indexed

end

/-! Normalized sums for ordinary E. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

namespace Algebra
variable {k : Nat}

def argTail (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :=
  let u := q.up A
  let t := (A.pull A.drop).call u.sig (R.pull A.drop) A.var
  u.input t

def normalPair (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) : TypeAt E r.data :=
  (A.pairing (q.argTail A R) q.pairs).grade (Nat.max_self _)

def recTail (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) :=
  let C := q.field A
  let a := A.pull C.drop
  let u := q.up C
  let t := (u.p.outputs a).call u.sig (R.pull C.drop) (u.values a C.var)
  u.input t

def recPair (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) : TypeAt E r.data :=
  ((q.field A).pairing (q.recTail A R) q.pairs).grade (Nat.max_self _)

def recurse (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) :
    Value (q.inputTarget.motive.hypothesis A R) :=
  let a := A.pull A.drop
  let v := q.up A
  let t := a.call v.sig (R.pull A.drop) A.var
  A.lam (v.sig.cut v.inputTarget.motive.endpoint v.runner t)

theorem recurseAt (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) (x : X) :
    (q.shapeProgram.methods.descend A R).code x = (q.recurse A R).code x := by
  let a := A.pull A.drop
  let v := q.up A
  let t := a.call v.sig (R.pull A.drop) A.var
  let b := v.inputTarget.motive.endpoint
  let f := v.sig.cut b (q.shapeProgram.methods.fold.pull A.drop) t
  let g := v.sig.cut b v.runner t
  exact spellLambda (x := x) (y := x) (A := A) (B := A) (v := f) (w := g) rfl
    (fun _ => rfl) fun s =>
      congrArg (fun F => GeneralIIR.Section.act v.sig.code b.code F t.code (x,s))
        (show (q.shapeProgram.methods.fold.pull A.drop).code = v.runner.code from
          congrArg (fun G => G ∘ A.drop.fn) q.readFold)

theorem recurseEq (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig)) :
    q.shapeProgram.methods.descend A R = q.recurse A R := marked (funext (q.recurseAt A R))

theorem descendEquation (q : Algebra E r) (A : TypeAt E k) (R : Value (A.arrow q.sig))
    (x : Value A) :
    (q.inputTarget.assume A R (q.recurse A R) x).Path (q.pack (A.call q.sig R x)) := by
  let v := q.up A
  let t := (A.pull A.drop).call v.sig (R.pull A.drop) A.var
  intro d u Γ b w
  obtain ⟨a⟩ := A.beta (v.sig.cut v.inputTarget.motive.endpoint v.runner t) x u w
  obtain ⟨e⟩ := q.inputTarget.compute (A.call q.sig R x) u w
  exact ⟨a.convert e⟩

theorem argTailEq (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :
    (q.argFamily A R (q.recurse A R)).Path (q.argTail A R) := by
  intro d u Γ b w
  exact (q.up A).descendEquation (A.pull A.drop) (R.pull A.drop) A.var u w

theorem recTailEq (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) :
    (q.recFamily A R (q.recurse (q.p.outputs A) R)).Path (q.recTail A R) := by
  let C := q.field A
  let a := A.pull C.drop
  let u := q.up C
  intro d y Γ x w
  exact u.descendEquation (u.p.outputs a) (R.pull C.drop) (u.values a C.var) y w

end Algebra
end GeneralIIR.Tight.Builder.Plain

/-! The marked family constructor at its genuine index. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

def Algebra.inputArrow (q : Algebra E r) (S : Value q.sig) (z : Value q.p.I) :=
  (q.input S z).arrow (q.D.atIndex z)

def Algebra.introTail (q : Algebra E r) (S : Value q.sig) :=
  let B := q.p.I
  (q.up B).inputArrow (S.pull B.drop) B.var

def Algebra.introSpine (q : Algebra E r) (S : Value q.sig) :=
  q.p.I.pi (q.introTail S)

def actualSig (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (formal Reading r).sig (CoreSig (fun h => h.toCore))

def actualData (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  ((formal Reading r).up (actualSig r)).actual id (actualSig r).var

def introSeries (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (actualData r).introSpine (actualSig r).var

def introBody (r : Rank) [Fits (r.data+1)] [Permit r.cfg] := (actualSig r).pi (introSeries r)
def introTy (r : Rank) [Fits (r.data+1)] [Permit r.cfg] := outer Reading r (introBody r)

structure Constructors (d : Display) : Prop extends Reading d where
  build (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : (introTy r).row (.intro r.cfg) d

theorem exactIntro (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
    ((introTy r).code () []).erase = (IIR.Symbol.intro r.cfg).type := rfl

end GeneralIIR.Tight.Builder.Indexed

/-! Ordinary extension equations and data constructor. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank} [Fits (r.data+1)]

namespace Algebra

theorem inputEnd (q : Algebra E r) (o : Value q.p.O) :
    (q.input (q.p.stop (CoreFields q.rules) o)).Path q.lastTy := by
  have e := @Program.endBeta room _ H X E r _ _ q.shapeProgram o
  unfold Program.onEnd at e
  erw [q.packed] at e
  intro d h Γ x w
  exact e h w

theorem inputArg (q : Algebra E r) (A : TypeAt E r.i) (R : Value (A.arrow q.sig)) :
    (q.input (q.p.arg (CoreFields q.rules) A R)).Path (q.normalPair A R) := by
  have e : (q.shapeProgram.onArg A R).Path
      (q.argAt A R (q.shapeProgram.methods.descend A R)).name := by
    intro d h Γ x w
    exact q.shapeProgram.argBeta A R h w
  unfold Program.onArg at e
  erw [q.packed,q.recurseEq] at e
  apply TypeAt.Path.trans (B := q.argAt A R (q.recurse A R))
  case k => exact TypeAt.Path.grade _ (A.pairingCongr q.pairs (q.argTailEq A R))
  intro d h Γ x w
  exact e h w

theorem inputRec (q : Algebra E r) (A : TypeAt E r.i)
    (R : Value ((q.p.outputs A).arrow q.sig)) :
    (q.input (q.p.recField (CoreFields q.rules) A R)).Path (q.recPair A R) := by
  have e : (q.shapeProgram.onRec A R).Path
      (q.recAt A R (q.shapeProgram.methods.descend (q.p.outputs A) R)).name := by
    intro d h Γ x w
    exact q.shapeProgram.recBeta A R h w
  unfold Program.onRec at e
  erw [q.packed,q.recurseEq] at e
  apply TypeAt.Path.trans (B := q.recAt A R (q.recurse (q.p.outputs A) R))
  case k => exact TypeAt.Path.grade _ ((q.field A).pairingCongr q.pairs (q.recTailEq A R))
  intro d h Γ x w
  exact e h w

def introSpine (q : Algebra E r) (S : Value q.sig) :=
  (q.input S).arrow q.D.x.el

end Algebra

def actualSig (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (formal Reading r).sig (CoreSig (fun h => h.toCore))

def actualData (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  ((formal Reading r).up (actualSig r)).actual id (actualSig r).var

def introSeries (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :=
  (actualData r).introSpine (actualSig r).var

def introBody (r : Rank) [Fits (r.data+1)] [Permit r.cfg] := (actualSig r).pi (introSeries r)
def introTy (r : Rank) [Fits (r.data+1)] [Permit r.cfg] := outer Reading r (introBody r)

structure Constructors (d : Display) : Prop extends Reading d where
  build (r : Rank) [Fits (r.data+1)] [Permit r.cfg] : (introTy r).row (.intro r.cfg) d

theorem exactIntro (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
    ((introTy r).code () []).erase = (IIR.Symbol.intro r.cfg).type := rfl

end GeneralIIR.Tight.Builder.Plain

/-! Exact constructor threshold. The extension functor uses a fold whose
motive returns a type, one step higher than the data. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder
section
variable [room : Panel] [Fits 0]

namespace Builder.Plain
theorem allBuilders : Constructors master where
  toReading := allData
  build r _ _ := ⟨⟨rfl,rfl⟩,payData (topBound r)⟩

theorem buildAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
    admitted (Builder.frame master) (.intro r.cfg) :=
  takeRow (introTy r) allData (allBuilders.build r)
end Builder.Plain

namespace Builder.Indexed
theorem allBuilders : Constructors master where
  toReading := allData
  build r _ _ := ⟨⟨rfl,rfl⟩,payData (topBound r)⟩

theorem buildAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] :
    admitted (Builder.frame master) (.intro r.cfg) :=
  takeRow (introTy r) allData (allBuilders.build r)
end Builder.Indexed

end

theorem constructor (r : Levels) (h : Nat) (c : Nat → Prop)
    (p : r.top+1 ≤ h) (u : r.data+2 ≤ h) (q : ∀ t ∈ active r, c t) :
    admitted ⟨master,h,c⟩ (.intro r) := by
  letI : Panel := ⟨h,c⟩
  rcases r with ⟨(_|k),i,j⟩
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Plain.Rank := ⟨i,j,by change max (i+1) j + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Plain.buildAt a
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Indexed.Rank := ⟨i,j,k,by change max (max (i+1) j) k + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Indexed.buildAt a

theorem lowWrite (i : Nat) :
    admitted ⟨master,i+2,fun x => x = i⟩ (.intro ⟨.plain,i,i+1⟩) := by
  apply constructor
  · simp [Levels.top,Levels.sig,Levels.data]
  · simp [Levels.data]
  · simp [active,Levels.data]

end GeneralIIR.Tight

/-! Path transport used at the end of an indexed description. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]

variable {H : Requirement} {X : Type} {E : Stage H X} {i j : Nat} [Fits i] [Fits j]

namespace Mark
def invariant (m : Mark E i) (h : Includes H Reflections) (P : Value (m.base.family j)) :
    Value (m.motive h j) :=
  let a := m.base
  let t := (a.pull a.drop).fibre j (P.pull a.drop) a.var
  let b := m.joint h
  a.lam (b.lam (t.name.pull b.drop))

theorem fixed (m : Mark E i) (h : Includes H Reflections) (P : Value (m.base.family j))
    (y : Value m.base) (p : Value (m.same h y)) :
    (m.result h j (m.invariant h P) y p).Path (m.base.fibre j P y) := by
  let a := m.base
  let t := (a.pull a.drop).fibre j (P.pull a.drop) a.var
  let b := m.joint h
  let f := b.lam (t.name.pull b.drop)
  have first := @TypeAt.beta room H X E _ _ a _ f y
  intro d u Γ x w
  exact y.insert.asBridge.reduce b (t.name.pull b.drop) p first u w

def carry (m : Mark E i) (h : Includes H Paths) (P : Value (m.base.family j))
    (y : Value m.base) (p : Value (m.same (underlying h) y))
    (t : Value (m.base.fibre j P m.elem)) : Value (m.base.fibre j P y) :=
  let s : Includes H Reflections := underlying h
  let x := t.cast (TypeAt.Path.swap (m.fixed s P m.elem (m.refl s)))
  (m.eliminate h j (m.invariant s P) x y p).cast (m.fixed s P y p)

end Mark
end GeneralIIR.Tight.Builder

module

public import IIR.Tight.Identity

@[expose] public section

set_option autoImplicit false

/-! The ordinary part of the fixed signature. The additional signature
can be supplied later without changing any of these rows. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel] [Fits 0]

structure Ordinary (d : Display) : Prop extends TwoRules d, PathRules d where
  pairs : PairRules d
  soleEq (i : Nat) [Fits i] : (sole i).claim (.singleton i) d

variable {H : Requirement} {X : Type} {E : Stage H X}

theorem unique (h : Includes H Ordinary) (i : Nat) [Fits i]
    (x : Value (one E (fun p => (h p).toAtoms) i)) :
    x.Path (star E (fun p => (h p).toPoints) i) := by
  let t : Includes H Points := fun p => (h p).toPoints
  let U := one E (fun p => (h p).toAtoms) i
  let c := Clause.mk (U.pull U.drop) U.var (star U.bind t i)
  have l : (U.close c).holds := by
    intro d a Γ z p
    exact (sole i).perform E (.singleton i) t (fun q => (h q).soleEq i) a p
  intro d a Γ z p
  exact U.specialize c x l a p

def master := GeneralIIR.Builder.finished.display

omit [Fits 0] in
theorem payOne (i : Nat) [Fits i] : (frame master).Permits (.inl (.unit i)) :=
  ⟨by simpa [frame,Stratification.FiniteBounds.sizeOfHead,IIR.Symbol.cut] using
    Nat.le_of_succ_le (Fits.tall (i := i)), by simp [Stratification.FiniteBounds.dataLevels]⟩

omit [Fits 0] in
theorem payTwo (i j : Nat) [Fits i] [Fits j] : (frame master).Permits (.inl (.sigma i j)) :=
  payOne (max i j)

theorem ordinary : Ordinary master where
  one i _ := ⟨⟨rfl,rfl⟩,payOne i⟩
  two := ⟨⟨rfl,rfl⟩,payOne 0⟩
  star i _ := ⟨⟨rfl,rfl⟩,payOne i⟩
  yes := ⟨⟨rfl,rfl⟩,payOne 0⟩
  no := ⟨⟨rfl,rfl⟩,payOne 0⟩
  choose i _ := ⟨⟨rfl,rfl⟩,payOne i⟩
  equation i _ b := by cases b <;> exact ⟨⟨rfl,rfl,rfl⟩,payOne i⟩
  soleEq i _ := ⟨⟨rfl,rfl,rfl⟩,payOne i⟩
  pairs := {
    sigma i j _ _ := ⟨⟨rfl,rfl⟩,payTwo i j⟩
    pair i j _ _ := ⟨⟨rfl,rfl⟩,payTwo i j⟩
    first i j _ _ := ⟨⟨rfl,rfl⟩,payTwo i j⟩
    second i j _ _ := ⟨⟨rfl,rfl⟩,payTwo i j⟩
    equation i j _ _ := ⟨⟨rfl,rfl,rfl⟩,payTwo i j⟩
    secondEq i j _ _ := ⟨⟨rfl,rfl,rfl⟩,payTwo i j⟩
    etaEq i j _ _ := ⟨⟨rfl,rfl,rfl⟩,payTwo i j⟩ }
  eq i _ := ⟨⟨rfl,rfl⟩,payOne i⟩
  reflexive i _ := ⟨⟨rfl,rfl⟩,payOne i⟩
  scheme i j _ _ := ⟨⟨rfl,rfl⟩,payTwo i j⟩
  computation i j _ _ := ⟨⟨rfl,rfl,rfl⟩,payTwo i j⟩

structure Core (d : Display) : Prop extends Ordinary d where
  plain : Plain.Laws d
  indexed : Indexed.Laws d

theorem fullCore : Core master :=
  ⟨ordinary, Plain.standardLaws, Indexed.standardLaws⟩

end GeneralIIR.Tight.Builder

/-! The proof object for each displayed axiom and law is bounded by the
same window. No constraint on the charge set is needed in this file. -/
namespace GeneralIIR.Tight
open IIR GeneralIIR.Tight.Builder

section
open GeneralIIR.Tight.Builder.Plain
variable [room : Panel]
theorem takePlain (r : Rank) (l : Nat) [Fits l] :
    Accessible (frame standard) r.cfg l := by
  have a := standardLaws
  exact {
    sig := takeRow (sigTy r) trivial (a.declaration r)
    stop := takeRow (stopTy r) a.toSignature (a.stop r)
    arg := takeRow (argTy r) a.toSignature (a.arg r)
    recField := takeRow (recTy r) a.toSignature (a.recField r)
    fold := takeRow (foldTy r l) a.toFields (a.scheme r l)
    endEq := (Formals.stopLaw r l).verify a.toFolds (a.endEq r l)
    argEq := (Formals.argLaw r l).verify a.toFolds (a.argEq r l)
    recEq := (Formals.recLaw r l).verify a.toFolds (a.recEq r l) }
end

theorem plain (i j l h : Nat) (c : Nat → Prop)
    (r : max (i+1) j + 1 ≤ h) (p : l+1 ≤ h) :
    Accessible ⟨master,h,c⟩ ⟨.plain,i,j⟩ l := by
  letI : Panel := ⟨h,c⟩
  letI : Fits l := ⟨p⟩
  exact takePlain ⟨i,j,r⟩ l

structure Elementary (d : Window) (i j : Nat) : Prop where
  one : admitted d (.unit i)
  star : admitted d (.star i)
  sole : reduces d (.singleton i)
  flag : admitted d .bool
  yes : admitted d .yes
  no : admitted d .no
  split : admitted d (.cases i)
  choice : ∀ b, reduces d (.boolean i b)
  eq : admitted d (.eq i)
  refl : admitted d (.refl i)
  path : admitted d (.path i j)
  transport : reduces d (.transport i j)
  sum : admitted d (.sigma i j)
  pair : admitted d (.pair i j)
  first : admitted d (.fst i j)
  second : admitted d (.snd i j)
  proj₁ : reduces d (.proj₁ i j)
  proj₂ : reduces d (.proj₂ i j)
  pairη : reduces d (.surjective i j)

set_option maxHeartbeats 1600000 in
theorem basics (i j h : Nat) (c : Nat → Prop)
    (p : i+1 ≤ h) (q : j+1 ≤ h) :
    Elementary ⟨master,h,c⟩ i j := by
  letI : Panel := ⟨h,c⟩
  letI : Fits 0 := ⟨Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) p⟩
  letI : Fits i := ⟨p⟩
  letI : Fits j := ⟨q⟩
  have a := ordinary
  have s := a.pairs
  exact {
    one := takeRow (level i) trivial (a.one i)
    star := takeRow (oneTy i) a.toAtoms (a.star i)
    sole := (sole i).verify a.toPoints (a.soleEq i)
    flag := takeRow (level 0) trivial a.two
    yes := takeRow bitTy a.toAtoms a.yes
    no := takeRow bitTy a.toAtoms a.no
    split := takeRow (splitTy i) a.toPoints (a.choose i)
    choice := fun b => (boolLaw i b).verify a.toBranches (a.equation i b)
    eq := takeRow (eqTy i) trivial (a.eq i)
    refl := takeRow (reflTy i) a.toIdents (a.reflexive i)
    path := takeRow (pathTy i j) a.toReflections (a.scheme i j)
    transport := (pathLaw i j).verify a.toPaths (a.computation i j)
    sum := takeRow (sigmaTy i j) trivial (s.sigma i j)
    pair := takeRow (pairTy i j) s.toSums (s.pair i j)
    first := takeRow (firstTy i j) s.toSums (s.first i j)
    second := takeRow (secondTy i j) s.toPairs (s.second i j)
    proj₁ := (leftLaw i j).verify s.toPairs (s.equation i j)
    proj₂ := (rightLaw i j).verify s.toLeftRules (s.secondEq i j)
    pairη := (etaLaw i j).verify s.toProjections (s.etaEq i j) }

end GeneralIIR.Tight

/-! Comparing two presentations of the very same annotated function.
All binder domains and bodies (including their own annotations) must
agree. Looking at a fresh *word* avoids expanding the context repeatedly. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
class Permit (r : IIR.Levels) : Prop where
  paid : ∀ i ∈ Stratification.FiniteBounds.active r, room.cost i

open GeneralIIR.Section
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
    {i j k l : Nat}

theorem spellPi {x : X} {y : Y} {A : TypeAt E i} {B : TypeAt F j}
    {a : TypeAt A.bind k} {b : TypeAt B.bind l}
    (h : A.code x = B.code y)
    (p : ∀ t, a.code (x,t) = b.code (y,t)) :
    (A.pi a).code x = (B.pi b).code y := by
  funext Γ
  change Term.pi (A.code x Γ)
    (a.code (x, bound (A.code x) Γ.length) (A.code x Γ :: Γ)) =
    Term.pi (B.code y Γ) (b.code (y, bound (B.code y) Γ.length) (B.code y Γ :: Γ))
  rw [h,p]

theorem spellFn {x : X} {y : Y} {A : TypeAt E i} {B : TypeAt F j}
    {a : TypeAt E k} {b : TypeAt F l}
    (h : A.code x = B.code y) (p : a.code x = b.code y) :
    (A.arrow a).code x = (B.arrow b).code y :=
  spellPi (A := A) (B := B) (x := x) (y := y)
    (a := a.pull A.drop) (b := b.pull B.drop) h (fun _ => p)

theorem spellLambda {x : X} {y : Y} {A : TypeAt E i} {B : TypeAt F j}
    {a : TypeAt A.bind k} {b : TypeAt B.bind l} {v : Value a} {w : Value b}
    (h : A.code x = B.code y)
    (p : ∀ t, a.code (x,t) = b.code (y,t))
    (q : ∀ t, v.code (x,t) = w.code (y,t)) :
    (A.lam v).code x = (B.lam w).code y := by
  funext Γ
  change Term.lam (A.code x Γ)
    (a.code (x, bound (A.code x) Γ.length) (A.code x Γ :: Γ))
    (v.code (x, bound (A.code x) Γ.length) (A.code x Γ :: Γ)) =
    Term.lam (B.code y Γ)
      (b.code (y, bound (B.code y) Γ.length) (B.code y Γ :: Γ))
      (w.code (y, bound (B.code y) Γ.length) (B.code y Γ :: Γ))
  rw [h,p,q]

def Value.retype {A : TypeAt E i} (v : Value A) (B : TypeAt E j)
    (p : ∀ x, A.code x = B.code x) : Value B :=
  ⟨v.code, fun h => by rw [← funext p]; exact v.ok h⟩

end GeneralIIR.Tight.Builder

/-! Data and decoding operations for indexed signatures. The decoder
requires only the family, so it is available when forming the input
of the data constructor. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

theorem CoreFields (h : Includes H Core) : Includes H Fields := fun a => (h a).indexed.toFields
theorem CoreSig (h : Includes H Core) : Includes H Signature := visible (CoreFields h)

def Params.universe (p : Params E r) := p.I.family r.data

def famBody (r : Rank) :=
  let p := formal Core r
  (p.sig (CoreSig id)).arrow p.universe

def famTy (r : Rank) := outer Core r (famBody r)

structure Families (d : Display) : Prop extends Core d where
  declared (r : Rank) [Permit r.cfg] : (famTy r).row (.fam r.cfg) d

def Params.base (p : Params E r) [Permit r.cfg] (h : Includes H Families)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Value p.universe :=
  let b : Includes H Core := fun a => (h a).toCore
  let f := p.use b (famBody r) (.fam r.cfg) (fun a => (h a).declared r)
  let q := formal Core r
  useArrow (p.instantiate b) (q.sig (CoreSig id)) q.universe f S

structure Data (E : Stage H X) (r : Rank) where
  par : Params E r
  x : Value par.universe

def Data.over (q : Data F r) (u : Bridge E F) : Data E r :=
  ⟨q.par.over u,q.x.over u⟩

def Data.pull {G : Stage H Y} (q : Data G r) (u : Move E G) : Data E r := q.over u.asBridge
def Data.up (q : Data E r) {l} (a : TypeAt E l) := q.pull a.drop

def Data.atIndex (q : Data E r) (z : Value q.par.I) := q.par.I.fibre r.data q.x z
def Data.decodeAt (q : Data E r) (z : Value q.par.I) := (q.atIndex z).arrow (q.par.out z)
def Data.readBody (q : Data E r) := (q.up q.par.I).decodeAt q.par.I.var
def Data.readType (q : Data E r) := q.par.I.pi q.readBody

def Params.family (p : Params E r) [Permit r.cfg] (h : Includes H Families)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Data E r := ⟨p,p.base h S⟩

def outSig (r : Rank) :=
  let p := formal Families r
  p.sig (CoreSig Families.toCore)

def outData (r : Rank) [Permit r.cfg] :=
  let q := (formal Families r).up (outSig r)
  q.family id (outSig r).var

def outBody (r : Rank) [Permit r.cfg] := (outSig r).pi (outData r).readType
def outTy (r : Rank) [Permit r.cfg] := outer Families r (outBody r)

structure Reading (d : Display) : Prop extends Families d where
  decoded (r : Rank) [Permit r.cfg] : (outTy r).row (.out r.cfg) d

structure Algebra (E : Stage H X) (r : Rank) where
  D : Data E r
  rules : Includes H Core
  out : Value D.readType

def Params.actual (p : Params E r) [Permit r.cfg] (h : Includes H Reading)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Algebra E r :=
  let b : Includes H Families := fun a => (h a).toFamilies
  let f := p.use b (outBody r) (.out r.cfg) (fun a => (h a).decoded r)
  ⟨p.family b S, fun a => (h a).toCore,
    (p.instantiate b).apply (outSig r) (outData r).readType f S⟩

namespace Algebra

def over (q : Algebra F r) (u : Bridge E F) : Algebra E r :=
  ⟨q.D.over u,fun a => q.rules (u.pre a),q.out.over u⟩

def pull {G : Stage H Y} (q : Algebra G r) (u : Move E G) : Algebra E r := q.over u.asBridge
def up (q : Algebra E r) {l} (a : TypeAt E l) := q.pull a.drop

abbrev p (q : Algebra E r) := q.D.par
abbrev sig (q : Algebra E r) := q.p.sig (CoreSig q.rules)

def decode (q : Algebra E r) (z : Value q.p.I) (t : Value (q.D.atIndex z)) :
    Value (q.p.out z) :=
  let f := q.p.I.cut q.D.readBody q.out z
  (q.D.atIndex z).call (q.p.out z) f t

def branch (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A)) :=
  (A.pull A.drop).call (q.up A).p.I (idx.pull A.drop) A.var

def slot (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A)) :=
  (q.up A).D.atIndex (q.branch A idx)

def field (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A)) :=
  (A.pi (q.slot A idx)).grade (j := r.data) (Nat.max_eq_right (Nat.le_max_left r.i r.k))

def values (q : Algebra E r) (A : TypeAt E r.i) (idx : Value (q.p.maps A))
    (f : Value (q.field A idx)) : Value (q.p.outputs A idx) :=
  let w := q.up A
  let a := A.pull A.drop
  let t := a.cut (w.slot a (idx.pull A.drop)) ((f.pull A.drop).retype _ (fun _ => rfl)) A.var
  A.lam (w.decode (q.branch A idx) t)

end Algebra

theorem exactData (r : Rank) [Permit r.cfg] :
    ((famTy r).code () []).erase = (IIR.Symbol.fam r.cfg).type ∧
    ((outTy r).code () []).erase = (IIR.Symbol.out r.cfg).type := ⟨rfl,rfl⟩

end GeneralIIR.Tight.Builder.Indexed

/-! Data and decoding operations for ordinary signatures. The decoder
requires only the family, so it is available when forming the input
of the data constructor. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

theorem CoreFields (h : Includes H Core) : Includes H Fields := fun a => (h a).plain.toFields
theorem CoreSig (h : Includes H Core) : Includes H Signature := visible (CoreFields h)

def Params.universe (_p : Params E r) := TypeAt.U E r.data

def famBody (r : Rank) :=
  let p := formal Core r
  (p.sig (CoreSig id)).arrow p.universe

def famTy (r : Rank) := outer Core r (famBody r)

structure Families (d : Display) : Prop extends Core d where
  declared (r : Rank) [Permit r.cfg] : (famTy r).row (.fam r.cfg) d

def Params.base (p : Params E r) [Permit r.cfg] (h : Includes H Families)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Value p.universe :=
  let b : Includes H Core := fun a => (h a).toCore
  let f := p.use b (famBody r) (.fam r.cfg) (fun a => (h a).declared r)
  let q := formal Core r
  useArrow (p.instantiate b) (q.sig (CoreSig id)) q.universe f S

structure Data (E : Stage H X) (r : Rank) where
  par : Params E r
  x : Value par.universe

def Data.over (q : Data F r) (u : Bridge E F) : Data E r :=
  ⟨q.par.over u,q.x.over u⟩

def Data.pull {G : Stage H Y} (q : Data G r) (u : Move E G) : Data E r := q.over u.asBridge
def Data.up (q : Data E r) {l} (a : TypeAt E l) := q.pull a.drop

def Data.readType (q : Data E r) := q.x.el.arrow q.par.O

def Params.family (p : Params E r) [Permit r.cfg] (h : Includes H Families)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Data E r := ⟨p,p.base h S⟩

def outSig (r : Rank) :=
  let p := formal Families r
  p.sig (CoreSig Families.toCore)

def outData (r : Rank) [Permit r.cfg] :=
  let q := (formal Families r).up (outSig r)
  q.family id (outSig r).var

def outBody (r : Rank) [Permit r.cfg] := (outSig r).pi (outData r).readType
def outTy (r : Rank) [Permit r.cfg] := outer Families r (outBody r)

structure Reading (d : Display) : Prop extends Families d where
  decoded (r : Rank) [Permit r.cfg] : (outTy r).row (.out r.cfg) d

structure Algebra (E : Stage H X) (r : Rank) where
  D : Data E r
  rules : Includes H Core
  out : Value D.readType

def Params.actual (p : Params E r) [Permit r.cfg] (h : Includes H Reading)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Algebra E r :=
  let b : Includes H Families := fun a => (h a).toFamilies
  let f := p.use b (outBody r) (.out r.cfg) (fun a => (h a).decoded r)
  ⟨p.family b S, fun a => (h a).toCore,
    (p.instantiate b).apply (outSig r) (outData r).readType f S⟩

namespace Algebra

def over (q : Algebra F r) (u : Bridge E F) : Algebra E r :=
  ⟨q.D.over u,fun a => q.rules (u.pre a),q.out.over u⟩

def pull {G : Stage H Y} (q : Algebra G r) (u : Move E G) : Algebra E r := q.over u.asBridge
def up (q : Algebra E r) {l} (a : TypeAt E l) := q.pull a.drop

abbrev p (q : Algebra E r) := q.D.par
abbrev sig (q : Algebra E r) := q.p.sig (CoreSig q.rules)

def decode (q : Algebra E r) (t : Value q.D.x.el) : Value q.p.O :=
  q.D.x.el.call q.p.O q.out t

def field (q : Algebra E r) (A : TypeAt E r.i) :=
  (A.arrow q.D.x.el).grade (Nat.max_self r.i)

def values (q : Algebra E r) (A : TypeAt E r.i)
    (f : Value (q.field A)) : Value (A.arrow q.p.O) :=
  let w := q.up A
  let a := A.pull A.drop
  let t := a.call w.D.x.el ((f.pull A.drop).retype _ (fun _ => rfl)) A.var
  A.lam (w.decode t)

end Algebra

theorem exactData (r : Rank) [Permit r.cfg] :
    ((famTy r).code () []).erase = (IIR.Symbol.fam r.cfg).type ∧
    ((outTy r).code () []).erase = (IIR.Symbol.out r.cfg).type := ⟨rfl,rfl⟩

end GeneralIIR.Tight.Builder.Plain

/-! The family and its output can be *formed* even at the top index.
Formation does not give an inhabitant of the constructor's argument. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder

structure CanRead (d : Window) (r : Levels) : Prop where
  fam : admitted d (.fam r)
  out : admitted d (.out r)

section
variable [room : Panel] [Fits 0]

omit [Fits 0] in
theorem payData {r : Levels} [Permit r] (p : r.top+1 ≤ room.cap) :
    (frame master).Permits (.inl (.fam r)) :=
  ⟨by simpa [sizeOfHead, Symbol.cut, frame] using Nat.le_of_succ_le p,
    Permit.paid (r := r)⟩

namespace Builder.Plain
theorem allData : Reading master where
  toCore := fullCore
  declared r _ := ⟨⟨rfl,rfl⟩,payData (topBound r)⟩
  decoded r _ := ⟨⟨rfl,rfl⟩,payData (topBound r)⟩

theorem readAt (r : Rank) [Permit r.cfg] :
    CanRead (frame master) r.cfg := by
  have h := allData
  exact ⟨takeRow (famTy r) h.toCore (h.declared r),
         takeRow (outTy r) h.toFamilies (h.decoded r)⟩
end Builder.Plain

namespace Builder.Indexed
theorem allData : Reading master where
  toCore := fullCore
  declared r _ := ⟨⟨rfl,rfl⟩,payData (topBound r)⟩
  decoded r _ := ⟨⟨rfl,rfl⟩,payData (topBound r)⟩

theorem readAt (r : Rank) [Permit r.cfg] :
    CanRead (frame master) r.cfg := by
  have h := allData
  exact ⟨takeRow (famTy r) h.toCore (h.declared r),
         takeRow (outTy r) h.toFamilies (h.decoded r)⟩
end Builder.Indexed

end

theorem reader (r : Levels) (h : Nat) (c : Nat → Prop)
    (p : r.top+1 ≤ h) (q : ∀ t ∈ active r, c t) : CanRead ⟨master,h,c⟩ r := by
  letI : Panel := ⟨h,c⟩
  rcases r with ⟨(_|k),i,j⟩
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Plain.Rank := ⟨i,j,by change max (i+1) j + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    exact Plain.readAt a
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Indexed.Rank := ⟨i,j,k,by change max (max (i+1) j) k + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    exact Indexed.readAt a

theorem terminalData (n : Nat) :
    CanRead ⟨master,n+2,fun _ => False⟩ ⟨.indexed (n+1),0,n+1⟩ := by
  apply reader
  · simp [Levels.top,Levels.sig,Levels.data]
  · simp [active,Levels.data]

end GeneralIIR.Tight

/-! Congruence and conversion for the open programming interface. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
open GeneralIIR.Tight.Section
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
    {i j : Nat} {A B C : TypeAt E i}

theorem Value.Path.over {a : TypeAt F i} {v w : Value a} (h : v.Path w) (m : Bridge E F) :
    (v.over m).Path (w.over m) := fun {_} e {_ _} p => h (m.pre e) ((m.ok e).pt p)

theorem TypeAt.Path.trans (h : A.Path B) (k : B.Path C) : A.Path C :=
  fun e => EqAt.chain (h e) (k e)

theorem TypeAt.Path.refl (A : TypeAt E i) : A.Path A := fun e => (A.ok e).same

theorem TypeAt.Path.over {a b : TypeAt F i} (h : a.Path b) (m : Bridge E F) :
    (a.over m).Path (b.over m) := fun {_} e {_ _} p => h (m.pre e) ((m.ok e).pt p)

theorem Value.Path.cast {u v : Value A} (h : u.Path v) (s : A.Path B) :
    (u.cast s).Path (v.cast s) := fun e => EqAt.convert (h e) (s e)

theorem TypeAt.abstraction (a : TypeAt E i) {b : TypeAt a.bind j} {u v : Value b}
    (h : u.Path v) : (a.lam u).Path (a.lam v) := by
  intro d e Γ x p
  obtain ⟨A⟩ := (a.ok e).has p
  obtain ⟨B⟩ := (b.ok e).has ((a.ok e).fresh p)
  obtain ⟨T⟩ := h e ((a.ok e).fresh p)
  rw [oldBound] at B T
  exact ⟨.lam A B T⟩

theorem TypeAt.arrowApply (a : TypeAt E i) (b : TypeAt E j) {f g : Value (a.arrow b)}
    {u v : Value a} (p : f.Path g) (t : u.Path v) :
    (a.call b f u).Path (a.call b g v) := by
  intro d e Γ x w
  exact Value.Path.atBoth (b := b.pull a.drop) (f := f) (g := g) p t e w

theorem TypeAt.product (a : TypeAt E i) {b c : TypeAt a.bind j} (q : b.Path c) :
    (a.pi b).Path (a.pi c) := by
  intro d e Γ x p
  obtain ⟨A⟩ := (a.ok e).has p
  obtain ⟨B⟩ := q e ((a.ok e).fresh p)
  rw [oldBound] at B
  exact ⟨.pi A B⟩

variable [Fits i] [Fits j]
def TypeAt.table (a : TypeAt E i) (b : TypeAt a.bind j) : Fibres E i j :=
  ⟨a,a.lam b.name⟩

def TypeAt.pairing (a : TypeAt E i) (b : TypeAt a.bind j) (h : Includes H Sums) :=
  (a.table b).sigma h

theorem TypeAt.fibreBeta (a : TypeAt E i) (b : TypeAt a.bind j) (t : Value a) :
    ((a.table b).atPoint t).Path (b.pull t.insert) := by
  intro d e Γ x p
  exact a.beta b.name t e p

def TypeAt.first (a : TypeAt E i) (b : TypeAt a.bind j) (h : Includes H Pairs)
    (z : Value (a.pairing b (fun p => (h p).toSums))) :=
  (a.table b).fst h z

def TypeAt.second (a : TypeAt E i) (b : TypeAt a.bind j) (h : Includes H Projections)
    (z : Value (a.pairing b (fun p => (h p).toSums))) :
    Value (b.pull (a.first b (fun p => (h p).toPairs) z).insert) :=
  ((a.table b).snd h z).cast (a.fibreBeta b _)

def TypeAt.cons (a : TypeAt E i) (b : TypeAt a.bind j) (h : Includes H Pairs)
    (x : Value a) (y : Value (b.pull x.insert)) : Value (a.pairing b (fun p => (h p).toSums)) :=
  (a.table b).pair h x (y.cast (TypeAt.Path.swap (a.fibreBeta b x)))

theorem TypeAt.pairingCongr (a : TypeAt E i) {b c : TypeAt a.bind j} (h : Includes H Sums)
    (e : b.Path c) : (a.pairing b h).Path (a.pairing c h) := by
  let T := TypeAt.U E i
  let F := T.var.el.family j
  let U := TypeAt.U T.bind (max i j)
  let p := (sigmaTy i j).symbol E (.sigma i j) (fun _ => True.intro) (fun k => (h k).sigma i j)
  let z := T.cut (F.arrow U) p a.name
  have v : (a.lam b.name).Path (a.lam c.name) := a.abstraction e
  intro d k Γ x u
  exact (a.family j).arrowApply (TypeAt.U E (max i j)) (f := z) (g := z)
    (Value.Path.refl _) v k u

end GeneralIIR.Tight.Builder

/-! Reduction of a spine of dependent lambdas after a change of base. -/
namespace GeneralIIR.Tight.Builder
variable [room : Panel]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y}
    {i j : Nat}

theorem Bridge.beta (f : Bridge E F) (a : TypeAt F i) {b : TypeAt a.bind j}
    (body : Value b) (t : Value (a.over f)) :
    (f.apply a b ((a.lam body).over f) t).Path (body.over (f.snoc a t)) := by
  intro d h Γ x p
  exact (a.over f).beta (body.over (f.lift a)) t h p

theorem Bridge.reduce (f : Bridge E F) (a : TypeAt F i) {b : TypeAt a.bind j}
    {v : Value ((a.pi b).over f)} (body : Value b) (t : Value (a.over f))
    (e : v.Path ((a.lam body).over f)) :
    (f.apply a b v t).Path (body.over (f.snoc a t)) := by
  exact Value.Path.trans (Value.Path.atArg (a := a.over f) (b := b.over (f.lift a))
    (f := v) (g := (a.lam body).over f) e t) (f.beta a body t)

theorem TypeAt.atLambda (a : TypeAt E i) {b : TypeAt a.bind j}
    {v : Value (a.pi b)} (body : Value b) (t : Value a) (h : v.Path (a.lam body)) :
    (v.app t).Path (body.pull t.insert) :=
  Value.Path.trans (Value.Path.atArg (f := v) (g := a.lam body) h t) (a.beta body t)

end GeneralIIR.Tight.Builder

/-! Building a signature fold from its displayed motive and its three
open terms. We preserve the literal lambda of the supplied motive. -/
namespace GeneralIIR.Tight.Builder.Indexed
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]

structure Target (E : Stage H X) (r : Rank) (l : Nat) [Fits l] where
  alg : Algebra E r
  body : TypeAt alg.sig.bind l

namespace Target

def motive (q : Target E r l) : Motive E r l :=
  ⟨q.alg.p,CoreFields q.alg.rules,q.alg.sig.lam q.body.name⟩

def over (q : Target F r l) (u : Bridge E F) : Target E r l :=
  ⟨q.alg.over u,q.body.over (u.lift q.alg.sig)⟩

def pull {G : Stage H Y} (q : Target G r l) (u : Move E G) := q.over u.asBridge
def up (q : Target E r l) {k} (a : TypeAt E k) := q.pull a.drop

def expect (q : Target E r l) (S : Value q.alg.sig) := q.body.pull S.insert

theorem compute (q : Target E r l) (S : Value q.alg.sig) :
    (q.motive.result S).Path (q.expect S) := q.alg.sig.fibreBeta q.body S

def give (q : Target E r l) (S : Value q.alg.sig) (w : Value (q.expect S)) :
    Value (q.motive.result S) :=
  w.cast (TypeAt.Path.swap (q.compute S))

def receive (q : Target E r l) (S : Value q.alg.sig) (v : Value (q.motive.result S)) :
    Value (q.expect S) :=
  v.cast (q.compute S)

def assume (q : Target E r l) {k} (A : TypeAt E k) (S : Value (A.arrow q.alg.sig))
    (w : Value (q.motive.hypothesis A S)) (x : Value A) :
    Value (q.expect (A.call q.alg.sig S x)) :=
  q.receive _ (A.cut (q.motive.hypothesisBody A S) w x)

end Target

namespace Motive

def asEnd (m : Motive E r l) (x : Value m.endCase) :
    Value ((generic r l).endCase.over m.place) := x

def asArg (m : Motive E r l) (x : Value m.argCase) :
    Value ((generic r l).argCase.over m.place) := x

def asRec (m : Motive E r l) (x : Value m.recCase) :
    Value ((generic r l).recCase.over m.place) :=
  x.retype _ fun y => spellPi (x := y) (y := m.place.fn y)
    (A := TypeAt.U E r.i) (B := TypeAt.U (motiveAt r l).bind r.i)
    (a := m.recursiveSeed) (b := (generic r l).recursiveSeed) rfl fun A =>
      let T := TypeAt.U E r.i
      let V := TypeAt.U (motiveAt r l).bind r.i
      let a := m.up T
      let b := (generic r l).up V
      let g := a.par.maps T.var.el
      let h := b.par.maps V.var.el
      spellPi (x := (y,A)) (y := (m.place.fn y,A)) (A := g) (B := h)
        (a := a.recursiveMap T.var.el) (b := b.recursiveMap V.var.el) rfl fun I =>
          let z := a.up g
          let w := b.up h
          let U := T.var.el.pull g.drop
          let W := V.var.el.pull h.drop
          spellPi (x := ((y,A),I)) (y := ((m.place.fn y,A),I))
            (A := (z.par.outputs U g.var).arrow z.sig)
            (B := (w.par.outputs W h.var).arrow w.sig)
            (a := z.recursiveBody U g.var) (b := w.recursiveBody W h.var) rfl fun R =>
              let C := (z.par.outputs U g.var).arrow z.sig
              let D := (w.par.outputs W h.var).arrow w.sig
              let v := z.up C
              let u := w.up D
              let V₁ := U.pull C.drop
              let V₂ := W.pull D.drop
              let g₁ := g.var.pull C.drop
              let g₂ := h.var.pull D.drop
              spellFn (x := (((y,A),I),R)) (y := (((m.place.fn y,A),I),R))
                (A := v.hypothesis (v.par.outputs V₁ g₁) C.var)
                (B := u.hypothesis (u.par.outputs V₂ g₂) D.var)
                (a := v.result (v.par.recField v.ready V₁ g₁ C.var))
                (b := u.result (u.par.recField u.ready V₂ g₂ D.var)) rfl rfl

def collect (m : Motive E r l) (h : Includes H Folds)
    (i : Value m.endCase) (s : Value m.argCase) (d : Value m.recCase) : Methods E r l :=
  ⟨m,h,m.asEnd i,m.asArg s,m.asRec d⟩

end Motive

end GeneralIIR.Tight.Builder.Indexed

/-! Building a signature fold from its displayed motive and its three
open terms. We preserve the literal lambda of the supplied motive. -/
namespace GeneralIIR.Tight.Builder.Plain
variable [room : Panel] [Fits 0]
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

variable {l : Nat} [Fits l]

structure Target (E : Stage H X) (r : Rank) (l : Nat) [Fits l] where
  alg : Algebra E r
  body : TypeAt alg.sig.bind l

namespace Target

def motive (q : Target E r l) : Motive E r l :=
  ⟨q.alg.p,CoreFields q.alg.rules,q.alg.sig.lam q.body.name⟩

def over (q : Target F r l) (u : Bridge E F) : Target E r l :=
  ⟨q.alg.over u,q.body.over (u.lift q.alg.sig)⟩

def pull {G : Stage H Y} (q : Target G r l) (u : Move E G) := q.over u.asBridge
def up (q : Target E r l) {k} (a : TypeAt E k) := q.pull a.drop

def expect (q : Target E r l) (S : Value q.alg.sig) := q.body.pull S.insert

theorem compute (q : Target E r l) (S : Value q.alg.sig) :
    (q.motive.result S).Path (q.expect S) := q.alg.sig.fibreBeta q.body S

def give (q : Target E r l) (S : Value q.alg.sig) (w : Value (q.expect S)) :
    Value (q.motive.result S) :=
  w.cast (TypeAt.Path.swap (q.compute S))

def receive (q : Target E r l) (S : Value q.alg.sig) (v : Value (q.motive.result S)) :
    Value (q.expect S) :=
  v.cast (q.compute S)

def assume (q : Target E r l) {k} (A : TypeAt E k) (S : Value (A.arrow q.alg.sig))
    (w : Value (q.motive.hypothesis A S)) (x : Value A) :
    Value (q.expect (A.call q.alg.sig S x)) :=
  q.receive _ (A.cut (q.motive.hypothesisBody A S) w x)

end Target

namespace Motive

def asEnd (m : Motive E r l) (x : Value m.endCase) :
    Value ((generic r l).endCase.over m.place) := x

def asArg (m : Motive E r l) (x : Value m.argCase) :
    Value ((generic r l).argCase.over m.place) := x

def asRec (m : Motive E r l) (x : Value m.recCase) :
    Value ((generic r l).recCase.over m.place) :=
  x

def collect (m : Motive E r l) (h : Includes H Folds)
    (i : Value m.endCase) (s : Value m.argCase) (d : Value m.recCase) : Methods E r l :=
  ⟨m,h,m.asEnd i,m.asArg s,m.asRec d⟩

end Motive

end GeneralIIR.Tight.Builder.Plain

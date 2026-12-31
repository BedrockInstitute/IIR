module

public import IIR.Constructors.Indexed
public import IIR.Constructors.Ordinary

@[expose] public section

set_option autoImplicit false

/-! The full signature fragment, including independent ordinary IR
and indexed IR. Only the data carriers and their operations are pending. -/
namespace GeneralIIR.Builder

def leadingType : IIR.Symbol → Option Entry
  | .sig ⟨.plain,i,j⟩ => some (Plain.sigTy ⟨i,j⟩).entry
  | .sig ⟨.indexed k,i,j⟩ => some (Indexed.sigTy ⟨i,j,k⟩).entry
  | .stop ⟨.plain,i,j⟩ => some (Plain.stopTy ⟨i,j⟩).entry
  | .stop ⟨.indexed k,i,j⟩ => some (Indexed.stopTy ⟨i,j,k⟩).entry
  | .arg ⟨.plain,i,j⟩ => some (Plain.argTy ⟨i,j⟩).entry
  | .arg ⟨.indexed k,i,j⟩ => some (Indexed.argTy ⟨i,j,k⟩).entry
  | .recField ⟨.plain,i,j⟩ => some (Plain.recTy ⟨i,j⟩).entry
  | .recField ⟨.indexed k,i,j⟩ => some (Indexed.recTy ⟨i,j,k⟩).entry
  | .fold ⟨.plain,i,j⟩ l => some (Plain.foldTy ⟨i,j⟩ l).entry
  | .fold ⟨.indexed k,i,j⟩ l => some (Indexed.foldTy ⟨i,j,k⟩ l).entry
  | _ => none

def leadingLaw : IIR.Rule → Option Equation
  | .stop ⟨.plain,i,j⟩ l => some (Plain.Formals.stopLaw ⟨i,j⟩ l).equation
  | .stop ⟨.indexed k,i,j⟩ l => some (Indexed.Formals.stopLaw ⟨i,j,k⟩ l).equation
  | .arg ⟨.plain,i,j⟩ l => some (Plain.Formals.argLaw ⟨i,j⟩ l).equation
  | .arg ⟨.indexed k,i,j⟩ l => some (Indexed.Formals.argLaw ⟨i,j,k⟩ l).equation
  | .recField ⟨.plain,i,j⟩ l => some (Plain.Formals.recLaw ⟨i,j⟩ l).equation
  | .recField ⟨.indexed k,i,j⟩ l => some (Indexed.Formals.recLaw ⟨i,j,k⟩ l).equation
  | _ => none

def signed (p : Catalogue) : Catalogue where
  types s := (leadingType s).getD (p.types s)
  laws r := (leadingLaw r).getD (p.laws r)

def leading (p : Catalogue) := extend (signed p)

structure Core (d : Display) : Prop extends Ordinary d where
  plain : Plain.Laws d
  indexed : Indexed.Laws d

theorem hasCore (p : Catalogue) : Core (leading p).display where
  toOrdinary := extended (signed p)
  plain := {
    declaration _ := ⟨rfl,rfl⟩
    stop _ := ⟨rfl,rfl⟩
    arg _ := ⟨rfl,rfl⟩
    recField _ := ⟨rfl,rfl⟩
    scheme _ _ := ⟨rfl,rfl⟩
    endEq _ _ := ⟨rfl,rfl,rfl⟩
    argEq _ _ := ⟨rfl,rfl,rfl⟩
    recEq _ _ := ⟨rfl,rfl,rfl⟩ }
  indexed := {
    declaration _ := ⟨rfl,rfl⟩
    stop _ := ⟨rfl,rfl⟩
    arg _ := ⟨rfl,rfl⟩
    recField _ := ⟨rfl,rfl⟩
    scheme _ _ := ⟨rfl,rfl⟩
    endEq _ _ := ⟨rfl,rfl,rfl⟩
    argEq _ _ := ⟨rfl,rfl,rfl⟩
    recEq _ _ := ⟨rfl,rfl,rfl⟩ }

theorem leadingBefore (p : Catalogue) (s : IIR.Symbol) (e : leadingType s ≠ none) :
    ((leading p).types s).before (leading p).display := by
  have h := hasCore p
  cases s <;> first | exact False.elim (e rfl) | skip
  all_goals cases ‹IIR.Levels›
  all_goals cases ‹IIR.Shape›
  all_goals first
    | exact True.intro
    | exact h.plain.toSignature
    | exact h.indexed.toSignature
    | exact h.plain.toFields
    | exact h.indexed.toFields

theorem leadingBeforeLaw (p : Catalogue) (r : IIR.Rule) (e : leadingLaw r ≠ none) :
    ((leading p).laws r).before (leading p).display := by
  have h := hasCore p
  cases r <;> first | exact False.elim (e rfl) | skip
  all_goals cases ‹IIR.Levels›
  all_goals cases ‹IIR.Shape›
  all_goals first | exact h.plain.toFolds | exact h.indexed.toFolds

end GeneralIIR.Builder

/-! Uniform boundary and syntax checks for the extended signature prefix. -/
namespace GeneralIIR.Builder

theorem leadingErases (p : Catalogue) (s : IIR.Symbol) (e : leadingType s ≠ none) :
    ((leading p).display.type s).erase = s.type := by
  cases s <;> first | exact False.elim (e rfl) | skip
  all_goals cases ‹IIR.Levels›
  all_goals cases ‹IIR.Shape›
  all_goals rfl

theorem leadingLiteral (p : Catalogue) (r : IIR.Rule) (e : leadingLaw r ≠ none) :
    Literal ((leading p).laws r).law r := by
  cases r <;> first | exact False.elim (e rfl) | skip
  all_goals cases ‹IIR.Levels›
  all_goals cases ‹IIR.Shape›
  all_goals exact ⟨rfl,rfl,rfl⟩

theorem leadingReady (p : Catalogue)
    (symbols : ∀ s, ordinaryType s = none → leadingType s = none →
      (p.types s).before (leading p).display)
    (laws : ∀ r, ordinaryLaw r = none → leadingLaw r = none →
      (p.laws r).before (leading p).display) :
    (leading p).Ready := by
  constructor
  · intro s
    cases e : ordinaryType s with
    | some a => exact beforeType (signed p) s (by rw [e]; nofun)
    | none =>
      cases h : leadingType s with
      | some a => exact leadingBefore p s (by rw [h]; nofun)
      | none =>
        have eq : (leading p).types s = p.types s := by
          change (ordinaryType s).getD ((leadingType s).getD (p.types s)) = p.types s
          rw [e,h]; rfl
        rw [eq]
        exact symbols s e h
  · intro r
    cases e : ordinaryLaw r with
    | some a => exact beforeLaw (signed p) r (by rw [e]; nofun)
    | none =>
      cases h : leadingLaw r with
      | some a => exact leadingBeforeLaw p r (by rw [h]; nofun)
      | none =>
        have eq : (leading p).laws r = p.laws r := by
          change (ordinaryLaw r).getD ((leadingLaw r).getD (p.laws r)) = p.laws r
          rw [e,h]; rfl
        rw [eq]
        exact laws r e h

theorem leadingMatches (p : Catalogue)
    (symbols : ∀ s, ordinaryType s = none → leadingType s = none →
      (p.display.type s).erase = s.type)
    (laws : ∀ r, ordinaryLaw r = none → leadingLaw r = none →
      Literal (p.laws r).law r) :
    Matches (leading p).display := by
  have lit : ∀ r, Literal ((leading p).laws r).law r := by
    intro r
    cases e : ordinaryLaw r with
    | some a => exact beforeLiteral (signed p) r (by rw [e]; nofun)
    | none =>
      cases h : leadingLaw r with
      | some a => exact leadingLiteral p r (by rw [h]; nofun)
      | none =>
        have eq : (leading p).laws r = p.laws r := by
          change (ordinaryLaw r).getD ((leadingLaw r).getD (p.laws r)) = p.laws r
          rw [e,h]; rfl
        rw [eq]
        exact laws r e h
  refine ⟨?_,fun r => (lit r).1,fun r => (lit r).2.1,fun r => (lit r).2.2⟩
  intro s
  cases e : ordinaryType s with
  | some a => exact beforeErases (signed p) s (by rw [e]; nofun)
  | none =>
    cases h : leadingType s with
    | some a => exact leadingErases p s (by rw [h]; nofun)
    | none =>
      have eq : (leading p).types s = p.types s := by
        change (ordinaryType s).getD ((leadingType s).getD (p.types s)) = p.types s
        rw [e,h]; rfl
      change (((leading p).types s).type.code () []).erase = _
      rw [eq]
      exact symbols s e h

def emptyExtension : Catalogue where
  types _ := (level 0).entry
  laws _ := (Clause.mk (level 1) (level 0).name (level 0).name).equation

theorem standardPrefix : (leading emptyExtension).Ready :=
  leadingReady emptyExtension (fun _ _ _ => True.intro) (fun _ _ _ => True.intro)

end GeneralIIR.Builder

/-! Comparing two presentations of the very same annotated function.
All binder domains and bodies (including their own annotations) must
agree. Looking at a fresh *word* avoids expanding the context repeatedly. -/
namespace GeneralIIR.Builder
open Section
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

end GeneralIIR.Builder

/-! Data and decoding operations for ordinary signatures. The decoder
requires only the family, so it is available when forming the input
of the data constructor. -/
namespace GeneralIIR.Builder.Plain
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

theorem CoreFields (h : Includes H Core) : Includes H Fields := fun a => (h a).plain.toFields
theorem CoreSig (h : Includes H Core) : Includes H Signature := visible (CoreFields h)

def Params.universe (_p : Params E r) := TypeAt.U E r.data

def famBody (r : Rank) :=
  let p := formal Core r
  (p.sig (CoreSig id)).arrow p.universe

def famTy (r : Rank) := outer Core r (famBody r)

structure Families (d : Display) : Prop extends Core d where
  declared (r : Rank) : (famTy r).row (.fam r.cfg) d

def Params.base (p : Params E r) (h : Includes H Families)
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

def Params.family (p : Params E r) (h : Includes H Families)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Data E r := ⟨p,p.base h S⟩

def outSig (r : Rank) :=
  let p := formal Families r
  p.sig (CoreSig Families.toCore)

def outData (r : Rank) :=
  let q := (formal Families r).up (outSig r)
  q.family id (outSig r).var

def outBody (r : Rank) := (outSig r).pi (outData r).readType
def outTy (r : Rank) := outer Families r (outBody r)

structure Reading (d : Display) : Prop extends Families d where
  decoded (r : Rank) : (outTy r).row (.out r.cfg) d

structure Algebra (E : Stage H X) (r : Rank) where
  D : Data E r
  rules : Includes H Core
  out : Value D.readType

def Params.actual (p : Params E r) (h : Includes H Reading)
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

theorem exactData (r : Rank) :
    ((famTy r).code () []).erase = (IIR.Symbol.fam r.cfg).type ∧
    ((outTy r).code () []).erase = (IIR.Symbol.out r.cfg).type := ⟨rfl,rfl⟩

end GeneralIIR.Builder.Plain

/-! Data and decoding operations for indexed signatures. The decoder
requires only the family, so it is available when forming the input
of the data constructor. -/
namespace GeneralIIR.Builder.Indexed
variable {H J : Requirement} {X Y : Type} {E : Stage H X} {F : Stage J Y} {r : Rank}

theorem CoreFields (h : Includes H Core) : Includes H Fields := fun a => (h a).indexed.toFields
theorem CoreSig (h : Includes H Core) : Includes H Signature := visible (CoreFields h)

def Params.universe (p : Params E r) := p.I.family r.data

def famBody (r : Rank) :=
  let p := formal Core r
  (p.sig (CoreSig id)).arrow p.universe

def famTy (r : Rank) := outer Core r (famBody r)

structure Families (d : Display) : Prop extends Core d where
  declared (r : Rank) : (famTy r).row (.fam r.cfg) d

def Params.base (p : Params E r) (h : Includes H Families)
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

def Params.family (p : Params E r) (h : Includes H Families)
    (S : Value (p.sig (CoreSig (fun a => (h a).toCore)))) : Data E r := ⟨p,p.base h S⟩

def outSig (r : Rank) :=
  let p := formal Families r
  p.sig (CoreSig Families.toCore)

def outData (r : Rank) :=
  let q := (formal Families r).up (outSig r)
  q.family id (outSig r).var

def outBody (r : Rank) := (outSig r).pi (outData r).readType
def outTy (r : Rank) := outer Families r (outBody r)

structure Reading (d : Display) : Prop extends Families d where
  decoded (r : Rank) : (outTy r).row (.out r.cfg) d

structure Algebra (E : Stage H X) (r : Rank) where
  D : Data E r
  rules : Includes H Core
  out : Value D.readType

def Params.actual (p : Params E r) (h : Includes H Reading)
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

theorem exactData (r : Rank) :
    ((famTy r).code () []).erase = (IIR.Symbol.fam r.cfg).type ∧
    ((outTy r).code () []).erase = (IIR.Symbol.out r.cfg).type := ⟨rfl,rfl⟩

end GeneralIIR.Builder.Indexed

/-! Congruence and conversion for the open programming interface. -/
namespace GeneralIIR.Builder
open Section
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
  exact ⟨.pi A B⟩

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

end GeneralIIR.Builder

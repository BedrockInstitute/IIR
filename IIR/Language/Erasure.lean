module

public import IIR.Language.Displayed
public import IIR.Calculus.Coverage

@[expose] public section

set_option autoImplicit false

/-!
# Constants and open judgemental computation

A legal presentation gives actual derivation trees for all three
constituents of every equation. The law for data elimination does not
ask for a constructor-form signature. The `atSub` operation takes any
substitution into a context of use.
-/
namespace GeneralIIR

variable {d : Display} {Γ Δ Θ : Con d} {i j : Nat}

def Ty.onPath (A : Ty Δ i) {s t : Sub Γ Δ} (p : s.Path t) :
    (A.reindex s).Path (A.reindex t) :=
  .action A.formed p

def Tm.atSub {A : Ty Δ i} {x y : Tm A} (s : Sub Γ Δ) (p : x.Path y) :
    (x.reindex s).Path (y.reindex s) :=
  .reflSubst A.formed p s.formed

def Ty.actionId (A : Ty Γ i) : (A.reindex (Sub.id Γ)).Path A :=
  .actId A.formed

def Ty.actionComp (A : Ty Θ i) (s : Sub Δ Θ) (t : Sub Γ Δ) :
    ((A.reindex s).reindex t).Path (A.reindex (s.comp t)) :=
  .actComp A.formed s.formed t.formed

def Ty.universePath (s : Sub Γ Δ) (i : Nat) :
    ((Ty.U Δ i).reindex s).Path (Ty.U Γ i) :=
  .univSub i s.formed

def Ty.piPath (A : Ty Δ i) (B : Ty A.ext j) (s : Sub Γ Δ) :
    ((A.pi B).reindex s).Path ((A.reindex s).pi (B.reindex (s.up A))) :=
  .piSub A.formed B.formed s.formed

def Ty.lamPath (A : Ty Δ i) (B : Ty A.ext j) (t : Tm B) (s : Sub Γ Δ) :
    (((A.lam B t).reindex s).cast (A.piPath B s)).Path
      ((A.reindex s).lam (B.reindex (s.up A)) (t.reindex (s.up A))) :=
  .convert (.lamSub A.formed B.formed t.formed s.formed) (A.piPath B s)

structure Side (d : Display) (r : IIR.Rule) where
  level : Nat
  typ : Tree d (.ty [] (d.lawType r) level)
  lhs : Tree d (.has [] (d.lhs r) (d.lawType r))
  rhs : Tree d (.has [] (d.rhs r) (d.lawType r))

structure Legal (d : Display) where
  declaration (s : IIR.Symbol) : Tree d (.ty [] (d.type s) (d.level s))
  computation (r : IIR.Rule) : Side d r

def Legal.declared (h : Legal d) (s : IIR.Symbol) : Ty (.nil d) (d.level s) :=
  ⟨_,h.declaration s⟩

def Legal.name (h : Legal d) (Γ : Con d) (s : IIR.Symbol) :
    Tm ((h.declared s).reindex (.nil Γ)) :=
  ⟨.const s,.constant s Γ.formed (h.declaration s)⟩

def Legal.namePath (h : Legal d) (s : IIR.Symbol) (τ : Sub Γ Δ) :
    (((h.name Δ s).reindex τ).cast
      (((h.declared s).actionComp (.nil Δ) τ).trans
        ((h.declared s).onPath (s := (Sub.nil Δ).comp τ) (t := .nil Γ)
          (.unique ((Sub.nil Δ).comp τ).formed)))).Path (h.name Γ s) :=
  .constSub s Γ.formed τ.formed (h.declaration s)

namespace Side
variable {r : IIR.Rule}

def target (c : Side d r) : Ty (.nil d) c.level := ⟨_,c.typ⟩
def before (c : Side d r) : Tm c.target := ⟨_,c.lhs⟩
def after (c : Side d r) : Tm c.target := ⟨_,c.rhs⟩

def equation (c : Side d r) : c.before.Path c.after :=
  .compute r c.typ c.lhs c.rhs

def opened (c : Side d r) (Γ : Con d) :
    (c.before.reindex (.nil Γ)).Path (c.after.reindex (.nil Γ)) :=
  Tm.atSub (x := c.before) (y := c.after) (.nil Γ) c.equation

def atSub (c : Side d r) (τ : Sub Γ Δ) :
    ((c.before.reindex (.nil Δ)).reindex τ).Path ((c.after.reindex (.nil Δ)).reindex τ) :=
  Tm.atSub (x := c.before.reindex (.nil Δ)) (y := c.after.reindex (.nil Δ))
    τ (c.opened Δ)

end Side

def Legal.openData (h : Legal d) (r : IIR.Levels) (l : Nat) (τ : Sub Γ Δ) :=
  ((h.computation (.out r)).atSub τ, (h.computation (.elim r l)).atSub τ)

end GeneralIIR

/-! A marked presentation uses a fixed signature, fixed computations and
a fixed family of target types. All the internal judgements are generated
independently of their comparison with an unannotated syntax. -/
namespace GeneralIIR

structure Language where
  display : Display
  legal : Legal display
  target : SetLogic.PR 2 → Ty (.nil display) 0

def Language.proves (L : Language) (q : SetLogic.PR 2) := Nonempty (Tm (L.target q))

end GeneralIIR

/-! Forgetting the data on a displayed inference tree preserves its
judgement, also when the signature is neutral. -/
namespace GeneralIIR
open IIR

variable {d : Display}

private theorem constType (m : Matches d) {Γ : Ctx} (c : Deriv (.ctx Γ Γ)) (s : Symbol) :
    ∃ i, Deriv (.tm Γ s.type (d.localType s).erase (.U i)) := by
  obtain ⟨i,e⟩ := Script.stableType c .empty (.terminal c) s
  unfold Display.localType
  rw [erase_pull, m.declaration]
  exact ⟨i,e.sym⟩

theorem Tree.erase (m : Matches d) {g : Cell} (p : Tree d g) : Deriv g.erase := by
  induction p with
  | empty => exact .empty
  | extend _ _ h a => exact .extend h a
  | contextSymm _ h => exact .symCtx h
  | contextTrans _ _ h k => exact .transCtx h k
  | arrowSymm _ h => exact .symSub h
  | arrowTrans _ _ h k => exact .transSub h k
  | symm _ p => exact .sym p
  | trans _ _ p q => exact .trans p q
  | changeEnds _ _ _ c e p => exact .convSub c e p
  | changeBase _ _ c p => exact .convCtx c p
  | convert _ _ p a => exact .conv p a
  | terminal _ h => exact .terminal h
  | unique _ p => exact .unique p
  | identity _ h => exact .identity h
  | comp _ _ _ _ p q => exact .comp p q
  | leftId _ p => exact .leftId p
  | rightId _ p => exact .rightId p
  | assoc _ _ _ p q r => exact .assoc p q r
  | weaken _ a => exact .wk a
  | last _ a => exact .last a
  | snoc _ _ _ a p t => exact .snoc (Deriv.left a) p t
  | first _ _ _ a p t => exact .first a p t
  | second _ _ _ a p t => exact .second a p t
  | snocComp _ _ _ _ a p t q => exact .snocComp a p t q
  | snocId _ a => exact .snocId a
  | subst _ _ _ _ _ _ p q => exact .subst p q
  | substId _ p => exact .substId p
  | substComp _ _ _ _ _ p q r => exact .substComp p q r
  | univ i _ p => exact .univ i p
  | univSub i _ p => exact .univSub i p
  | pi _ _ a b => exact .pi a b
  | piSub _ _ _ a b p => exact .piSub a b p
  | lam _ _ _ a b t => exact .lam (Deriv.left a) (Deriv.left b) t
  | app _ _ _ _ _ _ f t => exact .app f t
  | beta _ _ _ _ a b t u => exact .beta a b t u
  | eta _ _ _ _ _ f => exact .eta f
  | lamSub _ _ _ _ a b t s => exact .lamSub a b t s
  | constant s _ _ c _ =>
    obtain ⟨_,e⟩ := constType m c s
    exact .conv (.declared s c) e
  | constSub s _ _ _ c p _ =>
    obtain ⟨_,e⟩ := constType m c s
    exact .conv (.constSub s p) e
  | compute r _ _ _ _ _ _ =>
    change Deriv (.tm [] (d.lhs r).erase (d.rhs r).erase (d.lawType r).erase)
    rw [m.source,m.target,m.result]
    exact .computation r .empty

end GeneralIIR

/-! The upper bound uses the same program, even without linearity. -/
namespace GeneralIIR
open SetLogic

structure Standard (L : Language) : Prop extends Matches L.display where
  program (q) : (L.target q).code.erase = IIR.AccAll q

variable {L : Language} {q : PR 2}

theorem Standard.erase (h : Standard L) (x : Tm (L.target q)) :
    IIR.Deriv (.has [] x.code.erase (IIR.AccAll q)) := by
  rw [← h.program]
  exact x.formed.erase h.toMatches

theorem Standard.forget (h : Standard L) (p : L.proves q) : IIR.Proves q := by
  obtain ⟨x⟩ := p
  exact ⟨_, h.erase x⟩

/-- This direction uses only the set interpretation of the erased derivation. -/
theorem rawUpper {q : SetLogic.PR 2} (h : IIR.Proves q) :
    SetLogic.Provable IIR.RecursiveMahlo.external (SetLogic.PR.WF q) :=
  IIR.RecursiveMahlo.from_bundle (IIR.bundleProof h)

theorem Standard.upper (h : Standard L) (p : L.proves q) :
    Provable IIR.RecursiveMahlo.external (PR.WF q) :=
  rawUpper (h.forget p)

end GeneralIIR

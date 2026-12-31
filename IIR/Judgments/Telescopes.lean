module

public import IIR.Constructors.Substitutions
public import IIR.Judgments.WellFormedness

@[expose] public section

set_option autoImplicit false

/-!
The same word at the same base has a unique displayed type up to a
typed path. This also applies to the target of a substitution. The proof
uses no normalization, consistency assumption or injectivity of products.
-/
namespace GeneralIIR.Anchor
variable {d : Display} {Γ Δ Θ : Context} {t u A B : Term} {i j : Nat} {σ : Arr}

def Weighed (d : Display) : Cell → Type
  | .context .. => Unit
  | .arrow Γ σ τ Δ => Reaches d Γ σ Δ × Reaches d Γ τ Δ
  | .term Γ t u A => Checks d Γ t A × Checks d Γ u A

def diag {α : Type} (a : α) : α × α := ⟨a,a⟩

def atId : Reaches d Γ .id Γ := fun _ c => c.contextSymm
def atNil : Reaches d Γ .nil [] := fun _ _ => .empty
def compA {τ} (r : Reaches d Δ σ Θ) (p : Tree d (.ok Δ)) :
    Reaches d Γ (.comp Δ σ τ) Θ := fun _ _ => r p

def atLam (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j)) :
    Checks d Γ (.lam A B t) (.pi A B) := fun _ _ => ⟨_,.pi a b⟩

def atUni (c : Tree d (.ok Γ)) : Checks d Γ (.U i) (.U (i+1)) :=
  fun _ _ => ⟨_,.univ _ c⟩

def atPairQ (a : Tree d (.ty Δ A i)) (s : Tree d (.map Γ σ Δ))
    (v : Tree d (.has Γ t (pull Δ i A σ))) :
    Checks d Γ (.sub (A :: Δ) (pull Δ i A .p) .q (.snoc A σ t)) (pull Δ i A σ) :=
  let p := Tree.weaken a
  let q := Tree.snoc a s v
  (atSub (Tree.action a p) q).adjust
    ((Tree.actComp a p q).trans (.action a (.first a s v)))

def atSymbol {s} (a : Tree d (.ty [] (d.type s) (d.level s)))
    (h : Tree d (.map Γ σ Δ)) :
    Checks d Γ (.sub Δ (d.localType s) (.const s) σ) (d.localType s) :=
  let n := Tree.terminal h.toCtx
  (atSub (.action a n) h).adjust
    ((Tree.actComp a n h).trans (.action a (.unique (.comp h.toCtx n h))))

def classify {g : Cell} : Tree d g → Weighed d g
  | .empty | .extend _ _ | .contextSymm _ | .contextTrans _ _ => ()
  | .arrowSymm p | .symm p => let h := classify p; ⟨h.2,h.1⟩
  | .arrowTrans p q | .trans p q => ⟨(classify p).1,(classify q).2⟩
  | .changeEnds a b h => ⟨Reaches.move (classify h).1 a b, Reaches.move (classify h).2 a b⟩
  | .changeBase c h => ⟨Checks.move (classify h).1 c, Checks.move (classify h).2 c⟩
  | .convert h e => ⟨Checks.adjust (classify h).1 e, Checks.adjust (classify h).2 e⟩
  | .terminal _ => diag atNil
  | .unique h => ⟨(classify h).1, atNil⟩
  | .identity _ => diag atId
  | .comp c p _ => ⟨compA (classify p).1 c.firstCtx, fun _ _ => (classify p).2 c⟩
  | .leftId h => ⟨compA atId h.toCtx,(classify h).1⟩
  | .rightId h => ⟨compA (classify h).1 h.fromCtx,(classify h).1⟩
  | .assoc h _ _ =>
      ⟨fun _ _ => (classify h).1 h.fromCtx,fun _ _ => (classify h).1 h.fromCtx⟩
  | .weaken a => diag (atP a)
  | .last a => diag (atQ a)
  | .snoc a h _ =>
      ⟨atPair a.left (classify h).1,
       Reaches.move (atPair a.right (classify h).2) h.fromCtx (.extend h.toCtx a.symm)⟩
  | .first _ s _ => ⟨fun _ _ => s.toCtx,(classify s).1⟩
  | .second a s v => ⟨atPairQ a s v,(classify v).1⟩
  | .snocComp a p _ q =>
      ⟨compA (atPair a (classify p).1) q.toCtx,atPair a (compA (classify p).1 q.toCtx)⟩
  | .snocId a => ⟨atPair a (atP a),atId⟩
  | .subst c a _ s => ⟨atSub a.left s.firstMap, subBoth c a s⟩
  | .substId h => ⟨Checks.adjust (atSub h.typeOf (.identity h.base)) h.typeOf.actId,(classify h).1⟩
  | .substComp a _ s r =>
      ⟨Checks.adjust (atSub (.action a s) r) (a.actComp s r),atSub a (.comp s.fromCtx s r)⟩
  | .univ _ c => diag (atUni c)
  | .univSub _ s => ⟨Checks.adjust (atSub (.univ _ s.toCtx) s) (.univSub _ s), atUni s.fromCtx⟩
  | .pi a b => ⟨atPi a.left b.left,atPi a.right (.changeBase (.extend a.base a) b.right)⟩
  | .piSub a b s =>
      ⟨Checks.adjust (atSub (.univ _ s.toCtx) s) (.univSub _ s),
       atPi (.action a s) (.action b (.lifted a s))⟩
  | .lam a b _ =>
      ⟨atLam a.left b.left, Checks.adjust (atLam a.right (.changeBase (.extend a.base a) b.right))
        (Tree.pi a b).symm⟩
  | .app a b _ h => ⟨atApp a.left b.left h.left,appBoth a b h⟩
  | .beta a b _ v => ⟨atApp a b v,atSub b (.argument a v)⟩
  | .eta a b h => ⟨atLam a b,(classify h).1⟩
  | .lamSub a b _ s =>
      ⟨atSub (.pi a b) s,
        Checks.adjust (atLam (.action a s) (.action b (.lifted a s))) (Tree.piSub a b s).symm⟩
  | .constant _ c a => diag (localSymbol c a)
  | .constSub _ c s a => ⟨atSymbol a s,localSymbol c a⟩
  | .compute _ _ p q => ⟨(classify p).1,(classify q).1⟩

def synthesized (h : Tree d (.term Γ t u A)) :
    Tree d (.term Γ (guess d Γ t) A (.U (Grade.height d Γ t))) := by
  obtain ⟨i,e⟩ := (classify h).1 h.base
  rw [Grade.unique h.typeOf e.right]
  exact e

def coherent (p : Tree d (.has Γ t A)) (q : Tree d (.has Γ t B)) :
    Tree d (.term Γ A B (.U (Grade.height d Γ t))) :=
  (synthesized p).symm.trans (synthesized q)

def targets (p : Tree d (.map Γ σ Δ)) (q : Tree d (.map Γ σ Θ)) :
    Tree d (.context Δ Θ) :=
  ((classify p).1 p.fromCtx).contextSymm.contextTrans ((classify q).1 q.fromCtx)

end GeneralIIR.Anchor

/-!
Unary application is substitution-natural and has the expected computation
at an argument. The first two equations of the isomorphism are in Intrinsic.
The final two maps move between an arbitrary open equation and its closure.
-/
namespace GeneralIIR
variable {d : Display} {Γ Δ : Con d} {i j : Nat}

def Ty.openPath (A : Ty Γ i) (B : Ty A.ext j) {f g : Tm (A.pi B)} (r : f.Path g) :
    (A.openFn B f).Path (A.openFn B g) :=
  .atLast A.formed B.formed r

def Ty.appOpen (A : Ty Γ i) (B : Ty A.ext j) (f : Tm (A.pi B)) (u : Tm A) :
    (A.app B f u).Path ((A.openFn B f).reindex u.section) :=
  (Tree.app A.formed B.formed (A.eta B f).symm u.formed).trans
    (A.beta B (A.openFn B f) u)

def Ty.openNatural (A : Ty Δ i) (B : Ty A.ext j) (f : Tm (A.pi B)) (σ : Sub Γ Δ) :
    ((A.openFn B f).reindex (σ.up A)).Path
      ((A.reindex σ).openFn (B.reindex (σ.up A)) ((f.reindex σ).cast (A.piPath B σ))) :=
  let a := A.reindex σ
  let b := B.reindex (σ.up A)
  let u := (A.openFn B f).reindex (σ.up A)
  let e := (A.lamPath B (A.openFn B f) σ).symm.trans
    ((Tree.reflSubst (A.pi B).formed (A.eta B f) σ.formed).convert (A.piPath B σ))
  (a.openLam b u).symm.trans (.atLast a.formed b.formed e)

def Ty.closePath (A : Ty Γ i) (B : Ty A.ext j) (t u : Tm B) (r : t.Path u) :
    (A.lam B t).Path (A.lam B u) :=
  .lam A.formed B.formed r

def Ty.reopen (A : Ty Γ i) (B : Ty A.ext j) (t u : Tm B)
    (r : (A.lam B t).Path (A.lam B u)) : t.Path u :=
  ((A.openLam B t).symm.trans (.atLast A.formed B.formed r)).trans (A.openLam B u)

def Ty.extensional (A : Ty Γ i) (B : Ty A.ext j) (f g : Tm (A.pi B))
    (h : (A.openFn B f).Path (A.openFn B g)) : f.Path g :=
  ((A.eta B f).symm.trans (A.closePath B _ _ h)).trans (A.eta B g)

/-- The Russell cast commutes with substitution at the term code level.
The displayed universe equation is required for the type of the left side. -/
def Ty.russell (A : Ty Δ i) (σ : Sub Γ Δ) :
    ((A.name.reindex σ).cast (Ty.universePath σ i)).Path (A.reindex σ).name :=
  Tree.action A.formed σ.formed

end GeneralIIR

/-!
Application at the last variable respects all the displayed parameters.
In particular the domain in the lifting and both contexts of the
substitution in the codomain may change in one step.
-/
namespace GeneralIIR.Tree
variable {d : Display} {Γ : Context} {A A' B B' f g u : Term} {i j : Nat}

def lastAcross (a : Tree d (.term Γ A A' (.U i))) (b : Tree d (.term (A :: Γ) B B' (.U j)))
    (z : Tree d (.term Γ f g (.pi A B))) :
    Tree d (.term (A :: Γ) (applyLast Γ i j A B f) (applyLast Γ i j A' B' g) B) :=
  let p := weaken a.left
  let c := extend a.base a
  let a₁ := action a p
  let p₁ := weaken a₁.left
  let u := comp c p p₁
  let q := (last a₁.left).convert (actComp a.left p p₁)
  let b₁ := Anchor.pullEquals c b (snoc a u q)
  let w := (subst a.base (pi a b) z p).convert (piSub a.left b.left p)
  (app a₁ b₁ w (last a.left)).convert (result a.left b.left)

def call (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j))
    (z : Tree d (.has Γ f (.pi A B))) (v : Tree d (.has Γ u A)) :
    Tree d (.term Γ (.app A B f u)
      (.sub (A :: Γ) B (applyLast Γ i j A B f) (.atArg A u)) (inst Γ j A B u)) :=
  (app a b (eta a b z).symm v).trans (beta a b (atLast a b z) v)

end GeneralIIR.Tree

/-! Mutual admissibility at every judgement, leaving the entire
labelled conclusion unchanged. The translations act on derivations
and make no use of any equality on their erasures. -/
namespace GeneralIIR
variable {d : Display} {g : Cell}

def Tree.unary {g : Cell} : Tree d g → Unary d g
  | .empty => .empty
  | .extend p q => .extend (unary p) (unary q)
  | .contextSymm p => .contextSymm (unary p)
  | .contextTrans p q => .contextTrans (unary p) (unary q)
  | .arrowSymm p => .arrowSymm (unary p)
  | .arrowTrans p q => .arrowTrans (unary p) (unary q)
  | .symm p => .symm (unary p)
  | .trans p q => .trans (unary p) (unary q)
  | .changeEnds p q t => .changeEnds (unary p) (unary q) (unary t)
  | .changeBase p q => .changeBase (unary p) (unary q)
  | .convert p q => .convert (unary p) (unary q)
  | .terminal p => .terminal (unary p)
  | .unique p => .unique (unary p)
  | .identity p => .identity (unary p)
  | .comp p q t => .comp (unary p) (unary q) (unary t)
  | .leftId p => .leftId (unary p)
  | .rightId p => .rightId (unary p)
  | .assoc p q t => .assoc (unary p) (unary q) (unary t)
  | .weaken p => .weaken (unary p)
  | .last p => .last (unary p)
  | .snoc p q t => .snoc (unary p) (unary q) (unary t)
  | .first p q t => .first (unary p) (unary q) (unary t)
  | .second p q t => .second (unary p) (unary q) (unary t)
  | .snocComp p q t y => .snocComp (unary p) (unary q) (unary t) (unary y)
  | .snocId p => .snocId (unary p)
  | .subst p q t y => .subst (unary p) (unary q) (unary t) (unary y)
  | .substId p => .substId (unary p)
  | .substComp p q t y => .substComp (unary p) (unary q) (unary t) (unary y)
  | .univ i p => .univ i (unary p)
  | .univSub i p => .univSub i (unary p)
  | .pi p q => .pi (unary p) (unary q)
  | .piSub p q t => .piSub (unary p) (unary q) (unary t)
  | .lam p q t => .lam (unary p) (unary q) (unary t)
  | .app p q t y => .app (unary p) (unary q) (unary t) (unary y)
  | .beta p q t y => .beta (unary p) (unary q) (unary t) (unary y)
  | .eta p q t => .eta (unary p) (unary q) (unary t)
  | .lamSub p q t y => .lamSub (unary p) (unary q) (unary t) (unary y)
  | .constant s p q => .constant s (unary p) (unary q)
  | .constSub s p q t => .constSub s (unary p) (unary q) (unary t)
  | .compute r p q t => .compute r (unary p) (unary q) (unary t)

def Unary.binary {g : Cell} : Unary d g → Tree d g
  | .empty => .empty
  | .extend p q => .extend (binary p) (binary q)
  | .contextSymm p => .contextSymm (binary p)
  | .contextTrans p q => .contextTrans (binary p) (binary q)
  | .arrowSymm p => .arrowSymm (binary p)
  | .arrowTrans p q => .arrowTrans (binary p) (binary q)
  | .symm p => .symm (binary p)
  | .trans p q => .trans (binary p) (binary q)
  | .changeEnds p q t => .changeEnds (binary p) (binary q) (binary t)
  | .changeBase p q => .changeBase (binary p) (binary q)
  | .convert p q => .convert (binary p) (binary q)
  | .terminal p => .terminal (binary p)
  | .unique p => .unique (binary p)
  | .identity p => .identity (binary p)
  | .comp p q t => .comp (binary p) (binary q) (binary t)
  | .leftId p => .leftId (binary p)
  | .rightId p => .rightId (binary p)
  | .assoc p q t => .assoc (binary p) (binary q) (binary t)
  | .weaken p => .weaken (binary p)
  | .last p => .last (binary p)
  | .snoc p q t => .snoc (binary p) (binary q) (binary t)
  | .first p q t => .first (binary p) (binary q) (binary t)
  | .second p q t => .second (binary p) (binary q) (binary t)
  | .snocComp p q t y => .snocComp (binary p) (binary q) (binary t) (binary y)
  | .snocId p => .snocId (binary p)
  | .subst p q t y => .subst (binary p) (binary q) (binary t) (binary y)
  | .substId p => .substId (binary p)
  | .substComp p q t y => .substComp (binary p) (binary q) (binary t) (binary y)
  | .univ i p => .univ i (binary p)
  | .univSub i p => .univSub i (binary p)
  | .pi p q => .pi (binary p) (binary q)
  | .piSub p q t => .piSub (binary p) (binary q) (binary t)
  | .lam p q t => .lam (binary p) (binary q) (binary t)
  | .openPi p q t => .lastAcross (binary p) (binary q) (binary t)
  | .openLam p q t => .unlam (binary p) (binary q) (binary t)
  | .abbrevCall p q t y _ => .call (binary p) (binary q) (binary t) (binary y)
  | .eta p q t => .eta (binary p) (binary q) (binary t)
  | .lamSub p q t y => .lamSub (binary p) (binary q) (binary t) (binary y)
  | .constant s p q => .constant s (binary p) (binary q)
  | .constSub s p q t => .constSub s (binary p) (binary q) (binary t)
  | .compute r p q t => .compute r (binary p) (binary q) (binary t)

theorem unary_iff_binary : Nonempty (Unary d g) ↔ Nonempty (Tree d g) :=
  ⟨fun ⟨p⟩ => ⟨p.binary⟩, fun ⟨q⟩ => ⟨q.unary⟩⟩

end GeneralIIR

/-!
Closure and re-opening of a law with any finite telescope of arguments.
No freshness operation on strings and no appeal to normal forms are needed.
-/
namespace GeneralIIR

def product : Context → Term → Term
  | [], B => B
  | A :: Γ, B => product Γ (.pi A B)

def abstraction : Context → Term → Term → Term
  | [], _, t => t
  | A :: Γ, B, t => abstraction Γ (.pi A B) (.lam A B t)

def Closure (Γ : Context) (t u B : Term) : Cell :=
  .term [] (abstraction Γ B t) (abstraction Γ B u) (product Γ B)

namespace Tree
variable {d : Display} {Γ : Context} {t u A B : Term} {i j : Nat}

def top (c : Tree d (.ok (A :: Γ))) :
    Tree d (.ty Γ A (Grade.height d Γ A).pred) :=
  (components c).2

def sealLaw {Γ : Context} {t u B : Term} (h : Tree d (.term Γ t u B)) : Tree d (Closure Γ t u B) := by
  cases Γ with
  | nil => exact h
  | cons A Γ =>
    exact sealLaw (Γ := Γ) (t := .lam A B t) (u := .lam A B u) (B := .pi A B)
      (.lam h.base.top h.typeOf h)
termination_by structural Γ

def openLaw {Γ : Context} {t u B : Term} (l : Tree d (.has Γ t B)) (r : Tree d (.has Γ u B))
    (k : Tree d (Closure Γ t u B)) : Tree d (.term Γ t u B) := by
  cases Γ with
  | nil => exact k
  | cons A Γ =>
    have a := l.base.top
    have b := l.typeOf
    have p := openLaw (.lam a b l) (.lam a b r) k
    exact ((unlam a b l).symm.trans (atLast a b p)).trans (unlam a b r)
termination_by structural Γ

theorem law_iff (l : Tree d (.has Γ t B)) (r : Tree d (.has Γ u B)) :
    Nonempty (Tree d (Closure Γ t u B)) ↔ Nonempty (Tree d (.term Γ t u B)) :=
  ⟨fun ⟨h⟩ => ⟨openLaw l r h⟩,fun ⟨h⟩ => ⟨h.sealLaw⟩⟩

end Tree
end GeneralIIR

/-!
Opening a closed law is reversible even when no formation judgements
for the bodies are supplied. The arguments are recovered from the tree
of the closed equation, not from either side's erasure.
-/
namespace GeneralIIR
namespace Expose
variable {d : Display} {Γ Δ : Context} {A B C t u : Term} {i j : Nat}

def Seen (d : Display) (Γ : Context) : Term → Type
  | .lam A B t => (Σ i, Tree d (.ty Γ A i)) ×
      (Σ j, Tree d (.ty (A :: Γ) B j)) × Tree d (.has (A :: Γ) t B)
  | _ => Unit

def relocate (c : Tree d (.context Γ Δ)) : Seen d Γ t → Seen d Δ t := by
  cases t
  all_goals try exact fun _ => ()
  intro h
  let p := Tree.extend c h.1.2
  exact ⟨⟨_,.changeBase c h.1.2⟩,⟨_,.changeBase p h.2.1.2⟩,.changeBase p h.2.2⟩

def Endpoints (d : Display) : Cell → Type
  | .term Γ t u _ => Seen d Γ t × Seen d Γ u
  | _ => Unit

def inspect {g : Cell} : Tree d g → Endpoints d g
  | .symm h => let s := inspect h; ⟨s.2,s.1⟩
  | .trans h k => ⟨(inspect h).1,(inspect k).2⟩
  | .changeBase c h => let s := inspect h; ⟨relocate c s.1,relocate c s.2⟩
  | .convert h _ => let s := inspect h; s
  | .second _ _ v | .substId v => ⟨(),(inspect v).1⟩
  | .lam a b h =>
      let p := Tree.extend a.base a
      ⟨⟨⟨_,a.left⟩,⟨_,b.left⟩,h.left⟩,
       ⟨⟨_,a.right⟩,⟨_,.changeBase p b.right⟩,.changeBase p (.convert h.right b)⟩⟩
  | .eta a b h => ⟨⟨⟨_,a⟩,⟨_,b⟩,Tree.atLast a b h⟩,(inspect h).1⟩
  | .lamSub a b h σ =>
      let σ' := Tree.lifted a σ
      ⟨(),⟨⟨_,.action a σ⟩,⟨_,.action b σ'⟩,Tree.reflSubst b h σ'⟩⟩
  | .compute _ _ p q => ⟨(inspect p).1,(inspect q).1⟩
  | .last _ | .subst _ _ _ _ | .substComp _ _ _ _ | .univ _ _
    | .univSub _ _ | .pi _ _ | .piSub _ _ _ | .app _ _ _ _
    | .beta _ _ _ _ | .constant _ _ _ | .constSub _ _ _ _ => ⟨(),()⟩
  | .empty | .extend _ _ | .contextSymm _ | .contextTrans _ _ |
    .arrowSymm _ | .arrowTrans _ _ | .changeEnds _ _ _ | .terminal _ |
    .unique _ | .identity _ | .comp _ _ _ | .leftId _ | .rightId _ |
    .assoc _ _ _ | .weaken _ | .snoc _ _ _ | .first _ _ _ |
    .snocComp _ _ _ _ | .snocId _ => ()

def openOne (k : Tree d (.term Γ (.lam A B t) (.lam A B u) (.pi A B))) :
    Tree d (.term (A :: Γ) t u B) :=
  let s := inspect k
  let a := s.1.1.2
  let b := s.1.2.1.2
  ((Tree.unlam a b s.1.2.2).symm.trans (Tree.atLast a b k)).trans (Tree.unlam a b s.2.2.2)

def openConverted (k : Tree d (.term Γ (.lam A B t) (.lam A B u) C)) :
    Tree d (.term (A :: Γ) t u B) :=
  let s := (inspect k).1
  openOne (k.convert (Anchor.coherent k.left (.lam s.1.2 s.2.1.2 s.2.2)))

end Expose

namespace Tree
variable {d : Display}

def peelLaw {Γ : Context} {t u B : Term} (k : Tree d (Closure Γ t u B)) :
    Tree d (.term Γ t u B) := by
  cases Γ with
  | nil => exact k
  | cons A Γ =>
      exact Expose.openOne (peelLaw (Γ := Γ) (t := .lam A B t) (u := .lam A B u)
        (B := .pi A B) k)
termination_by structural Γ

theorem full_iff {Γ : Context} {t u B : Term} :
    Nonempty (Tree d (Closure Γ t u B)) ↔ Nonempty (Tree d (.term Γ t u B)) :=
  ⟨fun ⟨k⟩ => ⟨peelLaw k⟩,fun ⟨k⟩ => ⟨sealLaw k⟩⟩

end Tree
end GeneralIIR

/-!
List explicitly the binders stripped at the surface of a computation.
Only matching domain and family labels can be stripped.
-/
namespace GeneralIIR
namespace Expose

structure Opened where
  ctx : Context
  result : Term
  left : Term
  right : Term

abbrev Opened.goal (w : Opened) := Cell.term w.ctx w.left w.right w.result

inductive Prefix : Nat → Term → Term → Term → Type where
  | here {C t u} : Prefix 0 C t u
  | more {n A B t u} : Prefix n B t u →
      Prefix (n+1) (.pi A B) (.lam A B t) (.lam A B u)

namespace Prefix
variable {d : Display} {Γ : Context} {n : Nat} {C t u : Term}

def strip : {n : Nat} → {C t u : Term} → Prefix n C t u → Context → Opened
  | _, C, t, u, .here, Γ => ⟨Γ,C,t,u⟩
  | _, _, _, _, .more (A := A) p, Γ => strip p (A :: Γ)

theorem length (p : Prefix n C t u) (Γ : Context) : (p.strip Γ).ctx.length = n + Γ.length := by
  induction p generalizing Γ with
  | here => exact (Nat.zero_add _).symm
  | more p ih =>
    rw [strip,ih,List.length_cons,Nat.add_succ,Nat.succ_add]

def opening {Γ : Context} {n : Nat} {C t u : Term} (p : Prefix n C t u) (k : Tree d (.term Γ t u C)) :
    Tree d (p.strip Γ).goal :=
  match p with
  | .here => k
  | .more p => opening p (openOne k)

def closing {Γ : Context} {n : Nat} {C t u : Term} (p : Prefix n C t u) (k : Tree d (p.strip Γ).goal) :
    Tree d (.term Γ t u C) := by
  cases p with
  | here => exact k
  | more p =>
    have k' := closing p k
    exact .lam k'.base.top k'.typeOf k'
termination_by structural p

def over (w : Opened) (Δ : Context) (σ : Arr) (j : Nat) :=
  Cell.term Δ (.sub w.ctx w.result w.left σ) (.sub w.ctx w.result w.right σ)
    (pull w.ctx j w.result σ)

def instantiate {Δ : Context} {σ : Arr} (p : Prefix n C t u) (k : Tree d (.term Γ t u C))
    (s : Tree d (.map Δ σ (p.strip Γ).ctx)) :
    Tree d (over (p.strip Γ) Δ σ (Grade.height d (p.strip Γ).ctx (p.strip Γ).left)) :=
  let h := p.opening k
  .reflSubst h.typeOf h s

end Prefix

def arity : IIR.Rule → Nat
  | .proj₁ .. | .proj₂ .. | .transport .. => 4
  | .surjective .. | .boolean .. => 3
  | .singleton .. => 1
  | .stop ⟨.plain,_,_⟩ _ => 6
  | .stop ⟨.indexed _,_,_⟩ _ => 8
  | .arg ⟨.plain,_,_⟩ _ => 7
  | .arg ⟨.indexed _,_,_⟩ _ => 8
  | .recField ⟨.plain,_,_⟩ _ => 7
  | .recField ⟨.indexed _,_,_⟩ _ => 9
  | .out ⟨.plain,_,_⟩ => 3
  | .out ⟨.indexed _,_,_⟩ => 5
  | .elim ⟨.plain,_,_⟩ _ => 5
  | .elim ⟨.indexed _,_,_⟩ _ => 7

abbrev Table (d : Display) :=
  ∀ r, Prefix (arity r) (d.lawType r) (d.lhs r) (d.rhs r)

end Expose
end GeneralIIR

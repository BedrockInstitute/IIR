module

public import IIR.Layers.Calibration

@[expose] public section

set_option autoImplicit false

/-!
# Displayed syntax for general IR and IIR

An application remembers both the domain and the dependent codomain.
An explicit substitution remembers the target context and its source type.
In a composite, the intermediate context is part of the expression.
All annotations are themselves recursively annotated.
The intrinsically typed interface is provided by the typing judgements.
-/
namespace GeneralIIR

mutual
  inductive Term where
    | U (i : Nat)
    | q
    | const (s : IIR.Symbol)
    | pi (A B : Term)
    | lam (A B body : Term)
    | app (A B fn arg : Term)
    | sub (Δ : List Term) (A t : Term) (σ : Arr)

  inductive Arr where
    | nil
    | id
    | p
    | comp (Δ : List Term) (σ τ : Arr)
    | snoc (A : Term) (σ : Arr) (t : Term)
end

abbrev Context := List Term

mutual
  def Term.erase : Term → IIR.Expr
    | .U i => .U i
    | .q => .q
    | .const s => .const s
    | .pi A B => .pi A.erase B.erase
    | .lam _ _ t => .lam t.erase
    | .app _ _ f t => .app f.erase t.erase
    | .sub _ _ t σ => .sub t.erase σ.erase

  def Arr.erase : Arr → IIR.Sub
    | .nil => .nil
    | .id => .id
    | .p => .p
    | .comp _ σ τ => .comp σ.erase τ.erase
    | .snoc _ σ t => .snoc σ.erase t.erase
end

def forget (Γ : Context) : IIR.Ctx := Γ.map Term.erase

@[simp] theorem forget_nil : forget [] = [] := rfl
@[simp] theorem forget_cons (A : Term) (Γ : Context) :
    forget (A :: Γ) = A.erase :: forget Γ := rfl

def Arr.lift (Γ : Context) (A : Term) (σ : Arr) : Arr :=
  .snoc A (.comp Γ σ .p) .q

def Arr.atArg (A t : Term) : Arr := .snoc A .id t

/-- The universe level of a type in the source is part of its pullback. -/
def pull (Δ : Context) (i : Nat) (A : Term) (σ : Arr) : Term :=
  .sub Δ (.U i) A σ

def inst (Γ : Context) (j : Nat) (A B t : Term) : Term :=
  pull (A :: Γ) j B (.atArg A t)

def applyLast (Γ : Context) (i j : Nat) (A B f : Term) : Term :=
  .app (pull Γ i A .p) (pull (A :: Γ) j B (.lift (A :: Γ) A .p))
    (.sub Γ (.pi A B) f .p) .q

@[simp] theorem erase_lift (Γ : Context) (A : Term) (σ : Arr) :
    (Arr.lift Γ A σ).erase = σ.erase.lift := rfl
@[simp] theorem erase_atArg (A t : Term) :
    (Arr.atArg A t).erase = .atArg t.erase := rfl
@[simp] theorem erase_pull (Δ : Context) (i : Nat) (A : Term) (σ : Arr) :
    (pull Δ i A σ).erase = A.erase.sub σ.erase := rfl
@[simp] theorem erase_inst (Γ : Context) (j : Nat) (A B t : Term) :
    (inst Γ j A B t).erase = B.erase.instantiate t.erase := rfl
@[simp] theorem erase_applyLast (Γ : Context) (i j : Nat) (A B f : Term) :
    (applyLast Γ i j A B f).erase = f.erase.applyLast := rfl

end GeneralIIR

/-!
# Symbols and typed laws

A presentation fixes one decorated declaration for every symbol and
one decorated closed law for every primitive equation. The unlabelled
specification fixes their shapes, with *no* reference to derivability.
The typing rules below will still require the actual formations.
-/
namespace GeneralIIR

structure Display where
  level : IIR.Symbol → Nat
  type : IIR.Symbol → Term
  lawType : IIR.Rule → Term
  lhs : IIR.Rule → Term
  rhs : IIR.Rule → Term

/-- The comparison with the published table is a syntactic condition.
No part of formation or judgemental equality consults this predicate. -/
structure Matches (d : Display) : Prop where
  declaration (s) : (d.type s).erase = s.type
  result (r) : (d.lawType r).erase = IIR.Write.run r.law.ty
  source (r) : (d.lhs r).erase = IIR.Write.run r.law.lhs
  target (r) : (d.rhs r).erase = IIR.Write.run r.law.rhs

/-- A declaration is closed. Its type in an arbitrary context is its
pullback along the unique map to the empty context. -/
def Display.localType (d : Display) (s : IIR.Symbol) :=
  pull [] (d.level s) (d.type s) .nil

inductive Cell where
  | context (Γ Δ : Context)
  | arrow (Γ : Context) (σ τ : Arr) (Δ : Context)
  | term (Γ : Context) (t u A : Term)

abbrev Cell.ok (Γ : Context) := context Γ Γ
abbrev Cell.map (Γ : Context) (σ : Arr) (Δ : Context) := arrow Γ σ σ Δ
abbrev Cell.has (Γ : Context) (t A : Term) := term Γ t t A
abbrev Cell.ty (Γ : Context) (A : Term) (i : Nat) := has Γ A (.U i)

def Cell.erase : Cell → IIR.Goal
  | .context Γ Δ => .ctx (forget Γ) (forget Δ)
  | .arrow Γ σ τ Δ => .sub (forget Γ) σ.erase τ.erase (forget Δ)
  | .term Γ t u A => .tm (forget Γ) t.erase u.erase A.erase

end GeneralIIR

/-!
# Displayed inference trees

The three sorts of paths are simultaneous. Their reflexive endpoints
form the three sorts of objects. Intermediates in transitivity are the
very same annotated trees on both sides. Congruence also changes the
displayed parameters, but each such change is justified by a path in
the appropriate context.

The rules in this file do not use an external typing relation.
-/
namespace GeneralIIR

inductive Tree (d : Display) : Cell → Type where
  | empty : Tree d (.ok [])
  | extend {Γ Δ A B i} :
      Tree d (.context Γ Δ) → Tree d (.term Γ A B (.U i)) →
      Tree d (.context (A :: Γ) (B :: Δ))
  | contextSymm {Γ Δ} : Tree d (.context Γ Δ) → Tree d (.context Δ Γ)
  | contextTrans {Γ Δ Θ} : Tree d (.context Γ Δ) → Tree d (.context Δ Θ) →
      Tree d (.context Γ Θ)
  | arrowSymm {Γ Δ σ τ} : Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ τ σ Δ)
  | arrowTrans {Γ Δ σ τ ρ} : Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ τ ρ Δ) →
      Tree d (.arrow Γ σ ρ Δ)
  | symm {Γ t u A} : Tree d (.term Γ t u A) → Tree d (.term Γ u t A)
  | trans {Γ t u v A} : Tree d (.term Γ t u A) → Tree d (.term Γ u v A) →
      Tree d (.term Γ t v A)
  | changeEnds {Γ Γ' Δ Δ' σ τ} :
      Tree d (.context Γ Γ') → Tree d (.context Δ Δ') →
      Tree d (.arrow Γ σ τ Δ) → Tree d (.arrow Γ' σ τ Δ')
  | changeBase {Γ Δ t u A} :
      Tree d (.context Γ Δ) → Tree d (.term Γ t u A) → Tree d (.term Δ t u A)
  | convert {Γ t u A B i} :
      Tree d (.term Γ t u A) → Tree d (.term Γ A B (.U i)) → Tree d (.term Γ t u B)

  | terminal {Γ} : Tree d (.ok Γ) → Tree d (.map Γ .nil [])
  | unique {Γ σ} : Tree d (.map Γ σ []) → Tree d (.arrow Γ σ .nil [])
  | identity {Γ} : Tree d (.ok Γ) → Tree d (.map Γ .id Γ)
  | comp {Γ Δ Δ' Θ σ τ ρ θ} :
      Tree d (.context Δ Δ') → Tree d (.arrow Δ σ τ Θ) → Tree d (.arrow Γ ρ θ Δ) →
      Tree d (.arrow Γ (.comp Δ σ ρ) (.comp Δ' τ θ) Θ)
  | leftId {Γ Δ σ} : Tree d (.map Γ σ Δ) →
      Tree d (.arrow Γ (.comp Δ .id σ) σ Δ)
  | rightId {Γ Δ σ} : Tree d (.map Γ σ Δ) →
      Tree d (.arrow Γ (.comp Γ σ .id) σ Δ)
  | assoc {Γ Δ Θ Ξ σ τ ρ} :
      Tree d (.map Θ σ Ξ) → Tree d (.map Δ τ Θ) → Tree d (.map Γ ρ Δ) →
      Tree d (.arrow Γ (.comp Δ (.comp Θ σ τ) ρ) (.comp Θ σ (.comp Δ τ ρ)) Ξ)
  | weaken {Γ A i} : Tree d (.ty Γ A i) → Tree d (.map (A :: Γ) .p Γ)
  | last {Γ A i} : Tree d (.ty Γ A i) →
      Tree d (.has (A :: Γ) .q (pull Γ i A .p))
  | snoc {Γ Δ A A' i σ τ t u} :
      Tree d (.term Δ A A' (.U i)) → Tree d (.arrow Γ σ τ Δ) →
      Tree d (.term Γ t u (pull Δ i A σ)) →
      Tree d (.arrow Γ (.snoc A σ t) (.snoc A' τ u) (A :: Δ))
  | first {Γ Δ A i σ t} :
      Tree d (.ty Δ A i) → Tree d (.map Γ σ Δ) → Tree d (.has Γ t (pull Δ i A σ)) →
      Tree d (.arrow Γ (.comp (A :: Δ) .p (.snoc A σ t)) σ Δ)
  | second {Γ Δ A i σ t} :
      Tree d (.ty Δ A i) → Tree d (.map Γ σ Δ) → Tree d (.has Γ t (pull Δ i A σ)) →
      Tree d (.term Γ (.sub (A :: Δ) (pull Δ i A .p) .q (.snoc A σ t)) t (pull Δ i A σ))
  | snocComp {Γ Δ Θ A i σ τ t} :
      Tree d (.ty Θ A i) → Tree d (.map Δ σ Θ) → Tree d (.has Δ t (pull Θ i A σ)) →
      Tree d (.map Γ τ Δ) →
      Tree d (.arrow Γ (.comp Δ (.snoc A σ t) τ)
        (.snoc A (.comp Δ σ τ) (.sub Δ (pull Θ i A σ) t τ)) (A :: Θ))
  | snocId {Γ A i} :
      Tree d (.ty Γ A i) → Tree d (.arrow (A :: Γ) (.snoc A .p .q) .id (A :: Γ))

  | subst {Γ Δ Δ' A A' i t u σ τ} :
      Tree d (.context Δ Δ') → Tree d (.term Δ A A' (.U i)) →
      Tree d (.term Δ t u A) → Tree d (.arrow Γ σ τ Δ) →
      Tree d (.term Γ (.sub Δ A t σ) (.sub Δ' A' u τ) (pull Δ i A σ))
  | substId {Γ A t} :
      Tree d (.has Γ t A) → Tree d (.term Γ (.sub Γ A t .id) t A)
  | substComp {Γ Δ Θ A i σ τ t} :
      Tree d (.ty Θ A i) → Tree d (.has Θ t A) → Tree d (.map Δ σ Θ) → Tree d (.map Γ τ Δ) →
      Tree d (.term Γ (.sub Δ (pull Θ i A σ) (.sub Θ A t σ) τ)
        (.sub Θ A t (.comp Δ σ τ)) (pull Θ i A (.comp Δ σ τ)))
  | univ {Γ} (i : Nat) : Tree d (.ok Γ) → Tree d (.ty Γ (.U i) (i+1))
  | univSub {Γ Δ σ} (i : Nat) :
      Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (.sub Δ (.U (i+1)) (.U i) σ) (.U i) (.U (i+1)))
  | pi {Γ A A' B B' i j} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term Γ (.pi A B) (.pi A' B') (.U (max i j)))
  | piSub {Γ Δ A B i j σ} :
      Tree d (.ty Δ A i) → Tree d (.ty (A :: Δ) B j) → Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (pull Δ (max i j) (.pi A B) σ)
        (.pi (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))) (.U (max i j)))

  | lam {Γ A A' B B' i j t u} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term (A :: Γ) t u B) →
      Tree d (.term Γ (.lam A B t) (.lam A' B' u) (.pi A B))
  | app {Γ A A' B B' i j f g t u} :
      Tree d (.term Γ A A' (.U i)) → Tree d (.term (A :: Γ) B B' (.U j)) →
      Tree d (.term Γ f g (.pi A B)) → Tree d (.term Γ t u A) →
      Tree d (.term Γ (.app A B f t) (.app A' B' g u) (inst Γ j A B t))
  | beta {Γ A B i j t u} :
      Tree d (.ty Γ A i) → Tree d (.ty (A :: Γ) B j) →
      Tree d (.has (A :: Γ) t B) → Tree d (.has Γ u A) →
      Tree d (.term Γ (.app A B (.lam A B t) u)
        (.sub (A :: Γ) B t (.atArg A u)) (inst Γ j A B u))
  | eta {Γ A B i j f} :
      Tree d (.ty Γ A i) → Tree d (.ty (A :: Γ) B j) → Tree d (.has Γ f (.pi A B)) →
      Tree d (.term Γ (.lam A B (applyLast Γ i j A B f)) f (.pi A B))
  | lamSub {Γ Δ A B i j t σ} :
      Tree d (.ty Δ A i) → Tree d (.ty (A :: Δ) B j) → Tree d (.has (A :: Δ) t B) →
      Tree d (.map Γ σ Δ) →
      Tree d (.term Γ (.sub Δ (.pi A B) (.lam A B t) σ)
        (.lam (pull Δ i A σ) (pull (A :: Δ) j B (.lift Γ A σ))
          (.sub (A :: Δ) B t (.lift Γ A σ))) (pull Δ (max i j) (.pi A B) σ))

  | constant {Γ} (s : IIR.Symbol) : Tree d (.ok Γ) → Tree d (.ty [] (d.type s) (d.level s)) →
      Tree d (.has Γ (.const s) (d.localType s))
  | constSub {Γ Δ σ} (s : IIR.Symbol) :
      Tree d (.ok Γ) → Tree d (.map Γ σ Δ) → Tree d (.ty [] (d.type s) (d.level s)) →
      Tree d (.term Γ (.sub Δ (d.localType s) (.const s) σ) (.const s) (d.localType s))
  | compute {i} (r : IIR.Rule) :
      Tree d (.ty [] (d.lawType r) i) →
      Tree d (.has [] (d.lhs r) (d.lawType r)) →
      Tree d (.has [] (d.rhs r) (d.lawType r)) →
      Tree d (.term [] (d.lhs r) (d.rhs r) (d.lawType r))

end GeneralIIR

/-! The endpoints of a displayed judgement are themselves available, with
their full annotations and no choice of a derivation made by the metatheory. -/
namespace GeneralIIR.Tree

variable {d : Display} {Γ Δ : Context} {σ τ : Arr} {t u A : Term}

def left (p : Tree d (.term Γ t u A)) : Tree d (.has Γ t A) := p.trans p.symm
def right (p : Tree d (.term Γ t u A)) : Tree d (.has Γ u A) := p.symm.trans p
def firstMap (p : Tree d (.arrow Γ σ τ Δ)) : Tree d (.map Γ σ Δ) := p.arrowTrans p.arrowSymm
def secondMap (p : Tree d (.arrow Γ σ τ Δ)) : Tree d (.map Γ τ Δ) := p.arrowSymm.arrowTrans p
def firstCtx (p : Tree d (.context Γ Δ)) : Tree d (.ok Γ) := p.contextTrans p.contextSymm
def secondCtx (p : Tree d (.context Γ Δ)) : Tree d (.ok Δ) := p.contextSymm.contextTrans p

def Ends (d : Display) : Cell → Type
  | .context Γ Δ | .arrow Γ _ _ Δ => Tree d (.ok Γ) × Tree d (.ok Δ)
  | .term Γ _ _ _ => Tree d (.ok Γ)

def ends {g : Cell} : Tree d g → Ends d g
  | .empty => ⟨.empty,.empty⟩
  | .extend c a => ⟨.extend c.firstCtx a.left,.extend c.secondCtx (.changeBase c a.right)⟩
  | .contextSymm v => ⟨v.secondCtx,v.firstCtx⟩
  | .contextTrans p q => ⟨p.firstCtx,q.secondCtx⟩
  | .arrowSymm p | .symm p | .unique p | .leftId p | .rightId p | .substId p => let a := ends p; a
  | .arrowTrans p _ | .trans p _ | .convert p _ => let a := ends p; a
  | .changeEnds p q _ => ⟨p.secondCtx,q.secondCtx⟩
  | .changeBase p _ => p.secondCtx
  | .terminal c => ⟨c,.empty⟩
  | .identity c => ⟨c,c⟩
  | .comp _ p q | .assoc p _ q => ⟨(ends q).1,(ends p).2⟩
  | .weaken a => ⟨.extend (ends a) a,ends a⟩
  | .last a => .extend (ends a) a
  | .snoc a q _ => ⟨(ends q).1,.extend (ends a) a.left⟩
  | .first _ p _ | .second _ _ p => let a := ends p; a
  | .snocComp a _ _ q => ⟨(ends q).1,.extend (ends a) a⟩
  | .snocId a => ⟨.extend (ends a) a,.extend (ends a) a⟩
  | .subst _ _ _ p | .substComp _ _ _ p => (ends p).1
  | .univ _ c | .constant _ c _ => c
  | .univSub _ p | .constSub _ _ p _ => (ends p).1
  | .pi p _ | .lam p _ _ | .app p _ _ _ | .beta p _ _ _ | .eta p _ _ => let a := ends p; a
  | .piSub _ _ q | .lamSub _ _ _ q => (ends q).1
  | .compute _ _ _ _ => .empty

def base (t : Tree d (.term Γ t u A)) : Tree d (.ok Γ) := t.ends
def fromCtx (s : Tree d (.arrow Γ σ τ Δ)) : Tree d (.ok Γ) := s.ends.1
def toCtx (s : Tree d (.arrow Γ σ τ Δ)) : Tree d (.ok Δ) := s.ends.2

end GeneralIIR.Tree

/-! Lifting a substitution through a binder requires changing the displayed
source type of the outer substitution. This step uses a universe equation,
not a judgement about the erasures of the two annotations. -/
namespace GeneralIIR.Tree

variable {d : Display} {Γ Δ Θ : Context} {σ τ : Arr} {i j : Nat} {t u A B : Term}

def action (a : Tree d (.term Δ A B (.U i))) (s : Tree d (.arrow Γ σ τ Δ)) :
    Tree d (.term Γ (pull Δ i A σ) (pull Δ i B τ) (.U i)) :=
  (subst s.toCtx (univ i s.toCtx) a s).convert (univSub i s.firstMap)

def actId (a : Tree d (.ty Γ A i)) :
    Tree d (.term Γ (pull Γ i A .id) A (.U i)) :=
  substId a

def actComp (a : Tree d (.ty Θ A i)) (s : Tree d (.map Δ σ Θ)) (r : Tree d (.map Γ τ Δ)) :
    Tree d (.term Γ (pull Δ i (pull Θ i A σ) τ) (pull Θ i A (.comp Δ σ τ)) (.U i)) :=
  let correct := subst s.fromCtx (univSub i s).symm (action a s) r
  let first := correct.convert (univSub i r)
  let second := (substComp (univ i s.toCtx) a s r).convert
    (univSub i (comp s.fromCtx s r))
  first.trans second

def lifted (a : Tree d (.ty Δ A i)) (s : Tree d (.map Γ σ Δ)) :
    Tree d (.map (pull Δ i A σ :: Γ) (.lift Γ A σ) (A :: Δ)) :=
  let p := action a s
  let t := weaken p
  snoc a (comp s.fromCtx s t) ((last p).convert (actComp a s t))

def argument (a : Tree d (.ty Γ A i)) (x : Tree d (.has Γ t A)) :
    Tree d (.map Γ (.atArg A t) (A :: Γ)) :=
  snoc a (identity a.base) (x.convert a.actId.symm)

def instantiate (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j))
    (x : Tree d (.has Γ t A)) : Tree d (.ty Γ (inst Γ j A B t) j) :=
  action b (argument a x)

def reflSubst (a : Tree d (.ty Δ A i)) (p : Tree d (.term Δ t u A))
    (s : Tree d (.map Γ σ Δ)) :
    Tree d (.term Γ (.sub Δ A t σ) (.sub Δ A u σ) (pull Δ i A σ)) :=
  subst s.toCtx a p s

end GeneralIIR.Tree

/-!
# Application at the last variable

The two corrections to variable and family annotations in `cancel`
are judgemental equalities. Matching the two `q` erasures alone would
leave one of these corrections unjustified.
-/
namespace GeneralIIR.Tree

variable {d : Display} {Γ : Context} {A B t f g : Term} {i j : Nat}

def cancel (a : Tree d (.ty Γ A i)) :
    Tree d (.arrow (A :: Γ)
      (.comp (pull Γ i A .p :: A :: Γ) (.lift (A :: Γ) A .p) (.atArg (pull Γ i A .p) .q))
      .id (A :: Γ)) :=
  let p := weaken a
  let b := action a p
  let u := weaken b
  let h := comp p.fromCtx p u
  let v := (last a).convert b.actId.symm
  let k := argument b (last a)
  let w := first b (identity p.fromCtx) v
  let z := (second b (identity p.fromCtx) v).convert b.actId
  let e := (assoc p u k).arrowTrans ((comp p.fromCtx p w).arrowTrans (rightId p))
  let q := (last b).convert (actComp a p u)
  let src := subst u.fromCtx (actComp a p u).symm q k
  let adjusted := src.convert ((actComp a h k).trans (action a e))
  let eq := (adjusted.trans z).convert (action a e).symm
  ((snocComp a h q k).arrowTrans (snoc a e eq)).arrowTrans (snocId a)

def result (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j)) :
    Tree d (.term (A :: Γ)
      (inst (A :: Γ) j (pull Γ i A .p) (pull (A :: Γ) j B (.lift (A :: Γ) A .p)) .q)
      B (.U j)) :=
  let p := weaken a
  let u := lifted a p
  let k := argument (action a p) (last a)
  (actComp b u k).trans ((action b a.cancel).trans b.actId)

def atLast (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j))
    (h : Tree d (.term Γ f g (.pi A B))) :
    Tree d (.term (A :: Γ) (applyLast Γ i j A B f) (applyLast Γ i j A B g) B) :=
  let p := weaken a
  let u := lifted a p
  let F := (reflSubst (pi a b) h p).convert (piSub a b p)
  (app (action a p) (action b u) F (last a)).convert (result a b)

def unlam (a : Tree d (.ty Γ A i)) (b : Tree d (.ty (A :: Γ) B j))
    (h : Tree d (.has (A :: Γ) t B)) :
    Tree d (.term (A :: Γ) (applyLast Γ i j A B (.lam A B t)) t B) :=
  let p := weaken a
  let u := lifted a p
  let k := argument (action a p) (last a)
  let l := (lamSub a b h p).convert (piSub a b p)
  let m := app (action a p) (action b u) l (last a)
  let x := beta (action a p) (action b u) (reflSubst b h u) (last a)
  let v := (m.trans x).convert (result a b)
  let w := (action b a.cancel).trans b.actId
  let z := (substComp b h u k).convert w
  let endpt := (subst h.base b h a.cancel).convert w
  v.trans (z.trans (endpt.trans (substId h)))

end GeneralIIR.Tree

/-!
# Intrinsic formation operations

Variables, carriers, substitutions and judgemental equations have endpoints
in the same typed fibres. An operation on these fibres has no argument for
an external typing proof. A term in a universe is the data of a type.
-/
namespace GeneralIIR

structure Con (d : Display) where
  code : Context
  formed : Tree d (.ok code)

structure Ty {d : Display} (Γ : Con d) (i : Nat) where
  code : Term
  formed : Tree d (.ty Γ.code code i)

structure Tm {d : Display} {Γ : Con d} {i : Nat} (A : Ty Γ i) where
  code : Term
  formed : Tree d (.has Γ.code code A.code)

structure Sub {d : Display} (Γ Δ : Con d) where
  code : Arr
  formed : Tree d (.map Γ.code code Δ.code)

variable {d : Display} {Γ Δ Θ : Con d} {i j : Nat}

abbrev Con.Path (Γ Δ : Con d) := Tree d (.context Γ.code Δ.code)
abbrev Ty.Path (A B : Ty Γ i) := Tree d (.term Γ.code A.code B.code (.U i))
abbrev Tm.Path {A : Ty Γ i} (t u : Tm A) := Tree d (.term Γ.code t.code u.code A.code)
abbrev Sub.Path (s r : Sub Γ Δ) := Tree d (.arrow Γ.code s.code r.code Δ.code)

def Con.nil (d : Display) : Con d := ⟨[],.empty⟩
def Ty.ext (A : Ty Γ i) : Con d := ⟨A.code :: Γ.code,.extend Γ.formed A.formed⟩
def Sub.nil (Γ : Con d) : Sub Γ (.nil d) := ⟨.nil,.terminal Γ.formed⟩
def Sub.id (Γ : Con d) : Sub Γ Γ := ⟨.id,.identity Γ.formed⟩
def Sub.comp (s : Sub Δ Θ) (r : Sub Γ Δ) : Sub Γ Θ :=
  ⟨.comp Δ.code s.code r.code,.comp Δ.formed s.formed r.formed⟩
def Ty.p (A : Ty Γ i) : Sub A.ext Γ := ⟨.p,.weaken A.formed⟩

def Ty.reindex (A : Ty Δ i) (s : Sub Γ Δ) : Ty Γ i :=
  ⟨pull Δ.code i A.code s.code,.action A.formed s.formed⟩
def Tm.reindex {A : Ty Δ i} (t : Tm A) (s : Sub Γ Δ) : Tm (A.reindex s) :=
  ⟨.sub Δ.code A.code t.code s.code,.reflSubst A.formed t.formed s.formed⟩
def Ty.q (A : Ty Γ i) : Tm (A.reindex A.p) := ⟨.q,.last A.formed⟩
def Sub.pair (s : Sub Γ Δ) (A : Ty Δ i) (t : Tm (A.reindex s)) : Sub Γ A.ext :=
  ⟨.snoc A.code s.code t.code,.snoc A.formed s.formed t.formed⟩
def Sub.up (s : Sub Γ Δ) (A : Ty Δ i) : Sub (A.reindex s).ext A.ext :=
  ⟨.lift Γ.code A.code s.code,.lifted A.formed s.formed⟩
def Tm.section {A : Ty Γ i} (t : Tm A) : Sub Γ A.ext :=
  ⟨.atArg A.code t.code,.argument A.formed t.formed⟩

def Ty.U (Γ : Con d) (i : Nat) : Ty Γ (i+1) := ⟨.U i,.univ i Γ.formed⟩
def Ty.name (A : Ty Γ i) : Tm (Ty.U Γ i) := ⟨A.code,A.formed⟩
def Tm.El (t : Tm (Ty.U Γ i)) : Ty Γ i := ⟨t.code,t.formed⟩
def Tm.cast {A B : Ty Γ i} (t : Tm A) (r : A.Path B) : Tm B :=
  ⟨t.code,.convert t.formed r⟩
def Ty.pi (A : Ty Γ i) (B : Ty A.ext j) : Ty Γ (max i j) :=
  ⟨.pi A.code B.code,.pi A.formed B.formed⟩
def Ty.lam (A : Ty Γ i) (B : Ty A.ext j) (t : Tm B) : Tm (A.pi B) :=
  ⟨.lam A.code B.code t.code,.lam A.formed B.formed t.formed⟩
def Ty.app (A : Ty Γ i) (B : Ty A.ext j) (f : Tm (A.pi B)) (t : Tm A) :
    Tm (B.reindex t.section) :=
  ⟨.app A.code B.code f.code t.code,.app A.formed B.formed f.formed t.formed⟩
def Ty.openFn (A : Ty Γ i) (B : Ty A.ext j) (f : Tm (A.pi B)) : Tm B :=
  ⟨applyLast Γ.code i j A.code B.code f.code,.atLast A.formed B.formed f.formed⟩

def Ty.beta (A : Ty Γ i) (B : Ty A.ext j) (f : Tm B) (t : Tm A) :
    (A.app B (A.lam B f) t).Path (f.reindex t.section) :=
  .beta A.formed B.formed f.formed t.formed
def Ty.openLam (A : Ty Γ i) (B : Ty A.ext j) (t : Tm B) :
    (A.openFn B (A.lam B t)).Path t :=
  .unlam A.formed B.formed t.formed
def Ty.eta (A : Ty Γ i) (B : Ty A.ext j) (f : Tm (A.pi B)) :
    (A.lam B (A.openFn B f)).Path f :=
  .eta A.formed B.formed f.formed

/-- The three judgemental operations needed to transport along endpoints. -/
def Ty.move (A : Ty Γ i) (p : Γ.Path Δ) : Ty Δ i :=
  ⟨A.code,.changeBase p A.formed⟩
def Tm.move {A : Ty Γ i} (t : Tm A) (p : Γ.Path Δ) : Tm (A.move p) :=
  ⟨t.code,.changeBase p t.formed⟩
def Sub.move {Γ' Δ' : Con d} (s : Sub Γ Δ) (p : Γ.Path Γ') (q : Δ.Path Δ') : Sub Γ' Δ' :=
  ⟨s.code,.changeEnds p q s.formed⟩

end GeneralIIR

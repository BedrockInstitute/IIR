module

public import IIR.Results.Theorems

@[expose] public section

set_option autoImplicit false

/-!
Inverting typed endpoints for simultaneous reconstruction of annotations.
Only immediate operands are recovered here. Paths, conversion and change
of the source context do not require inspecting raw erasures.
-/
namespace GeneralIIR.Compact

variable {d : Display} {Γ Δ Θ Ξ : Context} {A B t u : Term} {σ τ : Arr} {i j : Nat}

abbrev Form (d : Display) (Γ : Context) (A : Term) := Σ i, Tree d (.ty Γ A i)

def Operands (d : Display) (Γ : Context) : Term → Type
  | .pi A B => Form d Γ A × Form d (A :: Γ) B
  | .lam A B t => Form d Γ A × Tree d (.has (A :: Γ) t B)
  | .app A B f t => Form d Γ A × Form d (A :: Γ) B ×
      Tree d (.has Γ f (.pi A B)) × Tree d (.has Γ t A)
  | .sub Δ A t σ => Tree d (.has Δ t A) × Tree d (.map Γ σ Δ)
  | _ => Unit

def Arrows (d : Display) (Γ : Context) : Arr → Type
  | .comp Δ σ τ => (Σ Θ, Tree d (.map Δ σ Θ)) × Tree d (.map Γ τ Δ)
  | .snoc A σ t => Σ Δ, Σ i, Tree d (.ty Δ A i) ×
      Tree d (.map Γ σ Δ) × Tree d (.has Γ t (pull Δ i A σ))
  | _ => Unit

def termShift (p : Tree d (.context Γ Δ)) : Operands d Γ t → Operands d Δ t := by
  cases t
  all_goals try exact fun _ => ()
  · intro h
    exact ⟨⟨_,.changeBase p h.1.2⟩,⟨_,.changeBase (.extend p h.1.2) h.2.2⟩⟩
  · intro h
    exact ⟨⟨_,.changeBase p h.1.2⟩,.changeBase (.extend p h.1.2) h.2⟩
  · intro h
    exact ⟨⟨_,.changeBase p h.1.2⟩,⟨_,.changeBase (.extend p h.1.2) h.2.1.2⟩,
      .changeBase p h.2.2.1,.changeBase p h.2.2.2⟩
  · exact fun h => ⟨h.1,.changeEnds p h.2.toCtx h.2⟩

def mapShift (p : Tree d (.context Γ Δ)) : Arrows d Γ σ → Arrows d Δ σ := by
  cases σ
  all_goals try exact fun _ => ()
  · exact fun h => ⟨h.1,.changeEnds p h.2.toCtx h.2⟩
  · rintro ⟨_,_,a,r,u⟩
    exact ⟨_,_,a,.changeEnds p r.toCtx r,.changeBase p u⟩

def Parts (d : Display) : Cell → Type
  | .context .. => Unit
  | .arrow Γ σ τ _ => Arrows d Γ σ × Arrows d Γ τ
  | .term Γ t u _ => Operands d Γ t × Operands d Γ u

def inspect {g : Cell} : Tree d g → Parts d g
  | .empty | .extend _ _ | .contextSymm _ | .contextTrans _ _ => ()
  | .arrowSymm h | .symm h => let b := inspect h; ⟨b.2,b.1⟩
  | .arrowTrans h k | .trans h k => ⟨(inspect h).1,(inspect k).2⟩
  | .changeEnds c _ h => let b := inspect h; ⟨mapShift c b.1,mapShift c b.2⟩
  | .changeBase c h => let b := inspect h; ⟨termShift c b.1,termShift c b.2⟩
  | .convert h _ => let b := inspect h; b
  | .terminal _ | .identity _ | .weaken _ | .last _ | .univ _ _ | .constant _ _ _ => ⟨(),()⟩
  | .unique p => ⟨(inspect p).1,()⟩
  | .comp c r s =>
      ⟨⟨⟨_,r.firstMap⟩,s.firstMap⟩,⟨⟨_,.changeEnds c r.toCtx r.secondMap⟩,
        .changeEnds s.fromCtx c s.secondMap⟩⟩
  | .leftId s => ⟨⟨⟨_,.identity s.toCtx⟩,s⟩,(inspect s).1⟩
  | .rightId s => ⟨⟨⟨_,s⟩,.identity s.fromCtx⟩,(inspect s).1⟩
  | .assoc a b c =>
      ⟨⟨⟨_,.comp a.fromCtx a b⟩,c⟩,⟨⟨_,a⟩,.comp b.fromCtx b c⟩⟩
  | .snoc a s t =>
      ⟨⟨_,_,a.left,s.firstMap,t.left⟩,⟨_,_,a.right,s.secondMap,
        .convert t.right (Anchor.pullEquals s.toCtx a s)⟩⟩
  | .first a s t => ⟨⟨⟨_,.weaken a⟩,.snoc a s t⟩,(inspect s).1⟩
  | .second a s t => ⟨⟨.last a,.snoc a s t⟩,(inspect t).1⟩
  | .snocComp a s t r =>
      ⟨⟨⟨_,.snoc a s t⟩,r⟩,⟨_,_,a,.comp s.fromCtx s r,
       .convert (.reflSubst (.action a s) t r) (a.actComp s r)⟩⟩
  | .snocId a => ⟨⟨_,_,a,.weaken a,.last a⟩,()⟩
  | .subst c a h s =>
      ⟨⟨h.left,s.firstMap⟩,⟨.changeBase c (.convert h.right a),.changeEnds s.fromCtx c s.secondMap⟩⟩
  | .substId p => ⟨⟨p,.identity p.base⟩,(inspect p).1⟩
  | .substComp a t s r =>
      ⟨⟨.reflSubst a t s,r⟩,⟨t,.comp s.fromCtx s r⟩⟩
  | .univSub i s => ⟨⟨.univ i s.toCtx,s⟩,()⟩
  | .pi a b =>
      ⟨⟨⟨_,a.left⟩,⟨_,b.left⟩⟩,⟨⟨_,a.right⟩,⟨_,.changeBase (.extend a.base a) b.right⟩⟩⟩
  | .piSub a b s =>
      ⟨⟨.pi a b,s⟩,⟨⟨_,.action a s⟩,⟨_,.action b (.lifted a s)⟩⟩⟩
  | .lam a b p =>
      ⟨⟨⟨_,a.left⟩,p.left⟩,⟨⟨_,a.right⟩,.changeBase (.extend a.base a) (.convert p.right b)⟩⟩
  | .app a b f t =>
      ⟨⟨⟨_,a.left⟩,⟨_,b.left⟩,f.left,t.left⟩,⟨⟨_,a.right⟩,
        ⟨_,.changeBase (.extend a.base a) b.right⟩,.convert f.right (.pi a b),.convert t.right a⟩⟩
  | .beta a b p t => ⟨⟨⟨_,a⟩,⟨_,b⟩,.lam a b p,t⟩,⟨p,.argument a t⟩⟩
  | .eta a b p => ⟨⟨⟨_,a⟩,.atLast a b p⟩,(inspect p).1⟩
  | .lamSub a b p s =>
      ⟨⟨.lam a b p,s⟩,⟨⟨_,.action a s⟩,.reflSubst b p (.lifted a s)⟩⟩
  | .constSub s _ r a => ⟨⟨.constant s r.toCtx a,r⟩,()⟩
  | .compute _ _ p q => ⟨(inspect p).1,(inspect q).1⟩

end GeneralIIR.Compact

/-!
A syntax with no context labels at all. An abstraction remembers only
its domain. A substitution into a term remembers only that term and
the substitution. Application and pairing still have displayed types.
-/
namespace GeneralIIR.Compact

mutual
  inductive Expr where
    | U (i : Nat)
    | q
    | const (s : IIR.Symbol)
    | pi (A B : Expr)
    | lam (A body : Expr)
    | app (A B f t : Expr)
    | sub (t : Expr) (σ : Map)

  inductive Map where
    | nil
    | id
    | p
    | comp (σ τ : Map)
    | snoc (A : Expr) (σ : Map) (t : Expr)
end

mutual
  def pack : Term → Expr
    | .U i => .U i
    | .q => .q
    | .const s => .const s
    | .pi A B => .pi (pack A) (pack B)
    | .lam A _ t => .lam (pack A) (pack t)
    | .app A B f t => .app (pack A) (pack B) (pack f) (pack t)
    | .sub _ _ t σ => .sub (pack t) (store σ)

  def store : Arr → Map
    | .nil => .nil
    | .id => .id
    | .p => .p
    | .comp _ σ τ => .comp (store σ) (store τ)
    | .snoc A σ t => .snoc (pack A) (store σ) (pack t)
end

open Anchor
mutual
  def unpack (d : Display) (Γ : Context) : Expr → Term
    | .U i => .U i
    | .q => .q
    | .const s => .const s
    | .pi A B =>
        let a := unpack d Γ A
        .pi a (unpack d (a :: Γ) B)
    | .lam A t =>
        let a := unpack d Γ A
        let b := unpack d (a :: Γ) t
        .lam a (guess d (a :: Γ) b) b
    | .app A B f t =>
        let a := unpack d Γ A
        .app a (unpack d (a :: Γ) B) (unpack d Γ f) (unpack d Γ t)
    | .sub t σ =>
        let s := restore d Γ σ
        let Δ := dest Γ s
        let b := unpack d Δ t
        .sub Δ (guess d Δ b) b s

  def restore (d : Display) (Γ : Context) : Map → Arr
    | .nil => .nil
    | .id => .id
    | .p => .p
    | .comp σ τ =>
        let r := restore d Γ τ
        let Δ := dest Γ r
        .comp Δ (restore d Δ σ) r
    | .snoc A σ t =>
        let s := restore d Γ σ
        .snoc (unpack d (dest Γ s) A) s (unpack d Γ t)
end

mutual
  theorem exactPack (d : Display) (Γ : Context) (e : Expr) :
      pack (unpack d Γ e) = e := by
    cases e with
    | U | q | const => rfl
    | pi A B =>
        rw [unpack,pack,exactPack d Γ A,exactPack d _ B]
    | lam A t =>
        rw [unpack,pack,exactPack d Γ A,exactPack d _ t]
    | app A B f t =>
        rw [unpack,pack,exactPack d Γ A,exactPack d _ B,exactPack d Γ f,exactPack d Γ t]
    | sub t σ =>
        rw [unpack,pack,exactPack d _ t,exactStore d Γ σ]
  termination_by structural e

  theorem exactStore (d : Display) (Γ : Context) (s : Map) :
      store (restore d Γ s) = s := by
    cases s with
    | nil | id | p => rfl
    | comp σ τ => rw [restore,store,exactStore d _ σ,exactStore d Γ τ]
    | snoc A σ t => rw [restore,store,exactPack d _ A,exactStore d Γ σ,exactPack d Γ t]
  termination_by structural s
end

end GeneralIIR.Compact

/-!
Reconstruction fixes all well-typed expressions up to judgemental
equality. Reconstruct the substitution first. Its synthesised target
supplies the context in which the substituted term is reconstructed.
The same procedure at an abstraction uses the extended telescope.
-/
namespace GeneralIIR.Compact
open Anchor
variable {d : Display} {Γ Δ Θ : Context} {A B t u : Term} {σ τ : Arr}

def matchType (h : Tree d (.has Γ t A)) (e : Tree d (.term Γ t u B)) :
    Tree d (.term Γ t u A) :=
  e.convert (coherent e.left h)

def matchTarget (h : Tree d (.map Γ σ Δ)) (e : Tree d (.arrow Γ σ τ Θ)) :
    Tree d (.arrow Γ σ τ Δ) :=
  .changeEnds h.fromCtx (targets e.firstMap h) e

def targetOf (e : Tree d (.arrow Γ σ τ Θ)) :
    Tree d (.context Θ (dest Γ τ)) :=
  ((classify e).2 e.fromCtx).contextSymm

mutual
  def recover (t : Term) {Γ : Context} {A : Term} (h : Tree d (.has Γ t A)) :
      Tree d (.term Γ t (unpack d Γ (pack t)) A) := by
    cases t with
    | U | const | q => exact h
    | pi a b =>
      let j := (inspect h).1
      let p := recover a j.1.2
      let c := Tree.extend h.base p
      let g := recover b (Tree.changeBase c j.2.2)
      exact matchType h (.pi p (.changeBase c.contextSymm g))
    | lam a b v =>
      let j := (inspect h).1
      let p := recover a j.1.2
      let c := Tree.extend h.base p
      let g := recover v (Tree.changeBase c j.2)
      let e := (synthesized g.right).symm
      exact matchType h (.lam p (.changeBase c.contextSymm e) (.changeBase c.contextSymm g))
    | app a b f t =>
      let j := (inspect h).1
      let p := recover a j.1.2
      let c := Tree.extend h.base p
      let g := recover b (Tree.changeBase c j.2.1.2)
      exact matchType h (.app p (.changeBase c.contextSymm g)
        (recover f j.2.2.1) (recover t j.2.2.2))
    | sub Δ b t σ =>
      let j := (inspect h).1
      let r := recoverMap σ j.2
      let c := targetOf r
      let g := recover t (Tree.changeBase c j.1)
      let e := (synthesized g.right).symm
      exact matchType h (.subst c (.changeBase c.contextSymm e) (.changeBase c.contextSymm g) r)
  termination_by structural t

  def recoverMap (σ : Arr) {Γ Δ : Context} (h : Tree d (.map Γ σ Δ)) :
      Tree d (.arrow Γ σ (restore d Γ (store σ)) Δ) := by
    cases σ with
    | nil | id | p => exact h
    | comp Θ σ τ =>
      let j := (inspect h).1
      let r := recoverMap τ j.2
      let c := targetOf r
      let g := recoverMap σ (Tree.changeEnds c j.1.2.toCtx j.1.2)
      exact matchTarget h (.comp c (.changeEnds c.contextSymm j.1.2.toCtx g) r)
    | snoc a σ t =>
      obtain ⟨_,_,p,s,v⟩ := (inspect h).1
      let r := recoverMap σ s
      let c := targetOf r
      let q := recover a (Tree.changeBase c p)
      exact matchTarget h (.snoc (.changeBase c.contextSymm q) r (recover t v))
  termination_by structural σ
end

end GeneralIIR.Compact

/-!
Simultaneous scope change, including the parameter types inside a
telescope. For an equality with typed endpoints, the compact encoding
is faithful. There is no such claim for ill-formed annotations.
-/
namespace GeneralIIR.Compact

variable {d : Display} {Γ Δ : Context} {A t u : Term} {σ τ : Arr} {i : Nat}

abbrev Scope := List Expr

def scope (Γ : Context) : Scope := Γ.map pack
def telescope (d : Display) : Scope → Context
  | [] => []
  | A :: p =>
      let Γ := telescope d p
      unpack d Γ A :: Γ

abbrev base (d : Display) (Γ : Context) := telescope d (scope Γ)
abbrev proposed (d : Display) (Γ : Context) (t : Term) := unpack d (base d Γ) (pack t)
abbrev projected (d : Display) (Γ : Context) (s : Arr) := restore d (base d Γ) (store s)

inductive Goal where
  | context (Γ Δ : Scope)
  | arrow (Γ : Scope) (σ τ : Map) (Δ : Scope)
  | term (Γ : Scope) (t u A : Expr)

def save : Cell → Goal
  | .context Γ Δ => .context (scope Γ) (scope Δ)
  | .arrow Γ σ τ Δ => .arrow (scope Γ) (store σ) (store τ) (scope Δ)
  | .term Γ t u A => .term (scope Γ) (pack t) (pack u) (pack A)

def load (d : Display) : Goal → Cell
  | .context Γ Δ => .context (telescope d Γ) (telescope d Δ)
  | .arrow p σ τ q =>
    let Γ := telescope d p
    .arrow Γ (restore d Γ σ) (restore d Γ τ) (telescope d q)
  | .term p t u A =>
    let Γ := telescope d p
    .term Γ (unpack d Γ t) (unpack d Γ u) (unpack d Γ A)

theorem exactScope (d : Display) (p : Scope) : scope (telescope d p) = p := by
  induction p with
  | nil => rfl
  | cons A p ih =>
    change pack (unpack d (telescope d p) A) :: scope (telescope d p) = A :: p
    rw [exactPack, ih]

theorem exactGoal (d : Display) (g : Goal) : save (load d g) = g := by
  cases g <;> simp only [load,save,exactScope,exactPack,exactStore]

def recoverCtx (Γ : Context) (h : Tree d (.ok Γ)) : Tree d (.context Γ (base d Γ)) := by
  cases Γ with
  | nil => exact h
  | cons A Γ =>
    let k := Tree.components h
    let c := recoverCtx Γ k.1
    exact .extend c (.changeBase c.contextSymm (recover A (.changeBase c k.2)))
termination_by structural Γ

def proposedEq (h : Tree d (.has Γ t A)) :
    Tree d (.term Γ t (proposed d Γ t) A) :=
  let c := recoverCtx Γ h.base
  .changeBase c.contextSymm (recover t (.changeBase c h))

def projectedEq (h : Tree d (.map Γ σ Δ)) :
    Tree d (.arrow Γ σ (projected d Γ σ) Δ) :=
  let c := recoverCtx Γ h.fromCtx
  .changeEnds c.contextSymm h.toCtx (recoverMap σ (.changeEnds c h.toCtx h))

/-- Both endpoints need to be independently typed in the source
presentation. For the forward direction this is automatic. -/
def Ends (d : Display) : Cell → Type
  | .context Γ Δ => Tree d (.ok Γ) × Tree d (.ok Δ)
  | .arrow Γ σ τ Δ => Tree d (.map Γ σ Δ) × Tree d (.map Γ τ Δ)
  | .term Γ t u A => Tree d (.has Γ t A) × Tree d (.has Γ u A)

def send {g : Cell} (h : Tree d g) : Tree d (load d (save g)) := by
  cases g with
  | context Γ Δ => exact ((recoverCtx Γ h.firstCtx).contextSymm.contextTrans h).contextTrans (recoverCtx Δ h.secondCtx)
  | arrow Γ σ τ Δ =>
    let e := ((projectedEq h.firstMap).arrowSymm.arrowTrans h).arrowTrans (projectedEq h.secondMap)
    exact .changeEnds (recoverCtx Γ h.fromCtx) (recoverCtx Δ h.toCtx) e
  | term Γ t u A =>
    let e := ((proposedEq h.left).symm.trans h).trans (proposedEq h.right)
    exact .changeBase (recoverCtx Γ h.base) (.convert e (proposedEq h.typeOf))

def receive {g : Cell} (v : Ends d g) (h : Tree d (load d (save g))) : Tree d g := by
  cases g with
  | context Γ Δ =>
    exact ((recoverCtx Γ v.1).contextTrans h).contextTrans (recoverCtx Δ v.2).contextSymm
  | arrow Γ σ τ Δ =>
    let e := Tree.changeEnds (recoverCtx Γ v.1.fromCtx).contextSymm (recoverCtx Δ v.1.toCtx).contextSymm h
    exact ((projectedEq v.1).arrowTrans e).arrowTrans (projectedEq v.2).arrowSymm
  | term Γ t u A =>
    let e := Tree.changeBase (recoverCtx Γ v.1.base).contextSymm h
    let q := e.convert (proposedEq v.1.typeOf).symm
    exact ((proposedEq v.1).trans q).trans (proposedEq v.2).symm

theorem faithful {g : Cell} (v : Ends d g) :
    Nonempty (Tree d g) ↔ Nonempty (Tree d (load d (save g))) :=
  ⟨fun ⟨h⟩ => ⟨send h⟩,fun ⟨h⟩ => ⟨receive v h⟩⟩

theorem inhabitance (h : Tree d (.ty Γ A i)) :
    (∃ t, Nonempty (Tree d (.has Γ t A))) ↔
    (∃ t : Expr, Nonempty (Tree d (load d (.term (scope Γ) t t (pack A))))) := by
  constructor
  · exact fun ⟨t,⟨p⟩⟩ => ⟨pack t,⟨send p⟩⟩
  · intro v
    obtain ⟨t,⟨p⟩⟩ := v
    let e := Tree.changeBase (recoverCtx Γ h.base).contextSymm p
    exact ⟨_,⟨e.convert (proposedEq h).symm⟩⟩

end GeneralIIR.Compact

/-!
Why the target of pairing is still labelled. The same prefix and the
same final term give two genuine maps. If any one displayed arrow could
be checked at both targets, every closed type at level zero would have
a term. No constants or postulated equations are used in this argument.
-/
namespace GeneralIIR.Compact.Pair
variable {d : Display}

def top : Term := .U 2
def one : Term := .U 1
def elt : Term := .U 0
def leg : Arr := .snoc top .id one
def over (A : Term) : Arr := .snoc A leg elt
def target (A : Term) : Context := [A,top]

def left : Arr := over .q
def right : Arr := over one

theorem erased : left.erase = right.erase := rfl
theorem common :
    store left = .snoc .q (store leg) (pack elt) ∧
    store right = .snoc (pack one) (store leg) (pack elt) := ⟨rfl,rfl⟩

def val (d : Display) : Tree d (.ty [] top 3) := .univ 2 .empty

def lastType (d : Display) : Tree d (.ty [top] .q 2) :=
  (Tree.last (val d)).convert (.univSub 2 (.weaken (val d)))

def evaluateLast {A : Term} (a : Tree d (.ty [] A 2)) :
    Tree d (.term [] (pull [top] 2 .q (.atArg top A)) A top) :=
  let k := val d
  let e := Tree.univSub 2 (.weaken k)
  let f := Tree.argument k a
  let l := Tree.subst f.toCtx e.symm (lastType d) f
  let b := Tree.second k (.identity .empty) (a.convert k.actId.symm)
  (l.convert (.univSub 2 f)).trans (b.convert (.univSub 2 (.identity .empty)))

def legTyped (d : Display) : Tree d (.map [] leg [top]) :=
  .argument (val d) (.univ 1 .empty)

def leftTyped (d : Display) : Tree d (.map [] left (target .q)) :=
  .snoc (lastType d) (legTyped d)
    (.convert (.univ 0 .empty) (evaluateLast (.univ 1 .empty)).symm)

def rightTyped (d : Display) : Tree d (.map [] right (target one)) :=
  .snoc (.univ 1 (legTyped d).toCtx) (legTyped d)
    (.convert (.univ 0 .empty) (Tree.univSub 1 (legTyped d)).symm)

def forceType (h : Tree d (.context (target .q) (target one)))
    {A : Term} (a : Tree d (.ty [] A 2)) :
    Tree d (.term [] A one top) :=
  let p : Tree d (.term [top] .q one top) := h.components.2
  let f := Tree.argument (val d) a
  ((evaluateLast a).symm.trans (.action p f)).trans (.univSub 1 f)

def collapse (h : Tree d (.context (target .q) (target one)))
    {A : Term} (a : Tree d (.ty [] A 0)) :
    Σ t, Tree d (.has [] t A) :=
  let b : Tree d (.ty [] one 2) := .univ 1 .empty
  let x : Tree d (.has [] elt one) := .univ 0 .empty
  let k := Tree.action a (.weaken b)
  let r := Tree.pi b k
  let f := x.convert (forceType h r).symm
  let e := Tree.app b k f x
  let p := Tree.first b (.identity .empty) (x.convert b.actId.symm)
  let u := (a.actComp (.weaken b) (.argument b x)).trans (.action a p)
  ⟨_,e.convert (u.trans a.actId)⟩

def collapseMap {σ : Arr} (a : Tree d (.map [] σ (target .q)))
    (b : Tree d (.map [] σ (target one)))
    {A : Term} (k : Tree d (.ty [] A 0)) : Σ t, Tree d (.has [] t A) :=
  collapse (Anchor.targets a b) k

end GeneralIIR.Compact.Pair

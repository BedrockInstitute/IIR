module

public import IIR.Presentations.Models

@[expose] public section

set_option autoImplicit false

/-! The syntactic model uses the binary-labelled application to realize unary exposure. Its predicates are actual path judgements before taking classes. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

def raw : Keys where
  C := Context
  S := Arr
  T := Term
  nil := []
  ext := fun Γ A => A :: Γ
  base := .nil
  ident := .id
  drop := .p
  comp := .comp
  append := .snoc
  uni := .U
  last := .q
  symbol := .const
  pi := .pi
  lam := .lam
  use := .app
  act := .sub
  expose := applyLast

mutual
  theorem rawCon (Γ : Context) : raw.con Γ = Γ := by
    cases Γ with
    | nil => rfl
    | cons a g => rw [Keys.con,rawCon g,rawTm a]; rfl
  theorem rawSub (s : Arr) : raw.hom s = s := by
    cases s with
    | nil | id | p => rfl
    | comp g f t => rw [Keys.hom,rawCon g,rawSub f,rawSub t]; rfl
    | snoc a f x => rw [Keys.hom,rawTm a,rawSub f,rawTm x]; rfl
  theorem rawTm (t : Term) : raw.tm t = t := by
    cases t with
    | U | q | const => rfl
    | pi a b => rw [Keys.tm,rawTm a,rawTm b]; rfl
    | lam a b x => rw [Keys.tm,rawTm a,rawTm b,rawTm x]; rfl
    | app a b f x => rw [Keys.tm,rawTm a,rawTm b,rawTm f,rawTm x]; rfl
    | sub g a x f => rw [Keys.tm,rawCon g,rawTm a,rawTm x,rawSub f]; rfl
end

def syntactic (d : Display) : Judgements raw where
  ctx g h := Nonempty (Tree d (.context g h))
  arr g f s h := Nonempty (Tree d (.arrow g f s h))
  val g x y A := Nonempty (Tree d (.term g x y A))

theorem evaluation (d : Display) (c : Cell) : (syntactic d).judges c ↔ Nonempty (Tree d c) := by
  cases c with
  | context g h => rw [Judgements.judges,rawCon,rawCon]; rfl
  | arrow g f s h => rw [Judgements.judges,rawCon,rawCon,rawSub,rawSub]; rfl
  | term g t u a => rw [Judgements.judges,rawCon,rawTm,rawTm,rawTm]; rfl

theorem evaluationClass (d : Display) (c : Cell) : (syntactic d).judges c ↔ admits d c :=
  (evaluation d c).trans (represented d c).symm

end Presentation

end GeneralIIR.CwF

/-! The path judgements satisfy the structural schema, including both coordinates of composition and the level-changing universe substitution. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

theorem basicLaw (d : Display) : Basic (syntactic d) where
  empty := ⟨.empty⟩
  extend := fun ⟨g⟩ ⟨a⟩ => ⟨.extend g a⟩
  crev := fun ⟨g⟩ => ⟨g.contextSymm⟩
  cseq := fun ⟨g⟩ ⟨h⟩ => ⟨g.contextTrans h⟩
  arev := fun ⟨f⟩ => ⟨f.arrowSymm⟩
  aseq := fun ⟨f⟩ ⟨s⟩ => ⟨f.arrowTrans s⟩
  rev := fun ⟨x⟩ => ⟨x.symm⟩
  seq := fun ⟨x⟩ ⟨y⟩ => ⟨x.trans y⟩
  ends := fun ⟨g⟩ ⟨h⟩ ⟨f⟩ => ⟨.changeEnds g h f⟩
  anchor := fun ⟨g⟩ ⟨x⟩ => ⟨.changeBase g x⟩
  cast := fun ⟨x⟩ ⟨a⟩ => ⟨.convert x a⟩
  source := fun ⟨f⟩ => ⟨f.fromCtx⟩
  target := fun ⟨f⟩ => ⟨f.toCtx⟩
  formed := fun ⟨x⟩ => ⟨⟨x.base⟩,_,⟨x.typeOf⟩⟩
  split := fun ⟨c⟩ => ⟨_,⟨c.components.2⟩⟩

theorem categoryLaw (d : Display) : Category (syntactic d) where
  toBasic := basicLaw d
  terminal := fun ⟨g⟩ => ⟨.terminal g⟩
  unique := fun ⟨f⟩ => ⟨.unique f⟩
  id := fun ⟨g⟩ => ⟨.identity g⟩
  comp := fun ⟨g⟩ ⟨s⟩ ⟨t⟩ => ⟨.comp g s t⟩
  leftId := fun ⟨f⟩ => ⟨.leftId f⟩
  rightId := fun ⟨f⟩ => ⟨.rightId f⟩
  assoc := fun ⟨s⟩ ⟨t⟩ ⟨f⟩ => ⟨.assoc s t f⟩
  substitute := fun ⟨g⟩ ⟨a⟩ ⟨t⟩ ⟨s⟩ => ⟨.subst g a t s⟩
  actId := fun ⟨t⟩ => ⟨.substId t⟩
  actComp := fun ⟨a⟩ ⟨x⟩ ⟨f⟩ ⟨s⟩ => ⟨.substComp a x f s⟩
  uni := fun i ⟨g⟩ => ⟨.univ i g⟩
  fixedU := fun i ⟨f⟩ => ⟨.univSub i f⟩

theorem comprehensionLaw (d : Display) : Comprehension (syntactic d) where
  toCategory := categoryLaw d
  projection := fun ⟨a⟩ => ⟨.weaken a⟩
  variableAt := fun ⟨a⟩ => ⟨.last a⟩
  append := fun ⟨a⟩ ⟨f⟩ ⟨x⟩ => ⟨.snoc a f x⟩
  fst := fun ⟨a⟩ ⟨f⟩ ⟨x⟩ => ⟨.first a f x⟩
  snd := fun ⟨a⟩ ⟨f⟩ ⟨x⟩ => ⟨.second a f x⟩
  appendComp := fun ⟨a⟩ ⟨s⟩ ⟨x⟩ ⟨t⟩ => ⟨.snocComp a s x t⟩
  appendId := fun ⟨a⟩ => ⟨.snocId a⟩

end Presentation

end GeneralIIR.CwF

/-! Both directions of the universal equational test. The system of equations realizes binary use as the abbreviation and unary exposure as the action in one extended context. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

theorem functionsLaw (d : Display) : Functions (syntactic d) where
  toComprehension := comprehensionLaw d
  pi := fun ⟨a⟩ ⟨b⟩ => ⟨.pi a b⟩
  piSub := fun ⟨a⟩ ⟨b⟩ ⟨s⟩ => ⟨.piSub a b s⟩
  lam := fun ⟨a⟩ ⟨b⟩ ⟨x⟩ => ⟨.lam a b x⟩
  openCong := fun ⟨a⟩ ⟨b⟩ ⟨x⟩ => ⟨.lastAcross a b x⟩
  openLam := fun ⟨a⟩ ⟨b⟩ ⟨x⟩ => ⟨.unlam a b x⟩
  lamOpen := fun ⟨a⟩ ⟨b⟩ ⟨x⟩ => ⟨.eta a b x⟩
  lamSub := fun ⟨a⟩ ⟨b⟩ ⟨x⟩ ⟨s⟩ => ⟨.lamSub a b x s⟩
  use := by
    rintro Γ A B i j f t ⟨a⟩ ⟨b⟩ ⟨x⟩ ⟨y⟩
    have e := Tree.atLast a b x
    exact ⟨(Tree.app a b (Tree.eta a b x).symm y).trans (Tree.beta a b e y)⟩

theorem inventoryLaw : Laws Builder.standard (syntactic fixed) where
  toFunctions := functionsLaw fixed
  sym := by
    rintro Γ s ⟨g⟩
    rw [rawTm]
    obtain ⟨a⟩ := fixedDomain s
    exact ⟨.constant s g a⟩
  stable := by
    rintro Γ Δ f s ⟨g⟩ ⟨v⟩
    rw [rawTm]
    obtain ⟨a⟩ := fixedDomain s
    exact ⟨.constSub s g v a⟩
  row := by
    intro r
    dsimp only
    rw [rawCon,rawTm,rawTm,rawTm]
    exact Builder.everyRow r

theorem characterization (c : Cell) :
    admits fixed c ↔ valid Builder.standard c :=
  ⟨fun w => semantic ((allCells c).mp w),
   fun h => (evaluationClass fixed c).mp (h _ _ inventoryLaw)⟩

theorem least {R : Judgements raw} (h : Laws Builder.standard R) (c : Cell) :
    admits fixed c → R.judges c :=
  fun u => (characterization c).mp u raw R h

theorem surfaceCriterion (c : Cell) :
    Nonempty (Surface Builder.standard c) ↔ valid Builder.standard c :=
  (allCells c).symm.trans (characterization c)

end Presentation

end GeneralIIR.CwF

/-! Uniformity of the same closed witness over the full class of typed presentations. No choice of one witness for every presentation is required. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Presentation

open SetLogic (PR)
open IIR.RecursiveMahlo

def InhabitedIn {K : Keys} (R : Judgements K) (a : Term) : Prop :=
  ∃ t : K.T, R.has K.nil t (K.tm a)

def Holds (a : Term) : Prop :=
  ∀ (K : Keys) (R : Judgements K), Laws Builder.standard R → InhabitedIn R a

def Uniform (a : Term) : Prop :=
  ∃ t : Term, valid Builder.standard (.has [] t a)

theorem allTypes (a : Term) : Holds a ↔ Uniform a := by
  constructor
  · intro h
    obtain ⟨t,u⟩ := h raw (syntactic fixed) inventoryLaw
    rw [rawTm] at u
    exact ⟨t,(characterization _).mp ((represented _ _).mpr u)⟩
  · rintro ⟨t,h⟩ K R law
    exact ⟨K.tm t,h K R law⟩

theorem criterion (q : PR 2) : Closed q ↔ Holds (Annotated.AccAll q) := by
  rw [allTypes,Closed,hasTerm (emptyName fixed) (testName q)]
  exact exists_congr (fun t => (represented _ _).symm.trans (characterization _))

theorem generated (q : PR 2) :
    GeneratedTerm q ↔ Holds (Annotated.AccAll q) :=
  (fromGenerators q).trans (criterion q)

theorem equivalent (q : PR 2) :
    Holds (Annotated.AccAll q) ↔ SetLogic.Provable external (PR.WF q) :=
  (criterion q).symm.trans (pointwise q)

theorem concrete :
    Holds (Annotated.AccAll Annotated.Script.Arithmetic.lessCode) ∧
    ¬ Holds (Annotated.AccAll .null) :=
  ⟨(criterion _).mp Audit.both.1,fun h => Audit.both.2 ((criterion _).mpr h)⟩

end Presentation

end GeneralIIR.CwF

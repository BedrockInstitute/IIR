module

public import IIR.Tight.Matching

@[expose] public section

set_option autoImplicit false

namespace Annotated.RuleAlignment.IndexedRule
open GeneralIIR.Tight.Builder Indexed Write
variable [room : GeneralIIR.Tight.Builder.Panel] [Fits 0]
variable {r : Rank} [Fits (r.data+1)] {l : Nat} [Fits l] [Fits (l+1)]

def saved (p : DecoderData r) : GeneralIIR.Builder.Indexed.DecoderData ⟨r.i,r.j,r.k⟩ :=
  ⟨p.I,p.O,p.X,p.v⟩

set_option maxHeartbeats 550000 in
private theorem inputWord (p : DecoderData r) (S z : Term) :
    p.input S z = (saved p).input S z := rfl

omit [Fits 0] in
private theorem hypWord (p : DecoderData r) (P S z : Term) :
    p.hyp l P S z = (saved p).hyp l P S z := by
  funext v
  exact spellHyp (r:=r) (l:=l) p.I p.O p.X p.v P S z v

private theorem stepWord (p : DecoderData r) (P S : Term) :
    p.method l P S = (saved p).method l P S := by
  funext z
  unfold DecoderData.method
  rw [hypWord,inputWord]
  rfl

private theorem placeWord (p : DecoderData r) (P : Term) :
    p.place l P = (saved p).place l P := by
  have e : p.all l P = (saved p).all l P := by
    funext S
    unfold DecoderData.all
    rw [stepWord]
    rfl
  funext S
  unfold DecoderData.place
  rw [e]
  rfl

private theorem getProgram (p : DecoderData r) (P g S : Term) :
    p.program l P g S = (saved p).program l P g S := by
  have e : p.sectionFold l P g = (saved p).sectionFold l P g :=
    sameSection r l p.I p.O p.X p.v P g
  unfold DecoderData.program
  rw [placeWord,e]
  rfl

theorem callBoth (p : DecoderData r) (P g S z t : Term) :
    p.output l P g S z t = (saved p).output l P g S z t := by
  unfold DecoderData.output DecoderData.serve
  rw [getProgram,inputWord,hypWord,stepWord]
  rfl

end Annotated.RuleAlignment.IndexedRule

section
set_option maxHeartbeats 650000
namespace Annotated.RuleAlignment.IndexedRule
open GeneralIIR.Tight.Builder Indexed Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

theorem label (t : Task E r l) (x : X) : t.A.q.ink x =
    DecoderData.mk (r := r) (t.A.p.I.code x) (t.A.p.O.code x)
      ((q t x).family (t.A.S.code x)) ((q t x).out (t.A.S.code x)) := by
  congr 1

theorem output (r : Rank) [Fits (r.data+1)] (l : Nat) [Fits l] [Fits (l+1)] (I O T v P g S z t : Term) :
    (DecoderData.mk (r := r) I O T v).output l P g S z t =
      (Write.Params.mk r.cfg I O).action l T v S P g z t :=
  callBoth (l := l) (DecoderData.mk (r := r) I O T v) P g S z t

theorem act (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.recovered b h z u).code x =
      (q t x).action l ((q t x).family (t.A.S.code x)) ((q t x).out (t.A.S.code x))
        (t.A.S.code x) (t.P.code x) ((q t x).elim l (t.A.S.code x) (t.P.code x) (h.code x))
        (z.code x) (u.code x) := by
  rw [←run t b h x]
  have e : ((t.action b h).get t.A.S z u).code x = (t.A.q.ink x).output l
      (t.P.code x) ((t.execute b h).code x) (t.A.S.code x) (z.code x) (u.code x) :=
    (t.action b h).outputWords t.A.S z u x
  rw [label t x,output] at e
  exact e

theorem serve (t : Task E r l) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.response h z u).code x = (q t x).useMethod l
      (t.A.S.code x) (t.P.code x) (h.code x) (z.code x) (u.code x) := by
  have key : (fun a => (t.tail z).code (x,a)) =
      (q t x).cell l (t.A.S.code x) (t.P.code x) (z.code x) :=
    funext fun a => entry (t.up (t.A.input z)) (z.pull (t.A.input z).drop) (t.A.input z).var (x,a)
  have e : (fun a => t.cases.code (x,a)) =
      (q t x).course l (t.A.S.code x) (t.P.code x) :=
    funext fun a => course (t.up t.A.p.I) t.A.p.I.var (x,a)
  unfold Write.Params.useMethod
  rw [←key,←e]
  rfl

theorem left (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.result b h z u).code x = (q t x).betaL l (t.A.S.code x)
      (t.P.code x) (h.code x) (z.code x) (u.code x) := by
  unfold Write.Params.betaL Write.Params.reduceAt
  rw [←run t b h x]
  rfl

omit [Fits 0] in
private theorem callWord {i j : Nat} (A : TypeAt E i) (B : TypeAt E j)
    (h : Value (A.arrow B)) (a : Value A) (x : X) :
    (A.call B h a).code x = val (A.code x) (B.code x) (h.code x) (a.code x) := rfl

theorem right (t : Task E r l) (b : Includes H Elimination) (h : Value t.algebra)
    (z : Value t.A.p.I) (u : Value (t.A.input z)) (x : X) :
    (t.expected b h z u).code x = (q t x).betaR l (t.A.S.code x)
      (t.P.code x) (h.code x) (z.code x) (u.code x) := by
  have e : (t.m.hyp t.A.S z u).code x =
      (q t x).hypotheses l ((q t x).family (t.A.S.code x))
        ((q t x).out (t.A.S.code x)) (t.A.S.code x) (t.P.code x) (z.code x) (u.code x) := hyp t z u x
  have d : (t.m.atData z (t.A.make z u)).code x =
      (q t x).conclude l (t.A.S.code x) (t.P.code x) (z.code x) (u.code x) := by
    rw [t.m.testWords z _ x]
    unfold Write.Params.conclude
    rw [← ctor t z u x]
    rfl
  unfold Task.expected
  refine (callWord (t.m.hyp t.A.S z u) (t.m.atData z (t.A.make z u))
    (t.response h z u) (t.recovered b h z u) x).trans ?_
  rw [e,d,serve,act]
  rfl

end Annotated.RuleAlignment.IndexedRule

end

section
set_option maxHeartbeats 500000
namespace Annotated.RuleAlignment.IndexedRule
open GeneralIIR.Tight.Builder Indexed Write

variable [room : GeneralIIR.Tight.Builder.Panel]
variable {H : Requirement} {X : Type} {E : Stage H X} {r : Rank} [Fits 0] [Fits (r.data+1)] [Permit r.cfg] {l : Nat} [Fits l] [Fits (l+1)]

theorem linelhs (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (z : Term) (u : Term) : (t.line b).lhs.code (((x,h),z),u) =
    (q t x).betaL l (t.A.S.code x) (t.P.code x) h z u := by
  let a := t.up t.algebra
  let I := a.A.p.I
  let c := a.up I
  let g := a.liftMethod I.drop.asBridge t.seeded
  let B := c.A.input I.var
  let s := B.drop.asBridge
  let j := c.liftMethod s g
  let d := c.up B
  let k := I.var.pull B.drop
  exact left d b j k B.var (((x,h),z),u)

theorem linerhs (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (z : Term) (u : Term) : (t.line b).rhs.code (((x,h),z),u) =
    (q t x).betaR l (t.A.S.code x) (t.P.code x) h z u := by
  let a := t.up t.algebra
  let I := a.A.p.I
  let c := a.up I
  let g := a.liftMethod I.drop.asBridge t.seeded
  let B := c.A.input I.var
  let s := B.drop.asBridge
  let j := c.liftMethod s g
  let d := c.up B
  let k := I.var.pull B.drop
  exact right d b j k B.var (((x,h),z),u)

theorem linety (t : Task E r l) (b : Includes H Elimination) (x : X)
    (h : Term) (z : Term) (u : Term) : (t.line b).ty.code (((x,h),z),u) =
    (q t x).conclude l (t.A.S.code x) (t.P.code x) z u := by
  let a := t.up t.algebra
  let I := a.A.p.I
  let c := a.up I
  let B := c.A.input I.var
  let s := B.drop.asBridge
  let d := c.up B
  let k := I.var.pull B.drop
  show (d.m.atData k (d.A.make k B.var)).code (((x,h),z),u) = _
  rw [d.m.testWords k _ (((x,h),z),u)]
  have e := ctor d k B.var (((x,h),z),u)
  rw [e]
  rfl

end Annotated.RuleAlignment.IndexedRule

end

namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder
namespace Builder.Indexed
variable [room : Panel] [Fits 0]

def Rank.original (r : Rank) : GeneralIIR.Builder.Indexed.Rank := ⟨r.i,r.j,r.k⟩

set_option maxHeartbeats 1900000 in
theorem innermost (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    Agrees ((GeneralIIR.Builder.Indexed.subject r.original l).line id) ((subject r l).line id) := by
  constructor
  · funext x
    obtain ⟨⟨⟨y,h⟩,z⟩,u⟩ := x
    exact (Annotated.Alignment.IndexedRule.linety (GeneralIIR.Builder.Indexed.subject r.original l) id y h z u).trans
      (Annotated.RuleAlignment.IndexedRule.linety (subject r l) id y h z u).symm
  · funext x
    obtain ⟨⟨⟨y,h⟩,z⟩,u⟩ := x
    exact (Annotated.Alignment.IndexedRule.linelhs (GeneralIIR.Builder.Indexed.subject r.original l) id y h z u).trans
      (Annotated.RuleAlignment.IndexedRule.linelhs (subject r l) id y h z u).symm
  · funext x
    obtain ⟨⟨⟨y,h⟩,z⟩,u⟩ := x
    exact (Annotated.Alignment.IndexedRule.linerhs (GeneralIIR.Builder.Indexed.subject r.original l) id y h z u).trans
      (Annotated.RuleAlignment.IndexedRule.linerhs (subject r l) id y h z u).symm

set_option maxHeartbeats 1900000 in
theorem outermost (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    Agrees (GeneralIIR.Builder.Indexed.finalLaw r.original l) (finalLaw r l) := by
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  apply link
  · rfl
  exact innermost r l

theorem allComplete : Complete master where
  toElimination := allElimination
  compute r _ _ l _ _ := toClaim (outermost r l) (GeneralIIR.Builder.general.compute r.original l) (payElim (topBound r) l)

theorem computeAt (r : Rank) [Fits (r.data+1)] [Permit r.cfg] (l : Nat) [Fits l] [Fits (l+1)] :
    reduces (Builder.frame master) (.elim r.cfg l) :=
  (finalLaw r l).verify allElimination (allComplete.compute r l)

end Builder.Indexed
end GeneralIIR.Tight

/-! Original judgmental computation with all formation costs included. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds GeneralIIR.Tight.Builder

theorem compute (r : Levels) (h l : Nat) (c : Nat → Prop)
    (p : r.top+1 ≤ h) (u : r.data+2 ≤ h) (z : l+2 ≤ h) (q : ∀ t ∈ active r, c t) :
    reduces ⟨master,h,c⟩ (.elim r l) := by
  letI : Panel := ⟨h,c⟩
  letI : Fits l := ⟨Nat.le_of_succ_le z⟩
  letI : Fits (l+1) := ⟨z⟩
  rcases r with ⟨(_|k),i,j⟩
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Plain.Rank := ⟨i,j,by change max (i+1) j + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Plain.computeAt a l
  · simp only [Levels.top,Levels.data,Levels.sig] at p
    let a : Indexed.Rank := ⟨i,j,k,by change max (max (i+1) j) k + 1 ≤ h; omega⟩
    letI : Fits 0 := ⟨by change 1 ≤ h; omega⟩
    letI : Permit a.cfg := ⟨q⟩
    letI : Fits (a.data+1) := ⟨u⟩
    exact Indexed.computeAt a l

theorem lowComputeElim (i : Nat) :
    reduces ⟨master,i+2,fun x => x = i⟩ (.elim ⟨.plain,i,i+1⟩ i) := by
  apply compute
  · simp [Levels.top,Levels.sig,Levels.data]
  · simp [Levels.data]
  · exact Nat.le_refl _
  · simp [active,Levels.data]

end GeneralIIR.Tight

/-! Congruence over changing source contexts. The top sort is never
itself introduced. Equality on the base is used only after pulling
each displayed type separately to the actual extended point. -/
namespace GeneralIIR.Tight.Section
variable {d : Window} {X Y Z : Type} {Γ Δ Θ : Context} {x y : X} {σ τ : Arr}
variable {E : Base d X} {F : Base d Y} {G : Base d Z} {i j : Nat}
variable {a b f g t u : Obj X} {B C J L L' : Body X}

theorem pairMap {w : X → Y} {A : Obj Y} (u : Arrow E F w) (h : Form F A i) :
    Arrow (Form.bind (h.pull u)) h.bind (fun p => (w p.1,p.2)) := by
  have m {Γ : Context} {p : X × Word} (v : Slot E (A ∘ w) Γ p) :
      Slot F A Γ (w p.1,p.2) := ⟨u.pt v.pos,v.use,v.weaken⟩
  exact ⟨fun v => m v,fun r => ⟨m r.left,m r.right,u.link r.base,r.top⟩⟩

theorem eta (h : Form E a i) (k : Form h.bind B j) (s : TermAt E f (prod a B)) :
    EqAt E (abs a B (fun x => act (a ∘ Prod.fst)
        (B ∘ fun p => (p.1.1,p.2)) (f ∘ Prod.fst) Prod.snd x))
        f (prod a B) := by
  let z := h.pull h.drop
  let w := k.pull (pairMap h.drop h)
  intro Γ x p
  have m := h.fresh p
  obtain ⟨l⟩ := h.has p
  obtain ⟨b⟩ := k.has m
  obtain ⟨t⟩ := s.has p
  let r := E.proj p l
  obtain ⟨v₀⟩ := h.sub r
  obtain ⟨c⟩ := k.sub (h.lift r)
  obtain ⟨e⟩ := s.sub r
  obtain ⟨q⟩ := h.var.has m
  obtain ⟨v⟩ := w.sub (Form.visit z m h.var)
  have u := Tree.lam l b ((Tree.app v₀.symm c.symm e.symm q).convert v)
  change Tree d (.term Γ _ (.lam _ _
    (.app _ _ _ (bound (a x) Γ.length (a x Γ :: Γ)))) _) at u
  rw [newest] at u
  exact ⟨u.trans (.eta l b t)⟩

theorem across (h : Form E a i) (k : Form E b i) (z : Same E a b i) (p : E.pt Γ x) :
    E.link (a x Γ :: Γ) x (b x Γ :: Γ) x .id := by
  obtain ⟨t⟩ := z p
  have e := Tree.extend t.base t
  let v := E.proj p t.left
  obtain ⟨l⟩ := h.sub v
  obtain ⟨r⟩ := k.sub v
  obtain ⟨m⟩ := z (E.fst v)
  have g := E.pair v t.right ((Tree.last t.left).convert (l.trans (m.trans r.symm)))
  exact E.change g (Tree.changeEnds e.contextSymm (.extend t.base t.right) (.snocId t.right))

theorem viaId (h : Form E a i) (q : Tree d (.context Γ Δ)) (r : E.link Γ x Δ y .id) :
    Check d (.term Γ (a x Γ) (a y Δ) (.U i)) := by
  obtain ⟨t⟩ := h.has (E.snd r)
  obtain ⟨w⟩ := h.sub r
  exact ⟨w.symm.trans (Tree.changeBase q.contextSymm t.actId)⟩

theorem sameFill (h : Form E a i) (k : Form h.bind B j) (s : TermAt E f a)
    (t : TermAt E g a) (q : EqAt E f g a) :
    Same E (fill B f) (fill B g) j := by
  intro Γ x p
  obtain ⟨u⟩ := q p
  have r : h.bind.link Γ (x,f x) Γ (x,g x) .id :=
    ⟨s.slot p,t.slot p,E.refl p,⟨(Tree.substId u.right).trans u.symm⟩⟩
  exact viaId k u.base r

theorem over (h : Form E a i) (k : Form E b i) (z : Same E a b i) :
    Arrow k.bind h.bind id :=
  (pairMap k.drop h).comp ((k.var.convert (k.pull k.drop) (fun p => z.rev p.pos)).insert
    (h.pull k.drop))

theorem acrossBody (h : Form E a i) (k : Form E b i) (z : Same E a b i) (p : E.pt Γ x) :
    h.bind.link (a x Γ :: Γ) (x,bound (a x) Γ.length)
      (b x Γ :: Γ) (x,bound (b x) Γ.length) .id := by
  have l := h.fresh p
  have r := (over h k z).pt (k.fresh p)
  have m := across h k z p
  refine ⟨l,r,m,?_⟩
  obtain ⟨w⟩ := z p
  have e := Tree.extend w.base w
  obtain ⟨c⟩ := viaId h e m
  obtain ⟨v⟩ := h.var.has r
  change Check d (.term _ (.sub _ (a x (b x Γ :: Γ))
      (bound (b x) Γ.length (b x Γ :: Γ)) .id)
      (bound (a x) Γ.length (a x Γ :: Γ)) (a x (a x Γ :: Γ)))
  rw [newest,newest]
  change Tree d (.has _ (bound (b x) Γ.length (b x Γ :: Γ)) (a x (b x Γ :: Γ))) at v
  rw [newest] at v
  exact ⟨(Tree.changeBase e.contextSymm (Tree.substId v)).convert c.symm⟩

variable (h : Form E a i) (k : Form E b i) (z : Same E a b i)
  (v : Form h.bind C j) (w : Same h.bind B C j)
include h k z v w

theorem piEq : Same E (prod a B) (prod b C) (max i j) := by
  intro Γ x p
  obtain ⟨c⟩ := z p
  obtain ⟨q⟩ := w (h.fresh p)
  obtain ⟨r⟩ := viaId v (.extend c.base c) (acrossBody h k z p)
  exact ⟨Tree.pi c (q.trans r)⟩

theorem applyAlong (r : Form h.bind B j) (t₀ : TermAt E t a)
    (s : EqAt E f g (prod a B)) (e : EqAt E t u a) :
    EqAt E (act a B f t) (act b C g u) (fill B t) := by
  intro Γ x p
  obtain ⟨c⟩ := z p
  obtain ⟨q⟩ := w (h.fresh p)
  obtain ⟨b⟩ := viaId v (.extend c.base c) (acrossBody h k z p)
  obtain ⟨m⟩ := s p
  obtain ⟨n⟩ := e p
  obtain ⟨a'⟩ := r.sub (h.visit p t₀)
  exact ⟨(Tree.app c (q.trans b) m n).convert a'⟩

theorem lambdaAlong (r : Form h.bind B j) (s : EqAt h.bind L L' B)
    (t : TermAt h.bind L' B) :
    EqAt E (abs a B L) (abs b C L') (prod a B) := by
  intro Γ x p
  let m := h.fresh p
  obtain ⟨c⟩ := z p
  obtain ⟨q⟩ := w m
  let e := Tree.extend c.base c
  let u := acrossBody h k z p
  obtain ⟨a'⟩ := viaId v e u
  obtain ⟨l⟩ := s m
  obtain ⟨g⟩ := t.has (h.bind.snd u)
  obtain ⟨n⟩ := t.sub u
  obtain ⟨a₀⟩ := viaId r e u
  exact ⟨Tree.lam c (q.trans a') (l.trans
    (n.symm.trans ((Tree.changeBase e.contextSymm (Tree.substId g)).convert a₀.symm)))⟩

end GeneralIIR.Tight.Section

/-! Exact characterization of the fragment at all judgments.
An old use of naturality at the highest sort can violate the cap
although the universal family itself reindexes within the cap. -/
namespace GeneralIIR.Tight
open Stratification.FiniteBounds

variable {d : Window} {g : Cell}

set_option maxHeartbeats 2000000 in
theorem ofBound (p : GeneralIIR.Tree d.display g) (h : height p ≤ d.cap)
    (ec : Covers d.cost (heads p)) :
    ∃ q : Tree d g, q.lower = p := by
  have ha := basisOfBound _ p h
  clear h
  induction p <;> simp only [basis,heads,Tree.costAppend,Tree.costNone,Tree.costSingle] at ha ec
  case empty =>
    exact ⟨.empty,rfl⟩
  case extend xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.extend up uq,rfl⟩
  case contextSymm xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.contextSymm up,rfl⟩
  case contextTrans xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.contextTrans up uq,rfl⟩
  case arrowSymm xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.arrowSymm up,rfl⟩
  case arrowTrans xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.arrowTrans up uq,rfl⟩
  case symm xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.symm up,rfl⟩
  case trans xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.trans up uq,rfl⟩
  case changeEnds xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.changeEnds up uq ut,rfl⟩
  case changeBase xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.changeBase up uq,rfl⟩
  case convert xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.convert up uq,rfl⟩
  case terminal xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.terminal up,rfl⟩
  case unique xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.unique up,rfl⟩
  case identity xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.identity up,rfl⟩
  case comp xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.comp up uq ut,rfl⟩
  case leftId xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.leftId up,rfl⟩
  case rightId xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.rightId up,rfl⟩
  case assoc xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.assoc up uq ut,rfl⟩
  case weaken xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.weaken up,rfl⟩
  case last xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.last up,rfl⟩
  case snoc xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.snoc up uq ut,rfl⟩
  case first xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.first up uq ut,rfl⟩
  case second xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.second up uq ut,rfl⟩
  case snocComp xp xq xt xu wp wq wt wu =>
    obtain ⟨hp,hq,ht,hu⟩ := ha
    obtain ⟨⟨⟨ep,eq⟩,et⟩,eu⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    obtain ⟨uu,rfl⟩ := wu eu hu
    exact ⟨.snocComp up uq ut uu,rfl⟩
  case snocId xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.snocId up,rfl⟩
  case subst xp xq xt xu wp wq wt wu =>
    obtain ⟨hp,hq,ht,hu⟩ := ha
    obtain ⟨⟨⟨ep,eq⟩,et⟩,eu⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    obtain ⟨uu,rfl⟩ := wu eu hu
    exact ⟨.subst up uq ut uu,rfl⟩
  case substId xp wp =>
    obtain ⟨up,rfl⟩ := wp ec ha
    exact ⟨.substId up,rfl⟩
  case substComp xp xq xt xu wp wq wt wu =>
    obtain ⟨hp,hq,ht,hu⟩ := ha
    obtain ⟨⟨⟨ep,eq⟩,et⟩,eu⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    obtain ⟨uu,rfl⟩ := wu eu hu
    exact ⟨.substComp up uq ut uu,rfl⟩
  case univ tag xp wp =>
    obtain ⟨hp,hta⟩ := ha
    obtain ⟨up,rfl⟩ := wp ec hp
    exact ⟨.univ tag up hta,rfl⟩
  case univSub tag xp wp =>
    obtain ⟨hp,hta⟩ := ha
    obtain ⟨up,rfl⟩ := wp ec hp
    exact ⟨.univSub tag up hta,rfl⟩
  case pi xp xq wp wq =>
    obtain ⟨hp,hq⟩ := ha
    obtain ⟨ep,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.pi up uq,rfl⟩
  case piSub xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.piSub up uq ut,rfl⟩
  case lam xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.lam up uq ut,rfl⟩
  case app xp xq xt xu wp wq wt wu =>
    obtain ⟨hp,hq,ht,hu⟩ := ha
    obtain ⟨⟨⟨ep,eq⟩,et⟩,eu⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    obtain ⟨uu,rfl⟩ := wu eu hu
    exact ⟨.app up uq ut uu,rfl⟩
  case beta xp xq xt xu wp wq wt wu =>
    obtain ⟨hp,hq,ht,hu⟩ := ha
    obtain ⟨⟨⟨ep,eq⟩,et⟩,eu⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    obtain ⟨uu,rfl⟩ := wu eu hu
    exact ⟨.beta up uq ut uu,rfl⟩
  case eta xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht⟩ := ha
    obtain ⟨⟨ep,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.eta up uq ut,rfl⟩
  case lamSub xp xq xt xu wp wq wt wu =>
    obtain ⟨hp,hq,ht,hu⟩ := ha
    obtain ⟨⟨⟨ep,eq⟩,et⟩,eu⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    obtain ⟨uu,rfl⟩ := wu eu hu
    exact ⟨.lamSub up uq ut uu,rfl⟩
  case constant tag xp xq wp wq =>
    obtain ⟨hp,hq,hta⟩ := ha
    obtain ⟨⟨hte,ep⟩,eq⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    exact ⟨.constant tag up uq ⟨hta,hte⟩,rfl⟩
  case constSub tag xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht,hta⟩ := ha
    obtain ⟨⟨⟨hte,ep⟩,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.constSub tag up uq ut ⟨hta,hte⟩,rfl⟩
  case compute tag xp xq xt wp wq wt =>
    obtain ⟨hp,hq,ht,hta⟩ := ha
    obtain ⟨⟨⟨hte,ep⟩,eq⟩,et⟩ := ec
    obtain ⟨up,rfl⟩ := wp ep hp
    obtain ⟨uq,rfl⟩ := wq eq hq
    obtain ⟨ut,rfl⟩ := wt et ht
    exact ⟨.compute tag up uq ut ⟨hta,hte⟩,rfl⟩

theorem sameJudgments (d : Window) (g : Cell) :
    Nonempty (Tree d g) ↔
    ∃ p : GeneralIIR.Tree d.display g, height p ≤ d.cap ∧ Covers d.cost (heads p) := by
  constructor
  · rintro ⟨p⟩
    exact ⟨_,p.valid⟩
  rintro ⟨p,h,e⟩
  obtain ⟨q,_⟩ := ofBound p h e
  exact ⟨q⟩

def testWindow (h : Nat) : Window := ⟨Builder.finished.display,h,fun _ => True⟩
theorem strictGoal (h : Nat) (q : SetLogic.PR 2) :
    limited h q ↔
    Nonempty (Tree (testWindow h) (.ty [] (Annotated.AccAll q) 0)) ∧
      ∃ t, Nonempty (Tree (testWindow h) (.has [] t (Annotated.AccAll q))) := by
  simp only [sameJudgments]
  constructor
  · rintro ⟨⟨a,p⟩,eq,⟨t,r⟩,k,u⟩
    change a = _ at eq
    subst a
    exact ⟨⟨p,k,fun _ _ _ _ => True.intro⟩,t,r,u,fun _ _ _ _ => True.intro⟩
  rintro ⟨⟨p,k,_⟩,t,r,u,_⟩
  exact ⟨⟨_,p⟩,rfl,⟨t,r⟩,k,u⟩

theorem oldCost (d : Display) (i : Nat) :
    ¬height (GeneralIIR.Tree.action (d := d) (.univ i (.empty)) (.identity .empty)) ≤ i+1 := by
  intro k
  have v := basisOfBound _ _ k
  simp only [GeneralIIR.Tree.action,basis] at v
  omega

theorem replacement (d : Display) (i : Nat) :
    ∃ p : GeneralIIR.Tree d (.term [] (pull [] (i+1) (.U i) .id)
         (pull [] (i+1) (.U i) .id) (.U (i+1))), height p ≤ i+1 :=
  let u : Tree ⟨d,i+1,fun _ => False⟩ (.term [] (pull [] (i+1) (.U i) .id)
         (.U i) (.U (i+1))) := .univSub i (.identity .empty) (Nat.le_refl _)
  ⟨_,u.left.valid.1⟩

end GeneralIIR.Tight

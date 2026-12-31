module

public import IIR.AdmissibleModel.Elimination

@[expose] public section

set_option autoImplicit false

/-! Cost of an IIR use. Ordinary type theory can be used at arbitrary
finite heights. Equations count in their own right. -/
namespace GeneralIIR.LevelSemantics
open IIR Stratification.FiniteBounds IIR.Space
variable {d : Display} {F : Nat → Prop} {n j : Nat} {A : Type} {V : Space A}

def ordinaryHead : Head → Prop
  | .inl s => Ordinary.standard s
  | .inr r => Ordinary.computational r

def accessible (n : Nat) (h : Head) := ordinaryHead h ∨ needed h ≤ n

structure Within (F : Nat → Prop) (n : Nat) (l : List Head) : Prop where
  covered : Covers F l
  cap : ∀ h ∈ l, accessible n h

variable {l r : List Head}

theorem Within.left (x : Within F n (l ++ r)) : Within F n l :=
  ⟨x.covered.left,fun h a => x.cap h (List.mem_append_left _ a)⟩

theorem Within.right (x : Within F n (l ++ r)) : Within F n r :=
  ⟨x.covered.right,fun h a => x.cap h (List.mem_append_right _ a)⟩

theorem Within.single {l : List Head} (h : Within F n l) (x : Head) (a : x ∈ l) :
    Within F n [x] := by
  constructor
  · intro y b
    rw [List.mem_singleton] at b
    subst y
    exact h.covered x a
  · intro y b
    rw [List.mem_singleton] at b
    subst y
    exact h.cap x a

theorem Within.one {u : Head} (e : Within F n [u]) : accessible n u :=
  e.cap u (List.mem_cons_self ..)

structure Slice (F : Nat → Prop) (V : Space A) (n j : Nat) : Prop where
  levels : ∀ i, i+1 ≤ j+1 → V.Q (V.univ (i+1)) (V.univ i) (V.univ i)
  products : ∀ i k, max i k ≤ j+1 → V.PiForm i k
  functions : ∀ i, i ≤ j+1 → V.PiIntro i
  symbols : ∀ s : Symbol, Thin.permitted F s → accessible n (.inl s) → s.cut ≤ j+1 →
    V.Equal [] (.const s) (.const s) s.type
  equations : ∀ r : Rule, Thin.permittedLaw F r → accessible n (.inr r) → r.cut ≤ j+1 →
    V.trueAt (r.law.goal [])

variable {Γ Δ : GeneralIIR.Context} {σ : GeneralIIR.Arr}

theorem atSymbolCapped (m : Matches d) (w : Slice F V n j) (s : Symbol) (e : Within F n [.inl s])
    (b : s.cut ≤ j+1) :
    V.trueAt (Cell.has Γ (.const s) (d.localType s)).erase := by
  change V.trueAt (.tm _ (.const s) (.const s) (d.localType s).erase)
  rw [Display.localType,erase_pull,m.declaration]
  apply Space.unit
  intro x y _
  have z : V.Env [] V.zero V.zero := by rw [Space.Env]; exact ⟨rfl,rfl⟩
  have q := (w.symbols s (permitted e.covered) e.one b).1 z
  change V.has (V.eval (s.type.sub .nil) x) (V.eval (.const s) x) (V.eval (.const s) y)
  rw [Language.subAt V.exactApp _ (Language.nil _ _),Language.decl,Language.decl]
  rw [Language.decl] at q
  exact q

theorem atLawCapped (m : Matches d) (w : Slice F V n j) (r : Rule) (e : Within F n [.inr r])
    (b : r.cut ≤ j+1) :
    V.trueAt (Cell.term [] (d.lhs r) (d.rhs r) (d.lawType r)).erase := by
  change V.trueAt (.tm [] (d.lhs r).erase (d.rhs r).erase (d.lawType r).erase)
  rw [m.source,m.target,m.result]
  exact w.equations r (paid e.covered) e.one b

theorem freeAt (m : Matches d) (w : Slice F V n j) {g : Cell} (p : Tree d g)
    (e : Within F n (heads p)) (hb : annotation p ≤ j) : V.trueAt g.erase := by
  let rules : LocalRules d (fun x => Within F n [x]) V j :=
    ⟨w.levels, w.products, w.functions,
      fun s cost bound _ => atSymbolCapped m w s cost bound, atLawCapped m w⟩
  exact rules.sound m p (fun x hx => e.single x hx) hb

end GeneralIIR.LevelSemantics

/-! The machine evaluates closed syntax without consulting its PER
table. Extending the table preserves such judgments even though it
can add related environments in an open context. -/
namespace GeneralIIR.Joint
open SetLogic SetLogic.PR IIR IIR.Numeric IIR.Arithmetic IIR.Table IIR.Epoch IIR.Reduce.Slice

noncomputable section
variable {D : Type} {M : Model D} {w : D} {n j : Nat} {f : Frame M w}
variable {T S : Terms M w} {F : Nat → Prop}
variable {m : Machine (Digits M w)} {p : Rules (Digits M w)}

theorem Spine.further (v : Spine m p n T) (i : Nat) :
    ∃ U, Spine m p (n+i+1) U ∧ Extends m T U := by
  induction i with
  | zero => exact v.extend
  | succ y ih =>
    obtain ⟨Z,h,w⟩ := ih
    obtain ⟨R,a,b⟩ := h.extend
    exact ⟨R,a,w.chain b⟩

variable {u t a : IIR.Expr}
theorem Spine.moveClosed {k : Nat} (v : Spine m p (n+1) T) (b : Spine m p (k+1) S)
    (d : Extends m T S) (e : m.Exact)
    (h : (Base.target v e).Rel [] u t a) : (Base.target b e).Rel [] u t a := by
  rintro _ _ ⟨rfl,rfl⟩
  obtain ⟨x,z,r,s,A,B,H⟩ := h (r := (Base.target v e).zero) (s := (Base.target v e).zero) ⟨rfl,rfl⟩
  exact ⟨x,z,r,s,A,B,d.grows H⟩

theorem Spine.liftClosed {k : Nat} (v : Spine m p (n+1) T) (b : Spine m p (k+1) S)
    (d : Extends m T S) (e : m.Exact)
    (h : (Base.target v e).Equal [] u t a) : (Base.target b e).Equal [] u t a :=
  ⟨v.moveClosed b d e h.1,v.moveClosed b d e h.2⟩

namespace Gate
open GeneralIIR.LevelSemantics (Slice)
variable (s : Gate (machine f) (rules (machine f)) n T)
variable (laws : Thin.Laws F (Ambient.target s (exactMachine f)) (n+1))
variable (r : Spine (machine f) (rules (machine f)) (j+2) S)
variable (inc : Extends (machine f) s.outer S)

include s laws r inc in
theorem freeLaws : Slice F (Base.target r (exactMachine f)) (n+1) j where
  levels _ h := r.level (Nat.lt_succ_of_le h)
  products _ _ h := r.piForm (exactMachine f) _ (Nat.lt_succ_of_le h)
  functions i _ := r.piIntro (exactMachine f) (Realize.code _) i
  symbols x p h l := by
    rcases h with y|y
    · exact Base.symbols r (exactMachine f) x y l []
    exact Spine.liftClosed (Gate.built s) r inc (exactMachine f) (laws.symbols x p y [])
  equations x p h l := by
    rcases h with y|y
    · exact Base.equations r (exactMachine f) x y l []
    exact Spine.liftClosed (Gate.built s) r inc (exactMachine f) (laws.equations x p y [])

end Gate

namespace Gate
variable {q : PR 2}
theorem readExtended (s : Gate (machine f) (rules (machine f)) (n+2) T)
    (r : Spine (machine f) (rules (machine f)) (j+2) S)
    (inc : Extends (machine f) s.outer S)
    (p : (Base.target r (exactMachine f)).Equal [] (IIR.AccAll q) (IIR.AccAll q) (.U 0))
    (v : (Base.target r (exactMachine f)).Equal [] u u (IIR.AccAll q)) :
    SetInduction M w (f.arithmetic.rel q) := by
  obtain ⟨R,_,w₀,b⟩ := s.bottom
  let V := Base.target r (exactMachine f)
  have env : V.Env [] V.zero V.zero := ⟨rfl,rfl⟩
  obtain ⟨i,o,x,y,h,k,l⟩ := p.1 env
  rw [Language.level] at o
  have e : some (tower (machine f) 0) = some i := o
  obtain rfl := Option.some.inj e
  change Q (machine f) S _ _ _ at l
  rw [← (inc.stable ((s.built.checks.below 0).mpr (by omega))).2,b] at l
  obtain ⟨i,d,c⟩ := v.1 env
  have eq := Option.some.inj (h.symm.trans d)
  subst i
  change LiftRel (Q (machine f) S x) _ _ at c
  rw [← (inc.stable (w₀.stable l.1).1).2] at c
  apply s.descend (u := u)
  · apply Space.unit
    rintro _ _ ⟨rfl,rfl⟩
    rw [Language.level]
    refine ⟨_,rfl,x,y,h,k,?_⟩
    change Q (machine f) s.outer (tower (machine f) 0) x y
    rw [b]
    exact l
  · apply Space.unit
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨x,h,c⟩

end Gate
end

end GeneralIIR.Joint

namespace UniverseLevels

section
/-! The only capped uses are IIR primitives, including their computation laws.
An ordinary MLTT signature may be instantiated at *any* external level. -/
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}
namespace Mixed
open GeneralIIR GeneralIIR.Joint Stratification.FiniteBounds IIR.Arithmetic SetLogic.Ordinal
open GeneralIIR.LevelSemantics (freeAt Within seenHead)

def boundedIIR (h b : Nat) (q : PR 2) : Prop :=
  ∃ A : Ty (Con.nil Builder.finished.display) 0, A.code = Annotated.AccAll q ∧
    ∃ t : Tm A, ∃ L : List Nat, L.length ≤ b ∧
      Within (fun i => i ∈ L) (h+1) (heads A.formed ++ heads t.formed)

theorem allowExtra {h : Nat} (z : joint h b q) : boundedIIR h b q := by
  obtain ⟨A,e,t,p,r,L,l,h₀⟩ := z
  refine ⟨A,e,t,L,l,h₀,fun x a => Or.inr ?_⟩
  rcases List.mem_append.mp a with u|u
  · exact seenHead A.formed Builder.faithful (Nat.le_trans (Nat.le_max_left ..) p) u
  · exact seenHead t.formed Builder.faithful (Nat.le_trans (Nat.le_max_left ..) r) u

theorem freeBase (p : boundedIIR (k+2) b q) :
    Provable (theory k b) (PR.WF q) := by
  obtain ⟨A,e,t,L,l,s⟩ := p
  apply withGate (n := k) (A := fun i => i ∈ L) (pure_wf q) l (fun _ _ a => a)
  intro D M w f T g c
  obtain ⟨N,u,v⟩ : ∃ N, annotation A.formed ≤ N ∧ annotation t.formed ≤ N :=
    ⟨_,Nat.le_max_left ..,Nat.le_max_right ..⟩
  obtain ⟨R,r,inc⟩ := g.built.further (N+1)
  have x := Gate.freeLaws (j := k+2+2+N) g (jointLaws g c) r inc
  have y := freeAt Builder.faithful x A.formed s.left (by omega)
  have z := freeAt Builder.faithful x t.formed s.right (by omega)
  change (Base.target r (exactMachine f)).Equal [] A.code.erase A.code.erase (.U 0) at y
  change (Base.target r (exactMachine f)).Equal [] t.code.erase t.code.erase A.code.erase at z
  rw [e,Annotated.eraseAccAll] at y z
  apply (wf_arithmetic f.kp f.ext q).mpr
  intro w' f'
  obtain rfl := Origin.omega_unique f.kp f.ext
    ((Origin.natural_iff f.kp f.ext).mp f.nat) ((Origin.natural_iff f.kp f.ext).mp f'.nat)
  have u : f' = f := Subsingleton.elim _ _
  rw [u]
  exact g.readExtended r inc y z

theorem freeBound (k b : Nat) : measured (boundedIIR (k+2) b) ≤ o (theory k b) :=
  sup_le fun c => line_le ⟨c.property.1.1,freeBase c.property.1.2⟩ c.property.2

end Mixed

end

section
/-! Reading the domain of the displayed goal already forces two levels.
Only formation of the type is used, independent of its inhabitant. -/
open GeneralIIR Stratification.FiniteBounds
variable {g : Cell} {h : Nat}

def demanded : GeneralIIR.Term → Nat
  | .const s => Builder.finished.display.level s
  | .pi A _ => demanded A
  | .app A _ f _ => max (demanded A) (demanded f)
  | _ => 0

def goalCost : Cell → Nat
  | .term _ t u _ => max (demanded t) (demanded u)
  | _ => 0

set_option maxHeartbeats 600000 in
theorem demandedBound (h : Nat) (p : Tree Builder.finished.display g) :
    annotation p ≤ h → goalCost g ≤ h ∧ endLevels g ≤ h := by
  induction p <;>
    simp_all only [annotation,endLevels,goalCost,Cell.ok,Cell.map,Cell.has,Cell.ty,
      applyLast,pull,term,context,demanded,Nat.max_le,Nat.zero_le,and_true,true_and] <;>
    grind only

theorem naturalCost (q : SetLogic.PR 2) : 2 ≤ demanded (Annotated.AccAll q) := by
  exact Nat.le_refl 2

theorem minimum {q : SetLogic.PR 2} (p : limited h q) : 2 ≤ h := by
  obtain ⟨A,e,_,l,_⟩ := p
  have c := (demandedBound h A.formed (Nat.le_trans (Nat.le_max_left _ _) l)).1
  change max (demanded A.code) (demanded A.code) ≤ h at c
  rw [e, Nat.max_self] at c
  exact Nat.le_trans (naturalCost _) c

end

end UniverseLevels

/-! The extra cost is an IIR cost, even if ordinary type theory
and structural rules are unrestricted. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds LevelSemantics
variable {h : Nat} {r : Levels} {l : Nat} {F : Nat → Prop}
  {d : Display} {g : Cell} {a : Head}

private theorem below (u : accessible (h+1) (.inl (.fold r l))) :
    max r.top l + 1 ≤ h := by
  have v := Or.resolve_left u (id : ¬ False)
  change max r.top l + 2 ≤ h+1 at v
  omega

theorem extraOf (p : requires (accessible (h+1)) a) : extra a ≤ h := by
  have upper {s : Levels} {i : Nat} (w : bothFolds (accessible (h+1)) s i) :
      max s.data i+2 ≤ h := by
    have k := below w.1
    have e := below w.2
    unfold Levels.ih at e
    omega
  have lower {s : Levels} (q : accessible (h+1) (.inl (.fold s (s.data+1)))) :
      s.data + 2 ≤ h := by
    have k := below q
    omega
  rcases a with s|s
  · cases s <;> first | exact Nat.zero_le _ | skip
    case intro r => exact lower (s := r) p
    case elim r l => exact upper (s := r) (i := l) p
  · cases s <;> first | exact Nat.zero_le _ | skip
    case out r => exact lower (s := r) p
    case elim r l => exact upper (s := r) (i := l) p

theorem crossover (m : Matches d) (p : GeneralIIR.Tree d g)
    (c : Within F (h+1) (heads p)) :
    ∀ x ∈ heads p, extra x ≤ h ∧ (ordinaryHead x ∨ TightAt h x) := by
  have z := (dependencies m (accessible (h+1)) p c.cap).1
  intro x y
  have e := extraOf (z x y)
  exact ⟨e,Or.imp_right (fun k => ⟨k,e⟩) (c.cap x y)⟩

theorem freeTwo (m : Matches d) (p : GeneralIIR.Tree d g)
    (c : Within F 3 (heads p)) (f : ∀ i, ¬ F i) :
    ∀ x ∈ heads p, ZeroCost x := by
  intro x y
  rcases (crossover (h:=2) m p c x y).2 with e|e
  · rcases x with z|z <;> cases z <;>
      first | exact True.intro | exact False.elim e
  · exact uncharged e (fun i v => f i (c.covered x y i v))

theorem emptyCalls (p : GeneralIIR.Tree Builder.finished.display g)
    (c : Within (fun _ => False) 3 (heads p)) :
    (∀ r, .inl (.intro r) ∈ heads p → OnlyLow r) ∧
    (∀ r, .inr (.out r) ∈ heads p → OnlyLow r) ∧
    (∀ r l, .inl (.elim r l) ∈ heads p → OnlyLow r ∧ l = 0) ∧
    (∀ r l, .inr (.elim r l) ∈ heads p → OnlyLow r ∧ l = 0) ∧
    (∀ r, .inl (.out r) ∈ heads p → Outer r) ∧
    (∀ r, .inl (.fam r) ∈ heads p → Outer r) := by
  have q := freeTwo Builder.faithful p c (fun _ => id)
  exact ⟨fun _ h => q _ h,fun _ h => q _ h,fun _ _ h => q _ h,
    fun _ _ h => q _ h,fun _ h => q _ h,fun _ h => q _ h⟩

end GeneralIIR.Tight

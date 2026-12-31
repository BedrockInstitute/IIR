module

public import IIR.Bounds.LocalSoundness

@[expose] public section

set_option autoImplicit false

/-!
A declaration in a displayed judgement has a type pulled back along
the terminal substitution. Evaluate that substitution directly. No
unbounded auxiliary derivation of the primitive type is required. -/
namespace Stratification.FiniteBounds
open IIR GeneralIIR
variable {d : Display} {F : Nat → Prop}
variable {Γ Δ : GeneralIIR.Context} {σ : GeneralIIR.Arr}

theorem localSymbol (m : Matches d) (s : Symbol) (e : Covers F [.inl s]) :
    Thin.Valid F (GeneralIIR.Cell.has Γ (.const s) (d.localType s)).erase := by
  change Thin.Valid F (.tm _ (.const s) (.const s) (d.localType s).erase)
  rw [Display.localType,erase_pull,m.declaration]
  refine ⟨s.cut,fun V _ b w => ?_⟩
  apply Space.unit
  intro x y _
  have z : V.Env [] V.zero V.zero := by rw [Space.Env]; exact ⟨rfl,rfl⟩
  have q := (w.symbols s (permitted e) b []).1 z
  change V.has (V.eval (s.type.sub .nil) x) (V.eval (.const s) x) (V.eval (.const s) y)
  rw [Language.subAt V.exactApp _ (Language.nil _ _),Language.decl,Language.decl]
  rw [Language.decl] at q
  exact q

theorem localSub (m : Matches d) (s : Symbol) (e : Covers F [.inl s])
    (a : Thin.Valid F (GeneralIIR.Cell.map Γ σ Δ).erase) :
    Thin.Valid F (GeneralIIR.Cell.term Γ (.sub Δ (d.localType s) (.const s) σ)
      (.const s) (d.localType s)).erase := by
  apply (localSymbol (Γ:=Γ) m s e).two a
  intro A V x u
  apply Space.same_value x
  intro r h
  obtain ⟨_,_,g,_⟩ := u h
  change V.eval (IIR.Expr.sub (.const s) σ.erase) r = V.eval (.const s) r
  rw [Language.subAt V.exactApp _ g,Language.decl,Language.decl]

theorem localLaw (m : Matches d) (r : Rule) (e : Covers F [.inr r]) :
    Thin.Valid F (GeneralIIR.Cell.term [] (d.lhs r) (d.rhs r) (d.lawType r)).erase := by
  change Thin.Valid F (.tm [] (d.lhs r).erase (d.rhs r).erase (d.lawType r).erase)
  rw [m.source,m.target,m.result]
  exact ⟨r.cut,fun V _ b w => w.equations r (paid e) b []⟩

end Stratification.FiniteBounds

/-! Interpret the charged displayed rules without first deriving
a complete unlabelled typing tree. -/
namespace Stratification.FiniteBounds
open IIR GeneralIIR IIR.Space

theorem sound {d : Display} (m : Matches d) {g : Cell} (p : Tree d g)
    {F : Nat → Prop} (e : Covers F (heads p)) : Thin.Valid F g.erase := by
  refine ⟨annotation p + 1, ?_⟩
  intro A V n h w
  apply GeneralIIR.LevelSemantics.preciseAt m (n := annotation p) _ p e (Nat.le_refl _)
  exact ⟨fun i l => w.levels i (Nat.le_trans l h),
    fun i j l => w.products i j (Nat.le_trans l h),
    fun i l => w.functions i (Nat.le_trans l h),
    fun s a l => w.symbols s a (Nat.le_trans l h),
    fun r a l => w.equations r a (Nat.le_trans l h)⟩

end Stratification.FiniteBounds

/-!
Only the distinct active data levels count. All other ordinary and
indexed levels, including target levels of elimination, remain unrestricted.
The semantics is applied directly to a displayed tree. -/
namespace Stratification.FiniteBounds
open IIR IIR.Thin IIR.Table SetLogic SetLogic.PR IIR.Numeric IIR.Arithmetic IIR.Epoch
open GeneralIIR
variable {k : Nat} {q : PR 2} {d : Display} {t A : GeneralIIR.Term}

def Meets (n : Nat) {g : Cell} (u : Tree d g) :=
  ∃ L : List Nat, L.length ≤ n ∧ Covers (fun i => i ∈ L) (heads u)

def Small (d : Display) (A : GeneralIIR.Term) (n : Nat) :=
  ∃ t, ∃ u : Tree d (.term [] t t A), Meets n u

theorem result (m : Matches d) (e : A.erase = IIR.AccAll q)
    (p : Small d A k) : SetLogic.Provable (Thin.theory k) (PR.WF q) := by
  obtain ⟨t,u,L,b,v⟩ := p
  obtain ⟨n,a⟩ := sound m u v
  apply Increment.in_theory (Thin.pure k)
  intro D M w f j
  have l : Listed k (fun i => i ∈ L) := ⟨L,b,fun _ h => h⟩
  obtain ⟨T,s,c⟩ := purchase l f j (n+1)
  have z := a _ (Nat.le_refl n) (laws s c)
  change (Stage.Ordinary.target s (exactMachine f)).trueAt
    (.tm [] t.erase t.erase A.erase) at z
  rw [e] at z
  intro X _ progress i
  obtain ⟨x,r⟩ := Counting.num_total f i
  obtain ⟨_,g⟩ := Descent.atNumbers z (Stage.Counting.has_numeral s r)
  have b₀ : Basic (actual f) (Lookup M X) := Seen.table (actual f) (Epoch.E.fixed X)
  exact Stage.Access.represented s q b₀ progress r g

theorem more {n : Nat} (l : k ≤ n) (p : Small d A k) : Small d A n := by
  obtain ⟨t,u,L,b,v⟩ := p
  exact ⟨t,u,L,Nat.le_trans b l,v⟩

theorem always {g : Cell} (u : Tree d g) :
    Meets ((heads u).flatMap dataLevels).length u := by
  refine ⟨_,Nat.le_refl _,?_⟩
  intro h l i b
  exact List.mem_flatMap.mpr ⟨h,l,b⟩

theorem precise (u : Tree d (.term [] t t A)) :
    Meets k u ↔ ∃ L : List Nat, L.length ≤ k ∧ (heads u).flatMap dataLevels ⊆ L := by
  constructor
  · rintro ⟨L,b,e⟩
    refine ⟨L,b,?_⟩
    intro i h
    obtain ⟨c,h,r⟩ := List.mem_flatMap.mp h
    exact e c h i r
  · rintro ⟨L,b,e⟩
    exact ⟨L,b,fun c h _ r => e (List.mem_flatMap.mpr ⟨c,h,r⟩)⟩

end Stratification.FiniteBounds

/-! A fixed finite stage already proves a line which forces more distinct
active levels than the stage index in every displayed proof tree. -/
namespace Stratification.FiniteBounds
open IIR SetLogic SetLogic.PR SetLogic.Ordinal GeneralIIR
open RecursiveMahlo (stage lift_stage same_stage external)

def budget (n : Nat) (q : PR 2) : Prop :=
  Small Builder.finished.display (Annotated.AccAll q) n

theorem upper {n : Nat} {q : PR 2} (h : budget n q) :
    Provable (Thin.theory n) (PR.WF q) :=
  result Builder.faithful (Annotated.eraseAccAll q) h

theorem exact (q : PR 2) : Annotated.Wrap.Intrinsic q ↔ ∃ n, budget n q := by
  rw [Annotated.Wrap.translate]
  constructor
  · rintro ⟨t,⟨d⟩⟩
    exact ⟨_,t,d,always d⟩
  · rintro ⟨_,t,d,_⟩
    exact ⟨t,⟨d⟩⟩

theorem tower (n : Nat) :
    measured (budget n) ≤ o (Thin.theory n) ∧ o (Thin.theory n) < o (stage n) := by
  constructor
  · apply sup_le
    intro c
    exact line_le ⟨c.property.1.1,upper c.property.1.2⟩ c.property.2
  · rw [RecursiveMahlo.compare (same_stage n)]
    exact Thin.strict n

end Stratification.FiniteBounds

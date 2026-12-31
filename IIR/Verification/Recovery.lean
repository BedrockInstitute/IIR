module

public import IIR.Verification.Testing

@[expose] public section

set_option autoImplicit false

/-! Recover the dual only for inputs known to be original formulas. Distinguish the
four renaming instructions position by position. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

variable (Ax : AxSet) (U : Extra)

theorem checkDual : DualRulesSem (value Ax U) where
  dualMem _ _  := by
    intro n A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeMem h
    rfl
  dualNmem _ _  := by
    intro n A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeNmem h
    rfl
  dualAd _  := by
    intro n A h
    obtain ⟨_, rfl, rfl⟩ := seeAd h
    rfl
  dualNad _  := by
    intro n A h
    obtain ⟨_, rfl, rfl⟩ := seeNad h
    rfl
  dualBoth _ _ u v ha hb := by
    intro n A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeBoth h
    obtain rfl := (show Dual _ u from ha) _ rfl
    obtain rfl := (show Dual _ v from hb) _ rfl
    rfl
  dualEither _ _ u v ha hb := by
    intro n A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeEither h
    obtain rfl := (show Dual _ u from ha) _ rfl
    obtain rfl := (show Dual _ v from hb) _ rfl
    rfl
  dualEvery _ u ha := by
    intro n A h
    obtain ⟨_, rfl, rfl⟩ := seeEvery h
    obtain rfl := (show Dual _ u from ha) _ rfl
    rfl
  dualExists _ u ha := by
    intro n A h
    obtain ⟨_, rfl, rfl⟩ := seeExists h
    obtain rfl := (show Dual _ u from ha) _ rfl
    rfl

theorem checkMove : MoveRulesSem (value Ax U) where
  moveShift x := by
    change Move shift x (s x)
    intro m n σ h i e
    cases h
    subst x
    rfl
  moveShift₂ x := by
    change Move Raw.shift₂ x (s (s x))
    intro m n σ h i e
    cases h
    subst x
    rfl
  moveHead x := by
    change Move (assign x) z x
    intro m n σ h i e
    cases h
    cases i using Fin.cases with
    | zero => rfl
    | succ => contradiction
  moveTail x j := by
    change Move (assign x) (s j) j
    intro m n σ h i e
    cases h
    cases i using Fin.cases with
    | zero => contradiction
    | succ => exact s_inj.mp e
  moveBound r := by
    change Move (under r) z z
    intro m n σ h i e
    cases h
    cases i using Fin.cases with
    | zero => rfl
    | succ => contradiction
  moveStep r x y ih := by
    change Move r x y at ih
    change Move (under r) (s x) (s y)
    intro m n σ h i e
    cases h with
    | next a =>
      cases i using Fin.cases with
      | zero => contradiction
      | succ j => exact congrArg s (ih a j (s_inj.mp e))

end SetLogic.Horn.Check

/-! Reconstruct the premise sequent and the closed formula while retaining the given
renaming instruction. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

variable (Ax : AxSet) (U : Extra)

theorem checkRename : RenameRulesSem (value Ax U) where
  renameMem r _ _ u v ha hb := by
    intro n m σ act A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeMem h
    obtain rfl := (show Move r _ u from ha) act _ rfl
    obtain rfl := (show Move r _ v from hb) act _ rfl
    rfl
  renameNmem r _ _ u v ha hb := by
    intro n m σ act A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeNmem h
    obtain rfl := (show Move r _ u from ha) act _ rfl
    obtain rfl := (show Move r _ v from hb) act _ rfl
    rfl
  renameAd r _ u ha := by
    intro n m σ act A h
    obtain ⟨_, rfl, rfl⟩ := seeAd h
    obtain rfl := (show Move r _ u from ha) act _ rfl
    rfl
  renameNad r _ u ha := by
    intro n m σ act A h
    obtain ⟨_, rfl, rfl⟩ := seeNad h
    obtain rfl := (show Move r _ u from ha) act _ rfl
    rfl
  renameBoth r _ _ u v ha hb := by
    intro n m σ act A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeBoth h
    obtain rfl := (show Rename r _ u from ha) act _ rfl
    obtain rfl := (show Rename r _ v from hb) act _ rfl
    rfl
  renameEither r _ _ u v ha hb := by
    intro n m σ act A h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := seeEither h
    obtain rfl := (show Rename r _ u from ha) act _ rfl
    obtain rfl := (show Rename r _ v from hb) act _ rfl
    rfl
  renameEvery r _ u ha := by
    intro n m σ act A h
    obtain ⟨_, rfl, rfl⟩ := seeEvery h
    obtain rfl := (show Rename (under r) _ u from ha) (.next act) _ rfl
    rfl
  renameExists₁ r _ u ha := by
    intro n m σ act A h
    obtain ⟨_, rfl, rfl⟩ := seeExists h
    obtain rfl := (show Rename (under r) _ u from ha) (.next act) _ rfl
    rfl

end SetLogic.Horn.Check

/-! Check the original inclusion element by element. Reading weakening backwards
recovers only the original inclusion of sequents. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

variable (Ax : AxSet) (U : Extra)

theorem checkLists : ListsSem (value Ax U) where
  closeZero a := by
    change Closure z a a
    intro n A e u
    have h := lit_inj.mp (show (lit 0 : Word) = lit n from e)
    cases h
    exact u
  closeSucc n a b ih := by
    change Closure (s n) a b
    intro m A e u
    obtain ⟨k,rfl,rfl⟩ := lit_step e
    subst a
    exact (show Closure (lit k) _ b from ih) (.all A) rfl rfl
  liftEmpty := by
    intro n Γ e
    rw [seq_nil e]
    rfl
  liftCons a u g d ha hg := by
    intro n Γ e
    obtain ⟨x,t,rfl,rfl,rfl⟩ := seq_pair e
    obtain rfl := (show Rename shift _ u from ha) .raise x rfl
    obtain rfl := (show Lifted _ d from hg) t rfl
    rfl
  first a g := by
    intro n Γ e
    obtain ⟨x,_,rfl,rfl,rfl⟩ := seq_pair e
    exact ⟨x,List.mem_cons_self,rfl⟩
  later a b g ih := by
    intro n Γ e
    obtain ⟨_,t,rfl,rfl,rfl⟩ := seq_pair e
    obtain ⟨y,hy,eq⟩ := (show Present a _ from ih) t rfl
    exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩
  noItems d := by
    intro n Γ _ e _
    rw [seq_nil e]
    simp
  moreItems a g d ha hg := by
    intro n Γ Δ e f
    obtain ⟨x,t,rfl,rfl,rfl⟩ := seq_pair e
    obtain ⟨y,hy,eq⟩ := (show Present _ d from ha) Δ f
    intro k hb
    rcases List.mem_cons.mp hb with rfl | hc
    · exact form_inj eq ▸ hy
    · exact (show Subset _ d from hg) t Δ rfl f hc

  manyEmpty _ hn := by
    obtain ⟨n,rfl⟩ := (show Number _ from hn)
    exact ⟨n,rfl,[],rfl⟩
  manyCons _ _ _ ha hg := by
    obtain ⟨n,rfl,a,rfl⟩ := (show Formula _ _ from ha)
    obtain ⟨t,rfl⟩ := Arity.atNat (n := n) (show Many _ _ from hg)
    exact ⟨n,rfl,a::t,rfl⟩

end SetLogic.Horn.Check

/-! Recover the seven original KP axiom families. For separation and collection decode
the original bounded formula using the given ambient arity. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

variable (Ax : AxSet) (U : Extra)

theorem checkBasic : BasicSem (value Ax U) where
  extAx := ⟨_,rfl,KP.extAx⟩
  pairAx := ⟨_,rfl,KP.pairAx⟩
  unionAx := ⟨_,rfl,KP.union⟩
  infAx := ⟨_,rfl,KP.inf⟩
  foundation n a w na out h g u c := by
    obtain ⟨m,rfl,A,rfl,p⟩ := Arity.prev (show PureForm (s n) a from h)
    obtain rfl := (show Rename (under shift) _ w from g) (.next .raise) A rfl
    obtain rfl := (show Dual _ na from u) A rfl
    have e := (show Closure (lit m) (indOut _ _ _) out from c) (found A) rfl
    exact ⟨_,e (Core.found_code A).symm,KP.ind A p⟩
  separation n a _ _ w nw out h g u c := by
    obtain ⟨m,rfl,A,rfl,p⟩ := Arity.prev (show Bounded (s n) a from h)
    obtain rfl := (show Rename (under Raw.shift₂) _ w from g) (.next .twice) A rfl
    obtain rfl := (show Dual _ nw from u) _ rfl
    have e := (show Closure (lit m) (sepOut _ _) out from c) (separate A) rfl
    exact ⟨_,e (Core.sep_code A).symm,KP.sep A p⟩
  collection n a _ _ w nw u out h g j v c := by
    obtain ⟨m,rfl,A,rfl,p⟩ := Arity.prev (Arity.prev (show Bounded (s (s n)) a from h))
    obtain rfl := (show Rename (under (under shift)) _ w from g) (.next (.next .raise)) A rfl
    obtain rfl := (show Dual _ nw from j) _ rfl
    obtain rfl := (show Rename (under (under Raw.shift₂)) _ u from v) (.next (.next .twice)) A rfl
    have e := (show Closure (lit m) (colOut _ _) out from c) (collect A) rfl
    exact ⟨_,e (Core.col_code A).symm,KP.col A p⟩

end SetLogic.Horn.Check

/-! Recover the same arity for each concluding sequent. Take the cut formula from an
actual premise. The witness for EX must be an existing position. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

variable (Ax : AxSet) (U : Extra)

theorem checkLogic : LogicSem (value Ax U) where
  init n a b h g := by
    obtain ⟨m,rfl,Γ,j⟩ := (show Many n (join a (Raw.one b)) from h)
    obtain ⟨A,t,rfl,u,rfl⟩ := seq_pair j
    obtain ⟨B,d,rfl,e,rfl⟩ := seq_pair u
    have v := (show Dual (form A) (form B) from g) A rfl
    rw [form_inj v]
    exact ⟨m,rfl,[A,neg A],rfl,.init A⟩
  axiomRule n a h g := by
    obtain ⟨C,rfl,ax⟩ := (show Axiom Ax a from g)
    obtain ⟨m,rfl,_⟩ := (show Many n _ from h)
    refine ⟨m,rfl,[embed C],?_,.ax ax⟩
    change Raw.one (form C) = join (form (embed (n := m) C)) z
    rw [Core.embedded]
    rfl
  sub n g d h inc p := by
    obtain ⟨m,rfl,Δ,rfl⟩ := (show Many n d from h)
    obtain ⟨Γ,rfl,hg⟩ := Arity.atNat (n := m) (show Derives Ax _ g from p)
    exact ⟨m,rfl,Δ,rfl,.sub ((show Subset _ _ from inc) Γ Δ rfl rfl) hg⟩
  cut n a b g h negA p q := by
    obtain ⟨m,rfl,Γ,rfl⟩ := (show Many n g from h)
    obtain ⟨Δ,j,hg⟩ := Arity.atNat (n := m) (show Derives Ax _ (join a (seq Γ)) from p)
    obtain ⟨A,t,rfl,e,rfl⟩ := seq_pair j
    have tΓ := seq_inj e
    subst t
    obtain rfl := (show Dual (form A) b from negA) A rfl
    exact ⟨m,rfl,Γ,rfl,.cut A hg (read_deriv q)⟩

  bothRule n a b g h p q := by
    obtain ⟨m,rfl,Γ,j⟩ := (show Many n (join (both a b) g) from h)
    obtain ⟨C,t,e,rfl,rfl⟩ := seq_pair j
    obtain ⟨A,B,rfl,rfl,rfl⟩ := seeBoth e
    exact ⟨m,rfl,.and A B :: t,rfl,.and (read_deriv p) (read_deriv q)⟩
  eitherRule n a b g h p := by
    obtain ⟨m,rfl,Γ,j⟩ := (show Many n (join (either a b) g) from h)
    obtain ⟨C,t,e,rfl,rfl⟩ := seq_pair j
    obtain ⟨A,B,rfl,rfl,rfl⟩ := seeEither e
    exact ⟨m,rfl,.or A B :: t,rfl,.or (read_deriv p)⟩
  allRule n a g d h w p := by
    obtain ⟨m,rfl,Γ,j⟩ := (show Many n (join (every a) g) from h)
    obtain ⟨C,t,e,rfl,rfl⟩ := seq_pair j
    obtain ⟨A,rfl,rfl⟩ := seeEvery e
    obtain rfl := (show Lifted _ d from w) t rfl
    exact ⟨m,rfl,.all A :: t,rfl,.all (read_deriv p)⟩
  existsRule n a x u g h i e p := by
    obtain ⟨m,rfl,Γ,j⟩ := (show Many n (join (exists₁ a) g) from h)
    obtain ⟨C,t,v,rfl,rfl⟩ := seq_pair j
    obtain ⟨A,rfl,rfl⟩ := seeExists v
    obtain ⟨z,rfl⟩ := Arity.atNat (n := m) (show Position _ x from i)
    obtain rfl := (show Rename (assign _) _ u from e) (.plug z) A rfl
    exact ⟨m,rfl,.ex A :: t,rfl,.ex A z (read_deriv p)⟩
  fresh n g d h e p := by
    obtain ⟨m,rfl,Γ,rfl⟩ := (show Many n g from h)
    obtain rfl := (show Lifted _ d from e) Γ rfl
    exact ⟨m,rfl,Γ,rfl,.fresh (read_deriv p)⟩

end SetLogic.Horn.Check

/-! Recover the original S₀ axiom unchanged and all nine rules. The argument is
independent of any model and works for every arity and concluding sequent. -/
namespace SetLogic.Horn.Check
open Raw Rules Pat
variable {n m k : Nat} {a b c d g w x y : Word}

theorem checkCore (Ax : AxSet) (U : Extra) (h : ∀ {C : F 0}, KP C → Ax C) :
    Core (value Ax U) := by
  refine ⟨checkNum Ax U, checkForm Ax U, checkPureForm Ax U, checkBounded Ax U,
    checkDual Ax U, checkMove Ax U, checkRename Ax U, checkLists Ax U, checkBasic Ax U,
    checkLogic Ax U, ?_⟩
  intro a t
  obtain ⟨C,e,w⟩ := (show Axiom KP a from t)
  exact ⟨C,e,h w⟩

theorem checkSmall (b : Basis) : Closed (value (S₀ b) ignore) (small b) :=
  (small_iff b).mpr ⟨checkCore _ _ (fun h => S₀.base h),
    (show Axiom (S₀ b) (form b.extra) from ⟨_,rfl,.extra⟩)⟩

theorem small_iff_deriv (b : Basis) (Γ : Seq n) :
    Generated (small b) (target Γ) ↔ Deriv (S₀ b) Γ :=
  ⟨fun h => read_deriv ((checkSmall b).run h), small_generated⟩

end SetLogic.Horn.Check

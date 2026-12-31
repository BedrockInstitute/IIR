module

public import IIR.Height.Corollaries

@[expose] public section

set_option autoImplicit false

/-! A new occurrence in a displayed tree need not change its endpoints
or even the annotations of its closed term. -/
namespace MahloDomains.Pad
open GeneralIIR Stratification.FiniteBounds IIR
open GeneralIIR.Tight (Window reader)
open GeneralIIR.Tight.Builder (master)
variable {d : Window} {s : Symbol} {i : Nat} {A t : GeneralIIR.Term}

abbrev path (u : Tight.Tree d (.ty [] (d.display.type s) (d.display.level s)))
    (p : d.Permits (.inl s)) : Tight.Tree d (.map [] .id []) :=
  let b := Tight.Tree.first u (.terminal .empty) (.constant s .empty u p)
  let a := Tight.Tree.arrowTrans (.unique (.identity .empty)) b.arrowSymm
  a.arrowTrans a.arrowSymm

abbrev insert (a : Tight.Tree d (.ty [] A i)) (r : Tight.Tree d (.has [] t A))
    (u : Tight.Tree d (.ty [] (d.display.type s) (d.display.level s)))
    (p : d.Permits (.inl s)) : Tight.Tree d (.has [] t A) :=
  let g := Tight.Tree.subst .empty a r (path u p)
  let h := g.convert (.substId a)
  let f := Tight.Tree.substId r
  f.symm.trans (h.trans f)

theorem visit (a : Tight.Tree d (.ty [] A i)) (r : Tight.Tree d (.has [] t A))
    (u : Tight.Tree d (.ty [] (d.display.type s) (d.display.level s)))
    (p : d.Permits (.inl s)) :
    (.inl s : Head) ∈ heads (insert a r u p).lower ∧
    ∀ h ∈ heads r.lower, h ∈ heads (insert a r u p).lower := by
  simp only [Tight.Tree.lower,heads,List.mem_append,List.mem_singleton]
  grind

def charge (i : Nat) : Levels := ⟨.plain,i,i+1⟩

theorem addOne {h : Nat} {C : Nat → Prop} (j : Nat) (e : j+2 ≤ h) (c : C j)
    (a : Tight.Tree ⟨master,h,C⟩ (.ty [] A i))
    (r : Tight.Tree ⟨master,h,C⟩ (.has [] t A)) :
    ∃ l : Tight.Tree ⟨master,h,C⟩ (.has [] t A),
      (.inl (.fam (charge j)) : Head) ∈ heads l.lower ∧
      ∀ x ∈ heads r.lower, x ∈ heads l.lower := by
  have v : (charge j).top + 1 ≤ h := by simp [charge,Levels.top,Levels.data,Levels.sig]; omega
  have m : ∀ i ∈ active (charge j), C i := by simp [charge,active,Levels.data,c]
  have p : Window.Permits ⟨master,h,C⟩ (.inl (.fam (charge j))) :=
    ⟨by simp only [sizeOfHead, Symbol.cut]; omega,m⟩
  obtain ⟨u⟩ := (reader (charge j) h C v m).fam.1
  exact ⟨_,visit a r u p⟩

end MahloDomains.Pad

namespace MahloDomains.Positions
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch

section
/-! Only the levels strictly above the last selected position have to be
supplied separately. The permission list may contain unused positions. -/
open UniverseLevels UniverseLevels.Mixed Stratification.Finite IIR.RecursiveMahlo GeneralIIR.LevelSemantics GeneralIIR.Joint
variable {D : Type} {M : Model D} {w : D} {b k m : Nat} {L : List Nat}

theorem floorAt (f : Frame M w) (sat : Saturated M) (last : m ∈ L)
    (cap : m ≤ k) (len : L.length ≤ b)
    (t : Models M (theory (b-1+(k-m)) b)) :
    ∃ d, Floor f k (fun i => i ∈ L) d := by
  have pos := Nat.lt_of_lt_of_le (List.length_pos_of_mem last) len
  obtain ⟨d,g⟩ := common sat t (matrix _ _)
  have head : Sat M (one (d 0)) (Mixed.base (b-1+(k-m)) b) := g 0
  have cut : ∃ y, M.mem y (d 1) ∧ Plan M w (fun i => i ∈ L) k y := by
    rw [Mixed.base] at head
    split at head
    · rename_i h
      obtain rfl : m = k := by omega
      have e := (Tails.entry ((kp_rules M).mpr f.kp) _ 0 _).mp head
      have v := (nested _).mp (chain.map (fun _ => (domain_iff f.kp f.ext).mpr) e)
      have r : Supply M (insideD M (d 1)) b := by
        cases b with
        | zero => omega
        | succ b => exact ⟨d 0,(g 1).2,by simpa using v⟩
      exact activeAllocation f r len (fun _ _ i => i) last
    · rename_i h
      have u : Reached (fun i => i ∈ L) k (b-1+(k-m)-b) :=
        .inr ⟨m,cap,by omega,last⟩
      obtain ⟨y,c,p⟩ := UniverseLevels.allocate f ((readColumn ..).mp head) len (fun _ _ i => i) u
      exact ⟨y,c.elim (fun eq => eq.symm ▸ (g 1).2) ((g 1).1.1 (g 1).2),p⟩
  obtain ⟨y,c,p⟩ := cut
  let r : Nat → D := fun j => Nat.casesOn j y (fun i => d (i+1))
  refine ⟨r,p,fun i => (g (i+1)).1,?_⟩
  intro i
  cases i with
  | zero => exact c
  | succ i => exact (g (i+2)).2

end

section
/-! Height-sensitive allocation for the same marked pair of display trees.
The additional ordinary type-theoretic heads are not bounded. -/
open UniverseLevels UniverseLevels.Mixed Stratification.FiniteBounds IIR.Arithmetic GeneralIIR GeneralIIR.Joint GeneralIIR.LevelSemantics IIR.RecursiveMahlo
open GeneralIIR.LevelSemantics (Within freeAt)
variable {b k m : Nat} {q : PR 2} {L : List Nat}

def permits (k : Nat) (L : List Nat) (q : PR 2) : Prop :=
  ∃ A : Ty (Con.nil Builder.finished.display) 0, A.code = Annotated.AccAll q ∧
    ∃ t : Tm A, Within (fun i => i ∈ L) (k+2+1) (heads A.formed ++ heads t.formed)

theorem permits.bounded (p : permits k L q) (len : L.length ≤ b) :
    boundedIIR (k+2) b q := by
  obtain ⟨A,e,t,s⟩ := p
  exact ⟨A,e,t,L,len,s⟩

/-- The theory index is b-1+(k-m); thus only k-m ordinary sets remain
above the b Mahlo sets. Any permitted position may serve as m. -/
theorem heightBound (p : permits k L q) (last : m ∈ L) (cap : m ≤ k)
    (len : L.length ≤ b) :
    Provable (theory (b-1+(k-m)) b) (PR.WF q) := by
  obtain ⟨A,e,t,s⟩ := p
  apply complete
  intro M g
  obtain ⟨D,N,_,u,sat,ele⟩ := saturate M ((true_ext M).mp (g (.kp .extAx)))
  have v : Models N (theory (b-1+(k-m)) b) :=
    fun _ a => (ele _ (Mixed.pure (matrix _ _) a)).mpr (g a)
  have k₀ := (kp_rules N).mp (show Models N KP from fun _ a => v (.kp a))
  obtain ⟨w,o⟩ := Origin.has_natural k₀ u
  let f : Frame N w := ⟨k₀,u,o⟩
  obtain ⟨_,step⟩ := floorAt f sat last cap len v
  obtain ⟨back,tbl,perm⟩ := step.prepare f sat
  obtain ⟨_,gate,c⟩ := provision back tbl perm
  apply (ele _ (pure_wf q)).mp
  obtain ⟨n,z,v⟩ : ∃ n, annotation A.formed ≤ n ∧ annotation t.formed ≤ n :=
    ⟨_,Nat.le_max_left ..,Nat.le_max_right ..⟩
  obtain ⟨_,r,inc⟩ := gate.built.further (n+1)
  have x := Gate.freeLaws (j := k+2+2+n) gate (jointLaws gate c) r inc
  have y := freeAt Builder.faithful x A.formed s.left (by omega)
  have z := freeAt Builder.faithful x t.formed s.right (by omega)
  change (Base.target r (exactMachine f)).Equal [] A.code.erase A.code.erase (.U 0) at y
  change (Base.target r (exactMachine f)).Equal [] t.code.erase t.code.erase A.code.erase at z
  rw [e,Annotated.eraseAccAll] at y z
  apply (wf_arithmetic f.kp f.ext q).mpr
  intro w' f'
  obtain rfl := Origin.omega_unique f.kp f.ext
    ((Origin.natural_iff f.kp f.ext).mp f.nat) ((Origin.natural_iff f.kp f.ext).mp f'.nat)
  have eq : f' = f := Subsingleton.elim _ _
  rw [eq]
  exact gate.readExtended r inc y z

end

end MahloDomains.Positions

/-! Sharp calls force use of every possible effective data level, even
with unbounded ordinary MLTT and arbitrary substitution detours.
The conclusion concerns the actual two trees, not a nominated budget. -/
namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds LevelSemantics SetLogic SetLogic.PR UniverseLevels.Mixed MahloDomains IIR.RecursiveMahlo
variable {a k : Nat} {q : PR 2} {x : Head}

theorem effectiveLevel (z : accessible (k+3) x) (e : a ∈ dataLevels x) : a ≤ k := by
  have helper {r : Levels} (b : r.top+2 ≤ k+3) (u : a ∈ active r) : a ≤ k := by
    obtain ⟨_,h,rfl⟩ := whereActive.mp u
    rcases r with ⟨_|j,i,l⟩ <;> simp only [Levels.top,Levels.sig,Levels.data] at b h ⊢ <;> omega
  rcases x with s|s <;> cases s <;>
    simp only [dataLevels,List.not_mem_nil] at e <;> try contradiction
  all_goals
    have h := Or.resolve_left z (id : ¬ False)
    apply helper _ e
    simp only [needed,Symbol.cut,Rule.cut] at h
    omega

variable (A : Ty (Con.nil Builder.finished.display) 0) (t : Tm A)
def uses (a : Nat) := ∃ x ∈ heads A.formed ++ heads t.formed, a ∈ dataLevels x

theorem fullIf (e : A.code = Annotated.AccAll q)
    (cap : ∀ x ∈ heads A.formed ++ heads t.formed, accessible (k+3) x)
    (bad : ¬ boundedIIR (k+2) k q) : ∀ a, uses A t a ↔ a ≤ k := by
  intro u
  constructor
  · rintro ⟨y,h,f⟩
    exact effectiveLevel (cap y h) f
  · intro b
    apply Classical.byContradiction
    intro hv
    apply bad
    let L := List.range (k+1)
    refine ⟨A,e,t,L.erase u,?_,?_,cap⟩
    · have v : u ∈ L := List.mem_range.mpr (by omega)
      rw [List.length_erase_of_mem v]
      simp [L]
    · intro x j i f
      have ne : i ≠ u := fun r => hv ⟨x,j,r ▸ f⟩
      exact (List.mem_erase_of_ne ne).mpr (List.mem_range.mpr (Nat.lt_succ_of_le
        (effectiveLevel (cap x j) f)))

theorem meshUses (e : A.code = Annotated.AccAll (Scale.mesh 0 (k+1)))
    (cap : ∀ x ∈ heads A.formed ++ heads t.formed, accessible (k+3) x) :
    ∀ a, uses A t a ↔ a ≤ k := by
  apply fullIf A t e cap
  intro z
  have h := ((forceActive (k+1)).2 k k z).1
  omega

theorem testUses (n : Nat) (e : A.code = Annotated.AccAll (UniverseLevels.test k (n+1)))
    (cap : ∀ x ∈ heads A.formed ++ heads t.formed, accessible (k+3) x) :
    ∀ a, uses A t a ↔ a ≤ k := by
  apply fullIf A t e cap
  intro z
  have h := (forceBoth k (n+1)).2 k k z
  omega

end GeneralIIR.Tight

namespace MahloDomains.Positions
open SetLogic SetLogic.PR IIR UniverseLevels UniverseLevels.Mixed GeneralIIR GeneralIIR.LevelSemantics Stratification.FiniteBounds

section
/-! For a separating test, one cannot move a marked layer towards the
top without increasing this very proof's IIR height or its budget. -/
open GeneralIIR.Tight (effectiveLevel uses)
variable {b k m n : Nat} {L : List Nat}

theorem room (p : permits k L (UniverseLevels.test b n)) (len : L.length ≤ b)
    (last : m ∈ L) (cap : m ≤ k) : m+n+1 ≤ k := by
  have l := (testAccepted ..).mp (heightBound p last cap len)
  have pos := Nat.lt_of_lt_of_le (List.length_pos_of_mem last) len
  unfold marks at l
  omega

variable {A : Ty (Con.nil Builder.finished.display) 0} {t : Tm A}

theorem noIdle (e : A.code = Annotated.AccAll (UniverseLevels.test b n))
    (s : Within (fun i => i ∈ L) (k+3) (heads A.formed ++ heads t.formed))
    (len : L.length ≤ b) :
    L.length = b ∧ ∀ i, uses A t i ↔ i ∈ L := by
  have force := (forceBoth b n).2 k
  have bound := force _ ⟨A,e,t,L,Nat.le_refl _,s⟩
  refine ⟨by omega,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨x,h,q⟩
    exact s.covered x h i q
  · intro u
    apply Classical.byContradiction
    intro bad
    have l : (L.erase i).length = b-1 := by rw [List.length_erase_of_mem u]; omega
    have h : boundedIIR (k+2) (b-1) (UniverseLevels.test b n) := by
      refine ⟨A,e,t,L.erase i,by omega,?_,s.cap⟩
      intro x v j z
      have ne : j ≠ i := fun eq => bad ⟨x,v,eq ▸ z⟩
      exact (List.mem_erase_of_ne ne).mpr (s.covered x v j z)
    have low := force _ h
    have pos := List.length_pos_of_mem u
    omega

theorem actualRoom (e : A.code = Annotated.AccAll (UniverseLevels.test b n))
    (s : Within (fun i => i ∈ L) (k+3) (heads A.formed ++ heads t.formed))
    (len : L.length ≤ b) : ∀ m, uses A t m → m+n+1 ≤ k := by
  rintro m ⟨x,h,q⟩
  exact room ⟨A,e,t,s⟩ len (s.covered x h m q) (effectiveLevel (s.cap x h) q)

theorem forced (e : A.code = Annotated.AccAll (UniverseLevels.test b n))
    (s : Within (fun i => i ∈ L) (b+n+3) (heads A.formed ++ heads t.formed))
    (len : L.length ≤ b) : ∀ m, uses A t m ↔ m < b := by
  have narrow := actualRoom e s len
  intro m
  constructor
  · intro u
    have h := narrow _ u
    omega
  intro l
  apply Classical.byContradiction
  intro deny
  have h : boundedIIR (b+n+2) (b-1) (UniverseLevels.test b n) := by
    refine ⟨A,e,t,(List.range b).erase m,?_,?_,s.cap⟩
    · rw [List.length_erase_of_mem (List.mem_range.mpr l),List.length_range]
      exact Nat.le_refl _
    intro x v j z
    have ne : j ≠ m := fun eq => deny ⟨x,v,eq ▸ z⟩
    have r := narrow j ⟨x,v,z⟩
    exact (List.mem_erase_of_ne ne).mpr (List.mem_range.mpr (by omega))
  have u := (forceBoth b n).2 _ _ h
  omega

end

section
/-! Annotated and liberal IIR ceilings use the same licence list. The very
last level alone admits no additional ordinal strength at larger heights. -/
open GeneralIIR.Tight (uses)
open SetLogic.Ordinal
variable {b k m n : Nat} {L : List Nat} {q : PR 2}

def strict (k : Nat) (L : List Nat) (q : PR 2) : Prop :=
  ∃ A : Ty (Con.nil Builder.finished.display) 0, A.code = Annotated.AccAll q ∧
    ∃ t : Tm A, height A.formed ≤ k+2 ∧ height t.formed ≤ k+2 ∧
      Covers (fun i => i ∈ L) (heads A.formed ++ heads t.formed)

theorem strict.relax (p : strict k L q) : permits k L q := by
  obtain ⟨A,e,t,u,v,z⟩ := p
  refine ⟨A,e,t,z,fun x a => Or.inr ?_⟩
  rcases List.mem_append.mp a with l|l
  · exact seenHead A.formed Builder.faithful (Nat.le_trans (Nat.le_max_left ..) u) l
  · exact seenHead t.formed Builder.faithful (Nat.le_trans (Nat.le_max_left ..) v) l

theorem strictOrd (last : m ∈ L) (cap : m ≤ k) :
    measured (strict k L) ≤ o (theory (L.length-1+(k-m)) L.length) :=
  sup_le fun c => line_le ⟨c.property.1.1,
    heightBound c.property.1.2.relax last cap (Nat.le_refl _)⟩ c.property.2

theorem liberalOrd (last : m ∈ L) (cap : m ≤ k) :
    measured (permits k L) ≤ o (theory (L.length-1+(k-m)) L.length) :=
  sup_le fun c => line_le ⟨c.property.1.1,
    heightBound c.property.1.2 last cap (Nat.le_refl _)⟩ c.property.2

theorem onePosition (p : permits k [m] q) (cap : m ≤ k) :
    Provable (theory (k-m) 1) (PR.WF q) :=
  by simpa using (heightBound p (m:=m) (b:=1) (by simp) cap (Nat.le_refl _))

theorem terminal (p : permits k [k] q) : Provable Stratification.Finite.Theory (PR.WF q) := by
  have v := onePosition p (Nat.le_refl k)
  rw [Nat.sub_self,atFull (by decide : 0 < 1)] at v
  exact Tails.zeroProof.mp v

theorem terminalOrder :
    measured (fun q => ∃ k, permits k [k] q) ≤ o Stratification.Finite.Theory := by
  apply sup_le
  intro c
  obtain ⟨_,p⟩ := c.property.1.2
  exact line_le ⟨c.property.1.1,terminal p⟩ c.property.2

theorem eachLicence (p : permits k L (UniverseLevels.test b n)) (len : L.length ≤ b) :
    L.length = b ∧ ∀ i ∈ L, i+n+1 ≤ k := by
  obtain ⟨A,e,t,s⟩ := p
  obtain ⟨v,u⟩ := noIdle e s len
  exact ⟨v,fun i r => actualRoom e s len _ ((u i).mpr r)⟩

theorem firstOnly (p : permits (b+n) L (UniverseLevels.test b n)) (len : L.length ≤ b) :
    L.length = b ∧ ∀ i, i ∈ L ↔ i < b := by
  obtain ⟨A,e,t,s⟩ := p
  obtain ⟨v,u⟩ := noIdle e s len
  exact ⟨v,fun i => (u i).symm.trans (forced e s len i)⟩

theorem shiftTest (b n : Nat) :
    Annotated.Wrap.Intrinsic (UniverseLevels.test b n) ∧
    Provable (theory (b+n) b) (PR.WF (UniverseLevels.test b n)) ∧
    ∀ L : List Nat, L.length ≤ b → permits (b+n) L (UniverseLevels.test b n) →
       ∀ i, i ∈ L ↔ i < b := by
  refine ⟨(forceBoth ..).1,(testAccepted ..).mpr ?_,fun _ l p => (firstOnly p l).2⟩
  unfold marks
  omega

end

end MahloDomains.Positions

/-! Saturating the permitted support is an existence statement about
another derivation. It makes no claim about minimal support. -/
namespace MahloDomains.Pad
open GeneralIIR Stratification.FiniteBounds IIR
open GeneralIIR.Tight (uses ofBound)
open GeneralIIR.Tight.Builder (master)
variable {k : Nat} {L : List Nat} {C : Nat → Prop}

theorem addAll {i : Nat} {A t : GeneralIIR.Term}
    (cap : ∀ j ∈ L, j ≤ k) (cost : ∀ j ∈ L, C j)
    (a : Tight.Tree ⟨master,k+2,C⟩ (.ty [] A i))
    (r : Tight.Tree ⟨master,k+2,C⟩ (.has [] t A)) :
    ∃ l : Tight.Tree ⟨master,k+2,C⟩ (.has [] t A),
      (∀ j ∈ L, (.inl (.fam (charge j)) : Head) ∈ heads l.lower) ∧
      ∀ x ∈ heads r.lower, x ∈ heads l.lower := by
  induction L with
  | nil => exact ⟨r,by simp,fun _ h => h⟩
  | cons j L ih =>
    obtain ⟨l,g,f⟩ := ih (fun x e => cap x (List.mem_cons_of_mem j e))
      (fun x e => cost x (List.mem_cons_of_mem j e))
    obtain ⟨p,h,s⟩ := addOne j (Nat.add_le_add_right (cap j List.mem_cons_self) 2)
      (cost j List.mem_cons_self) a l
    refine ⟨p,fun x e => ?_,fun x e => s x (f x e)⟩
    rcases List.mem_cons.mp e with rfl|u
    · exact h
    · exact s _ (g x u)

variable {A : Ty (Con.nil master) 0} {t : Tm A}

theorem sameTerm (cap : ∀ j ∈ L, j ≤ k)
    (p : height A.formed ≤ k+2) (s : height t.formed ≤ k+2)
    (z : Covers (fun i => i ∈ L) (heads A.formed ++ heads t.formed)) :
    ∃ v : Tm A, t.code = v.code ∧ height v.formed ≤ k+2 ∧
      (∀ x ∈ heads t.formed, x ∈ heads v.formed) ∧ (∀ i, uses A v i ↔ i ∈ L) := by
  let d : Tight.Window := ⟨master,k+2,fun i => i ∈ L⟩
  obtain ⟨a,_⟩ := ofBound (d:=d) A.formed p z.left
  obtain ⟨r,e⟩ := ofBound (d:=d) t.formed s z.right
  obtain ⟨l,h,f⟩ := addAll cap (fun j e => e) a r
  let v : Tm A := ⟨t.code,l.lower⟩
  refine ⟨v,rfl,l.valid.1,fun x u => f x (e.symm ▸ u),fun i => ⟨?_,?_⟩⟩
  · rintro ⟨x,y,q⟩
    rcases List.mem_append.mp y with g|g
    · exact z.left x g i q
    · exact l.valid.2 x g i q
  · intro u
    exact ⟨_,List.mem_append_right _ (h i u),by simp [dataLevels,active,charge,Levels.data]⟩

theorem saturated (q : SetLogic.PR 2) (cap : ∀ j ∈ L, j ≤ k) :
    Positions.strict k L q ↔
    ∃ A : Ty (Con.nil master) 0, A.code = Annotated.AccAll q ∧ ∃ t : Tm A,
      height A.formed ≤ k+2 ∧ height t.formed ≤ k+2 ∧ (∀ i, uses A t i ↔ i ∈ L) := by
  constructor
  · rintro ⟨A,e,t,p,r,z⟩
    obtain ⟨v,_,s,_,u⟩ := sameTerm cap p r z
    exact ⟨A,e,v,p,s,u⟩
  · rintro ⟨A,e,t,p,s,h⟩
    exact ⟨A,e,t,p,s,fun x u i d => (h i).mp ⟨x,u,d⟩⟩

end MahloDomains.Pad

/-! An accessibility statement has a uniform formation proof.
    In particular the two resources of a given inhabitant can be projected
    without choosing different witnesses at the two bounds. -/
namespace UniverseLevels.Resources
open IIR SetLogic GeneralIIR Stratification.FiniteBounds
variable {k h b : Nat} {q : PR 2} {L : List Nat}

/-- Only the inhabitant, with its entire tree of premises. -/
def has (k : Nat) (F : Nat → Prop) (q : PR 2) :=
  ∃ t, ∃ v : Tree Builder.finished.display (.term [] t t (Annotated.AccAll q)),
    height v ≤ k+2 ∧ Covers F (heads v)

theorem atList : MahloDomains.Positions.strict k L q ↔ has k (fun i => i ∈ L) q := by
  constructor
  · rintro ⟨A,e,t,_,a,c⟩
    rw [has, ← e]
    exact ⟨t.code,t.formed,a,c.right⟩
  · rintro ⟨w,t,a,c⟩
    obtain ⟨p,r,u⟩ := Annotated.Layered.formFree q
    refine ⟨⟨_,p⟩,rfl,⟨w,t⟩,Nat.le_trans r (by omega),a,?_⟩
    intro s e i f
    rcases List.mem_append.mp e with l|l
    · exact False.elim (u s l i f)
    · exact c s l i f

theorem atHeight : limited (k+2) q ↔ has k (fun _ => True) q := by
  constructor
  · rintro ⟨A,e,t,_,a⟩
    rw [has, ← e]
    exact ⟨t.code,t.formed,a,fun _ _ _ _ => trivial⟩
  · rintro ⟨w,t,a,_⟩
    obtain ⟨p,r,_⟩ := Annotated.Layered.formFree q
    exact ⟨⟨_,p⟩,rfl,⟨w,t⟩,Nat.le_trans r (by omega),a⟩

theorem atBoth : joint (k+2) b q ↔ ∃ L : List Nat, L.length ≤ b ∧
    has k (fun i => i ∈ L) q := by
  constructor
  · rintro ⟨A,e,t,r,h,L,c,s⟩
    exact ⟨L,c,atList.mp ⟨A,e,t,r,h,s⟩⟩
  · rintro ⟨L,c,d⟩
    obtain ⟨A,e,t,r,h,s⟩ := atList.mpr d
    exact ⟨A,e,t,r,h,L,c,s⟩

/-- Height is measured on the very inhabitant that pays for the data levels. -/
theorem forgetHeight : budget b q ↔ ∃ k, joint (k+2) b q := by
  constructor
  · rintro ⟨w,p,L,c,s⟩
    exact ⟨height p,atBoth.mpr ⟨L,c,w,p,Nat.le_add_right _ _,s⟩⟩
  · rintro ⟨_,f⟩
    exact f.project.2

theorem emptyList : joint (k+2) 0 q ↔ has k (fun _ => False) q := by
  simp only [atBoth,Nat.le_zero,List.length_eq_zero_iff,exists_eq_left,List.not_mem_nil]

theorem singly : joint (k+2) 1 q ↔ ∃ i : Nat, has k (· = i) q := by
  constructor
  · intro d
    obtain ⟨L,c,t,u,r,p⟩ := atBoth.mp d
    match L with
    | [] => exact ⟨0,t,u,r,fun s a j e => False.elim (List.not_mem_nil (p s a j e))⟩
    | [i] => exact ⟨i,t,u,r,fun s a j e => List.mem_singleton.mp (p s a j e)⟩
    | _::_::_ => simp at c
  · rintro ⟨i,d⟩
    exact atBoth.mpr ⟨[i],Nat.le_refl _,by simpa using d⟩

end UniverseLevels.Resources

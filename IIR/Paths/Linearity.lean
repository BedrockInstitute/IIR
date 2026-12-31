module

public import IIR.Paths.Induction

@[expose] public section

set_option autoImplicit false

/-! The standard comparison. At a first differing coordinate use
the smaller digit, then proper extensions before equal-length copies. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {E R : B 2} {u v w i j x y n k d : Nat}

theorem path.atIndex (p : path E usual u) (t : tip usual u n) (b : i ≤ n) :
    ∃ x, cell usual u i x :=
  (p.scan t (Nat.lt_succ_of_le b)).imp fun _ e => e.1

theorem tip.index (p : tip usual u n) (e : cell usual u i x) : i ≤ n :=
  Nat.le_of_lt_succ (p.present e)

theorem path.depth (p : path E usual u) (e : cell usual u i x) : i < u := by
  obtain ⟨n,h,t,_⟩ := p
  exact Nat.lt_of_le_of_lt (t.index e) h

theorem diff.toCmp (d : diff usual v u j) (p : path E usual u) : cmp usual v u :=
  ⟨j,p.depth d.2.choose_spec.choose_spec.2.1,.inl d⟩

theorem more.toCmp (m : more usual v u i) : cmp usual v u := ⟨i,m.1.limit,.inr m⟩

theorem more.head (m : more usual v u i) (p : path E usual u) :
    ∃ x, cell usual v i x := by
  obtain ⟨x,t⟩ := p.atIndex m.1 (Nat.le_refl _)
  exact ⟨x,m.2.1.2 i (Nat.lt_succ_self _) x t⟩

theorem matchAt.cut (p : matchAt usual v u i) (b : j ≤ i) : matchAt usual v u j :=
  p.limit (fun _ h => Nat.lt_of_lt_of_le h b)

theorem diff.chain (e : diff usual w v i) (d : diff usual v u j)
    (pv : path E usual v) (pu : path E usual u) : cmp usual w u := by
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact (e.first d.1 h (fun _ q => Nat.lt_trans q h)).toCmp pu
  · obtain ⟨s,w₀,v₀,a,b,r⟩ := e
    obtain ⟨t,v₁,u₀,c,f,l⟩ := d
    obtain rfl := pv.single b c
    exact diff.toCmp ⟨s.trans t,w₀,u₀,a,f,Nat.lt_trans r l⟩ pu
  · exact (diff.second e.1 d h (fun _ q => Nat.lt_trans q h)).toCmp pu

theorem more.chain (e : more usual w v i) (d : more usual v u j)
    (pv : path E usual v) (pu : path E usual u) : cmp usual w u := by
  obtain ⟨_,t⟩ := d.head pu
  have h := e.1.index t
  have b := (e.2.1.cut (Nat.succ_le_succ h)).trans d.2.1
  apply more.toCmp (i:=j)
  refine ⟨d.1,b,?_⟩
  rcases Nat.lt_or_eq_of_le h with hj|rfl
  · obtain ⟨x,r⟩ := pv.atIndex e.1 hj
    exact .inl ⟨x,e.2.1.2 _ (Nat.succ_lt_succ hj) x r⟩
  · rcases e.2.2 with c|⟨f,q⟩
    · exact .inl c
    rcases d.2.2 with ⟨z,g⟩|⟨_,r⟩
    · exact False.elim ((Nat.not_succ_le_self _) (e.1.index g))
    · exact .inr ⟨f,Nat.lt_trans q r⟩

theorem cmp.trans (a : cmp usual w v) (b : cmp usual v u)
    (pv : path E usual v) (pu : path E usual u) : cmp usual w u := by
  obtain ⟨i,_,l⟩ := a
  obtain ⟨j,_,r⟩ := b
  rcases l with e|e <;> rcases r with d|d
  · exact e.chain d pv pu
  · obtain ⟨_,c⟩ := d.head pu
    have t := e.2.choose_spec.choose_spec.2.1
    rcases d.2.2 with ⟨_,x⟩|⟨f,_⟩
    · by_cases h : i ≤ j
      · exact (e.first d.2.1 (Nat.lt_succ_of_le h)
          (fun _ q => Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt q) h))).toCmp pu
      · have r : j+1 ≤ i := Nat.lt_of_not_ge h
        apply more.toCmp (i:=j)
        refine ⟨d.1,(e.1.cut r).trans d.2.1,.inl ?_⟩
        rcases Nat.lt_or_eq_of_le r with lt|rfl
        · exact ⟨_,e.1.2 _ lt _ x⟩
        · exact ⟨_,e.2.choose_spec.choose_spec.1⟩
    · have h := f.index t
      exact (e.first d.2.1 (Nat.lt_succ_of_le h)
        (fun _ q => Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt q) h))).toCmp pu
  · have h := e.1.index d.2.choose_spec.choose_spec.1
    exact (diff.second e.2.1 d (Nat.lt_succ_of_le h)
      (fun _ q => Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt q) h))).toCmp pu
  · exact e.chain d pv pu

end Stratification.FiniteBounds.Browse

/-! Annotated linearity on standard natural numbers. No domain
restriction on the codes, nor linearity of the initial relation. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {E R : B 2} {u v w i j x y n k d : Nat}

theorem cmp.irrefl (p : path E usual u) : ¬cmp usual u u := by
  rintro ⟨i,_,⟨_,y,x,b,c,l⟩|⟨t,_,⟨y,e⟩|⟨_,l⟩⟩⟩
  · obtain rfl := p.single c b
    exact Nat.lt_irrefl _ l
  · exact (Nat.not_succ_le_self _) (t.index e)
  · exact Nat.lt_irrefl _ l

theorem matchAt.advance (p : path E usual v) (q : path E usual u)
    (h : matchAt usual v u i) (c : cell usual v i x) (d : cell usual u i x) :
    matchAt usual v u (i+1) := by
  constructor
  · intro j l y r
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
    · exact h.1 j a y r
    · exact (p.single c r).symm ▸ d
  · intro j l y r
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
    · exact h.2 j a y r
    · exact (q.single d r).symm ▸ c

theorem matchAt.through (p : path E usual v) (q : path E usual u)
    (tv : tip usual v i) (tu : tip usual u j) (b : n ≤ i+1) (c : n ≤ j+1)
    (r : ¬cmp usual v u) (s : ¬cmp usual u v) : matchAt usual v u n := by
  induction n with
  | zero =>
    exact ⟨fun j h => (Nat.not_lt_zero j h).elim,fun j h => (Nat.not_lt_zero j h).elim⟩
  | succ n ih =>
    have m := ih (Nat.le_of_succ_le b) (Nat.le_of_succ_le c)
    obtain ⟨x,g⟩ := p.atIndex tv (Nat.le_of_succ_le_succ b)
    obtain ⟨y,h⟩ := q.atIndex tu (Nat.le_of_succ_le_succ c)
    rcases Nat.lt_trichotomy x y with l|rfl|l
    · exact (r (diff.toCmp ⟨m,x,y,g,h,l⟩ q)).elim
    · exact m.advance p q g h
    · exact (s (diff.toCmp ⟨m.symm,y,x,h,g,l⟩ p)).elim

theorem cmp.total (p : path E usual v) (q : path E usual u) (ne : v ≠ u) :
    cmp usual v u ∨ cmp usual u v := by
  by_cases r : cmp usual v u
  · exact .inl r
  by_cases s : cmp usual u v
  · exact .inr s
  obtain ⟨i,_,tv,_⟩ := (show path E usual v from p)
  obtain ⟨j,_,tu,_⟩ := (show path E usual u from q)
  have f := matchAt.through (n:=min i j+1) p q tv tu
    (Nat.succ_le_succ (Nat.min_le_left ..)) (Nat.succ_le_succ (Nat.min_le_right ..)) r s
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · rw [Nat.min_eq_left (Nat.le_of_lt l)] at f
    exact .inr (more.toCmp ⟨tv,f.symm,.inl (q.atIndex tu l)⟩)
  · rw [Nat.min_self] at f
    rcases Nat.lt_or_gt_of_ne ne with g|g
    · exact .inl (more.toCmp ⟨tu,f,.inr ⟨tv,g⟩⟩)
    · exact .inr (more.toCmp ⟨tv,f.symm,.inr ⟨tu,g⟩⟩)
  · rw [Nat.min_eq_right (Nat.le_of_lt l)] at f
    exact .inl (more.toCmp ⟨tu,f,.inl (p.atIndex tv l)⟩)

theorem order (E : B 2) : Line.Strict (prior E usual) := by
  constructor
  · rintro u (⟨n,r⟩|⟨p,_,c⟩)
    · exact Nat.lt_irrefl u (r.resolve_left n)
    · exact cmp.irrefl p c
  · rintro w v u (⟨nw,e⟩|⟨a,b,h⟩) (⟨nv,d⟩|⟨c,t,j⟩)
    · exact .inl ⟨nw,d.imp_right (Nat.lt_trans (e.resolve_left nv))⟩
    · exact .inl ⟨nw,.inl t⟩
    · exact (nv b).elim
    · exact .inr ⟨a,t,h.trans j b t⟩
  · intro v u ne
    by_cases p : path E usual v <;> by_cases q : path E usual u
    · exact (cmp.total p q ne).imp (fun t => .inr ⟨p,q,t⟩) (fun t => .inr ⟨q,p,t⟩)
    · exact .inr (.inl ⟨q,.inl p⟩)
    · exact .inl (.inl ⟨p,.inl q⟩)
    · exact (Nat.lt_or_gt_of_ne ne).imp (fun t => .inl ⟨p,.inr t⟩) (fun t => .inl ⟨q,.inr t⟩)

theorem strict (E : B 2) : Line.Strict (PR.holds (code E)) := by
  have eq : PR.holds (code E) = prior E usual := funext fun v => funext fun u => propext (actual E v u)
  exact eq ▸ order E

end Stratification.FiniteBounds.Browse

/-! Writing is only used in the standard direction. Every actual
descent can be extended by a given actual edge. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {E R : B 2} {u v w i j x y n k d : Nat}

def writes (u n : Nat) (F : Nat → Nat) :=
  tip usual u n ∧ ∀ i, i ≤ n → cell usual u i (F i)

def walk (E : B 2) (n : Nat) (F : Nat → Nat) :=
  ∀ i, i < n → header E usual (F (i+1)) (F i)

theorem large (n : Nat) (F : Nat → Nat) : ∃ k, n < k ∧ ∀ i, i ≤ n → F i < k := by
  induction n with
  | zero => exact ⟨F 0+1,by omega,fun i h => by obtain rfl := Nat.eq_zero_of_le_zero h; omega⟩
  | succ n ih =>
    obtain ⟨k,g,h⟩ := ih
    refine ⟨k + F (n+1) + 1,by omega,?_⟩
    intro i l
    rcases Nat.lt_or_eq_of_le l with t|rfl
    · have := h i (by omega)
      omega
    · omega

theorem pack (n : Nat) (F : Nat → Nat) (d : walk E n F) :
    ∃ u, path E usual u ∧ writes u n F := by
  obtain ⟨k,hn,bd⟩ := large n F
  obtain ⟨b,_,test⟩ := square_bits k (fun i x => x = F i)
  let u := row n k b
  have a : Tag usual n k b u := indexed _ _ _
  have t : tip usual u n := ⟨n,k,b,a,rfl⟩
  have cells (i) (h : i ≤ n) : cell usual u i (F i) := by
    have p := bd i h
    exact ⟨Nat.lt_trans p a.pos,n,k,b,a,Nat.lt_succ_of_le h,p,
      (test i (Nat.lt_of_le_of_lt h hn) _ p).mpr rfl⟩
  have uniq (i x : Nat) (m : cell usual u i x) : x = F i := by
    have hi := t.index m
    obtain ⟨_,_,_,_,r,_,s,g⟩ := m
    obtain ⟨rfl,rfl,rfl⟩ := a.same r
    exact (test i (Nat.lt_of_le_of_lt hi hn) x s).mp g
  refine ⟨u,⟨n,t.limit,t,?_⟩,t,cells⟩
  intro i h
  refine ⟨F i,cells i (Nat.le_of_lt_succ h),uniq i,?_⟩
  intro y q
  rw [uniq _ _ q]
  exact d i (t.index q)

theorem unpack (p : path E usual u) (t : tip usual u n) :
    ∃ F, walk E n F ∧ writes u n F := by
  have h (i) : ∃ x, i ≤ n → cell usual u i x := by
    by_cases m : i ≤ n
    · obtain ⟨x,c⟩ := p.atIndex t m
      exact ⟨x,fun _ => c⟩
    · exact ⟨0,fun v => (m v).elim⟩
  exact ⟨fun i => (h i).choose,fun i hi =>
    p.edge ((h i).choose_spec (Nat.le_of_lt hi)) ((h (i+1)).choose_spec hi),
    t,fun i => (h i).choose_spec⟩

def ends (E : B 2) (u x : Nat) :=
  path E usual u ∧ ∃ n, tip usual u n ∧ cell usual u n x

theorem start (E : B 2) (x : Nat) : ∃ u, ends E u x := by
  obtain ⟨u,p,t,r⟩ := pack 0 (fun _ => x) (E:=E) (fun i h => (Nat.not_lt_zero i h).elim)
  exact ⟨u,p,0,t,r 0 (Nat.le_refl _)⟩

theorem append (g : ends E u x) (e : header E usual y x) :
    ∃ v, prior E usual v u ∧ ends E v y := by
  obtain ⟨p,n,t,h⟩ := g
  obtain ⟨F,d,_,w⟩ := unpack p t
  let G := fun i => if i ≤ n then F i else y
  have a (i) (l : i ≤ n) : G i = F i := ite_eq_left l
  have b : G (n+1) = y := ite_eq_right (Nat.not_succ_le_self n)
  have z : walk E (n+1) G := by
    intro i r
    rw [a _ (Nat.le_of_lt_succ r)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r) with l|rfl
    · rw [a _ l]
      exact d i l
    · rw [b,p.single h (w _ (Nat.le_refl _))]
      exact e
  obtain ⟨v,q,s,k⟩ := pack _ _ z
  have m : matchAt usual v u (n+1) := by
    constructor
    · intro i r x c
      have hi := Nat.le_of_lt_succ r
      have f := q.single (k i (Nat.le_succ_of_le hi)) c
      rw [f,a _ hi]
      exact w _ hi
    · intro i r x c
      have hi := Nat.le_of_lt_succ r
      rw [p.single (w i hi) c,← a _ hi]
      exact k _ (Nat.le_succ_of_le hi)
  have last := k (n+1) (Nat.le_refl _)
  rw [b] at last
  exact ⟨v,.inr ⟨q,p,more.toCmp ⟨t,m,.inl ⟨y,last⟩⟩⟩,q,n+1,s,last⟩

end Stratification.FiniteBounds.Browse

/-! A graph with a certified bounded edge test admits a strictly
increasing map into its certified comparison order. No injection
of incomparable arguments is required. -/
namespace Stratification.FiniteBounds.Browse
open SetLogic SetLogic.Test SetLogic.Line SetLogic.PR Stratification.FiniteBounds.Ribbon
variable {E R : B 2} {u v w i j x y n k d : Nat}

open SetLogic.Ordinal

theorem smallest (w : WellFounded (PR.holds (code E))) (x : Nat) :
    ∃ u, ends E u x ∧ ∀ v, PR.holds (code E) v u → ¬ends E v x :=
  (line _ (strict E) w).first (fun u => ends E u x) (start E x)

theorem index (w : WellFounded (PR.holds (code E))) :
    ∃ f : Nat → Nat, ∀ y x, header E usual y x → PR.holds (code E) (f y) (f x) := by
  let f := fun x => (smallest w x).choose
  refine ⟨f,?_⟩
  intro y x e
  have h (z) : ends E (f z) z ∧ ∀ v, PR.holds (code E) v (f z) → ¬ends E v z :=
    (smallest w z).choose_spec
  obtain ⟨v,p,q⟩ := append (h x).1 e
  have a := (actual E v (f x)).mpr p
  rcases (line _ (strict E) w).cases (f y) v with g|g|g
  · exact (strict E).trans g a
  · exact (show f y = v from g).symm ▸ a
  · exact ((h y).2 _ g q).elim

theorem transfer {S : AxSet} (p : Provable S (PR.WF (code E)))
    (w : WellFounded (PR.holds (code E))) :
    Short (PR.holds (Algebra.compile E)) (o S) := by
  obtain ⟨f,r⟩ := index w
  let l := line _ (strict E) w
  refine ⟨fun i => rank l (f i),?_,fun i =>
    lt_of_le (rank_lt l (f i)) (line_le ⟨strict E,p⟩ w)⟩
  intro y x h
  exact rank_lt_rank.mpr (r y x ((Algebra.eval_compile E _).mp h))

theorem assigned {C : F 0} (a : SetLogic.Pure C) (s : Reliable (Increment.theory C)) :
    Ranked (Increment.theory C) := by
  intro b p
  have d := convert a p
  exact transfer d (s _ ⟨strict b,d⟩)

theorem graphRank {C : F 0} (a : SetLogic.Pure C) (s : Reliable (Increment.theory C)) :
    Exact (PR.holds (master C)) (o (Increment.theory C)) :=
  topRank a (assigned a s)

end Stratification.FiniteBounds.Browse

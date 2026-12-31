module

public import IIR.SetTheory.NaturalNumbers

@[expose] public section

set_option autoImplicit false

/-! Open and close the index records one row at a time. Extend the table using the
seven given clauses alone, without assuming full KP in the domain. -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} {M : Model D} {m : D → D → Prop}
variable {g i j r I U : D}

theorem zero_ne_succ (h : Graph.empty m r) (s : succ m r g) : False := by
  obtain ⟨_, _, u, hu, _⟩ := s
  exact h u hu

theorem indexAt.up (w : indexAt m I g i) (j : sub m I U) : indexAt m U g i := by
  rcases w with t | ⟨p,q,s,u,a⟩
  · exact .inl t
  · exact .inr ⟨p,q,s,u,a.up j⟩

theorem add_index (v : Valid M) (em : Extensional M)
    (b : IndexRows M.mem I) (w : indexAt M.mem I g i) :
    Index M.mem g i := by
  obtain ⟨p, op⟩ := v.make_ordered g i
  obtain ⟨T, j, pT, t⟩ := add v em I p
  refine ⟨T, ?_, p, pT, op⟩
  intro r hr
  rcases t r hr with f | rfl
  · obtain ⟨g', i', op', a⟩ := b r f
    exact ⟨g', i', op', a.up j⟩
  · exact ⟨g, i, op, w.up j⟩

theorem index_zero_v (v : Valid M) (em : Extensional M) (h : Graph.empty M.mem g)
    (z : Graph.empty M.mem i) : Index M.mem g i :=
  add_index v em (I := g) (fun t ht => (h t ht).elim) (.inl ⟨h,z⟩)

theorem index_succ_v (v : Valid M) (em : Extensional M) (s : succ M.mem r g)
    (w : Graph.single M.mem j i) (h : Index M.mem g i) : Index M.mem r j := by
  obtain ⟨I, a, p⟩ := h
  exact add_index v em a (.inr ⟨_,_,s,w,p⟩)

theorem index_zero (k : KPRules M) (em : Extensional M) (h : Graph.empty M.mem g)
    (z : Graph.empty M.mem i) : Index M.mem g i := index_zero_v (kp_valid k) em h z

theorem index_succ (k : KPRules M) (em : Extensional M) (s : succ M.mem r g)
    (w : Graph.single M.mem j i) (h : Index M.mem g i) : Index M.mem r j :=
  index_succ_v (kp_valid k) em s w h

theorem Index.unroll (h : Index M.mem r j) (em : Extensional M) :
    Graph.empty M.mem r ∧ Graph.empty M.mem j ∨
    ∃ g i, succ M.mem r g ∧ Graph.single M.mem j i ∧ Index M.mem g i := by
  obtain ⟨I, b, p⟩ := h
  rcases Rows.elim b em p with z | ⟨g,i,s,t,w⟩
  · exact .inl z
  · exact .inr ⟨g,i,s,t,I,b,w⟩

theorem Index.zero (h : Index M.mem g i) (em : Extensional M) (z : Graph.empty M.mem g) :
    Graph.empty M.mem i := by
  rcases h.unroll em with b | ⟨_,_,s,_⟩
  · exact b.2
  · exact (zero_ne_succ z s).elim

theorem Index.down (h : Index M.mem r j) (em : Extensional M) (s : succ M.mem r g) :
    ∃ i, Graph.single M.mem j i ∧ Index M.mem g i := by
  rcases h.unroll em with b | ⟨_,i,⟨_,_,q⟩,w⟩
  · exact (zero_ne_succ b.1 s).elim
  · obtain ⟨_, _, p⟩ := s
    exact ⟨i, (unpair em q p).2 ▸ w⟩

end SetLogic.Seven.Recode

/-! Use set induction in the ambient model on the encoded formula. The model may be
externally ill-founded. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {g i j : D}

def dIndexVar {n : Nat} {x y : Val n} (s : Formula.Index x) (t : Formula.Index y) :
    Defines .unbounded (n := n)
      (fun D M ρ => Recode.Index M.mem (x D M ρ) (y D M ρ)) :=
  (dIndex.place (cons s.pos (cons t.pos Fin.elim0))).change
    (fun M _ ρ => by rw [s.read, t.read]; rfl)

def dUnique : Defines .unbounded (n := 1) (fun _ M ρ =>
    ∀ g j, Recode.Index M.mem g (ρ 0) → Recode.Index M.mem g j → ρ 0 = j) := by
  repeat' first | apply dIndexVar | formula_step

theorem index_unique (k : KPRules M) (em : Extensional M)
    (h : Recode.Index M.mem g i) (q : Recode.Index M.mem g j) : i = j := by
  have step := dUnique.induction k em Fin.elim0
  refine step ?_ i g j h q
  intro x ih y z xy yz
  rcases xy.unroll em with a | ⟨f,u,s,t,w⟩
  · exact rep em (empty_same a.2 (yz.zero em a.1))
  · obtain ⟨v,b,a⟩ := yz.down em s
    have uv : u = v := ih u t.1 f v w a
    subst v
    exact rep em (single_same (model_left ((kp_rules M).mpr k)) t b (.refl _ _))

end SetLogic.Seven.Recode

/-! A bounded binary lookup graph compiled in the ambient model. Every decoded value
and every witnessing table belongs to the specified h. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {n : Nat} {h : D}

/-- All three arguments, the decoded index and both tables belong to h. -/
def RawRead (m : D → D → Prop) (h g r x : D) : Prop :=
  m g h ∧ m r h ∧ m x h ∧ ∃ i I, m i h ∧ m I h ∧ IndexRows m I ∧ row m I g i ∧
    ∃ A R, m A h ∧ m R h ∧ Graph.book m A R ∧ Graph.lookup m A R i r x

def dLookup {a b i r x : Val n} (aa : Formula.Index a) (bb : Formula.Index b)
    (ii : Formula.Index i) (rr : Formula.Index r) (xx : Formula.Index x) :
    Defines .bounded (n := n) (fun D M ρ => Graph.lookup M.mem
      (a D M ρ) (b D M ρ) (i D M ρ) (r D M ρ) (x D M ρ)) :=
  ⟨_, (Seven.lookup aa.pos bb.pos ii.pos rr.pos xx.pos).cert, fun M _ ρ => by
    rw [aa.read, bb.read, ii.read, rr.read, xx.read]; exact holds_lookup M ρ ..⟩

def dBook {a b : Val n} (aa : Formula.Index a) (bb : Formula.Index b) :
    Defines .bounded (n := n) (fun D M ρ => Graph.book M.mem (a D M ρ) (b D M ρ)) :=
  ⟨_, (Seven.book aa.pos bb.pos).cert, fun M _ ρ => by
    rw [aa.read, bb.read]; exact holds_book M ρ ..⟩

def dIndexRowsVar {a : Val n} (aa : Formula.Index a) :
    Defines .bounded (n := n) (fun D M ρ => IndexRows M.mem (a D M ρ)) :=
  (dIndexRows.place (fun _ => aa.pos)).change (fun M _ ρ => by rw [aa.read]; rfl)

def dRawRead : Defines .bounded (n := 4)
    (fun _ M ρ => RawRead M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  let p : Rel 4 := fun _ M ρ =>
    M.mem (ρ 1) (ρ 0) ∧ M.mem (ρ 2) (ρ 0) ∧ M.mem (ρ 3) (ρ 0) ∧
      ∃ i, M.mem i (ρ 0) ∧ ∃ I, M.mem I (ρ 0) ∧ IndexRows M.mem I ∧ row M.mem I (ρ 1) i ∧
      ∃ A, M.mem A (ρ 0) ∧ ∃ R, M.mem R (ρ 0) ∧
      Graph.book M.mem A R ∧ Graph.lookup M.mem A R i (ρ 2) (ρ 3)
  have t : Defines .bounded p := by
    unfold p
    repeat' first | apply dIndexRowsVar | apply dRow | apply dBook | apply dLookup | formula_step
  exact t.change (fun _ _ _ => by simp only [p, RawRead, exists_and_left])

theorem absolute {P : Rel n} (f : Defines .bounded P) (em : Extensional M)
    (tr : Transitive M h) (ρ : Fin n → {x // M.mem x h}) :
    P _ (onDomain M h) ρ ↔ P _ M (Subtype.val ∘ ρ) :=
  (f.spec _ (ext_domain em tr) ρ).symm.trans
    ((absolute_expr tr ρ ⟨f.form, f.valid⟩).trans (f.spec _ em _))

theorem index_in (em : Extensional M) (tr : Transitive M h) (g i : {x // M.mem x h}) :
    Recode.Index (onDomain M h).mem g i ↔
      ∃ I, M.mem I h ∧ IndexRows M.mem I ∧ row M.mem I g.val i.val := by
  have jr (I : {x // M.mem x h}) :
      IndexRows (onDomain M h).mem I ↔ IndexRows M.mem I.val :=
    absolute dIndexRows em tr (cons I Fin.elim0)
  have pr (I : {x // M.mem x h}) :
      row (onDomain M h).mem I g i ↔ row M.mem I.val g.val i.val :=
    absolute (dRow (.var 0) (.var 1) (.var 2)) em tr (cons I (cons g (cons i Fin.elim0)))
  simp only [Recode.Index, jr, pr, Subtype.exists, exists_prop]

theorem rawRead_in (em : Extensional M) (tr : Transitive M h)
    (g r x : {x // M.mem x h}) :
    RawRead M.mem h g.val r.val x.val ↔
      ∃ i, Recode.Index (onDomain M h).mem g i ∧ Graph.readAt (onDomain M h).mem i r x := by
  constructor
  · rintro ⟨_,_,_,i,I,hi,hI,a,s,A,R,hA,hR,b,l⟩
    refine ⟨⟨i,hi⟩, (index_in em tr _ _).mpr ⟨I,hI,a,s⟩, ⟨A,hA⟩, ⟨R,hR⟩, ?_, ?_⟩
    · exact (book_domain tr _ _).mpr b
    · exact (lookup_domain tr _ _ _ _ _).mpr l
  · rintro ⟨i,t,A,R,b,l⟩
    obtain ⟨I,hI,a,s⟩ := (index_in em tr _ _).mp t
    exact ⟨g.property, r.property, x.property, i.val, I, i.property, hI, a, s, A.val,
      R.val, A.property, R.property, (book_domain tr _ _).mp b, (lookup_domain tr _ _ _ _ _).mp l⟩

end SetLogic.Seven.Recode

/-! Set induction along membership chains of fixed positive length. Strengthen the
induction formula in the ambient model to avoid first forming the transitive closure. -/

namespace SetLogic.Seven.Recode
open Formula
variable {D : Type} {n : Nat} {M : Model D}

def path (m : D → D → Prop) : Nat → D → D → Prop
  | 0, x, y => y = x
  | l+1, x, y => ∃ z, m z x ∧ path m l z y

def levels (p : Rel (n+1)) : Nat → Rel (n+1)
  | 0 => p
  | l+1 => fun D M ρ =>
      p D M ρ ∧ ∀ y, M.mem y (ρ 0) → levels p l D M (cons y (fun i => ρ i.succ))

def levels_formula {p : Rel (n+1)} (d : Defines .unbounded p) :
    (l : Nat) → Defines .unbounded (levels p l)
  | 0 => d
  | l+1 => by
    rw [levels]
    apply Defines.conj d
    apply Defines.ball (Formula.Index.var 0)
    let r : Ren (n+1) (n+2) := cons 0 (fun i => i.succ.succ)
    refine ((levels_formula d l).place r).change ?_
    intro D M _ ρ
    have e : ρ ∘ r = cons (ρ 0) (fun i : Fin n => ρ i.succ.succ) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [e]
    rfl

theorem levels_head {p : Rel (n+1)} {l : Nat} {ρ : Fin (n+1) → D}
    (h : levels p l D M ρ) : p D M ρ := by
  cases l with
  | zero => exact h
  | succ l => exact h.1

theorem levels_down {p : Rel (n+1)} {l : Nat} {ρ : Fin (n+1) → D}
    (h : levels p (l+1) D M ρ) : levels p l D M ρ := by
  induction l generalizing ρ with
  | zero => exact h.1
  | succ l ih => exact ⟨h.1, fun y f => ih (h.2 y f)⟩

theorem at_path {p : Rel (n+1)} {l : Nat} {ρ : Fin n → D} {x y : D}
    (h : levels p l D M (cons x ρ)) (t : path M.mem l x y) :
    p D M (cons y ρ) := by
  induction l generalizing x with
  | zero =>
    have eq : y = x := t
    exact eq.symm ▸ h
  | succ l ih =>
    obtain ⟨z,hz,g⟩ := t
    exact ih (h.2 z hz) g

theorem path_induction (k : KPRules M) (em : Extensional M) {p : Rel (n+1)}
    (d : Defines .unbounded p) (ρ : Fin n → D) (l : Nat)
    (step : ∀ x, (∀ y, path M.mem (l+1) x y → p D M (cons y ρ)) → p D M (cons x ρ)) :
    ∀ x, p D M (cons x ρ) := by
  have big : ∀ x, levels p l D M (cons x ρ) := by
    apply (levels_formula d l).induction k em ρ
    intro x ih
    have current : p D M (cons x ρ) := by
      apply step
      rintro y ⟨z,hz,g⟩
      exact at_path (ih z hz) g
    cases l with
    | zero => exact current
    | succ l => exact ⟨current, fun y hy => levels_down (ih y hy)⟩
  exact fun x => levels_head (big x)

end SetLogic.Seven.Recode

/-! Read binary lookups in reverse without supplying a separate inductive syntax tree
for the index. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i r x y f a b p : D}

theorem left_part (tr : Transitive M h) (hp : M.mem p h) (s : Graph.ordered M.mem p a b) :
    M.mem a h := by
  obtain ⟨_, hx, _, _, t, _⟩ := s
  exact tr (tr hp hx) t.1

theorem right_part (tr : Transitive M h) (hp : M.mem p h) (s : Graph.ordered M.mem p a b) :
    M.mem b h := by
  obtain ⟨_, _, _, hx, _, t, _⟩ := s
  exact tr (tr hp hx) t.2.1

theorem left_path (s : Graph.ordered M.mem p a b) : path M.mem 2 p a := by
  obtain ⟨u, hx, _, _, t, _⟩ := s
  exact ⟨u,hx,a,t.1,rfl⟩

theorem right_path (s : Graph.ordered M.mem p a b) : path M.mem 2 p b := by
  obtain ⟨_, _, u, hx, _, t, _⟩ := s
  exact ⟨u,hx,b,t.2.1,rfl⟩

theorem RawRead.split (w : RawRead M.mem h g r x) (em : Extensional M)
    (tr : Transitive M h) :
    (Graph.empty M.mem g ∧ ∃ a, Graph.ordered M.mem r x a) ∨
      ∃ f y a, succ M.mem g f ∧ Graph.ordered M.mem r y a ∧ RawRead M.mem h f a x := by
  obtain ⟨hg,hr,hx,i,I,hi,hI,bi,ri,A,R,hA,hR,bk,s,hs,u⟩ := w
  have gl := Rows.elim bi em ri
  rcases checked_lookup (bk s hs) u with k | k
  · obtain ⟨_,_,_,_,_,_,a,_,w,hz,q⟩ := k
    obtain ⟨e,d,t⟩ := lookup_parts w u
    cases rep em e
    cases rep em d
    cases rep em t
    rcases gl with k | ⟨_,_,_,t,_⟩
    · exact .inl ⟨k.1,a,q⟩
    · exact (hz _ t.1).elim
  · obtain ⟨_,_,j,_,_,_,_,_,y,_,a,_,w,hj,q,l⟩ := k
    obtain ⟨e,d,t⟩ := lookup_parts w u
    cases rep em e
    cases rep em d
    cases rep em t
    rcases gl with k | ⟨u,v,sg,sv,t⟩
    · exact (k.2 _ hj.1).elim
    · have eq := rep em (single_injective hj sv (.refl _ _))
      subst v
      obtain ⟨z,hz,oz⟩ := sg
      exact .inr ⟨u,y,a,⟨z,hz,oz⟩,q,right_part tr hg oz,right_part tr hr q,hx,
        j,I,tr hi hj.1,hI,bi,t,A,R,hA,hR,bk,l⟩

theorem RawRead.zero (w : RawRead M.mem h g r x) (em : Extensional M) (tr : Transitive M h)
    (z : Graph.empty M.mem g) (p : Graph.ordered M.mem r b a) : x = b := by
  rcases w.split em tr with ⟨_,_,q⟩ | ⟨_,_,_,s,_⟩
  · exact (unpair em q p).1
  · exact (zero_ne_succ z s).elim

theorem RawRead.down (w : RawRead M.mem h g r x) (em : Extensional M) (tr : Transitive M h)
    (s : succ M.mem g f) (p : Graph.ordered M.mem r b a) : RawRead M.mem h f a x := by
  rcases w.split em tr with ⟨z,_⟩ | ⟨u,_,v,⟨_,_,t⟩,q,l⟩
  · exact (zero_ne_succ z s).elim
  · obtain ⟨_,_,o⟩ := s
    obtain rfl := (unpair em t o).2
    obtain rfl := (unpair em q p).2
    exact l

end SetLogic.Seven.Recode

/-! Use KP and extensionality in the ambient model, together with the seven clauses
and transitive weak infinity in the subdomain. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i r x y f a b : D}

theorem raw_zero (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (hg : M.mem g h) (hr : M.mem r h)
    (z : Graph.empty M.mem g) (p : Graph.ordered M.mem r b a) :
    RawRead M.mem h g r x ↔ x = b := by
  refine ⟨fun w => w.zero em s.trans z p, ?_⟩
  rintro rfl
  let G : {x // M.mem x h} := ⟨g,hg⟩
  let R : {x // M.mem x h} := ⟨r,hr⟩
  let B : {x // M.mem x h} := ⟨x,left_part s.trans hr p⟩
  let A : {x // M.mem x h} := ⟨a,right_part s.trans hr p⟩
  have iz : Graph.empty (onDomain M h).mem G := fun w => z w.val
  have ui := index_zero_v (domain_valid s) (ext_domain em s.trans) iz iz
  have lr := (domain_rules k s).read_zero (x := B) iz ((ordered_domain s.trans R B A).mpr p)
  exact (rawRead_in em s.trans G R B).mpr ⟨G, ui, lr.mpr (.refl _ _)⟩

theorem raw_succ (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (hg : M.mem g h) (hr : M.mem r h)
    (u : succ M.mem g f) (p : Graph.ordered M.mem r b a) :
    RawRead M.mem h g r x ↔ RawRead M.mem h f a x := by
  refine ⟨fun w => w.down em s.trans u p, ?_⟩
  intro w
  obtain ⟨z,hz,o⟩ := u
  let G : {x // M.mem x h} := ⟨g,hg⟩
  let R : {x // M.mem x h} := ⟨r,hr⟩
  let B : {x // M.mem x h} := ⟨b,left_part s.trans hr p⟩
  let A : {x // M.mem x h} := ⟨a,right_part s.trans hr p⟩
  let F : {x // M.mem x h} := ⟨f,w.1⟩
  let X : {x // M.mem x h} := ⟨x,w.2.2.1⟩
  let Z : {x // M.mem x h} := ⟨z,left_part s.trans hg o⟩
  have sg : succ (onDomain M h).mem G F :=
    ⟨Z, fun w => hz w.val, (ordered_domain s.trans G Z F).mpr o⟩
  obtain ⟨i,t,l⟩ := (rawRead_in em s.trans F A X).mp w
  obtain ⟨j,j₁⟩ := (domain_valid s).singleton i
  have h₁ := index_succ_v (domain_valid s) (ext_domain em s.trans) sg j₁ t
  have h₂ := (domain_rules k s).read_next (x := X) j₁ ((ordered_domain s.trans R B A).mpr p)
  exact (rawRead_in em s.trans G R X).mpr ⟨j,h₁,h₂.mpr l⟩

def dReadVar {n : Nat} {h g r x : Val n} (a : Formula.Index h) (b : Formula.Index g)
    (c : Formula.Index r) (d : Formula.Index x) :
    Defines .bounded (n := n) (fun D M ρ =>
      RawRead M.mem (h D M ρ) (g D M ρ) (r D M ρ) (x D M ρ)) :=
  (dRawRead.place (cons a.pos (cons b.pos (cons c.pos (cons d.pos Fin.elim0))))).change
    (fun M _ ρ => by rw [a.read,b.read,c.read,d.read]; rfl)

def dSingleRead : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ g x y, RawRead M.mem (ρ 1) g (ρ 0) x →
        RawRead M.mem (ρ 1) g (ρ 0) y → x = y) := by
  repeat' first | apply Defines.weaken <;> apply dReadVar | formula_step

theorem raw_unique (k : KPRules M) (em : Extensional M) (tr : Transitive M h)
    (p : RawRead M.mem h g r x) (q : RawRead M.mem h g r y) : x = y := by
  refine path_induction k em dSingleRead (cons h Fin.elim0) 1 ?_ r g x y p q
  intro z ih f a b s t
  rcases s.split em tr with ⟨i,_,v⟩ | ⟨j,y,c,u,w,l⟩
  · exact (t.zero em tr i v).symm
  · exact ih c (right_path w) j a b l (t.down em tr u w)

end SetLogic.Seven.Recode

/-! Both representations of finite tags in the comparison table admit bounded checks.
Verify the two successor operations separately. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {n : Nat} {v : Val n}

def dNumeral : (k : Nat) → Defines .bounded (n := 1) (fun _ M ρ => numeral M.mem k (ρ 0))
  | 0 => dEmpty (.var 0)
  | k+1 => by
    have d : Defines .bounded (n := 1) (fun _ M ρ =>
        parts M.mem (ρ 0) fun z f => Graph.empty M.mem z ∧ numeral M.mem k f) := by
      apply dParts (Formula.Index.var 0)
      unfold unpacked
      apply Defines.conj
      · exact dEmpty (.var 2)
      · exact (dNumeral k).place (fun _ => 0)
    refine d.change ?_
    intro D M _ ρ
    constructor
    · rintro ⟨z,f,p,e,g⟩
      exact ⟨f,⟨z,e,p⟩,g⟩
    · rintro ⟨f,⟨z,e,p⟩,g⟩
      exact ⟨z,f,p,e,g⟩

def dGlyph : (k : Nat) → Defines .bounded (n := 1) (fun _ M ρ => glyph M.mem k (ρ 0))
  | 0 => dEmpty (.var 0)
  | k+1 => by
    have d : Defines .bounded (n := 1) (fun _ M ρ =>
        ∃ y, M.mem y (ρ 0) ∧ Graph.single M.mem (ρ 0) y ∧ glyph M.mem k y) := by
      apply Defines.bex (Formula.Index.var 0)
      unfold enter
      apply Defines.conj
      · exact dSingle (.var 1) (.var 0)
      · exact (dGlyph k).place (fun _ => 0)
    refine d.change ?_
    intro D M _ ρ
    constructor
    · rintro ⟨f,_,p,g⟩
      exact ⟨f,p,g⟩
    · rintro ⟨f,p,g⟩
      exact ⟨f,p.1,p,g⟩

def dNumVar (k : Nat) (i : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => numeral M.mem k (v D M ρ)) :=
  ((dNumeral k).place (fun _ => i.pos)).change (fun M _ ρ => by rw [i.read]; rfl)

def dGlyphVar (k : Nat) (i : Formula.Index v) :
    Defines .bounded (n := n) (fun D M ρ => glyph M.mem k (v D M ρ)) :=
  ((dGlyph k).place (fun _ => i.pos)).change (fun M _ ρ => by rw [i.read]; rfl)

def dMatch (k : Nat) : Defines .bounded (n := 4)
    (fun _ M ρ => matchAt M.mem k (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  let check : Rel 4 := fun _ M ρ =>
    parts M.mem (ρ 2) fun t p => numeral M.mem k t ∧
    parts M.mem p fun x y => parts M.mem (ρ 3) fun v q => glyph M.mem k v ∧
    parts M.mem q fun a b => row M.mem (ρ 0) x a ∧ row M.mem (ρ 1) y b
  have w : Defines .bounded check := by
    unfold check
    repeat' first | apply dParts | apply dNumVar | apply dGlyphVar | apply dRow
                  | unfold unpacked | formula_step
  refine w.change ?_
  intro D M _ ρ
  constructor
  · rintro ⟨t,p,u,m,x,y,v,s,q,d,n,a,b,j,left,right⟩
    exact ⟨x,y,a,b,⟨t,p,m,u,v⟩,⟨s,q,n,d,j⟩,left,right⟩
  · rintro ⟨x,y,a,b,⟨t,p,m,u,v⟩,⟨s,q,n,d,j⟩,left,right⟩
    exact ⟨t,p,u,m,x,y,v,s,q,d,n,a,b,j,left,right⟩

end SetLogic.Seven.Recode

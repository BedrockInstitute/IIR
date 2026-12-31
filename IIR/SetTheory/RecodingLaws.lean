module

public import IIR.SetTheory.CertificatePaths

@[expose] public section

set_option autoImplicit false

/-! Formula translation also uses bounded checks of individual rows and an existential
quantifier over the whole table. -/

namespace SetLogic.Seven.Recode
open Graph Formula

def dCodeAt : Defines .bounded (n := 4)
    (fun _ M ρ => codeAt M.mem (ρ 0) (ρ 1) (ρ 2) (ρ 3)) := by
  let ll : Ren 4 4 := cons 0 (cons 0 (cons 2 (cons 3 Fin.elim0)))
  let rr : Ren 4 4 := cons 1 (cons 1 (cons 2 (cons 3 Fin.elim0)))
  let lr : Ren 4 4 := cons 0 (cons 1 (cons 2 (cons 3 Fin.elim0)))
  exact Defines.disj ((dMatch 0).place ll) (Defines.disj ((dMatch 1).place ll)
    (Defines.disj ((dMatch 2).place rr) (Defines.disj ((dMatch 3).place rr)
      (Defines.disj ((dMatch 4).place lr) ((dMatch 5).place lr)))))

def dCodeRows : Defines .bounded (n := 2)
    (fun _ M ρ => CodeRows M.mem (ρ 0) (ρ 1)) := by
  unfold CodeRows Rows
  apply Defines.ball (Formula.Index.var 1)
  unfold enter
  change Defines .bounded (fun _ M ρ => parts M.mem (ρ 0) (codeAt M.mem (ρ 1) (ρ 2)))
  apply dParts (Formula.Index.var 0)
  exact dCodeAt.place (cons 5 (cons 6 (cons 2 (cons 0 Fin.elim0))))

def dCode : Defines .unbounded (n := 2) (fun _ M ρ => Code M.mem (ρ 0) (ρ 1)) := by
  unfold Code
  apply Defines.ex
  unfold enter
  apply Defines.ex
  unfold enter
  apply Defines.conj
  · exact (dIndexRows.place (fun _ => 1)).weaken
  apply Defines.conj
  · exact (dCodeRows.place (cons 1 (cons 0 Fin.elim0))).weaken
  · exact (dRow (.var 0) (.var 2) (.var 3)).weaken

def dCodeVar {n : Nat} {x y : Val n} (s : Formula.Index x) (t : Formula.Index y) :
    Defines .unbounded (n := n)
      (fun D M ρ => Code M.mem (x D M ρ) (y D M ρ)) :=
  (dCode.place (cons s.pos (cons t.pos Fin.elim0))).change
    (fun M _ ρ => by rw [s.read,t.read]; rfl)

end SetLogic.Seven.Recode

/-! Extend the two translation tables independently. Atoms, connectives and
quantifiers in translated formulas refer to different kinds of subsidiary rows. -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} {M : Model D} {m : D → D → Prop}
variable {I R J S g i j r t x y a b : D} {n : Nat}

theorem matchAt.up (p : matchAt m n I R g i) (u : sub m I J) (v : sub m R S) :
    matchAt m n J S g i := by
  obtain ⟨x,y,a,b,s,t,l,h⟩ := p
  exact ⟨x,y,a,b,s,t,l.up u,h.up v⟩

theorem codeAt.up (p : codeAt m I R g i) (u : sub m I J) (v : sub m R S) :
    codeAt m J S g i :=
  p.imp (·.up u u) fun p => p.imp (·.up u u) fun p => p.imp (·.up v v) fun p =>
    p.imp (·.up v v) fun p => p.imp (·.up u v) (·.up u v)

structure Page (m : D → D → Prop) where
  idx : D
  frm : D
  ib : IndexRows m idx
  fb : CodeRows m idx frm

def Page.take (A : Page m) (b : Bool) : D := if b then A.frm else A.idx

/-- The tag false selects an index and true selects a subformula. -/
def link (m : D → D → Prop) (b : Bool) := if b then Code m else Index m

def fstCode : Nat → Bool
  | 2 | 3 => true
  | _ => false

def sndCode : Nat → Bool
  | 0 | 1 => false
  | _ => true

theorem link.page {u : Bool} (h : link m u g i) (z : ∃ a, Graph.empty m a) :
    ∃ A : Page m, row m (A.take u) g i := by
  cases u with
  | false =>
    obtain ⟨I,ib,w⟩ := h
    obtain ⟨a,hz⟩ := z
    exact ⟨⟨I,a,ib,fun r hr => (hz r hr).elim⟩,w⟩
  | true =>
    obtain ⟨I,R,ib,fb,w⟩ := h
    exact ⟨⟨I,R,ib,fb⟩,w⟩

theorem Page.out (A : Page m) {u : Bool} (h : row m (A.take u) g i) :
    link m u g i := by
  cases u with
  | false => exact ⟨A.idx,A.ib,h⟩
  | true => exact ⟨A.idx,A.frm,A.ib,A.fb,h⟩

theorem Page.join (v : Valid M) (em : Extensional M) (A B : Page M.mem) :
    ∃ C : Page M.mem, (∀ u, sub M.mem (A.take u) (C.take u)) ∧
      ∀ u, sub M.mem (B.take u) (C.take u) := by
  obtain ⟨I,i⟩ := union_two v em A.idx B.idx
  obtain ⟨R,s⟩ := union_two v em A.frm B.frm
  have il : sub M.mem A.idx I := fun x h => (i x).mpr (.inl h)
  have ir : sub M.mem B.idx I := fun x h => (i x).mpr (.inr h)
  have sl : sub M.mem A.frm R := fun x h => (s x).mpr (.inl h)
  have sr : sub M.mem B.frm R := fun x h => (s x).mpr (.inr h)
  have ib : IndexRows M.mem I := by
    intro x hx
    rcases (i x).mp hx with p | p
    · obtain ⟨a,b,q,k⟩ := A.ib x p
      exact ⟨a,b,q,k.up il⟩
    · obtain ⟨a,b,q,k⟩ := B.ib x p
      exact ⟨a,b,q,k.up ir⟩
  have fb : CodeRows M.mem I R := by
    intro x hx
    rcases (s x).mp hx with p | p
    · obtain ⟨a,b,q,k⟩ := A.fb x p
      exact ⟨a,b,q,k.up il sl⟩
    · obtain ⟨a,b,q,k⟩ := B.fb x p
      exact ⟨a,b,q,k.up ir sr⟩
  exact ⟨⟨I,R,ib,fb⟩,(fun | false => il | true => sl),(fun | false => ir | true => sr)⟩

theorem add_code (v : Valid M) (em : Extensional M) (P : Page M.mem)
    (w : codeAt M.mem P.idx P.frm g i) : Code M.mem g i := by
  obtain ⟨p,op⟩ := v.make_ordered g i
  obtain ⟨T,j,pT,t⟩ := add v em P.frm p
  refine ⟨P.idx,T,P.ib,?_,p,pT,op⟩
  intro r hr
  rcases t r hr with f | rfl
  · obtain ⟨g', i', op', a⟩ := P.fb r f
    exact ⟨g', i', op', a.up (.refl _ _) j⟩
  · exact ⟨g,i,op,w.up (.refl _ _) j⟩

theorem code_step (v : Valid M) (em : Extensional M) (n₀ : n < 6)
    (src : binary M.mem n g x y) (dst : shape M.mem n i a b)
    (l : link M.mem (fstCode n) x a) (r : link M.mem (sndCode n) y b) :
    Code M.mem g i := by
  have e : ∃ z, Graph.empty M.mem z := by
    obtain ⟨t,_,j,_⟩ := dst
    obtain ⟨_,u⟩ := v.bound_glyph j
    exact u.empty_root
  obtain ⟨A,s⟩ := l.page e
  obtain ⟨B,t⟩ := r.page e
  obtain ⟨C,u,w⟩ := Page.join v em A B
  apply add_code v em C
  have h : matchAt M.mem n (C.take (fstCode n)) (C.take (sndCode n)) g i :=
    ⟨x,y,a,b,src,dst,s.up (u _),t.up (w _)⟩
  match n with
  | 0 => exact .inl h
  | 1 => exact .inr (.inl h)
  | 2 => exact .inr (.inr (.inl h))
  | 3 => exact .inr (.inr (.inr (.inl h)))
  | 4 => exact .inr (.inr (.inr (.inr (.inl h))))
  | 5 => exact .inr (.inr (.inr (.inr (.inr (h)))))
  | _ + 6 => omega

end SetLogic.Seven.Recode

/-! Decompose any given binary formula row in reverse. The original ordered pair
determines the tag and both arguments for all rows with that source. -/

namespace SetLogic.Seven.Recode
open Graph
variable {D : Type} {M : Model D} {m : D → D → Prop}
variable {g i j r t x y a b : D} {n l : Nat}

theorem numeral_unique (em : Extensional M) (h : numeral M.mem n x)
    (p : numeral M.mem l x) : n = l := by
  induction n generalizing l x with
  | zero =>
    cases l with
    | zero => rfl
    | succ l =>
      obtain ⟨_,s,_⟩ := p
      exact (zero_ne_succ h s).elim
  | succ n ih =>
    obtain ⟨g,⟨_,_,v⟩,t⟩ := h
    cases l with
    | zero =>
      obtain ⟨w, hw, _⟩ := v
      exact (p w hw).elim
    | succ l =>
      obtain ⟨f,⟨_,_,w⟩,u⟩ := p
      exact congrArg Nat.succ (ih t ((unpair em w v).2 ▸ u))

theorem binary_unique (em : Extensional M) (h : binary M.mem n g x y)
    (p : binary M.mem l g a b) : n = l ∧ x = a ∧ y = b := by
  obtain ⟨t,q,u,v,w⟩ := h
  obtain ⟨_,_,u',v',w'⟩ := p
  obtain ⟨rfl,rfl⟩ := unpair em v v'
  exact ⟨numeral_unique em u u', unpair em w w'⟩

theorem glyph_unique (em : Extensional M) (h : glyph M.mem n x)
    (p : glyph M.mem n y) : x = y := by
  induction n generalizing x y with
  | zero => exact rep em (empty_same h p)
  | succ n ih =>
    obtain ⟨u,s,a⟩ := h
    obtain ⟨v,t,b⟩ := p
    obtain rfl := ih a b
    have E : LeftSubst M.mem := fun _ _ _ e => rep em e ▸ id
    exact rep em (single_same E s t (.refl _ _))

theorem shape_unique (em : Extensional M) (h : shape M.mem n i a b)
    (p : shape M.mem n j a b) : i = j := by
  obtain ⟨t,q,u,v,w⟩ := h
  obtain ⟨_,_,u',v',w'⟩ := p
  obtain rfl := glyph_unique em u u'
  obtain rfl := pair_unique em w w'
  exact pair_unique em v v'

theorem Page.elim (P : Page m) (h : codeAt m P.idx P.frm g i) :
    ∃ n, n < 6 ∧ matchAt m n (P.take (fstCode n)) (P.take (sndCode n)) g i := by
  rcases h with p | p | p | p | p | p
  · exact ⟨0,by decide,p⟩
  · exact ⟨1,by decide,p⟩
  · exact ⟨2,by decide,p⟩
  · exact ⟨3,by decide,p⟩
  · exact ⟨4,by decide,p⟩
  · exact ⟨5,by decide,p⟩

theorem Code.unroll (c : Code M.mem g i) (em : Extensional M) :
    ∃ n x y a b, n < 6 ∧ binary M.mem n g x y ∧ shape M.mem n i a b ∧
      link M.mem (fstCode n) x a ∧ link M.mem (sndCode n) y b := by
  obtain ⟨I,R,ii,rr,w⟩ := c
  let P : Page M.mem := ⟨I,R,ii,rr⟩
  obtain ⟨n,s,x,y,a,b,v,t,l,r⟩ := P.elim (g := g) (i := i) (Rows.elim rr em w)
  exact ⟨n,x,y,a,b,s,v,t,P.out l,P.out r⟩

theorem Code.parts (c : Code M.mem g i) (em : Extensional M)
    (u : binary M.mem n g x y) :
    ∃ a b, shape M.mem n i a b ∧ link M.mem (fstCode n) x a ∧ link M.mem (sndCode n) y b := by
  obtain ⟨_,_,_,a,b,_,v,t,l,r⟩ := c.unroll em
  obtain ⟨rfl,rfl,rfl⟩ := binary_unique em u v
  exact ⟨a,b,t,l,r⟩

theorem binary_paths (u : binary M.mem n g x y) : path M.mem 4 g x ∧ path M.mem 4 g y := by
  obtain ⟨_,_,_,p,q⟩ := u
  obtain ⟨z,hz,j,hj,e⟩ := right_path p
  subst j
  exact ⟨⟨z,hz,_,hj,left_path q⟩,⟨z,hz,_,hj,right_path q⟩⟩

end SetLogic.Seven.Recode

/-! Every translation result certified in the ambient domain belongs to the subdomain,
even when the source word and original certificate lie outside it. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i j r t x y a b : D} {n : Nat}

def dCodeUnique : Defines .unbounded (n := 1)
    (fun _ M ρ => ∀ i j, Code M.mem (ρ 0) i → Code M.mem (ρ 0) j → i = j) := by
  repeat' first | apply dCodeVar | formula_step

theorem code_unique (k : KPRules M) (em : Extensional M)
    (p : Code M.mem g i) (q : Code M.mem g j) : i = j := by
  refine path_induction k em dCodeUnique Fin.elim0 3 ?_ g i j p q
  intro z ih u v c d
  obtain ⟨n,y,w,a,b,_,f,s,l,r⟩ := c.unroll em
  obtain ⟨a',b',s',l',r'⟩ := d.parts em f
  have un {t x y} (b : Bool) (at₀ : path M.mem 4 z t)
      (a : link M.mem b t x) (a' : link M.mem b t y) : x = y := by
    cases b with
    | false => exact index_unique k em a a'
    | true => exact ih t at₀ x y a a'
  obtain ⟨py,pw⟩ := binary_paths f
  obtain rfl := un _ py l l'
  obtain rfl := un _ pw r r'
  exact shape_unique em s s'

theorem single_abs (tr : Transitive M h) (a b : {x // M.mem x h}) :
    Graph.single (onDomain M h).mem a b ↔ Graph.single M.mem a.val b.val := by
  let ρ := cons a (cons b Fin.elim0)
  exact (holds_single _ ρ 0 1).symm.trans ((absolute_expr tr ρ _).trans (holds_single M _ 0 1))

theorem empty_abs (tr : Transitive M h) (a : {x // M.mem x h}) :
    Graph.empty (onDomain M h).mem a ↔ Graph.empty M.mem a.val :=
  ⟨fun s x w => s ⟨x,tr a.property w⟩ w, fun s x w => s x.val w⟩

variable (k : KPRules M) (em : Extensional M) (s : Interior M h table)
include k em s

theorem zero_in (p : Graph.empty M.mem i) : M.mem i h := by
  obtain ⟨a,t⟩ := domain_zero k s
  have eq := rep em (empty_same ((empty_abs s.trans _).mp t) p)
  exact eq ▸ a.property

theorem singleton_in (p : Graph.single M.mem j i) (u : M.mem i h) : M.mem j h := by
  obtain ⟨a,t⟩ := (domain_valid s).singleton ⟨i,u⟩
  have t' := (single_abs s.trans _ _).mp t
  have e := model_left ((kp_rules M).mpr k)
  have eq := rep em (single_same e t' p (.refl _ _))
  exact eq ▸ a.property

omit k in
theorem ordered_in (p : Graph.ordered M.mem t a b) (u : M.mem a h) (w : M.mem b h) :
    M.mem t h := by
  obtain ⟨z,j⟩ := (domain_valid s).make_ordered ⟨a,u⟩ ⟨b,w⟩
  have eq := pair_unique em ((ordered_domain s.trans _ _ _).mp j) p
  exact eq ▸ z.property

theorem glyph_in (p : glyph M.mem n t) : M.mem t h := by
  induction n generalizing t with
  | zero => exact zero_in k em s p
  | succ n ih =>
    obtain ⟨_,j,t⟩ := p
    exact singleton_in k em s j (ih t)

theorem shape_in (p : shape M.mem n t a b) (u : M.mem a h) (w : M.mem b h) :
    M.mem t h := by
  obtain ⟨_,_,g,l,r⟩ := p
  exact ordered_in em s l (glyph_in k em s g) (ordered_in em s r u w)

def dIndexKept : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ g, Recode.Index M.mem g (ρ 0) → M.mem (ρ 0) (ρ 1)) := by
  repeat' first | apply dIndexVar | formula_step

theorem index_in_domain (p : Recode.Index M.mem g i) : M.mem i h := by
  refine dIndexKept.induction k em (cons h Fin.elim0) ?_ i g p
  intro j ih x r
  rcases r.unroll em with z | ⟨u,v,_,m,w⟩
  · exact zero_in k em s z.2
  · exact singleton_in k em s m (ih v m.1 u w)

def dCodeKept : Defines .unbounded (n := 2)
    (fun _ M ρ => ∀ i, Code M.mem (ρ 0) i → M.mem i (ρ 1)) := by
  repeat' first | apply dCodeVar | formula_step

theorem code_in_domain (p : Code M.mem g i) : M.mem i h := by
  refine path_induction k em dCodeKept (cons h Fin.elim0) 3 ?_ g i p
  intro z ih u d
  obtain ⟨n,y,w,a,b,_,f,t,l,r⟩ := d.unroll em
  have enter₁ {g i} (b : Bool) (at₀ : path M.mem 4 z g)
      (v : link M.mem b g i) : M.mem i h := by
    cases b with
    | false => exact index_in_domain k em s v
    | true => exact ih g at₀ i v
  obtain ⟨p₁,p₂⟩ := binary_paths f
  exact shape_in k em s t (enter₁ _ p₁ l) (enter₁ _ p₂ r)

end SetLogic.Seven.Recode

/-! Recover a local translation table with the same bound h. The original certificate
need not belong to h. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i j r t x y a b : D} {n : Nat}

def LocalIndex (m : D → D → Prop) (h g i : D) : Prop :=
  m g h ∧ m i h ∧ ∃ I, m I h ∧ IndexRows m I ∧ row m I g i

def LocalCode (m : D → D → Prop) (h g i : D) : Prop :=
  m g h ∧ m i h ∧ ∃ I, m I h ∧ ∃ R, m R h ∧ IndexRows m I ∧ CodeRows m I R ∧ row m R g i

def dLocalIndex : Defines .bounded (n := 3)
    (fun _ M ρ => LocalIndex M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold LocalIndex
  repeat' first | apply dIndexRowsVar | apply dRow | formula_step

def dCodeRowsVar {x y : Val n} (a : Formula.Index x) (b : Formula.Index y) :
    Defines .bounded (n := n) (fun D M ρ => CodeRows M.mem (x D M ρ) (y D M ρ)) :=
  (dCodeRows.place (cons a.pos (cons b.pos Fin.elim0))).change
    (fun M _ ρ => by rw [a.read,b.read]; rfl)

def dLocalCode : Defines .bounded (n := 3)
    (fun _ M ρ => LocalCode M.mem (ρ 0) (ρ 1) (ρ 2)) := by
  unfold LocalCode
  repeat' first | apply dIndexRowsVar | apply dCodeRowsVar | apply dRow | formula_step

theorem code_in (em : Extensional M) (tr : Transitive M h) (g i : {x // M.mem x h}) :
    Code (onDomain M h).mem g i ↔ LocalCode M.mem h g.val i.val := by
  have idx (I : {x // M.mem x h}) :
      IndexRows (onDomain M h).mem I ↔ IndexRows M.mem I.val :=
    absolute dIndexRows em tr (cons I Fin.elim0)
  have frm (I R : {x // M.mem x h}) :
      CodeRows (onDomain M h).mem I R ↔ CodeRows M.mem I.val R.val :=
    absolute dCodeRows em tr (cons I (cons R Fin.elim0))
  have atR (R : {x // M.mem x h}) :
      row (onDomain M h).mem R g i ↔ row M.mem R.val g.val i.val :=
    absolute (dRow (.var 0) (.var 1) (.var 2)) em tr (cons R (cons g (cons i Fin.elim0)))
  constructor
  · rintro ⟨I,R,l,u,w⟩
    exact ⟨g.property,i.property,I.val,I.property,R.val,R.property,(idx I).mp l,
      (frm I R).mp u,(atR R).mp w⟩
  · rintro ⟨_,_,I,hi,R,hr,l,u,w⟩
    exact ⟨⟨I,hi⟩,⟨R,hr⟩,(idx _).mpr l,(frm _ _).mpr u,(atR _).mpr w⟩

def dIndexLocal : Defines .unbounded (n := 2) (fun _ M ρ => ∀ g,
    Recode.Index M.mem g (ρ 0) → LocalIndex M.mem (ρ 1) g (ρ 0)) := by
  apply Defines.all
  unfold enter
  apply Defines.implies
  · exact dIndexVar (.var 0) (.var 1)
  · exact (dLocalIndex.place (cons 2 (cons 0 (cons 1 Fin.elim0)))).weaken

theorem index_local (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (p : Recode.Index M.mem g i) : LocalIndex M.mem h g i := by
  have v := domain_valid s
  have e := ext_domain em s.trans
  refine dIndexLocal.induction k em (cons h Fin.elim0) ?_ i g p
  intro j ih t w
  have hj := index_in_domain k em s w
  rcases w.unroll em with z | ⟨f,i,⟨z,hz,tz⟩,q,b⟩
  · have ht := zero_in k em s z.1
    refine ⟨ht,hj,(index_in em s.trans ⟨t,ht⟩ ⟨j,hj⟩).mp ?_⟩
    exact index_zero_v v e (fun y => z.1 y.val) (fun y => z.2 y.val)
  · obtain ⟨hf,hi,a⟩ := ih i q.1 f b
    have hu := zero_in k em s hz
    have ht := ordered_in em s tz hu hf
    refine ⟨ht,hj,(index_in em s.trans ⟨t,ht⟩ ⟨j,hj⟩).mp ?_⟩
    exact index_succ_v v e ⟨⟨z,hu⟩,fun y => hz y.val,
        (ordered_domain s.trans _ _ ⟨f,hf⟩).mpr tz⟩
      ((single_abs s.trans _ ⟨i,hi⟩).mpr q) ((index_in em s.trans _ _).mpr a)

theorem index_inside (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (g i : {x // M.mem x h}) : Recode.Index (onDomain M h).mem g i ↔ Recode.Index M.mem g.val i.val := by
  rw [index_in em s.trans g i]
  constructor
  · rintro ⟨I,_,a,b⟩
    exact ⟨I,a,b⟩
  · exact fun p => (index_local k em s p).2.2

end SetLogic.Seven.Recode

/-! Rebuild the translation table for the six formulas row by row by induction along
membership chains, bringing both the original binary code and the singleton code into
the inner domain. -/

namespace SetLogic.Seven.Recode
open Graph Formula
variable {D : Type} {M : Model D} {h g i j r x y : D} {n : Nat}

theorem binary_abs (em : Extensional M) (tr : Transitive M h) (g x y : {z // M.mem z h}) :
    binary (onDomain M h).mem n g x y ↔ binary M.mem n g.val x.val y.val := by
  have read (t : {z // M.mem z h}) :
      numeral (onDomain M h).mem n t ↔ numeral M.mem n t.val :=
    absolute (dNumeral n) em tr (cons t Fin.elim0)
  constructor
  · rintro ⟨t,q,l,p,w⟩
    exact ⟨t.val,q.val,(read _).mp l,(ordered_domain tr _ _ _).mp p,(ordered_domain tr _ _ _).mp w⟩
  · rintro ⟨t,q,l,p,w⟩
    exact ⟨⟨t,left_part tr g.property p⟩,⟨q,right_part tr g.property p⟩,
      (read _).mpr l,(ordered_domain tr _ _ _).mpr p,(ordered_domain tr _ _ _).mpr w⟩

theorem shape_abs (em : Extensional M) (tr : Transitive M h) (i x y : {z // M.mem z h}) :
    shape (onDomain M h).mem n i x y ↔ shape M.mem n i.val x.val y.val := by
  have read (t : {z // M.mem z h}) :
      glyph (onDomain M h).mem n t ↔ glyph M.mem n t.val :=
    absolute (dGlyph n) em tr (cons t Fin.elim0)
  constructor
  · rintro ⟨t,q,l,p,w⟩
    exact ⟨t.val,q.val,(read _).mp l,(ordered_domain tr _ _ _).mp p,(ordered_domain tr _ _ _).mp w⟩
  · rintro ⟨t,q,l,p,w⟩
    exact ⟨⟨t,left_part tr i.property p⟩,⟨q,right_part tr i.property p⟩,
      (read _).mpr l,(ordered_domain tr _ _ _).mpr p,(ordered_domain tr _ _ _).mpr w⟩

theorem numeral_in (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (p : numeral M.mem n i) : M.mem i h := by
  induction n generalizing i with
  | zero => exact zero_in k em s p
  | succ n ih =>
    obtain ⟨_,⟨_,hz,t⟩,l⟩ := p
    exact ordered_in em s t (zero_in k em s hz) (ih l)

theorem binary_in (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (p : binary M.mem n r x y) (a : M.mem x h) (b : M.mem y h) : M.mem r h := by
  obtain ⟨_,_,j,t,l⟩ := p
  exact ordered_in em s t (numeral_in k em s j) (ordered_in em s l a b)

def dCodeLocal : Defines .unbounded (n := 2) (fun _ M ρ => ∀ i,
    Code M.mem (ρ 0) i → LocalCode M.mem (ρ 1) (ρ 0) i) := by
  apply Defines.all
  unfold enter
  apply Defines.implies
  · exact dCodeVar (.var 1) (.var 0)
  · exact (dLocalCode.place (cons 2 (cons 1 (cons 0 Fin.elim0)))).weaken

theorem code_local (k : KPRules M) (em : Extensional M) (s : Interior M h table)
    (p : Code M.mem g i) : LocalCode M.mem h g i := by
  refine path_induction k em dCodeLocal (cons h Fin.elim0) 3 ?_ g i p
  intro z ih u d
  obtain ⟨n,y,w,a,b,m,f,t,l,r⟩ := d.unroll em
  have enter₁ {g i} (b : Bool) (at₀ : path M.mem 4 z g)
      (v : link M.mem b g i) :
      ∃ he : M.mem g h, ∃ hi : M.mem i h, link (onDomain M h).mem b ⟨g,he⟩ ⟨i,hi⟩ := by
    cases b with
    | false =>
      obtain ⟨he,hi,p⟩ := index_local k em s v
      exact ⟨he,hi,(index_in em s.trans _ _).mpr p⟩
    | true =>
      have a : LocalCode M.mem h g i := ih g at₀ i v
      exact ⟨a.1,a.2.1,(code_in em s.trans _ _).mpr a⟩
  obtain ⟨p₁,p₂⟩ := binary_paths f
  obtain ⟨hy,ha,q⟩ := enter₁ _ p₁ l
  obtain ⟨hw,hb,j⟩ := enter₁ _ p₂ r
  have hz := binary_in k em s f hy hw
  have hu := shape_in k em s t ha hb
  exact (code_in em s.trans ⟨z,hz⟩ ⟨u,hu⟩).mp
    (code_step (domain_valid s) (ext_domain em s.trans) m
      ((binary_abs em s.trans _ ⟨y,hy⟩ ⟨w,hw⟩).mpr f)
      ((shape_abs em s.trans _ ⟨a,ha⟩ ⟨b,hb⟩).mpr t) q j)

end SetLogic.Seven.Recode

module

public import IIR.Heights.Ordinals

@[expose] public section

set_option autoImplicit false

/-!
# Six ordinal tags for instructions

Each separator from the finite hierarchy takes a bounding set and
three parameters. We distinguish these operations from constants and stage names.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {a b c d w x y z v : D}

def Tag (M : Model D) : Nat → D → Prop
  | 0,t => empty M.mem t
  | i+1,t => ∃ s, M.mem s t ∧ Tag M i s ∧ ∀ u, M.mem u t → M.mem u s ∨ u = s

def tagForm (j : Nat) : Defines .bounded (n := 1) (fun _ M ρ => Tag M j (ρ 0)) := by
  induction j with
  | zero => unfold Tag; apply Seven.Recode.dEmpty; formula_step
  | succ i h =>
    simp only [Tag]
    apply Defines.bex (Formula.Index.var 0)
    apply Defines.conj
    · exact h.place (fun _ => 0)
    repeat' formula_step

def onTag (j : Nat) {t : Val n} (i : Formula.Index t) :
    Defines .bounded (n := n) (fun D M ρ => Tag M j (t D M ρ)) :=
  at1 (P := fun _ M => Tag M j) (tagForm j) i

theorem tag (k : KPRules M) (e : Extensional M) (j : Nat) :
    ∃ t, Origin.Ordinal M t ∧ Tag M j t := by
  induction j with
  | zero =>
    let h := (Horn.modelStock k).void
    exact ⟨_,⟨fun _ u => (h _ u).elim,fun _ u => (h _ u).elim⟩,h⟩
  | succ i ih =>
    obtain ⟨s,u,m⟩ := ih
    obtain ⟨t,⟨v,l,_⟩,h⟩ := bump k e u u
    refine ⟨t,v,s,l,m,fun y r => ?_⟩
    rcases Origin.compare k e y s (v.lower r) u with g|g|g
    · exact .inl g
    · exact .inr g
    exact (h y r ⟨v.lower r,g,g⟩).elim

theorem Tag.index (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M z) {i j : Nat} (s : Tag M i z) (t : Tag M j z) :
    i = j := by
  induction i generalizing j z with
  | zero =>
    cases j with
    | zero => rfl
    | succ =>
      obtain ⟨a,h,_⟩ := t
      exact (s a h).elim
  | succ i ih =>
    obtain ⟨a,h,p,r⟩ := s
    cases j with
    | zero => exact (t a h).elim
    | succ j =>
      obtain ⟨b,l,q,v⟩ := t
      rcases r b l with m|rfl
      · rcases v a h with g|g
        · exact (Origin.no_self k e a ((o.lower h).1 _ m _ g)).elim
        subst b
        exact (Origin.no_self k e _ m).elim
      exact congrArg Nat.succ (ih (o.lower h) p q)

end MahloDomains.OrdinalCode

/-!
# Pairs of readings on a certificate table

A proof of agreement compares the same address in two unrelated
tables. It is available strictly below the code of a pair.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {n : Nat} {R S w p t a b c d Z U : D}

def Twins (M : Model D) (w R p a b Z : D) :=
  ∃ i, M.mem i Z ∧ ∃ j, M.mem j Z ∧
    (∃ z, M.mem z Z ∧ Pair M w i j p z) ∧ row M.mem R i a ∧ row M.mem R j b

def dTwins {a b c d f g : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index c) (h : Formula.Index d) (t : Formula.Index f) (u : Formula.Index g) :
    Defines .bounded (n := n) (fun D M ρ =>
      Twins M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ) (f D M ρ) (g D M ρ)) := by
  apply at6 (P := fun _ => Twins) _ i j l h t u
  unfold Twins
  repeat' first | apply dPair | apply dRow | formula_step

def Agrees (M : Model D) (R S q : D) :=
  ∀ i, M.mem i q → ∀ y z, row M.mem R i y → row M.mem S i z → y = z

theorem Agrees.below (q : Agrees M R S t) (h : Origin.Ordinal M t) (m : M.mem p t) :
    Agrees M R S p := fun i l => q i (h.1 _ m _ l)

theorem Twins.up (h : Twins M w R p a b Z) (r : sub M.mem R S) : Twins M w S p a b Z := by
  obtain ⟨i,u,j,v,l,x,y⟩ := h
  exact ⟨i,u,j,v,l,x.up r,y.up r⟩

variable (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)
include k e o

theorem Twins.unique (h : Twins M w R p a b Z) (g : Twins M w S p c d U)
    (f : Agrees M R S p) : a = c ∧ b = d := by
  obtain ⟨i,_,j,_,⟨_,_,l⟩,x,y⟩ := h
  obtain ⟨i',_,j',_,⟨_,_,m⟩,u,v⟩ := g
  obtain ⟨rfl,rfl⟩ := l.injective k e o m
  obtain ⟨_,r,s⟩ := l.bounds k e o
  exact ⟨f _ r _ _ x u,f _ s _ _ y v⟩

theorem twins {i j : D} (l : Origin.Ordinal M i) (r : Origin.Ordinal M j)
    (s : row M.mem R i a) (t : row M.mem R j b) :
    ∃ p Z, Origin.Ordinal M p ∧ Twins M w R p a b Z := by
  obtain ⟨p,z,h⟩ := pair k e o l r
  let H := Horn.modelStock k
  let xs := [i,j,z]
  exact ⟨p,H.finite xs,(h.bounds k e o).1,i,H.member (xs := xs) (by simp [xs]),
    j,H.member (xs := xs) (by simp [xs]),⟨z,H.member (xs := xs) (by simp [xs]),h⟩,s,t⟩

end MahloDomains.OrdinalCode

/-!
# Computing a four-argument separator from an ordinal address
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {n : Nat} {R S w p x y Z U : D} {c : Cut}

def EvalCut (c : Cut) (M : Model D) (w R p y Z : D) :=
  ∃ i, M.mem i Z ∧ ∃ j, M.mem j Z ∧ (∃ h, M.mem h Z ∧ Pair M w i j p h) ∧
  ∃ a, M.mem a Z ∧ ∃ b, M.mem b Z ∧ (∃ g, M.mem g Z ∧ Twins M w R i a b g) ∧
  ∃ u, M.mem u Z ∧ ∃ v, M.mem v Z ∧ (∃ f, M.mem f Z ∧ Twins M w R j u v f) ∧
  slice c M y a b u v

def dEvalCut (c : Cut) {a b u d f : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index u) (h : Formula.Index d) (t : Formula.Index f) :
    Defines .bounded (n := n)
    (fun D M ρ => EvalCut c M (a D M ρ) (b D M ρ) (u D M ρ) (d D M ρ) (f D M ρ)) := by
  apply at5 (P := fun _ => EvalCut c) _ i j l h t
  unfold EvalCut
  repeat' first | apply dPair | apply dTwins | apply onSlice | formula_step

theorem EvalCut.up (h : EvalCut c M w R p y Z) (r : sub M.mem R S) :
    EvalCut c M w S p y Z := by
  obtain ⟨i,a,j,b,q,t,m,z,n,⟨g,l,f⟩,u,v,k,d,⟨r',l',f'⟩,s⟩ := h
  exact ⟨i,a,j,b,q,t,m,z,n,⟨g,l,f.up r⟩,u,v,k,d,⟨r',l',f'.up r⟩,s⟩

variable (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)
include k e o

theorem EvalCut.unique (h : EvalCut c M w R p x Z) (g : EvalCut c M w S p y U)
    (f : Agrees M R S p) : x = y := by
  obtain ⟨i,_,j,_,⟨_,_,l⟩,_,_,_,_,⟨_,_,a⟩,_,_,_,_,⟨_,_,b⟩,u⟩ := h
  obtain ⟨i',_,j',_,⟨_,_,r⟩,_,_,_,_,⟨_,_,a'⟩,_,_,_,_,⟨_,_,b'⟩,v⟩ := g
  obtain ⟨rfl,rfl⟩ := l.injective k e o r
  obtain ⟨d,m,n⟩ := l.bounds k e o
  obtain ⟨rfl,rfl⟩ := a.unique k e o a' (f.below d m)
  obtain ⟨rfl,rfl⟩ := b.unique k e o b' (f.below d n)
  exact Stratification.Hierarchy.unique e u v

def Has (M : Model D) (R x : D) := ∃ i, Origin.Ordinal M i ∧ row M.mem R i x

theorem buildCut {a b t v : D} (d : slice c M y a b t v)
    (fa : Has M R a) (fb : Has M R b) (ft : Has M R t) (fv : Has M R v) :
    ∃ p Z, Origin.Ordinal M p ∧ EvalCut c M w R p y Z := by
  obtain ⟨_,ua,ha⟩ := fa
  obtain ⟨_,ub,hb⟩ := fb
  obtain ⟨_,ut,ht⟩ := ft
  obtain ⟨_,uv,hv⟩ := fv
  obtain ⟨i,g,I,r⟩ := twins k e o ua ub ha hb
  obtain ⟨j,f,J,s⟩ := twins k e o ut uv ht hv
  obtain ⟨p,h,q⟩ := pair k e o I J
  let H := Horn.modelStock k
  let xs := [i,j,h,a,b,g,t,v,f]
  have ok {x : D} (w : x ∈ xs) := H.member w
  refine ⟨p,H.finite xs,(q.bounds k e o).1,i,ok ?_,j,ok ?_,⟨h,ok ?_,q⟩,
    a,ok ?_,b,ok ?_,⟨g,ok ?_,r⟩,t,ok ?_,v,ok ?_,⟨f,ok ?_,s⟩,d⟩
  all_goals simp [xs]

end MahloDomains.OrdinalCode

/-!
# An address is a tag paired with its payload

The instructions for ordinals and stages are leaves. The four
remaining instructions use addresses strictly below the payload.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode Stratification.Hierarchy
variable {D : Type} {M : Model D} {n : Nat} {R S w p x y Z U t : D}

def Run (j : Nat) (M : Model D) (w R p y Z : D) :=
  match j with
  | 0 => y = p
  | 1 => Register M w Z ∧ row M.mem Z p y
  | 2 => EvalCut cPair M w R p y Z
  | 3 => EvalCut cUnion M w R p y Z
  | 4 => EvalCut cRow M w R p y Z
  | _ => EvalCut cPack M w R p y Z

def Active (M : Model D) (w R t p y Z : D) :=
  (Tag M 0 t ∧ Run 0 M w R p y Z) ∨ (Tag M 1 t ∧ Run 1 M w R p y Z) ∨
  (Tag M 2 t ∧ Run 2 M w R p y Z) ∨ (Tag M 3 t ∧ Run 3 M w R p y Z) ∨
  (Tag M 4 t ∧ Run 4 M w R p y Z) ∨ (Tag M 5 t ∧ Run 5 M w R p y Z)

def act {a b c d f g : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index c) (h : Formula.Index d) (s : Formula.Index f) (u : Formula.Index g) :
    Defines .bounded (n := n) (fun D M ρ =>
      Active M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ) (f D M ρ) (g D M ρ)) := by
  apply at6 (P := fun _ => Active) _ i j l h s u
  unfold Active
  simp only [Run]
  repeat' first | apply onTag | apply dEvalCut | apply onRegister | apply dRow | formula_step

theorem Active.parts (a : Active M w R t p y Z) :
    ∃ j, Tag M j t ∧ Run j M w R p y Z := by
  rcases a with h|h|h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  exact ⟨5,h⟩

theorem Active.up (a : Active M w R t p y Z) (r : sub M.mem R S) :
    Active M w S t p y Z := by
  rcases a with h|h|⟨q,h⟩|⟨q,h⟩|⟨q,h⟩|⟨q,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨q,EvalCut.up h r⟩))
  · exact .inr (.inr (.inr (.inl ⟨q,EvalCut.up h r⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨q,EvalCut.up h r⟩))))
  exact .inr (.inr (.inr (.inr (.inr ⟨q,EvalCut.up h r⟩))))

theorem Active.unique (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)
    (g : Origin.Ordinal M t) (a : Active M w R t p x Z) (b : Active M w S t p y U)
    (f : Agrees M R S p) : x = y := by
  obtain ⟨i,m,s⟩ := a.parts
  obtain ⟨j,l,q⟩ := b.parts
  obtain rfl := m.index k e g l
  match i with
  | 0 => exact Eq.trans s (Eq.symm q)
  | 1 => exact deterministic k e w p x y ⟨Z,s⟩ ⟨U,q⟩
  | 2 => exact EvalCut.unique (c := cPair) k e o s q f
  | 3 => exact EvalCut.unique (c := cUnion) k e o s q f
  | 4 => exact EvalCut.unique (c := cRow) k e o s q f
  | _ + 5 => exact EvalCut.unique (c := cPack) k e o s q f

end MahloDomains.OrdinalCode

/-!
# Bounded certificates for reading a single ordinal parameter

Tables may be partial and need not agree as sets. The value at
a common address is nevertheless unique by pure set induction.
-/
namespace MahloDomains.OrdinalCode
open SetLogic Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat} {R S w p x y Z U t : D}

def Ticket (M : Model D) (w R U p x : D) :=
  ∃ a, M.mem a U ∧ ∃ b, M.mem b U ∧ (∃ z, M.mem z U ∧ Pair M w a b p z) ∧
    ∃ u, M.mem u U ∧ Active M w R a b x u

def dTicket {a b c d f : Val n} (i : Formula.Index a) (j : Formula.Index b)
    (l : Formula.Index c) (h : Formula.Index d) (t : Formula.Index f) :
    Defines .bounded (n := n)
    (fun D M ρ => Ticket M (a D M ρ) (b D M ρ) (c D M ρ) (d D M ρ) (f D M ρ)) := by
  apply at5 (P := fun _ => Ticket) _ i j l h t
  unfold Ticket
  repeat' first | apply dPair | apply act | formula_step

def Good (M : Model D) (w R U : D) :=
  ∀ s, M.mem s R → ∃ p, M.mem p U ∧ ∃ x, M.mem x U ∧ ordered M.mem s p x ∧ Ticket M w R U p x

def dGood : Defines .bounded (n := 3) (fun _ M ρ => Good M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Good
  repeat' first | apply dOrdered | apply dTicket | formula_step

def onGood {a b c : Val n} (i : Formula.Index a) (j : Formula.Index b) (l : Formula.Index c) :
    Defines .bounded (n := n) (fun D M ρ => Good M (a D M ρ) (b D M ρ) (c D M ρ)) :=
  at3 (P := fun _ => Good) dGood i j l

def Read (M : Model D) (w p x : D) :=
  ∃ R U, Good M w R U ∧ row M.mem R p x

def dRead : Defines .unbounded (n := 3) (fun _ M ρ => Read M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold Read
  apply Defines.ex
  apply Defines.ex
  apply Defines.weaken
  repeat' first | apply onGood | apply dRow | formula_step

def onRead {a b c : Val n} (i : Formula.Index a) (j : Formula.Index b) (l : Formula.Index c) :
    Defines .unbounded (n := n) (fun D M ρ => Read M (a D M ρ) (b D M ρ) (c D M ρ)) :=
  at3 (P := fun _ => Read) dRead i j l

def dUnique : Defines .unbounded (n := 2) (fun _ M ρ =>
    ∀ x y, Read M (ρ 1) (ρ 0) x → Read M (ρ 1) (ρ 0) y → x = y) := by
  repeat' first | apply onRead | formula_step

theorem Good.read (e : Extensional M) (h : Good M w R U) (r : row M.mem R p x) :
    Ticket M w R U p x := by
  obtain ⟨s,v,d⟩ := r
  obtain ⟨_,_,_,_,q,t⟩ := h _ v
  obtain ⟨rfl,rfl⟩ := unpair e d q
  exact t

variable (k : KPRules M) (e : Extensional M) (o : Origin.Ordinal M w)
include k e o

theorem Read.ordinal (r : Read M w p x) : Origin.Ordinal M p := by
  obtain ⟨R,U,h,s⟩ := r
  obtain ⟨_,_,_,_,⟨_,_,v⟩,_⟩ := h.read e s
  exact (v.bounds k e o).1

theorem unique : ∀ p x y, Read M w p x → Read M w p y → x = y := by
  apply dUnique.induction k e (one w)
  rintro p ih x y ⟨R,U,h,s⟩ ⟨S,V,g,t⟩
  have f : Agrees M R S p :=
    fun i l z z' r r' => ih _ l z z' ⟨R,U,h,r⟩ ⟨S,V,g,r'⟩
  obtain ⟨a,_,b,_,⟨_,_,j⟩,_,_,v⟩ := h.read e s
  obtain ⟨c,_,d,_,⟨_,_,m⟩,_,_,u⟩ := g.read e t
  obtain ⟨rfl,rfl⟩ := j.injective k e o m
  obtain ⟨p',n,r⟩ := j.bounds k e o
  exact v.unique k e o (p'.lower n) u (f.below p' r)

end MahloDomains.OrdinalCode

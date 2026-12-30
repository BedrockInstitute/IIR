import IIR.Transfer.Part02

set_option autoImplicit false

section
/-! 对同一批守卫码，明列将读数从原层换到任意较高位置层所需的三条语义律。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}

structure Laws (E : Base X) (i j : Nat) (F t : Obj X) (M : Room X) (D : Grid X) : Prop where
  origin : ∃ N G, Sense E i i F N G ∧ Lit E F N G t
  target : Sense E i j (Name i F) M D
  deny : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) (negate i (F ∘ m) (t ∘ m) x)) w ↔
      Has L (Place.no (M.to m) (Place.right (D ∘ m) x)) w)
  meet : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    TermAt L x (Name i (F ∘ m)) → TermAt L y (Name i (F ∘ m)) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) (conjoin i (F ∘ m) (t ∘ m) x y)) w ↔
      Has L (Place.right (D ∘ m) x) w ∧ Has L (Place.right (D ∘ m) y) w)
  each : ∀ {Y : Type} {L : Base Y} {m : Y → X} {I f w : Obj Y}, Arrow L E m →
    Form L I i → TermAt L f (line I (Name i (F ∘ m))) → Here L (M.to m) w →
    (Has L (Place.right (D ∘ m) (universal i (F ∘ m) (t ∘ m) I f)) w ↔
      Has L (gather I (hi (D ∘ m) f)) w)

theorem Laws.pull (s : Laws E i j F t M D) (r : Arrow L E m) :
    Laws L i j (F ∘ m) (t ∘ m) (M.to m) (D ∘ m) := by
  obtain ⟨N,G,h,k⟩ := s.origin
  exact ⟨⟨_,_,h.pull r,k.pull r⟩,s.target.pull r,
    fun l => s.deny (r.comp l),fun l => s.meet (r.comp l),fun l => s.each (r.comp l)⟩

theorem original (s : Sense E i i F M D) (h : Lit E F M D t) :
    Laws E i i F t M (values i F M D) := by
  refine ⟨⟨M,D,s,h⟩,decode s,?_,?_,?_⟩
  · intro Y L m x w r x₀ w₀
    rw [valueMove]
    exact negative (s.pull r) (h.pull r) x₀ w₀
  · intro Y L m x y w r x₀ y₀ w₀
    rw [valueMove]
    exact joined (s.pull r) x₀ y₀ (h.pull r) w₀
  · intro Y L m I f w r f₀ t₀ w₀
    rw [valueMove]
    exact every (s.pull r) (h.pull r) f₀ t₀ w₀

theorem outer {a : Survey.Field X} {c : Outer.Table X}
    (s : Site E i M) (b : Outer.Interpretation E i M a π c G) :
    Laws E i (i+1) (family i M.pt) (bright i) c.room G :=
  ⟨⟨_,_,localWords s,alwaysOn s⟩,b.names,fun r => (b.pull r).invert,
    fun r => (b.pull r).combine,fun r => (b.pull r).gatherAt⟩

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 原程序的判断等式保留读数。对否定与合取逐点换成目标位置层的规则。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}

structure Represents (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (x : Obj X) (P : Place.Row X) : Prop where
  code : TermAt E x (Name i F)
  row : Fixed E M j P
  reads : Equivalent E M (Place.right D x) P

theorem identity (s : Sense E i j (Name i F) M D) (x₀ : TermAt E x (Name i F)) :
    Represents E i j F M D x (Place.right D x) :=
  ⟨x₀,s.light (.refl _) x₀,fun ⦃_ _ _ _⦄ _ _ => .rfl⟩

namespace Represents
variable (p : Represents E i j F M D x P)
include p

theorem pull (r : Arrow L E m) :
    Represents L i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (P ∘ m) :=
  ⟨p.code.pull r,p.row.pull r,fun ⦃_ _ _ _⦄ e => p.reads (r.comp e)⟩

theorem atPoint (w₀ : Here E M w) : Has E (Place.right D x) w ↔ Has E P w :=
  p.reads (Arrow.refl _) w₀

variable (s : Laws E i j F t M D)
include s

theorem recode (y₀ : TermAt E y (Name i F)) (h : EqAt E y x (Name i F)) :
    Represents E i j F M D y P := by
  refine ⟨y₀,p.row,?_⟩
  intro Y L m v r v₀
  let q := (s.target.pull r).guardEq (y₀.pull r) (p.code.pull r) (h.pull r) v₀
  exact Iff.trans ⟨fun z => z.byEq q,fun z => z.byEq q.rev⟩ ((p.pull r).atPoint v₀)

theorem not : Represents E i j F M D (negate i F t x) (Place.no M P) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨negateAt b.syntaxTy h.typed p.code,p.row.flip s.target.site,?_⟩
  intro Y L m v r v₀
  let z := s.target.pull r
  let u := p.pull r
  exact (s.deny r u.code v₀).trans
    (z.site.exchange (z.light (.refl _) u.code).typed u.row.typed v₀ fun l w₀ => u.reads l w₀)

theorem and (q : Represents E i j F M D y Q) :
    Represents E i j F M D (conjoin i F t x y) (both j P Q) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨conjoinAt b p.code q.code h.typed,s.target.site.meetAt p.row q.row,?_⟩
  intro Y L m v r v₀
  let u := p.pull r
  let z := q.pull r
  exact (s.meet r u.code z.code v₀).trans
    ((and_congr (u.atPoint v₀) (z.atPoint v₀)).trans (paired u.row z.row v₀).symm)

theorem implies (q : Represents E i j F M D y Q) :
    Represents E i j F M D (implication i F t x y) (arrowTo j M P Q) :=
  (p.and s (q.not s)).not s

end Represents

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 只在原小类型上量化，目标读数允许落在更高一层。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}

structure Range (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I g : Obj X) (G : Grid X) : Prop where
  size : Form E I i
  terms : TermAt E g (line I (Name i F))
  atArg : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i j (F ∘ m) (M.to m) (D ∘ m)
      (act (g ∘ m) a) (Place.right (G ∘ m) a)

namespace Range
variable (p : Range E i j F M D I g G)
include p

theorem batch : Batch E M i j I G := ⟨p.size,fun r a₀ => (p.atArg r a₀).row⟩
theorem pull (r : Arrow L E m) :
    Range L i j (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (g ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,p.terms.pull r,fun u => p.atArg (r.comp u)⟩

variable (s : Laws E i j F t M D)
include s

theorem atWorld (w₀ : Here E M w) :
    Has E (gather I (hi D g)) w ↔ Has E (gather I G) w := by
  let b := s.target.guards p.size p.terms
  constructor
  · intro z
    exact p.batch.bring w₀ fun r a₀ => ((p.atArg r a₀).atPoint (w₀.pull r)).mp
      ((b.pull r).apply (w₀.pull r) (z.pull r) a₀)
  · intro z
    exact b.bring w₀ fun r a₀ => ((p.atArg r a₀).atPoint (w₀.pull r)).mpr
      ((p.batch.pull r).apply (w₀.pull r) (z.pull r) a₀)

theorem all : Represents E i j F M D (universal i F t I g) (gather I G) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨universalAt b.syntaxTy h.typed p.size p.terms,
    (p.batch.valid s.target.site).levelAt (Nat.max_eq_right s.target.width),?_⟩
  intro Y L m v r v₀
  let z := p.pull r
  exact (s.each r z.size z.terms v₀).trans (z.atWorld (s.pull r) v₀)

theorem flip : Range E i j F M D I (opposites i F t g) (denied M G) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  refine ⟨p.size,oppositesAt b.syntaxTy h.typed p.size p.terms,?_⟩
  intro Y L m a r a₀
  rw [substituted]
  let u := b.pull r
  let e := h.pull r
  let z := p.pull r
  let o := oppositesAt u.syntaxTy e.typed z.size z.terms
  exact ((p.atArg r a₀).not (s.pull r)).recode (s.pull r)
    (use z.size u.namesTy o a₀) (opposite u.syntaxTy e.typed z.size z.terms a₀)

theorem existsAt : Represents E i j F M D (witness i F t I g) (someAt M I G) :=
  ((p.flip s).all s).not s

end Range

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 有界存在式中的门与后件在目标层合取，输入域保持原层。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
structure Indexed (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I : Obj X) (B : Panel X) (G : Grid X) : Prop where
  size : Form E I i
  item : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y}, Arrow L E m →
    TermAt L a (I ∘ m) → Represents L i j (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (B ∘ m) a) (Place.right (G ∘ m) a)

namespace Indexed
variable {B : Panel X} {G : Grid X} (p : Indexed E i j F M D I B G)
include p

theorem pull (r : Arrow L E m) :
    Indexed L i j (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (B ∘ m) (G ∘ m) :=
  ⟨p.size.wk r,fun u => p.item (r.comp u)⟩

variable (s : Laws E i j F t M D)
include s

theorem range : Range E i j F M D I (assemble B) G := by
  let k := p.size
  let b := (p.item k.drop k.var).code
  have q : TermAt E (assemble B) (line I (Name i F)) := funLam k s.target.syntaxTy b
  refine ⟨k,q,?_⟩
  intro Y L m a r a₀
  let h := k.wk r
  let u := s.pull r
  let e := ((p.pull r).item h.drop h.var).code
  exact (p.item r a₀).recode u (use h u.target.syntaxTy (q.pull r) a₀)
    (Script.beta h (u.target.syntaxTy.wk h.drop) e a₀)

end Indexed

variable {A B : Panel X} (s : Laws E i j F t M D)
include s

theorem gatesRead (k : Form E I i) (f₀ : TermAt E f (line I (Name i F))) :
    Indexed E i j F M D I (applied f) (hi D f) := by
  refine ⟨k,?_⟩
  intro Y L m a r a₀
  rw [hiMove]
  exact identity (s.target.pull r) (use (k.wk r) (s.target.syntaxTy.wk r) (f₀.pull r) a₀)

theorem Indexed.conjunction (p : Indexed E i j F M D I A G) (q : Indexed E i j F M D I B H) :
    Indexed E i j F M D I (together i F t A B) (guardPair j G H) := by
  refine ⟨p.size,?_⟩
  intro Y L m a r a₀
  change Represents L i j (F ∘ m) (M.to m) (D ∘ m)
    (atIndex (together i (F ∘ m) (t ∘ m) (A ∘ m) (B ∘ m)) a)
    (Place.right (guardPair j (G ∘ m) (H ∘ m)) a)
  rw [togetherAt,splitGuard]
  exact (p.item r a₀).and (s.pull r) (q.item r a₀)

theorem Indexed.some (p : Indexed E i j F M D I A G) (q : Indexed E i j F M D I B H) :
    Represents E i j F M D (boundedSome i F t I A B) (someAt M I (guardPair j G H)) :=
  ((p.conjunction s q).range s).existsAt s

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 比较沿两侧小分枝分别核验匹配。比较表本身取目标场的稳定读数。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
structure Entries (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (I J : Obj X) (R : Array₂ X) (C : Place.Matrix X) : Prop where
  entry : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a b : Obj Y},
    Arrow L E m → TermAt L a (I ∘ m) → TermAt L b (J ∘ m) →
    Represents L i j (F ∘ m) (M.to m) (D ∘ m)
      (atIndex (rowAt (R ∘ m) a) b) (Place.right (slice (C ∘ m) a) b)

namespace Entries
variable {J : Obj X} {A B : Panel X} {R : Array₂ X} {C : Place.Matrix X}
variable {G H : Grid X} (p : Entries E i j F M D I J R C)
include p

theorem pull (r : Arrow L E m) :
    Entries L i j (F ∘ m) (M.to m) (D ∘ m) (I ∘ m) (J ∘ m) (R ∘ m) (C ∘ m) :=
  ⟨fun l => p.entry (r.comp l)⟩

theorem switch : Entries E i j F M D J I (reverse R) (turn C) :=
  ⟨fun r b₀ a₀ => p.entry r a₀ b₀⟩

theorem fromRow (k : Form E J i) (a₀ : TermAt E a I) :
    Indexed E i j F M D J (rowAt R a) (slice C a) :=
  ⟨k,fun r b₀ => p.entry r (a₀.pull r) b₀⟩

variable (s : Laws E i j F t M D)
    (l : Indexed E i j F M D I A G) (r : Indexed E i j F M D J B H)
include s l r
theorem pairs : Indexed E i j F M D I (matchAt i F t J A B R) (requireMatch j M J G H C) := by
  refine ⟨l.size,?_⟩
  intro Y L m a u a₀
  rw [matchHere,requiredHere]
  let c := (p.pull u).fromRow (r.size.wk u) a₀
  exact (l.item u a₀).implies (s.pull u) ((r.pull u).some (s.pull u) c)

theorem covers : Represents E i j F M D (matching i F t I J A B R) (coversEach j M I J G H C) :=
  ((p.pairs s l r).range s).all s

theorem compared : Represents E i j F M D (agreeing i F t I J A B R) (compareAt j M I J G H C) :=
  (p.covers s l r).and s (p.switch.covers s r l)

end Entries
end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 两种读法是否同值可在位置本层检验。提升位置层时不另加真值宇宙。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}

open Survey.Dates

theorem sayAgreement (s : Site E j M) (u : Fixed E M j P) (v : Fixed E M j Q) :
    Say E j (fun L m => Equivalent L (M.to m) (P ∘ m) (Q ∘ m)) := by
  refine ((sayBinds s u.typed v.typed).pair (sayBinds s v.typed u.typed)).congr ?_
  intro Y L m _
  constructor
  · intro h Z K n w r w₀
    exact ⟨h.1 r w₀,h.2 r w₀⟩
  · intro h
    exact ⟨fun r w₀ => (h r w₀).mp,fun r w₀ => (h r w₀).mpr⟩

def logicalEq (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  similar i j (Name i F) M D x y

theorem logicalMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    logicalEq i j F M D x y ∘ m =
    logicalEq i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold logicalEq similar
  rw [← nameMove,← computeAlong i j (Name i F) M D m]
  rfl

structure Accurate (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x y : Obj X) : Prop where
  accepts : Represents E i j F M D (equalNames i F t x y) (logicalEq i j F M D x y)

def comparisonAt (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x y : Obj X) : Question X :=
  fun L m => Accurate L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) (y ∘ m)

theorem sayAccuracy (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F))) :
    Say E j (comparisonAt i j F M D t x y) := by
  obtain ⟨_,_,b,h⟩ := s.origin
  let k := equalNamesAt b h x₀ y₀
  let p := s.target.light (.refl _) k
  let q := s.target.similarAt x₀ y₀
  refine (sayAgreement s.target.site p q).congr ?_
  intro Y L m r
  change Equivalent L (M.to m) (Place.right (D ∘ m) (equalNames i F t x y ∘ m))
    (logicalEq i j F M D x y ∘ m) ↔ _
  rw [equalMove,logicalMove]
  let z := equalNamesAt (b.pull r) (h.pull r) (x₀.pull r) (y₀.pull r)
  let c := (s.target.pull r).similarAt (x₀.pull r) (y₀.pull r)
  exact ⟨fun e => ⟨⟨z,c,e⟩⟩,fun e => e.accepts.reads⟩

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 相等码的正确性对右边所有名字一致成立。归纳命题只需容纳名字与位置的较高一层。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
structure Total (E : Base X) (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t x : Obj X) : Prop where
  test : ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
    Arrow L E m → TermAt L y (Name i (Name i (F ∘ m))) →
    Accurate L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) y

def allRights (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (t : Obj X) : Property X :=
  fun L m x => Total L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) x

theorem eachTest (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (t x : Obj X)
    (L : Base Y) (m : Y → X) :
    Question.each (Name i (Name i F))
      (comparisonAt i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd) L m ↔
        allRights i j F M D t L m (x ∘ m) := by
  constructor
  · intro a
    refine ⟨?_⟩
    intro Z K n y u y₀
    have h : TermAt K y (Name i (Name i F) ∘ m ∘ n) := by
      rw [nameMove,nameMove]
      exact y₀
    exact a u h
  · intro a Z K n y u y₀
    rw [nameMove,nameMove] at y₀
    exact a.test u y₀

theorem givenSecond (k : Form E (Name i (Name i F)) (i+1))
    (a : Say k.bind j
      (comparisonAt i j (next F) (M.to Prod.fst) (D ∘ Prod.fst) (next t) (next x) Prod.snd)) :
    Say E (max (i+1) j) (fun L m => allRights i j F M D t L m (x ∘ m)) := by
  refine (Say.all k a).congr ?_
  intro Y L m e
  exact eachTest i j F M D t x L m

theorem sayAllRights (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) :
    Say E (max (i+1) j) (fun L m => allRights i j F M D t L m (x ∘ m)) := by
  let A := s.target.namesTy
  let r := A.drop
  exact givenSecond A (sayAccuracy (s.pull r) (x₀.pull r) A.var)

theorem sayInduction (s : Laws E i j F t M D) :
    Say (names s.target.syntaxTy).bind (max (i+1) j) (asks (allRights i j F M D t)) := by
  let A := names s.target.syntaxTy
  refine (sayAllRights (s.pull A.drop) A.var).congr ?_
  intro Y L m r
  exact Iff.rfl

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 比较每对子树时，递归程序仍使用原层的计算方程，目标只读出高层同值。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
def entries (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) :=
  VTree.cells i j (Name i F) M D x y

def entry (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X) :=
  Place.right (slice (entries i j F M D x y) a) b

theorem entriesMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y : Obj X) (m : Y → X) :
    entries i j F M D x y ∘ m =
      entries i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) := by
  unfold entries VTree.cells recursive
  rw [← nameMove,← computeAlong i j (Name i F) M D m]
  rfl

theorem entryMove (i j : Nat) (F : Obj X) (M : Room X) (D : Grid X) (x y a b : Obj X)
    (m : Y → X) :
    entry i j F M D x y a b ∘ m =
      entry i j (F ∘ m) (M.to m) (D ∘ m) (x ∘ m) (y ∘ m) (a ∘ m) (b ∘ m) := by
  unfold entry
  rw [← entriesMove]
  rfl

variable (s : Laws E i j F t M D) (x₀ : TermAt E x (Name i (Name i F)))
    (y₀ : TermAt E y (Name i (Name i F))) (a₀ : TermAt E a (Ix i (Name i F) x))
    (b₀ : TermAt E b (Ix i (Name i F) y))
include s x₀ y₀ a₀ b₀
theorem sameEntry :
    Equivalent E M (entry i j F M D x y a b)
      (logicalEq i j F M D (below i (Name i F) x a) (below i (Name i F) y b)) := by
  intro Y L m v r v₀
  rw [entryMove,logicalMove]
  exact (s.target.pull r).matchChildren (x₀.pull r) (y₀.pull r) (a₀.pull r) (b₀.pull r) v₀

theorem composed
    (z : Accurate E i j F M D t (below i (Name i F) x a) (below i (Name i F) y b)) :
    Represents E i j F M D (act (act (childFunctions i F t x) a)
      (below i (Name i F) y b)) (entry i j F M D x y a b) := by
  obtain ⟨_,_,src,h⟩ := s.origin
  let d := s.target
  let u := d.sub y₀ b₀
  let k := use (size src.namesTy x₀) (answerTypeAt src) (childFunctionsAt src h x₀) a₀
  let e := arrowEq d.namesTy src.namesTy (childBeta src h x₀ a₀) u u.same
  let q := z.accepts.recode s (use d.namesTy src.namesTy k u) e
  refine ⟨q.code,(d.table x₀ y₀).entry (Arrow.refl E) a₀ b₀,?_⟩
  intro Y L m v r v₀
  exact (q.reads r v₀).trans (sameEntry s x₀ y₀ a₀ b₀ r v₀).symm

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 沿原名字的重构路径搬运高层读数。替换只依赖该路径与门的判断相等。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
include s x₀ y₀

theorem followPath (z₀ : TermAt E z (Name i (Name i F))) (w₀ : Here E M w)
    (e : Able E (Grove.equate (i+1) (Name i (Name i F)) x z)) :
    Has E (Place.right D (equalNames i F t x y)) w ↔
    Has E (Place.right D (equalNames i F t z y)) w := by
  obtain ⟨_,_,src,h⟩ := s.origin
  let u := s.target
  let A := u.namesTy
  let r := A.drop
  let k := use (A.wk r) (answerTypeAt src |>.wk r) ((compareNamesAt src h).pull r) A.var
  let f := use (A.wk r) (src.namesTy.wk r) k (y₀.pull r)
  exact Grove.bothPaths A ((u.light r f).typed.use (w₀.pull r)) x₀ z₀ e

theorem readEquation (w₀ : Here E M w) :
    Has E (Place.right D (equalNames i F t x y)) w ↔
    Has E (Place.right D (equation i F t x y)) w := by
  obtain ⟨_,_,src,h⟩ := s.origin
  let p := spine src.namesTy
  let v := p.reconstruction x₀
  let e := s.target.guardEq (equalNamesAt src h v y₀) (equationAt src h x₀ y₀)
    (byConstructor src h x₀ y₀) w₀
  exact (followPath s v y₀ x₀ w₀ (p.restore x₀)).symm.trans
    ⟨fun a => a.byEq e,fun a => a.byEq e.rev⟩

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 子项比较可逐个搬运到目标层，合并后正好解释左右两向覆盖。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
structure BelowTotal (E : Base X) (i j : Nat) (F : Obj X) (M : Room X)
    (D : Grid X) (t x : Obj X) : Prop where
  belowAt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Obj Y},
    Arrow L E m → TermAt L a (Ix i (Name i F) x ∘ m) →
    Total L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (below i (Name i (F ∘ m)) (x ∘ m) a)

theorem ixPull (i : Nat) (F x : Obj X) (m : Y → X) :
    Ix i (Name i F) x ∘ m = Ix i (Name i (F ∘ m)) (x ∘ m) := rfl

theorem BelowTotal.pull (p : BelowTotal E i j F M D t x) (r : Arrow L E m) :
    BelowTotal L i j (F ∘ m) (M.to m) (D ∘ m) (t ∘ m) (x ∘ m) :=
  by
    refine ⟨?_⟩
    intro Z K n a u a₀
    rw [← ixPull] at a₀
    exact p.belowAt (r.comp u) a₀

theorem crossMove (i : Nat) (F g y : Obj X) (m : Y → X) :
    cross i F g y ∘ m = cross i (F ∘ m) (g ∘ m) (y ∘ m) := rfl

variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F))) (y₀ : TermAt E y (Name i (Name i F)))
    (d : BelowTotal E i j F M D t x)
include s x₀ y₀ d

theorem trueEntries :
    Entries E i j F M D (Ix i (Name i F) x) (Ix i (Name i F) y)
      (cross i F (childFunctions i F t x) y) (entries i j F M D x y) := by
  refine ⟨?_⟩
  intro Y L m a b r a₀ b₀
  rw [crossMove,childFunctionsMove,entriesMove]
  let u := s.pull r
  let z := (d.belowAt r a₀).test (Arrow.refl _) ((u.target).sub (y₀.pull r) b₀)
  exact composed u (x₀.pull r) (y₀.pull r) a₀ b₀ z

theorem equationReads :
    Represents E i j F M D (equation i F t x y)
      (window i j (Name i F) M D x y) :=
  (trueEntries s x₀ y₀ d).compared s
    (gatesRead s (size s.target.syntaxTy x₀) (gates s.target.syntaxTy x₀))
    (gatesRead s (size s.target.syntaxTy y₀) (gates s.target.syntaxTy y₀))

theorem trueAtPoint (w₀ : Here E M w) :
    Has E (Place.right D (equalNames i F t x y)) w ↔
    Has E (logicalEq i j F M D x y) w :=
  (readEquation s x₀ y₀ w₀).trans (((equationReads s x₀ y₀ d).atPoint w₀).trans
    ((s.target).unfoldPair x₀ y₀ w₀).symm)

end Model
end Mahlo.VTree.Guard

end IIR

end

section
/-! 对所有合法名字，固定的原相等程序在任一满足三条律的目标位置层都给出集合相等。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
namespace Model
variable {j : Nat} {G H : Grid X}
variable (s : Laws E i j F t M D)
    (x₀ : TermAt E x (Name i (Name i F)))
include s x₀

theorem accurateAt (d : BelowTotal E i j F M D t x) (y₀ : TermAt E y (Name i (Name i F))) :
    Accurate E i j F M D t x y := by
  obtain ⟨_,_,src,h⟩ := s.origin
  refine ⟨⟨equalNamesAt src h x₀ y₀,s.target.similarAt x₀ y₀,?_⟩⟩
  intro Y L m w r w₀
  change Has L (Place.right (D ∘ m) (equalNames i F t x y ∘ m)) w ↔ _
  rw [equalMove,logicalMove]
  exact trueAtPoint (s.pull r) (x₀.pull r) (y₀.pull r) (d.pull r) w₀

theorem stepAll (d : BelowTotal E i j F M D t x) : Total E i j F M D t x := by
  refine ⟨?_⟩
  intro Y L m y r y₀
  exact accurateAt (s.pull r) (x₀.pull r) (d.pull r) y₀

theorem allEqual : Total E i j F M D t x := by
  refine infer (T := allRights i j F M D t) s.target.syntaxTy (sayInduction s) x₀ ?_
  intro Y L m y r y₀ ih
  refine stepAll (s.pull r) y₀ ⟨?_⟩
  intro Z K n a u a₀
  exact ih u a₀

theorem equality (y₀ : TermAt E y (Name i (Name i F))) :
    Represents E i j F M D (equalNames i F t x y) (logicalEq i j F M D x y) :=
  ((allEqual s x₀).test (Arrow.refl _) y₀).accepts

end Model
end Mahlo.VTree.Guard

end IIR

end

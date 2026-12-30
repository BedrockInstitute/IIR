import IIR.Universes.Part03

set_option autoImplicit false

section
/-! 从显式代入导出一次同时换掉多个依赖参数的判断等式。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

variable {m n : Y → X} {p q : Obj Y}

structure Change (L : Base Y) (E : Base X) (m n : Y → X) : Prop where
  fst : Arrow L E m
  snd : Arrow L E n
  same : ∀ {Γ r}, L.pt Γ r → E.link Γ (m r) Γ (n r) .id

theorem reflChange (r : Arrow L E m) : Change L E m m :=
  ⟨r,r,fun h => E.refl (r.pt h)⟩

namespace Change
variable (h : Change L E m n)
include h

theorem atType (v₀ : Form E A i) :
    Same L (A ∘ m) (A ∘ n) i := by
  intro Γ y z₀
  exact (v₀.sub (h.same z₀)).sym.trans (Deriv.substId (v₀.has (h.snd.pt z₀)))

theorem onValue (a₀ : Form E A i) (v₀ : TermAt E t A) :
    EqAt L (t ∘ m) (t ∘ n) (A ∘ m) := by
  intro Γ y z₀
  exact (v₀.sub (h.same z₀)).sym.trans
    ((Deriv.substId (v₀.has (h.snd.pt z₀))).conv ((h.atType a₀).rev z₀))

theorem more (a₀ : Form E A i) (v₀ : TermAt L p (A ∘ m))
    (v₁ : TermAt L q (A ∘ n)) (z₀ : EqAt L p q (A ∘ m)) :
    Change L a₀.bind (fun y => (m y,p y)) (fun y => (n y,q y)) := by
  let e₀ := along h.fst a₀ v₀
  let e₁ := along h.snd a₀ v₁
  refine ⟨e₀,e₁,?_⟩
  intro Γ y r
  exact ⟨e₀.pt r,e₁.pt r,h.same r,
    ((Deriv.substId (v₁.has r)).conv ((h.atType a₀).rev r)).trans ((z₀ r).sym)⟩

end Change
end Grove

end IIR.Mahlo

end

section
/-! 经判断等式看成依赖和的载荷。第二项的实际类型是将第一项填入原开放体。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def link (i : Nat) (A : Obj X) (d : Family X) (a b : Obj X) : Obj X :=
  fun x => (sum i i A (abs d) x).pair (a x) (b x)
def fst (i : Nat) (A : Obj X) (d : Family X) (a : Obj X) : Obj X :=
  fun x => (sum i i A (abs d) x).fst (a x)
def snd (i : Nat) (A : Obj X) (d : Family X) (a : Obj X) : Obj X :=
  fun x => (sum i i A (abs d) x).snd (a x)

structure Pairing (E : Base X) (i : Nat) (T A : Obj X) (d : Family X) : Prop where
  total : Form E T i
  first : Form E A i
  tail : Form first.bind d i
  convert : Same E T (sumOf i A (abs d)) i

namespace Pairing
variable (s : Pairing E i T A d)
include s
theorem pull {m : Y → X} (r : Arrow L E m) :
    Pairing L i (T ∘ m) (A ∘ m) (relabel d m) := by
  let h := s.first.wk r
  exact ⟨s.total.wk r,h,s.tail.wk (along (r.comp h.drop) s.first h.var),s.convert.pull r⟩

theorem join (n : TermAt E a A) (v₀ : TermAt E b (fill d a)) :
    TermAt E (link i A d a b) T :=
  (pack s.first (chooseType s.first s.tail) n (v₀.conv (letType s.first s.tail n).rev)).conv
    s.convert.rev
theorem left (w : TermAt E t T) : TermAt E (fst i A d t) A :=
  proj₁ s.first (chooseType s.first s.tail) (w.conv s.convert)
theorem right (w : TermAt E t T) : TermAt E (snd i A d t) (fill d (fst i A d t)) :=
  (proj₂ s.first (chooseType s.first s.tail) (w.conv s.convert)).conv
    (letType s.first s.tail (s.left w))
theorem restore (w : TermAt E t T) :
    EqAt E (link i A d (fst i A d t) (snd i A d t)) t T :=
  ((((etaLaw E i i).arg s.first).arg (chooseType s.first s.tail)).arg
    (w.conv s.convert)).eq.conv s.convert.rev
theorem beta₁ (n : TermAt E a A) (v₀ : TermAt E b (fill d a)) :
    EqAt E (fst i A d (link i A d a b)) a A :=
  firstBeta s.first (chooseType s.first s.tail) n (v₀.conv (letType s.first s.tail n).rev)
theorem beta₂ (n : TermAt E a A) (v₀ : TermAt E b (fill d a)) :
    EqAt E (snd i A d (link i A d a b)) b (fill d a) :=
  let c := letType s.first s.tail n
  (secondBeta s.first (chooseType s.first s.tail) n (v₀.conv c.rev)).conv c
theorem vary {b₀ : Obj X} (n : TermAt E a A)
    (v₀ : TermAt E b (fill d a)) (v₁ : TermAt E b₀ (fill d a))
    (e₀ : EqAt E b b₀ (fill d a)) :
    EqAt E (link i A d a b) (link i A d a b₀) T := by
  let h := s.tail.wk (n.insert s.first)
  let w := (s.pull h.drop).join (n.pull h.drop) h.var
  exact sameBody h (s.total.wk h.drop) w v₀ v₁ e₀
end Pairing
end Grove

end IIR.Mahlo

end

section
/-! W 族中普通字段和递归字段对应的两层记录。终点 λ 可以含有尚未规约的子族输出。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

abbrev Dec (E : Base X) (i : Nat) (W D : Obj X) :=
  Decoder E (stub i).r (hold (unit 0)) (hold (unit 0)) W D
abbrev Signs (i : Nat) : Obj X := hold (stub i).sig
abbrev Shape (E : Base X) (i : Nat) (S : Obj X) := PlainSig E i S
def payload (i : Nat) (W D S : Obj X) : Obj X :=
  fun q => (stub i).shapeType (W q) (D q) (S q) (star 0)
def band (i : Nat) (A : Obj X) : Obj X := fun q => fork i (A q)
def body (i : Nat) (B : Obj X) := abs (band i (act (next B) Prod.snd))
def stage (i : Nat) (W D B : Obj X) :=
  payload i (next W) (next D) (act (next (body i B)) Prod.snd)
def rest (i : Nat) (W D : Obj X) :=
  payload i (next W) (next D) (act (hold (lam fun _ => tips i)) (answers (next D) Prod.snd))
def nil (i : Nat) : Obj X := hold (star i)
def strip (i : Nat) (W D A b : Obj X) :=
  link i (line A W) (rest i W D) b (nil i)

theorem signs (E : Base X) (i : Nat) : Form E (Signs i) (i+1) :=
  (plain E i).sig
theorem unpack (p : Dec E i W D) (s : Shape E i S) : Form E (payload i W D S) i :=
  p.payload s (Script.sole _ _)
theorem retag (p : Dec E i W D) (s : Shape E i S) (r : Shape E i R)
    (e₀ : EqAt E S R (Signs i)) :
    Same E (payload i W D S) (payload i W D R) i := by
  let z₀ := signs E i
  exact sameFill z₀ (unpack (p.pull z₀.drop) z₀.var) s r e₀
theorem bodyType (h : Form E A i) (m : TermAt E B (family i A)) :
    TermAt E (body i B) (line A (Signs i)) :=
  funLam h (signs E i) (forkType (mapType (h.wk h.drop) (m.pull h.drop) h.var))
theorem openBody (h : Form E A i) (m : TermAt E B (family i A)) (n : TermAt E a A) :
    EqAt E (act (body i B) a) (band i (act B a)) (Signs i) :=
  beta h ((signs E i).wk h.drop) (forkType (mapType (h.wk h.drop) (m.pull h.drop) h.var)) n

section
variable (p : Dec E i W D) (h : Form E A i)
include p h

theorem argPair (m : TermAt E B (family i A)) :
    Pairing E i (payload i W D (roots i A B)) A (stage i W D B) := by
  let k := bodyType h m
  let v₀ := use (h.wk h.drop) ((signs E i).wk h.drop) (k.pull h.drop) h.var
  exact ⟨unpack p (rootType h m),h,unpack (p.pull h.drop) v₀,p.argEq h k (Script.sole _ _)⟩

theorem slotEq (m : TermAt E B (family i A)) (n : TermAt E a A) :
    Same E (fill (stage i W D B) a) (payload i W D (band i (act B a))) i :=
  retag p (use h (signs E i) (bodyType h m) n) (forkType (mapType h m n)) (openBody h m n)

theorem fields : Form E (line A W) i := p.fields h (trivialMap h)

end

def ending (i : Nat) : Obj X := hold (lam fun _ => tips i)

section
variable (p : Dec E i W D) (h : Form E A i)
include p h
theorem finish : TermAt E (ending i) (line (line A (hold (unit 0))) (Signs i)) :=
  funLam (p.results h (trivialMap h)) (signs E i) (tipType _ i)
theorem following (v₀ : TermAt E b (line A W)) :
    Shape E i (act (ending i) (answers D b)) :=
  use (p.results h (trivialMap h)) (signs E i)
    (finish p h) (p.values h (trivialMap h) v₀)

theorem fieldPair :
    Pairing E i (payload i W D (band i A)) (line A W) (rest i W D) := by
  let w := fields p h
  let y₀ := following (p.pull w.drop) (h.wk w.drop) w.var
  exact ⟨unpack p (forkType h),w,unpack (p.pull w.drop) y₀,
    p.recEq h (trivialMap h) (finish p h) (Script.sole _ _)⟩

theorem tip (v₀ : TermAt E b (line A W)) :
    Same E (fill (rest i W D) b) (hold (unit i)) i := by
  let r := p.results h (trivialMap h)
  let w := p.values h (trivialMap h) v₀
  let e₀ := beta r ((signs E i).wk r.drop) (tipType _ i) w
  let j₀ := Script.sole E 0
  exact (retag p (following p h v₀) (tipType E i) e₀).thenEq (p.endEq j₀ j₀ j₀)

theorem nilAt (v₀ : TermAt E b (line A W)) :
    TermAt E (nil i) (fill (rest i W D) b) :=
  (Script.sole E i).conv (tip p h v₀).rev
theorem stripType (v₀ : TermAt E b (line A W)) :
    TermAt E (strip i W D A b) (payload i W D (band i A)) :=
  (fieldPair p h).join v₀ (nilAt p h v₀)

def kids (i : Nat) (W D A t : Obj X) :=
  fst i (line A W) (rest i W D) t

theorem rebuild (r : TermAt E t (payload i W D (band i A))) :
    EqAt E (strip i W D A (kids i W D A t)) t (payload i W D (band i A)) := by
  let z₀ := fieldPair p h
  let v₀ := z₀.left r
  let a₀ := z₀.right r
  let m := tip p h v₀
  let e₀ := ((unique _ i).arg (a₀.conv m)).eq
  exact (z₀.vary v₀ (nilAt p h v₀) a₀ (e₀.rev.conv m.rev)).thenEq (z₀.restore r)
end
end Grove

end IIR.Mahlo

end

section
/-! W 的原构造子和两项投影。任一原载荷判断等于一次按两投影重建的载荷。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def decoding (i : Nat) (A B : Obj X) : Obj X :=
  fun q => (stub i).out (roots i A B q)
def cargo (i : Nat) (A B : Obj X) :=
  payload i (treeOf i A B) (decoding i A B) (roots i A B)
def roll (i : Nat) (A B x : Obj X) : Obj X :=
  fun q => (stub i).intro (roots i A B q) (star 0) (x q)
def address (i : Nat) (A B : Obj X) :=
  stage i (treeOf i A B) (decoding i A B) B
def branch (i : Nat) (A B a : Obj X) := line (act B a) (treeOf i A B)
def cover (i : Nat) (A B a b : Obj X) :=
  strip i (treeOf i A B) (decoding i A B) (act B a) b
def make (i : Nat) (A B a b : Obj X) :=
  link i A (address i A B) a (cover i A B a b)
def sup (i : Nat) (A B a b : Obj X) := roll i A B (make i A B a b)
def top (i : Nat) (A B x : Obj X) := fst i A (address i A B) x
def dataAt (i : Nat) (A B x : Obj X) := snd i A (address i A B) x
def down (i : Nat) (A B x : Obj X) :=
  kids i (treeOf i A B) (decoding i A B) (act B (top i A B x)) (dataAt i A B x)
def angles (i : Nat) (A B : Obj X) :=
  branch i (next A) (next B) Prod.snd

structure FamilyOf (E : Base X) (i : Nat) (A B : Obj X) : Prop where
  base : Form E A i
  fibers : TermAt E B (family i A)

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem pull {m : Y → X} (r : Arrow L E m) :
    FamilyOf L i (A ∘ m) (B ∘ m) := ⟨p.base.wk r,p.fibers.pull r⟩
theorem fixed : Shape E i (roots i A B) := rootType p.base p.fibers
theorem decoder : Dec E i (treeOf i A B) (decoding i A B) :=
  (plain E i).decoder p.fixed
theorem tree : Form E (treeOf i A B) i := treeWell p.base p.fibers
theorem incoming : Form E (cargo i A B) i := unpack p.decoder p.fixed
theorem raw (t₀ : TermAt E t (cargo i A B)) : TermAt E (roll i A B t) (treeOf i A B) :=
  (plain E i).intro p.fixed (Script.sole E 0) t₀
theorem field (n : TermAt E a A) : Form E (act B a) i := mapType p.base p.fibers n
theorem domain (n : TermAt E a A) : Form E (branch i A B a) i :=
  fields p.decoder (p.field n)
theorem second : Form p.base.bind (angles i A B) i :=
  (p.pull p.base.drop).domain p.base.var
theorem pair : Pairing E i (cargo i A B) A (address i A B) :=
  argPair p.decoder p.base p.fibers
theorem packAt (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (cover i A B a b) (fill (address i A B) a) :=
  (stripType p.decoder (p.field n) v₀).conv (slotEq p.decoder p.base p.fibers n).rev
theorem packed (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (make i A B a b) (cargo i A B) :=
  p.pair.join n (p.packAt n v₀)
theorem cons (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    TermAt E (sup i A B a b) (treeOf i A B) := p.raw (p.packed n v₀)

theorem root (s : TermAt E x (cargo i A B)) : TermAt E (top i A B x) A :=
  p.pair.left s
theorem remain (s : TermAt E x (cargo i A B)) :
    TermAt E (dataAt i A B x)
      (payload i (treeOf i A B) (decoding i A B) (band i (act B (top i A B x)))) :=
  (p.pair.right s).conv (slotEq p.decoder p.base p.fibers (p.root s))
theorem below (s : TermAt E x (cargo i A B)) :
    TermAt E (down i A B x) (branch i A B (top i A B x)) :=
  (fieldPair p.decoder (p.field (p.root s))).left (p.remain s)
theorem back (s : TermAt E x (cargo i A B)) :
    EqAt E (make i A B (top i A B x) (down i A B x)) x (cargo i A B) := by
  let n := p.root s
  let c := p.pair
  let k₀ := slotEq p.decoder p.base p.fibers n
  let e₀ := (rebuild p.decoder (p.field n) (p.remain s)).conv k₀.rev
  exact (c.vary n (p.packAt n (p.below s)) (c.right s) e₀).thenEq (c.restore s)
end FamilyOf
end Grove

end IIR.Mahlo

end

section
/-! η 后再按两坐标引入，得到对原载荷方法的依赖抽取及其同时开放 β。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def twice (m : Y → X) (a b : Obj Y) : Y → (X × Term) × Term :=
  fun y => ((m y,a y),b y)
def projectAt (m : Y → X) (x : Obj Y) : Y → X × Term :=
  fun y => (m y,x y)
def arranged (i : Nat) (A B : Obj X) : (X × Term) × Term → X × Term :=
  projectAt (Prod.fst ∘ Prod.fst) (make i (again A) (again B) (next Prod.snd) Prod.snd)
def split (i : Nat) (A B x : Obj X) :=
  twice id (top i A B x) (down i A B x)
def reduced (i : Nat) (A B : Obj X) (c : PairSig X) : Family X :=
  c ∘ twice Prod.fst (top i (next A) (next B) Prod.snd) (down i (next A) (next B) Prod.snd)

theorem openBranches (p : Dec E i W D) (h : Form E A i)
    (s : TermAt E B (family i A)) :
    TermAt (argPair p h s).tail.bind
      (kids i (again W) (again D) (act (again B) (next Prod.snd)) Prod.snd)
      (line (act (again B) (next Prod.snd)) (again W)) := by
  let c := (argPair p h s).tail
  let r := c.drop
  let q := p.pull (h.drop.comp r)
  let n := h.var.pull r
  let k₀ := h.wk (h.drop.comp r)
  let m := s.pull (h.drop.comp r)
  let e₀ := slotEq q k₀ m n
  let v₀ := c.var.conv e₀
  exact (fieldPair q (mapType k₀ m n)).left v₀

namespace FamilyOf
variable (p : FamilyOf E i A B)
include p

theorem readBranches : TermAt p.pair.tail.bind
    (kids i (again (treeOf i A B)) (again (decoding i A B))
      (act (again B) (next Prod.snd)) Prod.snd)
    (angles i A B ∘ Prod.fst) :=
  openBranches p.decoder p.base p.fibers

theorem unchanged (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    Change E p.second.bind (twice id a b) (split i A B (make i A B a b)) := by
  let y₀ := p.packAt n v₀
  let m := p.pair
  let z₀ := p.packed n v₀
  let j₀ := (reflChange (Arrow.refl E)).more m.first n (m.left z₀) (m.beta₁ n y₀).rev
  let k₀ := j₀.more m.tail y₀ (m.right z₀) (m.beta₂ n y₀).rev
  let s := p.field n
  let r := (fieldPair p.decoder s).beta₁ v₀ (nilAt p.decoder s v₀)
  let l := k₀.onValue (p.second.wk m.tail.drop) p.readBranches
  exact j₀.more p.second v₀ (p.below z₀) (r.rev.thenEq l)

theorem pairArrow : Arrow p.second.bind p.incoming.bind (arranged i A B) :=
  let r := p.second.drop
  let j₀ := p.base.drop.comp r
  along j₀ p.incoming ((p.pull j₀).packed (p.base.var.pull r) p.second.var)

theorem extract (h : Form p.incoming.bind e j)
    (u₀ : TermAt p.second.bind c (e ∘ arranged i A B)) :
    TermAt p.incoming.bind (reduced i A B c) e := by
  let w := p.incoming
  let q := p.pull w.drop
  let a₀ := q.root w.var
  let b₀ := q.below w.var
  let l := along (along w.drop p.base a₀) p.second b₀
  let k₀ := (reflChange w.drop).more w (q.packed a₀ b₀) w.var (q.back w.var)
  exact (u₀.pull l).conv (k₀.atType h)

theorem reducing (h : Form p.incoming.bind e j)
    (u₀ : TermAt p.second.bind c (e ∘ arranged i A B))
    (n : TermAt E a A) (v₀ : TermAt E b (branch i A B a)) :
    EqAt E (act (abs (reduced i A B c)) (make i A B a b)) (c ∘ twice id a b)
      (fill e (make i A B a b)) := by
  let x₀ := beta p.incoming h (p.extract h u₀) (p.packed n v₀)
  let k₀ := (p.unchanged n v₀).onValue (h.wk p.pairArrow) u₀
  exact x₀.thenEq k₀.rev
end FamilyOf
end Grove

end IIR.Mahlo

end

section
/-! 动机作用下的 IH 及 mapIH 可沿同一次依赖坐标变换搬运。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

abbrev Principal (E : Base X) (i l : Nat) (W D P : Obj X) :=
  Motive E (stub i).r (hold (unit 0)) (hold (unit 0)) W D P l
abbrev sectionOf (W P : Obj X) := sectionFn W P
def requirement (i l : Nat) (W D P S x : Obj X) :=
  IHAt (stub i).r l (hold (unit 0)) (hold (unit 0)) W D P S (hold (star 0)) x
def call (i l : Nat) (W D P g S x : Obj X) :=
  serve (stub i).r (mappedIH (stub i).r l (hold (unit 0)) (hold (unit 0)) W D P g S)
    (hold (star 0)) x

theorem needed (p : Principal E i l W D P) (s : Shape E i S)
    (n : TermAt E x (payload i W D S)) :
    Form E (requirement i l W D P S x) (max i l) :=
  p.ihForm s (Script.sole _ _) n

theorem used (p : Principal E i l W D P)
    (v₀ : TermAt E g (sectionOf W P)) (s : Shape E i S)
    (n : TermAt E x (payload i W D S)) :
    TermAt E (call i l W D P g S x) (requirement i l W D P S x) :=
  p.map v₀ s (Script.sole _ _) n

section
variable (p : Principal E i l W D P) (h : Shape E i S) (k₀ : Shape E i R)
    (n : TermAt E x (payload i W D S)) (m : TermAt E y (payload i W D R))
    (z₀ : EqAt E S R (Signs i)) (t₀ : EqAt E x y (payload i W D S))
include p h k₀ n m z₀ t₀

theorem changeRequirement : Same E (requirement i l W D P S x)
    (requirement i l W D P R y) (max i l) := by
  let a₀ := signs E i
  let c := unpack (p.toDecoder.pull a₀.drop) a₀.var
  let r := a₀.drop.comp c.drop
  let b₀ := needed (p.pull r) (a₀.var.pull c.drop) c.var
  let j₀ := (reflChange (Arrow.refl E)).more a₀ h k₀ z₀
  exact (j₀.more c n m t₀).atType b₀

theorem changeCall (w : TermAt E g (sectionOf W P)) :
    EqAt E (call i l W D P g S x) (call i l W D P g R y) (requirement i l W D P S x) := by
  let a₀ := signs E i
  let c := unpack (p.toDecoder.pull a₀.drop) a₀.var
  let r := a₀.drop.comp c.drop
  let b₀ := needed (p.pull r) (a₀.var.pull c.drop) c.var
  let v₀ := used (p.pull r) (w.pull r) (a₀.var.pull c.drop) c.var
  let j₀ := (reflChange (Arrow.refl E)).more a₀ h k₀ z₀
  exact (j₀.more c n m t₀).onValue b₀ v₀

end
end Grove

end IIR.Mahlo

end

section
/-! 在实参 a 和真实子族 b 处，IH 与 mapIH 的开头普通字段可一并略去。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

variable (p : Principal E i l W D P) (h : Form E A i)
include p h

def out (i : Nat) (W D A B a b : Obj X) :=
  link i A (stage i W D B) a (strip i W D (act B a) b)

section
variable (m : TermAt E B (family i A)) (n : TermAt E a A)
    (v₀ : TermAt E b (line (act B a) W))
include m n v₀
local notation "Band" => band i (act B a)
local notation "Record" => out i W D A B a b
local notation "Strip" => strip i W D (act B a) b
local notation "Req" => requirement i l W D P
local notation "Code" => roots i A B

theorem secondAt :
    TermAt E Strip (fill (stage i W D B) a) :=
  (stripType p.toDecoder (mapType h m n) v₀).conv (slotEq p.toDecoder h m n).rev

theorem firstTrace : Same E (Req Code Record) (Req Band Strip) (max i l) := by
  let j₀ := Script.sole E 0
  let q := p.toDecoder
  let c := argPair q h m
  let x₀ := secondAt p h m n v₀
  let k := c.join n x₀
  let h₀ := bodyType h m
  let l₀ := use h (signs E i) h₀ n
  let r₀ := use h (signs E i) h₀ (c.left k)
  let z₀ := arrowEq h (signs E i) h₀.same n (c.beta₁ n x₀).rev
  let f₀ := changeRequirement p l₀ r₀ x₀ (c.right k) z₀ (c.beta₂ n x₀).rev
  let w₀ := stripType q (mapType h m n) v₀
  let s₀ := changeRequirement p l₀ (forkType (mapType h m n)) x₀ w₀ (openBody h m n) x₀.same
  exact ((p.ihArg j₀ h h₀ k).thenEq f₀.rev).thenEq s₀

theorem moveFirst (w : TermAt E g (sectionOf W P)) :
    EqAt E (call i l W D P g Code Record) (call i l W D P g Band Strip) (Req Band Strip) := by
  let j₀ := Script.sole E 0
  let q := p.toDecoder
  let c := argPair q h m
  let x₀ := secondAt p h m n v₀
  let k := c.join n x₀
  let h₀ := bodyType h m
  let l₀ := use h (signs E i) h₀ n
  let r₀ := use h (signs E i) h₀ (c.left k)
  let z₀ := arrowEq h (signs E i) h₀.same n (c.beta₁ n x₀).rev
  let f₀ := changeCall p l₀ r₀ x₀ (c.right k) z₀ (c.beta₂ n x₀).rev w
  let w₀ := stripType q (mapType h m n) v₀
  let s₀ := changeCall p l₀ (forkType (mapType h m n)) x₀ w₀ (openBody h m n) x₀.same w
  let f₁ := changeRequirement p l₀ r₀ x₀ (c.right k) z₀ (c.beta₂ n x₀).rev
  let t₀ := (p.mapping w).atArg q j₀ h h₀ k
  let t₁ := (p.mapping w).after q j₀ h h₀ (c.left k) (c.right k)
  let t₂ := (t₀.conv (p.ihArg j₀ h h₀ k)).thenEq t₁
  exact (((t₂.conv f₁.rev).thenEq f₀.rev).thenEq s₀).conv (changeRequirement p l₀
    (forkType (mapType h m n)) x₀ w₀ (openBody h m n) x₀.same)

end
end Grove

end IIR.Mahlo

end

section
/-! 对实际递归字段读取 IH 的首分量。未调用的末端 IH 保留原始定义。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

def expected (A P b : Obj X) :=
  prod A (act (next P) (act (next b) Prod.snd))
def moves (g b : Obj X) := abs (act (next g) (act (next b) Prod.snd))
def extras (i l : Nat) (W D P A x : Obj X) :=
  furtherIH (stub i).r l (hold (unit 0)) (hold (unit 0)) W D P A
    (hold (lam fun _ => star 0)) (ending i) (hold (star 0)) x
def projectAtField (i l : Nat) (W D P A x t : Obj X) : Obj X :=
  fun q => (times (max i l) (max i l) (expected A P (kids i W D A x) q)
    (extras i l W D P A x q)).fst (t q)

theorem firstOfPair (h : Form E A i) (v₀ : Form E B i) (n : TermAt E a A)
    (t₀ : TermAt E b B) (m : TermAt E x (meet i A B))
    (e₀ : EqAt E x (fun q => (times i i (A q) (B q)).pair (a q) (b q)) (meet i A B)) :
    EqAt E (fun q => (times i i (A q) (B q)).fst (x q)) a A := by
  let z₀ := timesForm h v₀
  let w := project (h.wk z₀.drop) (v₀.wk z₀.drop) z₀.var
  let q := sameBody z₀ (h.wk z₀.drop) w m (pairOf h v₀ n t₀) e₀
  exact q.thenEq (firstBeta h (constant h v₀) n (t₀.conv (constBeta h n v₀).rev))

section
variable (p : Principal E i l W D P) (h : Form E A i) (m : TermAt E x (payload i W D (band i A)))
include p h m
local notation "Kids" => kids i W D A x
local notation "Rest" => extras i l W D P A x
local notation "Want" => expected A P Kids

theorem extrasType : Form E Rest (max i l) := by
  let q := p.toDecoder
  let k := q.recParts h (Script.sole _ _) (trivialMap h) (finish q h) m
  exact p.ihForm (following q h k.1) (Script.sole _ _) k.2

theorem childClaims : Form E Want (max i l) :=
  p.eachBranch h (trivialMap h) ((fieldPair p.toDecoder h).left m)

theorem facts : Same E (requirement i l W D P (band i A) x)
    (meet (max i l) Want Rest) (max i l) :=
  p.ihRec (Script.sole E 0) h (trivialMap h) (finish p.toDecoder h) m

theorem fetch (n : TermAt E t (requirement i l W D P (band i A) x)) :
    TermAt E (projectAtField i l W D P A x t) Want :=
  project (childClaims p h m) (extrasType p h m) (n.conv (facts p h m))

theorem fetchBeta (w : TermAt E g (sectionOf W P)) :
    EqAt E (projectAtField i l W D P A x (call i l W D P g (band i A) x))
      (moves g Kids) Want := by
  let q := p.toDecoder
  let r := trivialMap h
  let v₀ := finish q h
  let j₀ := Script.sole E 0
  let y₀ := (p.mapping w).action q
  let f₀ := mapped q.toScheme (y₀.algebra q.toScheme) (q.results h r) v₀
  let z₀ := p.goals.recurse q h j₀ r v₀ f₀ m
  let e₀ := ((p.mapping w).atRec q j₀ h r v₀ m).conv (facts p h m)
  let n := p.applyBranches w h r ((fieldPair q h).left m)
  let c := (used p w (forkType h) m).conv (facts p h m)
  exact firstOfPair (childClaims p h m) (extrasType p h m) n z₀ c e₀
end

end Grove

end IIR.Mahlo

end

section
/-! 回到递归函数 b 本身。应用映射给出的各位置假设与在 b z 上调用原截面判断相等。 -/
namespace IIR.Mahlo
open Write Script

variable {X Y : Type} {E : Base X} {L : Base Y} {i j : Nat}
variable {W D S R A B x y u v a b f g z t k : Obj X}

variable {G H P Q R₀ V : Obj X} {d e : Family X}

variable {Z : Type} {K : Base Z} {T J N M F O : Obj X} {c c' : PairSig X} {l : Nat}

namespace Grove

variable (p : Principal E i l W D P) (h : Form E A i)
include p h

theorem expectedType (m : TermAt E b (line A W)) :
    Form E (expected A P b) (max i l) :=
  p.eachBranch h (trivialMap h) m
theorem readMoves (m : TermAt E b (line A W)) (w : TermAt E g (sectionOf W P)) :
    TermAt E (moves g b) (expected A P b) :=
  p.applyBranches w h (trivialMap h) m

section
variable (m : TermAt E b (line A W))
include m
local notation "Stripe" => strip i W D A b
local notation "Kids" => kids i W D A (strip i W D A b)
local notation "Want" => expected A P b
local notation "Field" => projectAtField i l W D P A (strip i W D A b)
local notation "Real" => call i l W D P g (band i A) (strip i W D A b)

theorem childEq : Same E (expected A P Kids) Want (max i l) := by
  let q := p.toDecoder
  let v₀ := fields q h
  let z₀ := fieldPair q h
  let j₀ := z₀.left (stripType q h m)
  let e₀ := z₀.beta₁ m (nilAt q h m)
  let b₀ := expectedType (p.pull v₀.drop) (h.wk v₀.drop) v₀.var
  exact sameFill v₀ b₀ j₀ m e₀

theorem advances (w : TermAt E g (sectionOf W P)) :
    EqAt E (moves g Kids) (moves g b) Want := by
  let q := p.toDecoder
  let v₀ := fields q h
  let z₀ := fieldPair q h
  let j₀ := z₀.left (stripType q h m)
  let e₀ := z₀.beta₁ m (nilAt q h m)
  let b₀ := expectedType (p.pull v₀.drop) (h.wk v₀.drop) v₀.var
  let d₀ := readMoves (p.pull v₀.drop) (h.wk v₀.drop) v₀.var (w.pull v₀.drop)
  exact (sameBody v₀ b₀ d₀ j₀ m e₀).conv (childEq p h m)

theorem prompt (v₀ : TermAt E t (requirement i l W D P (band i A) Stripe)) :
    TermAt E (Field t) Want :=
  (fetch p h (stripType p.toDecoder h m) v₀).conv (childEq p h m)

theorem response (w : TermAt E g (sectionOf W P))
    (v₀ : TermAt E t (requirement i l W D P (band i A) Stripe))
    (q₀ : EqAt E t Real (requirement i l W D P (band i A) Stripe)) :
    EqAt E (Field t) (moves g b) Want := by
  let s := stripType p.toDecoder h m
  let z₀ := needed p (forkType h) s
  let d₀ := expectedType p h m
  let r := z₀.drop
  let f₀ := prompt (p.pull r) (h.wk r) (m.pull r) z₀.var
  let c := sameBody z₀ (d₀.wk r) f₀ v₀ (used p w (forkType h) s) q₀
  let e₀ := (fetchBeta p h s w).conv (childEq p h m)
  exact (c.thenEq e₀).thenEq (advances p h m w)
end
end Grove

end IIR.Mahlo

end

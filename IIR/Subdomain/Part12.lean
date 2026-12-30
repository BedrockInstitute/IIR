import IIR.Subdomain.Part11

set_option autoImplicit false

section
/-! 只移动可表达的纤维断言。动机的第二个实参是路径，正文不读该实参。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

def alongId (D : Family X) := abs (abs (next D))

theorem alongIdTyped (h : Form E A i) (x₀ : TermAt E x A) (d : Form h.bind D₀ j) :
    TermAt E (alongId D₀) (atPath i j A x) :=
  let z := idForm (h.wk h.drop) (x₀.pull h.drop) h.var
  Script.lambda h (funSpace z (univ _ j)) (chooseType z (d.wk z.drop))

theorem atPathBeta (h : Form E A i) (x₀ : TermAt E x A)
    (d : Form h.bind D₀ j) (y₀ : TermAt E y A)
    (e : TermAt E u (Mahlo.path i A x y)) :
    Same E (act (act (alongId D₀) y) u) (fill D₀ y) j := by
  let z := idForm (h.wk h.drop) (x₀.pull h.drop) h.var
  let q := Script.beta h (funSpace z (univ _ j)) (chooseType z (d.wk z.drop)) y₀
  exact (arrowEq (idForm h x₀ y₀) (univ E j) q e e.same).thenEq
    (constBeta (idForm h x₀ y₀) e (d.wk (Mahlo.along (.refl E) h y₀)))

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 用路径消去运送开放询问，结果仍为原推导中的真正项。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

theorem carry (h : Form E A i) (x₀ : TermAt E x A)
    (d : Form h.bind D₀ j) (y₀ : TermAt E y A)
    (e : Able E (Mahlo.path i A x y)) (p : Able E (fill D₀ x)) :
    Able E (fill D₀ y) := by
  obtain ⟨_,t⟩ := e
  obtain ⟨_,u⟩ := p
  let v := u.conv (atPathBeta h x₀ d x₀ (Script.reflexive h x₀)).rev
  exact ⟨_,(Script.path h x₀ (alongIdTyped h x₀ d) v y₀ t).conv (atPathBeta h x₀ d y₀ t)⟩

theorem homotopy (h : Form E A i) (x₀ : TermAt E x A)
    (y₀ : TermAt E y A) (e : EqAt E x y A) : Able E (Mahlo.path i A x y) :=
  let z := idForm (h.wk h.drop) (x₀.pull h.drop) h.var
  ⟨_,(Script.reflexive h x₀).conv (sameFill h z x₀ y₀ e)⟩

theorem invoke (h : Form E A i) (f₀ : Say h.bind j (Guard.asks R₀))
    (x₀ : TermAt E x A) (y₀ : TermAt E y A) (e : Able E (Mahlo.path i A x y))
    (p : R₀ E id x) : R₀ E id y := by
  obtain ⟨_,a⟩ := f₀
  exact (a.read (Mahlo.along (.refl E) h y₀)).mp (carry h x₀ a.form y₀ e
    ((a.read (Mahlo.along (.refl E) h x₀)).mpr p))

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 表中每个合法地址都读为原来的名字，后续换基保留可表达性。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

def rest (R : Property X) (m : Y → X) : Property Y :=
  fun K n x => R K (m ∘ n) x

def HasSay (E : Base X) (j : Nat) (A : Obj X) (R : Property X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (A ∘ m) →
    Say L j (fun K n => R K (m ∘ n) (x ∘ n))

theorem HasSay.pull (h : HasSay E j A R₀) (r : Arrow L E m) :
    HasSay L j (A ∘ m) (rest R₀ m) := fun g => h (r.comp g)

theorem HasSay.test (h : HasSay E j A R₀) (t : Form E A i) :
    Say t.bind j (Guard.asks R₀) := h t.drop t.var

def Summons (i : Nat) (A W C : Obj X) (R : Property X) : Property X :=
  fun L m x =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {t : Obj Z},
      Arrow K L n → TermAt K t (W ∘ m ∘ n) →
      Able K (Mahlo.path i (A ∘ m ∘ n) (x ∘ n) (act (C ∘ m ∘ n) t)) →
      R K (m ∘ n) (act (C ∘ m ∘ n) t)

theorem issue (w : Form E W i) (h : Form E A (i+1)) (c₀ : TermAt E C (line W A))
    (x₀ : TermAt E x A) (k : HasSay E i A R₀) :
    Say E (i+1) (fun L m => Summons (i+1) A W C R₀ L m (x ∘ m)) := by
  let b := w.drop
  let t := use (w.wk b) (h.wk b) (c₀.pull b) w.var
  let r := idForm (h.wk b) (x₀.pull b) t
  let p := Say.each w ((Say.embody r).send (k b t)) (Nat.le_max_right _ i)
  have e : max (i+1) i = i+1 := Nat.max_eq_left (Nat.le_succ _)
  refine (p.transport e).congr ?_
  intro Y L m j
  constructor
  · intro a Z K n u l u₀ g
    exact a l u₀ (.refl K) g
  · intro a Z K n u l u₀ V B o f g
    exact a (l.comp f) (u₀.pull f) g

theorem advertised (w : Form E W i) (h : Form E A (i+1)) (c₀ : TermAt E C (line W A))
    (k : HasSay E i A R₀) :
    HasSay E (i+1) A (Summons (i+1) A W C R₀) :=
  fun r x => issue (R₀:=rest R₀ _) (w.wk r) (h.wk r) (c₀.pull r) x (HasSay.pull k r)

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 归纳假设自身也是原演算中的开放询问，因而可以沿父名称的路径移动。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

def familyBelow (i : Nat) (F : Obj X) (R : Property X) : Property X :=
  fun L m x =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {t : Obj Z},
      Arrow K L n → TermAt K t (Ix i (F ∘ m) x ∘ n) →
      R K (m ∘ n) (below i (F ∘ m ∘ n) (x ∘ n) t)

theorem families (h : Form E F (i+1)) (k : HasSay E (i+1) (Name i F) R₀) :
    HasSay E (i+1) (Name i F) (familyBelow i F R₀) := by
  intro Y L m x j x₀
  let a := h.wk j
  let w := size a x₀
  let z := use (w.wk w.drop) ((names a).wk w.drop) ((children a x₀).pull w.drop) w.var
  let p := k (j.comp w.drop) z
  refine (Say.each w p (Nat.le_succ _)).congr ?_
  intro Z K n b
  exact Iff.rfl

theorem moved (h : Form E F (i+1)) (k : HasSay E (i+1) (Name i F) R₀)
    (x₀ : TermAt E x (Name i F)) (y₀ : TermAt E y (Name i F))
    (e : Able E (Mahlo.path (i+1) (Name i F) x y))
    (b : familyBelow i F R₀ E id x) : familyBelow i F R₀ E id y :=
  invoke (R₀:=familyBelow i F R₀) (names h) (HasSay.test (families h k) (names h)) x₀ y₀ e b

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在有地址的名字上落实服务。小域里的实读等式只作同一语法项的换写。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

theorem extract (h : Form E A (i+1)) (k : HasSay E i A R₀)
    (w : Form E W i) (c₀ : TermAt E C (line W A))
    (x₀ : TermAt E x A) (s₀ : Hull.Has E A W C x)
    (b : Summons (i+1) A W C R₀ E id x) : R₀ E id x := by
  obtain ⟨_,l,e⟩ := s₀
  let t := use w h c₀ l
  let j := b (.refl E) l (homotopy h x₀ t e.rev)
  exact invoke (R₀:=R₀) h (HasSay.test k h) t x₀ (homotopy h t x₀ e) j

structure Descends (E : Base X) (i : Nat) (F W C : Obj X) : Prop where
  labels : Form E F (i+1)
  points : Form E W i
  decode : TermAt E C (line W (Name i F))
  next : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x t : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
    Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) x →
    TermAt L t (Ix i (F ∘ m) x) →
    Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) (below i (F ∘ m) x t)

theorem Descends.pull (h : Descends E i F W C) (r : Arrow L E m) :
    Descends L i (F ∘ m) (W ∘ m) (C ∘ m) :=
  ⟨h.labels.wk r,h.points.wk r,h.decode.pull r,fun e => h.next (r.comp e)⟩

def Admissible (E : Base X) (i : Nat) (F W C : Obj X) (R : Property X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (Name i (F ∘ m)) →
    Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) x →
      familyBelow i F R L m x → R L m x

theorem Admissible.pull (h : Admissible E i F W C R₀) (r : Arrow L E m) :
    Admissible L i (F ∘ m) (W ∘ m) (C ∘ m) (rest R₀ m) :=
  fun a => h (r.comp a)

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 只沿实取的上一层登记表调用归纳步。路径从任意开放父节点到带码父节点。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

def guarded (i : Nat) (F W C : Obj X) (R : Property X) : Property X :=
  Summons (i+1) (Name i F) W C R

theorem Descends.caseAt (h : Descends E i F W C) (k : HasSay E i (Name i F) R₀)
    (b : Admissible E i F W C R₀)
    (x₀ : TermAt E x (Name i F))
    (d : familyBelow i F (guarded i F W C R₀) E id x)
    (t₀ : TermAt E t W)
    (e : Able E (Mahlo.path (i+1) (Name i F) x (act C t))) :
    R₀ E id (act C t) := by
  let v := use h.points (names h.labels) h.decode t₀
  have o : Hull.Has E (Name i F) W C (act C t) := ⟨t,t₀,v.same⟩
  have g : familyBelow i F (guarded i F W C R₀) E id (act C t) :=
    moved (R₀:=guarded i F W C R₀) h.labels (advertised h.points (names h.labels)
      h.decode k) x₀ v e d
  refine b (.refl E) v o ?_
  intro Y L m u r u₀
  let a := h.pull r
  let w := v.pull r
  let p := use (size a.labels w) (names a.labels) (children a.labels w) u₀
  have q : Hull.Has L (Name i (F ∘ m)) (W ∘ m) (C ∘ m) (act (C ∘ m) (t ∘ m)) :=
    ⟨_,t₀.pull r,w.same⟩
  exact extract (R₀:=rest R₀ m) (names a.labels) (HasSay.pull k r)
    a.points a.decode p (h.next r w q u₀) (g r u₀)

theorem Descends.guide (h : Descends E i F W C) (k : HasSay E i (Name i F) R₀)
    (b : Admissible E i F W C R₀)
    (x₀ : TermAt E x (Name i F))
    (d : familyBelow i F (guarded i F W C R₀) E id x) :
    guarded i F W C R₀ E id x := by
  intro Y L m t r t₀ e
  refine (h.pull r).caseAt (R₀:=rest R₀ m) (HasSay.pull k r) (Admissible.pull b r)
    (x₀.pull r) ?_ t₀ e
  intro Z K n y u y₀
  exact d (r.comp u) y₀

theorem Descends.infer (h : Descends E i F W C) (k : HasSay E i (Name i F) R₀)
    (b : Admissible E i F W C R₀)
    (x₀ : TermAt E x (Name i F)) (d : Hull.Has E (Name i F) W C x) :
    R₀ E id x := by
  have u : HasSay E (i+1) (Name i F) (guarded i F W C R₀) :=
    advertised h.points (names h.labels) h.decode k
  refine extract (names h.labels) k h.points h.decode x₀ d ?_
  apply Guard.infer (T:=guarded i F W C R₀) h.labels (HasSay.test u (names h.labels)) x₀
  intro Y L m y r y₀ l
  exact (h.pull r).guide (R₀:=rest R₀ m) (HasSay.pull k r) (Admissible.pull b r) y₀ l

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 由任意内场位置上的两个小真值构造逐点等价的开放子式。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

def coincides (N : Room X) (P Q : Row X) : Question X :=
  fun L m =>
    ∀ {Z : Type} {K : Base Z} {n : Z → _} {v : Obj Z},
      Arrow K L n → Here K (N.to (m ∘ n)) v →
      (Has K (P ∘ m ∘ n) v ↔ Has K (Q ∘ m ∘ n) v)

theorem pointwise (t : Site E i N) (p : Fits E N i P₀) (q : Fits E N i Q₀) :
    Say E i (coincides N P₀ Q₀) := by
  let a := t.points
  let b := Say.embody (p a.drop a.var)
  let d := Say.embody (q a.drop a.var)
  refine (Say.each a ((b.arrow d).pair (d.arrow b)) (Nat.le_refl i)).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n v e v₀
    exact ⟨(h e v₀).1 (.refl _),(h e v₀).2 (.refl _)⟩
  · intro h Z K n v e v₀
    exact ⟨fun {_ _ _} u => (h (e.comp u) (v₀.pull u)).mp,
      fun {_ _ _} u => (h (e.comp u) (v₀.pull u)).mpr⟩

def disclose (i : Nat) (s : Booklet X) (c : Counter X) : Property X :=
  fun L m x => Revealed L i (s.to m) (c.to m) x

theorem sayOnce (p : Counting E i s c) (x₀ : TermAt E x (localNames i s.base)) :
    Say E i (fun L m => Revealed L i (s.to m) (c.to m) (x ∘ m)) := by
  obtain ⟨_,h⟩ := p.force x₀
  let u := p.table.known.book.original.compose p.view
  have a : Fits E c.room i (meaning i s.base c.room (raw c.home s.route) x) :=
    (Guard.fixed (Guard.along u) x₀).typed
  refine (pointwise p.site h.stable.typed a).congr ?_
  intro Y L m r
  constructor
  · intro g Z K n v t v₀
    have d := (h.read (r.comp t) v₀).symm.trans (g t v₀)
    rw [meaningMove] at d
    exact d
  · intro g Z K n v t v₀
    rw [meaningMove]
    exact (h.read (r.comp t) v₀).trans (g t v₀)

theorem sayAll (p : Counting E i s c) :
    HasSay E i (localNames i s.base) (disclose i s c) :=
  fun r x₀ => sayOnce (p.pull r) x₀

end Section
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 已登记守卫构成沿全部真实孩子闭合的名字域。以该域为索引应用对象层归纳。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

namespace Section

variable {R₀ : Property X} {D₀ : Family X}

theorem down (k : Built E i s) :
    Descends E i (family i s.base.pt) s.width s.text := by
  let v := k.book.names.toBranches
  refine ⟨(localWords k.book.original.source).syntaxTy,v.base.small,v.expr,?_⟩
  intro Y L m x t r x₀ d t₀
  exact (((Atlas.parts k) r x₀ d).2 t₀).1

theorem entitled (p : Counting E i s c) (a : Alternatives E i s u)
    (b : Lamps E i s.base s.width s.text) :
    Admissible E i (family i s.base.pt) s.width s.text (disclose i s c) := by
  intro Y L m x r x₀ d e
  have j : Clause L i (s.to m) x := ⟨x₀,d⟩
  intro Z K n y w y₀
  exact j.reveal (p.pull r) (Lamps.pull b r) (a.pull r) e w y₀

end Section

theorem Clause.exactRead (h : Clause E i s x) (p : Counting E i s c)
    (a : Alternatives E i s u) (b : Lamps E i s.base s.width s.text) :
    Revealed E i s c x := by
  intro Y L m v r v₀
  exact (Section.down p.table.known).infer (R₀:=Section.disclose i s c)
    (Section.sayAll p) (Section.entitled p a b) h.typed h.code r v₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把小场读回接到实际投影。小域内守卫用原场的登记码表达。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace Dates
open Grove

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Row X}

variable {y₀ : Obj X}

structure Foyer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X) : Prop where
  count : Counting E i s c
  branch : ∃ u, Alternatives E i s u
  lamps : Lamps E i s.base s.width s.text

def anchorPath (s : Booklet X) (c : Counter X) : Row X := raw c.home s.route

def signAt (i : Nat) (s : Booklet X) (c : Counter X) (x : Obj X) :=
  meaning i s.base c.room (anchorPath s c) x

def heardAt (i : Nat) (s : Booklet X) (c : Counter X) (g t : Obj X) :=
  signAt i s c (ticketOn s g t)

theorem Foyer.pull (h : Foyer E i s c) (r : Arrow L E m) :
    Foyer L i (s.to m) (c.to m) :=
  ⟨h.count.pull r,h.branch.elim (fun _ a => ⟨_,a.pull r⟩),Lamps.pull h.lamps r⟩

theorem Foyer.booklet (h : Foyer E i s c) : Built E i s := h.count.table.known

theorem Foyer.reader (h : Foyer E i s c) :
    View E i i s.base c.room (anchorPath s c) :=
  h.booklet.book.original.compose h.count.view

theorem Foyer.clause (h : Foyer E i s c) (g₀ : TermAt E g (line s.width s.width))
    (t₀ : TermAt E t s.width) : Clause E i s (ticketOn s g t) := by
  let z := h.booklet.book.names.toBranches
  let u := z.code g₀ t₀
  exact ⟨u,_,use z.base.small z.base.small g₀ t₀,u.same⟩

theorem Foyer.truth (h : Foyer E i s c) (w₀ : Here E c.room w)
    (a : Clause E i s x) :
    Insists E i s (c.entry w) x ↔ Has E (signAt i s c x) w := by
  obtain ⟨_,b⟩ := h.branch
  exact a.exactRead h.count b h.lamps (.refl E) w₀

theorem Foyer.decision (h : Foyer E i s c)
    (g₀ : TermAt E g (line s.width s.width)) (t₀ : TermAt E t s.width) :
    Fixed E c.room i (heardAt i s c g t) :=
  Guard.fixed (Guard.along h.reader) (h.clause g₀ t₀).typed

end Dates
end Survey
end Place

end IIR.Mahlo

end

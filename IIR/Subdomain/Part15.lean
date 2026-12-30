import IIR.Subdomain.Part14

set_option autoImplicit false

section
/-! 先对实际有地址的名字实施收集。名单给出的收集集同样有一个实际小地址。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

theorem FileOn.forEach (a : FileOn E i s c A₁ x H)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (w₀ : Here E c.room w) (l : Listed E i s q)
    (e : GroupAt E i s c (folio i s x) H q w) :
    AllSolved E i i (localNames i s.base) c.room D₁ A₁ x (pouch i s o₀ q) w := by
  intro Y L m v y r v₀ j y' m'
  let u := h.pull r
  let b := (l.packed h.room).typed
  refine u.room.sense.byMember y' (k.typed.pull r) v₀
    (u.verdict.answered y' (b.pull r)) m' ?_
  intro Z K n z t j₀ z' o t₀ v' y₀
  let d := r.comp j₀
  let t' := h.room.sense.site.chain d (w₀.pull d) (v₀.pull j₀) z' (j.pull j₀) o
  exact (a d t₀).solved (h.pull d) (k.pull d) t₀ z' (Listed.pull l d)
    (e d z' t' t₀) (y'.pull j₀) v' y₀

theorem LocalAsk.atResident (h : LocalAsk E i s c D₁ o₀ A₁ f)
    (k : Resident E i s x) (w₀ : Here E c.room w)
    (p : AllSolved E i i (localNames i s.base) c.room D₁ A₁ x (roster i s o₀) w)
    (u : Fixed E c.room j P₀)
    (useIt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y},
      Arrow L E m → Here L (c.room.to m) v → Way L (c.room.to m) (w ∘ m) v →
      Resident L i (s.to m) b →
      AllSolved L i i (localNames i (s.base.to m)) (c.room.to m) (D₁ ∘ m) (A₁ ∘ m)
        (x ∘ m) b v → Has L (P₀ ∘ m) v) :
    Has E P₀ w := by
  obtain ⟨H,g⟩ := h.openFile k
  refine h.room.ready.settle w₀ (FileOn.requests g h k p) u ?_
  intro Y L m v q r v₀ b q₀ j
  let a := h.pull r
  refine useIt r v₀ b (Listed.packed q₀ a.room) ?_
  intro Z K n z y l z₀ o y₀ d
  exact FileOn.forEach (FileOn.pull g r) a (k.pull r) v₀ q₀ j l z₀ o y₀ d

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 按索引的实名收集接口。成员与实参只要求在现场相似。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

def AtIndex (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (A : Place.Matrix X) (W g b : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y},
    Arrow L E m → Here L (M.to m) v → TermAt L t (W ∘ m) →
    AllSolved L i i (F ∘ m) (M.to m) (D ∘ m) (A ∘ m) (act (g ∘ m) t) (b ∘ m) v →
    ∀ {j : Nat} {P : Row Y}, Fixed L (M.to m) j P →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {w y : Obj Z}, Arrow K L n →
        Here K (M.to (m ∘ n)) w → Way K (M.to (m ∘ n)) (v ∘ n) w →
        TermAt K y (Name i (F ∘ m ∘ n)) →
        Has K (VTree.member i i (F ∘ m ∘ n) (M.to (m ∘ n)) (D ∘ m ∘ n) y (b ∘ m ∘ n)) w →
        AllSolved K i i (F ∘ m ∘ n) (M.to (m ∘ n)) (D ∘ m ∘ n) (A ∘ m ∘ n)
          (act (g ∘ m) t ∘ n) y w → Has K (P ∘ n) w) → Has L P v

theorem AtIndex.localCol (q : AtIndex E i F M D₁ A₁ W g x)
    (s : Regular E i i F M D₁ A₁) (a : Shows E i i F M D₁ W G g x) :
    LocalCollection E i i F M D₁ A₁ x := by
  intro Y L m w b r w₀ b₀ j p k P u d
  let h := s.pull r
  refine (a.pull r).casesAt h.interpret b₀ w₀ u j ?_
  intro Z K n v t l v₀ p₀ t₀ _ z
  let y := r.comp l
  let h' := s.pull y
  let e := (a.pull y).actual h'.interpret t₀
  refine q y v₀ t₀ ?_ (u.pull l) ?_
  · intro U B o v' x' l' v₁ o' z' p'
    exact AllSolved.change h' (p.pull l) (b₀.pull l) e
      (w₀.pull l) v₀ p₀ z l' v₁ o' z' p'
  intro U B o v' x' l' v₁ o' z' a' p'
  let o₁ := l.comp l'
  let h₁ := h'.pull l'
  let s₀ := h₁.interpret
  let g₁ := h'.interpret.similarAt (b₀.pull l) e
  let m₀ := h.interpret.site.chain o₁ (w₀.pull o₁) (v₀.pull l') v₁ (p₀.pull l') o'
  refine d o₁ v₁ m₀ z' a' ?_
  let r₀ := s₀.sym (b₀.pull o₁) (e.pull l') v₁ (g₁.move l' (v₀.pull l') v₁ o' (z.pull l'))
  intro V H e' w' y' r' w'₀ p'' y₁ l₁
  exact AllSolved.change h₁ p' (e.pull l') (b₀.pull o₁) v₁ v₁
    (s₀.site.stay (.refl _) v₁) r₀ r' w'₀ p'' y₁ l₁

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原场投影上的整张 W 表具有带登记参数的局部收集。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

theorem rosterMove (i : Nat) (s : Booklet X) (t : Obj X) (m : Y → X) :
    roster i s t ∘ m = roster i (s.to m) (t ∘ m) := rfl

theorem LocalAsk.allInputs (h : LocalAsk E i s c D₁ o₀ A₁ f) :
    AtIndex E i (localNames i s.base) c.room D₁ A₁ s.width s.names (roster i s o₀) := by
  intro Y L m w t r w₀ t₀ j k P u d
  let a := h.pull r
  let y := a.room.ready.booklet.resident t₀
  rw [rosterMove] at j
  refine a.atResident y w₀ j u ?_
  intro Z K n z b r' z₀ z' b₀ p
  let e := b₀.member (a.room.pull r') z₀
  refine d r' z₀ z' b₀.typed ?_ ?_
  · rw [rosterMove]
    exact e
  · intro A B m' v b' r₁ v₀ e₀ b'₀ d'
    exact p r₁ v₀ e₀ b'₀ d'

theorem LocalAsk.collect (h : LocalAsk E i s c D₁ o₀ A₁ f) :
    LocalCollection E i i (localNames i s.base) c.room D₁ A₁ (roster i s o₀) :=
  AtIndex.localCol h.allInputs h.verdict h.room.all

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 一列实到参数，各自具有原名字的类型与同表地址。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def AtType (E : Base X) (U : Obj X) (ρ : Fin k → Obj X) := ∀ j, TermAt E (ρ j) U

def AtCode (E : Base X) (U W A : Obj X) (ρ : Fin k → Obj X) :=
  ∀ j, Hull.Has E U W A (ρ j)

def Batches (X : Type) (k : Nat) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → (Fin k → Obj Y) → Prop

def familyUse (A B : Obj X) (p : Batches X k) : Postcondition X :=
  fun L m W D => ∀ {ρ : Fin k → _}, AtType L (A ∘ m) ρ →
    AtCode L (A ∘ m) W (answers (B ∘ m) D) ρ → p L m W D ρ

def enterEach (E : Base X) (i : Nat) (O A : Obj X) (p : Batches X k) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} (_r : Arrow L E m) {ρ : Fin k → Obj Y},
    AtType L (A ∘ m) ρ → Code L i (O ∘ m) (fun K n W D => p K (m ∘ n) W D (Bounded.change ρ n))

def extendBatch (p : Batches X (k+1)) : Batches (X × Term) k :=
  fun L m W D ρ => p L (Prod.fst ∘ m) W D (SetLogic.cons (Prod.snd ∘ m) ρ)

theorem enterEach.extend {p : Batches X (k+1)}
    (h : enterEach E i O A p) (b : Form E A (i+1)) :
    enterEach b.bind i (next O) (next A) (extendBatch p) := by
  intro Y L m r ρ y
  let x₀ := b.var.pull r
  have e : AtType L (A ∘ Prod.fst ∘ m) (SetLogic.cons (Prod.snd ∘ m) ρ) := by
    intro j
    cases j using Fin.cases with
    | zero => exact x₀
    | succ a => exact y a
  refine (h (b.drop.comp r) e).deduce ?_
  intro Z K n W D _ _ q
  have g := q (.refl K)
  change p K (Prod.fst ∘ m ∘ n) W D (Bounded.change (SetLogic.cons (Prod.snd ∘ m) ρ) n) at g
  rw [Bounded.consChange] at g
  exact g

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 每次仅引用当前已入表的一个地址。对参数个数归纳，把同一族闭包操作入码。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

theorem Code.multi {p : Batches X k} (u : Port E i O A f g)
    (h : enterEach E i O A p) : Code E i O (familyUse A f p) := by
  induction k generalizing X with
  | zero =>
      let σ : Fin 0 → Obj X := Fin.elim0
      have e : AtType E A σ := fun z => Fin.elim0 z
      refine (h (.refl E) e).deduce ?_
      intro Y L m W D _ _ t ρ _ _
      have d : Bounded.change σ (m ∘ id) = ρ := by funext z; exact Fin.elim0 z
      have q := t (.refl L)
      change p L m W D (Bounded.change σ (m ∘ id)) at q
      rw [d] at q
      exact q
  | succ k ih =>
      let j := ih (u.pull u.target.drop) (enterEach.extend h u.target)
      refine (Code.prev u j).deduce ?_
      intro Y L m W D _ _ t ρ e a
      let y := e 0
      let z := a 0
      have b : AtType L (A ∘ m) (ρ ∘ Fin.succ) := fun l => e l.succ
      have d : AtCode L (A ∘ m) W (answers (f ∘ m) D) (ρ ∘ Fin.succ) :=
        fun l => a l.succ
      have q := t (.refl L) y z b d
      change p L m W D (SetLogic.cons (ρ 0) (ρ ∘ Fin.succ)) at q
      have j₀ : SetLogic.cons (ρ 0) (ρ ∘ Fin.succ) = ρ := by
        funext a
        cases a using Fin.cases <;> rfl
      rw [j₀] at q
      exact q

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 固定一个原有界式，允许在任意后来的语境中登记其余参数。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def pred2 (i : Nat) (M : Room X) (C : Bounded.Code (k+2)) (ρ : Fin k → Obj X) :=
  Guard.relation i M C ρ Prod.snd

def sky (i : Nat) (M : Room X) := Name i (localNames i M)

theorem pred2Typed (z : Site E i M) (C : Bounded.Code (k+2))
    (p : Bounded.Env E i (localNames i M) ρ) :
    TermAt E (pred2 i M C ρ) (line (sky i M) (line (sky i M) (localNames i M))) :=
  let b := names (localWords z).namesTy
  Guard.relationAt z C p b b.var

theorem pred2Move (i : Nat) (M : Room X) (C : Bounded.Code (k+2)) (ρ : Fin k → Obj X)
    (m : Y → X) :
    pred2 i M C ρ ∘ m = pred2 i (M.to m) C (Bounded.change ρ m) :=
  Guard.relationMove i M C ρ Prod.snd m

def finiteStock (i : Nat) (M : Room X) (A C : Obj X)
    (P : Bounded.Code (k+2)) : Batches X k :=
  fun L m W D ρ =>
    ScopedPair L i (M.to m) W (answers (A ∘ m) D) (answers (A ∘ m) D) (answers (C ∘ m) D)
      (sky i (M.to m)) (sky i (M.to m)) (pred2 i (M.to m) P ρ)

theorem stockOf (s : Site E i M) (P : Bounded.Code (k+2))
    (a : Port E i O (sky i M) A u) (b : Port E i O (localNames i M) C v) :
    Code E i O (familyUse (sky i M) A (finiteStock i M A C P)) := by
  refine Code.multi a ?_
  intro Y L m r ρ d
  let t := pred2Typed (s.pull r) P (ρ:=ρ) d
  refine (Code.binary (M:=M.to m) (a.pull r) (a.pull r) (b.pull r) t).deduce ?_
  intro Z K n W D _ _ h
  have u₀ : ScopedPair K i ((M.to m).to n) W
      (answers (A ∘ m ∘ n) D) (answers (A ∘ m ∘ n) D) (answers (C ∘ m ∘ n) D)
      (sky i (M.to m) ∘ n) (sky i (M.to m) ∘ n) (pred2 i (M.to m) P ρ ∘ n) :=
    h (.refl K)
  rw [pred2Move] at u₀
  exact @u₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一套 W 地址登记一个带后到参数的有界二元关系。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def CanAsk (E : Base X) (i : Nat) (M : Room X) (W A C : Obj X)
    (P : Bounded.Code (k+2)) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {ρ : Fin k → Obj Y}, Arrow L E m →
    Bounded.Env L i (localNames i (M.to m)) ρ →
    AtCode L (sky i (M.to m)) (W ∘ m) (A ∘ m) ρ →
    ScopedPair L i (M.to m) (W ∘ m) (A ∘ m) (A ∘ m) (C ∘ m)
      (sky i (M.to m)) (sky i (M.to m)) (pred2 i (M.to m) P ρ)

theorem CanAsk.pull (p : CanAsk E i M W A C b₁) (r : Arrow L E m) :
    CanAsk L i (M.to m) (W ∘ m) (A ∘ m) (C ∘ m) b₁ := by
  intro Z K n θ v e u
  exact p (r.comp v) e u

def dossier (i : Nat) (M : Room X) (P : Bounded.Code (k+2)) : Supplement X :=
  fun L m W _ A C => CanAsk L i (M.to m) W A C P

theorem prepare (s : Site E i M) (P : Bounded.Code (k+2)) :
    Supply E i M (dossier i M P) := by
  intro O T B A C D t
  obtain ⟨_,a⟩ := t.title
  obtain ⟨_,b⟩ := t.entry
  refine (stockOf s P a b).deduce ?_
  intro Y L m W d _ _ v Z K n ρ r g e
  exact v r g e

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同表登记一个恒真名，用它打包所有实际参数和名单。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def sunrise (i : Nat) (M : Room X) := VTree.empty i (family i M.pt)

def day (i : Nat) (M : Room X) : Supplement X :=
  fun L m W _ _ C => Hull.Has L (localNames i (M.to m)) W C (sunrise i (M.to m))

theorem sunriseMove (i : Nat) (M : Room X) (m : Y → X) :
    sunrise i M ∘ m = sunrise i (M.to m) := Guard.emptyMove i (family i M.pt) m

theorem green (s : Site E i M) : Supply E i M (day i M) := by
  intro O T B A C D t
  obtain ⟨_,b⟩ := t.entry
  refine (Code.birth b (emptyAt (famTy s.points))).deduce ?_
  intro Y L m W d _ _ h
  have e := h (.refl L)
  change Hull.Has L (localNames i (M.to m)) W (answers (C ∘ m) d) (sunrise i (M.to m))
  rw [← sunriseMove]
  exact e

def addSupply (p q : Supplement X) : Supplement X :=
  fun L m W B A C => p L m W B A C ∧ q L m W B A C

theorem Supply.add {p q : Supplement X} (a : Supply E i M p) (b : Supply E i M q) :
    Supply E i M (addSupply p q) :=
  fun r => Code.both r.output (a r) (b r)

theorem brightInside (a : Foyer E i s c) :
    Lit E (localNames i s.base) c.room (tableValues i s c) (sunrise i s.base) := by
  refine ⟨emptyAt (famTy a.reader.source.points),?_⟩
  intro Y L m w r w₀
  change Has L (meaning i s.base c.room (anchorPath s c) (sunrise i s.base) ∘ m) w
  rw [Guard.meaningMove,sunriseMove]
  exact Guard.trueAt (Guard.along (a.reader.pull r)) w₀

theorem Foyer.illuminate (a : Foyer E i s c)
    (h : Hull.Has E (localNames i s.base) s.width s.text (sunrise i s.base)) :
    LitRoom E i s c (tableValues i s c) (sunrise i s.base) :=
  ⟨a,rfl,⟨(brightInside a).typed,h⟩,brightInside a⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 这组询问的读数与原公式的两个变量在内场上逐点相同。 -/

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

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

def collectionTest (i : Nat) (s : Booklet X) (c : Counter X) (D : Grid X)
    (P : Bounded.Code (k+2)) (ρ : Fin k → Obj X) :=
  Bounded.binary i i (localNames i s.base) c.room D P ρ

theorem LitRoom.fixedMatrix (h : LitRoom E i s c D₁ o₀)
    (u : Bounded.Env E i (localNames i s.base) ρ)
    (a : AtCode E (citizen i s) s.width s.names ρ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    LocalAsk E i s c D₁ o₀ (collectionTest i s c D₁ b₁ ρ) (pred2 i s.base b₁ ρ) := by
  let z := h.ready.reader.source
  refine ⟨h,Bounded.regular h.sense b₁ u,pred2Typed z b₁ u,b (.refl E) u a,?_⟩
  intro Y L m x y w r x₀ y' w₀
  let k := names (localWords z).namesTy
  have v := Guard.respond b₁ u k k.var r (h.ready.reader.pull r) x₀.typed y'.typed w₀
  unfold collectionTest
  rw [Bounded.binaryChange,Bounded.binaryAt,h.owner,tableValuesMove]
  exact v

theorem LitRoom.matrixCol (h : LitRoom E i s c D₁ o₀)
    (u : Bounded.Env E i (localNames i s.base) ρ)
    (a : AtCode E (citizen i s) s.width s.names ρ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    LocalCollection E i i (localNames i s.base) c.room D₁
      (collectionTest i s c D₁ b₁ ρ) (roster i s o₀) :=
  (h.fixedMatrix u a b).collect

end Dates
end Survey
end Place

end IIR.Mahlo

end

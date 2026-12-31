module

public import IIR.MahloStep.Relativization

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place.AddressClosure.LocalFields

section
/-! First apply collection to names with addresses. The bounding set obtained from the
list also has a small address. -/
open VTree Menu Guard ObjectTrees Registering
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}
variable {I q : Obj X} {o₀ y₀ : Obj X}

theorem FileOn.forEach [Deep i] (a : FileOn E i s c A₁ x H)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (w₀ : Here E (c.room i) w) (l : Listed E i s q)
    (e : GroupAt E i s c (folio i s x) H q w) :
    AllSolved E i i (localNames i s.base) (c.room i) D₁ A₁ x (pouch i s o₀ q) w := by
  intro Y L m v y r v₀ j y' m'
  let u := h.pull r
  rw [pouchMove]
  let b := ((Listed.pull l r).packed u.room).typed
  change Has L (solves i i (localNames i (s.to m).base) ((c.to m).room i)
    (D₁ ∘ m) (A₁ ∘ m) y (pouch i (s.to m) (o₀ ∘ m) (q ∘ m))) v
  refine u.room.sense.byMember y' (k.typed.pull r) v₀
    (u.verdict.answered y' b) m' ?_
  intro Z K n z t j₀ z' o t₀ v' y₀
  let d := r.comp j₀
  let t' := h.room.sense.site.chain d (w₀.pull d) (v₀.pull j₀) z' (j.pull j₀) o
  have input : TermAt K t (folio i (s.to (m ∘ n)) (x ∘ m ∘ n)) := t₀
  have orig : TermAt K t (folio i s x ∘ (m ∘ n)) := by
    rw [folioMoved]
    exact input
  rw [chamberSolution,pouchMove]
  exact (a d orig).solved (h.pull d) (k.pull d) input z' (Listed.pull l d)
    (e d z' t' orig) (y'.pull j₀) v' y₀

theorem LocalAsk.atResident [Charged 0] [Deep i] (h : LocalAsk E i s c D₁ o₀ A₁ f)
    (k : Resident E i s x) (w₀ : Here E (c.room i) w)
    (p : AllSolved E i i (localNames i s.base) (c.room i) D₁ A₁ x (roster i s o₀) w)
    (u : Fixed E (c.room i) j P₀)
    (useIt : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v b : Obj Y},
      Arrow L E m → Here L ((c.room i).to m) v → Way L ((c.room i).to m) (w ∘ m) v →
      Resident L i (s.to m) b →
      AllSolved L i i (localNames i (s.base.to m)) ((c.room i).to m) (D₁ ∘ m) (A₁ ∘ m)
        (x ∘ m) b v → Has L (P₀ ∘ m) v) :
    Has E P₀ w := by
  obtain ⟨H,g⟩ := h.openFile k
  refine h.room.ready.settle w₀ (FileOn.requests g h k p) u ?_
  intro Y L m v q r v₀ b q₀ j
  let a := h.pull r
  refine useIt r v₀ b (Listed.packed q₀ a.room) ?_
  intro Z K n z y l z₀ o y₀ d
  exact FileOn.forEach (FileOn.pull g r) a (k.pull r) v₀ q₀ j l z₀ o y₀ d

end

section
/-! State collection for an indexed family of names. A member and the supplied
argument need only be extensionally equal at the current position. -/
open VTree
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M : Room X} {G D₁ : Grid X} {A₁ : Place.Matrix X}

def AtIndex (E : Base X) (i : Nat) (F : Obj X) (M : Room X) (D : Grid X)
    (A : Place.Matrix X) (W g b : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {v t : Obj Y},
    Arrow L E m → Here L (M.to m) v → TermAt L t (W ∘ m) →
    AllSolved L i i (F ∘ m) (M.to m) (D ∘ m) (A ∘ m) (call (W ∘ m) (Name i (F ∘ m)) (g ∘ m) t) (b ∘ m) v →
    ∀ {j : Nat} {P : Row Y}, Fixed L (M.to m) j P →
      (∀ {Z : Type} {K : Base Z} {n : Z → Y} {w y : Obj Z}, Arrow K L n →
        Here K (M.to (m ∘ n)) w → Way K (M.to (m ∘ n)) (v ∘ n) w →
        TermAt K y (Name i (F ∘ m ∘ n)) →
        Has K (VTree.member i i (F ∘ m ∘ n) (M.to (m ∘ n)) (D ∘ m ∘ n) y (b ∘ m ∘ n)) w →
        AllSolved K i i (F ∘ m ∘ n) (M.to (m ∘ n)) (D ∘ m ∘ n) (A ∘ m ∘ n)
          (call (W ∘ m) (Name i (F ∘ m)) (g ∘ m) t ∘ n) y w → Has K (P ∘ n) w) → Has L P v

theorem AtIndex.localCol [Deep i] (q : AtIndex E i F M D₁ A₁ W g x)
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

end

section
open VTree Menu Guard ObjectTrees Registering

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}
variable {I q : Obj X} {o₀ y₀ : Obj X}

section
/-! On the projection to the original field, the entire W-table satisfies local
collection with registered parameters. -/
omit [WithTrees] in
theorem rosterMove (i : Nat) (s : Booklet X) (t : Obj X) (m : Y → X) :
    roster i s t ∘ m = roster i (s.to m) (t ∘ m) := rfl

theorem LocalAsk.allInputs [Charged 0] [Deep i] (h : LocalAsk E i s c D₁ o₀ A₁ f) :
    AtIndex E i (localNames i s.base) (c.room i) D₁ A₁ s.width s.names (roster i s o₀) := by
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

theorem LocalAsk.collect [Charged 0] [Deep i] (h : LocalAsk E i s c D₁ o₀ A₁ f) :
    LocalCollection E i i (localNames i s.base) (c.room i) D₁ A₁ (roster i s o₀) :=
  AtIndex.localCol h.allInputs h.verdict h.room.all

end

section
variable {d₀ : Cases X} {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

section
/-! On the inner field these questions agree pointwise with the readings of the
formula at its two arguments. -/
theorem LitRoom.matrixCol [Charged 0] [Deep i] (h : LitRoom E i s c D₁ o₀)
    (u : Bounded.Env E i (localNames i s.base) ρ)
    (a : AtCode E (citizen i s) s.width s.names ρ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    LocalCollection E i i (localNames i s.base) (c.room i) D₁
      (collectionTest i s c D₁ b₁ ρ) (roster i s o₀) :=
  (h.fixedMatrix u a b).collect

end

section
/-! At the original position, obtain one assertion covering all registered parameters
supplied later. -/
theorem LitRoom.used [Charged 0] [Deep i] (a : LitRoom E i s c D₁ o₀)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    ColInside E i s (c.room i) D₁ o₀ b₁ := by
  intro Y L m ρ r p d
  exact (a.pull r).matrixCol p d (CanAsk.pull b r)

end

section
/-! Interpret every parameter instance and all future inputs in the same inner field. -/
theorem Assembled.answers [Charged 0] [Deep i] (h : Assembled E i s c d₀ σ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    ColInside E i s (c.room i) (tableValues i s c) (sunrise i s.base) b₁ :=
  h.lamp.used b

end

end

end

section
/-! For any specified bounded relation, a single table and a single conservative inner
field suffice for collection. -/
variable [Book] [Recipes] [WithTrees] [WithComputation] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z}
variable {i j l : Nat} {A B C u v w x y z f g b t F O W : Obj X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G D₁ : Grid X} {A₁ : Place.Matrix X}
variable {s : Booklet X} {z₀ z₁ z₂ : Slip X} {P₀ Q₀ : Place.Row X}
variable {c : Counter X}
variable {I q : Obj X} {o₀ y₀ : Obj X}
variable {d₀ : Cases X} {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}
variable {a : Field X} {R : Rate X}

theorem everyMatrix [Charged i] [Charged 0] [Deep i] (h : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (j : Inputs E i M f g u y) (e : SoundChoice E i M u) (P : Bounded.Code (k+2)) :
    ∃ T b o W B A C D c d σ,
      let s := clerk M a π R T b o W B A C D
      Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      CanAsk E i M W A C P ∧ Assembled E i s c d σ ∧
      ColInside E i s (c.room i) (tableValues i s c) (sunrise i M) P := by
  obtain ⟨T,b,o,W,B,A,C,D,k,j₀,m,l,d₀,r₀⟩ := makeAtlasCol h v p₀ r j P
  let s := clerk M a π R T b o W B A C D
  have a₀ : Built E i s := k
  obtain ⟨c,d,σ,z⟩ := a₀.mounted j₀ e l d₀
  exact ⟨T,b,o,W,B,A,C,D,c,d,σ,k,j₀,m,r₀,z,z.answers r₀⟩

end

end

end Place.AddressClosure.LocalFields
end Annotated.Layered.Mahlo

section
/-! Once the relation is registered, any parameters subsequently supplied from the
domain may be used. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

omit [WithComputation] in
theorem ColInside.display [Deep i] (h : ColInside E i s (c.room i) D₁ o₀ b₁)
    (d : LitRoom E i s c D₁ o₀) :
    EveryInstance E i i (localNames i s.base) (c.room i) D₁ b₁ (roster i s o₀) := by
  refine ByAddress.exact ?_ d.sense d.all
  intro Y L m θ r t p
  rw [rosterMove]
  exact h r t p

omit [WithComputation] in
theorem Assembled.everyAt [Charged 0] [Deep i] (h : Assembled E i s c d₀ σ)
    (b : CanAsk E i s.base s.width s.names s.text b₁) :
    EveryInstance E i i (localNames i s.base) (c.room i) (tableValues i s c)
      b₁ (roster i s (sunrise i s.base)) :=
  ColInside.display (h.answers b) h.lamp

end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

/-! Combine the original input, guard and inner domain with the corresponding
parameterised collection instance. -/

namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees] [WithComputation]
open Annotated.Write hiding U
open Annotated.Layered.Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Place.Row X} {G : Grid X}

namespace AddressClosure
open VTree Menu
variable {a d e : Field X} {q I J t : Obj X} {τ : Place.Row X}

variable {W D V T : Obj X} {b c : Field X} {l₀ : Family X}

namespace LocalFields
open ObjectTrees

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {s : Booklet X} {z₀ z₁ z₂ : Slip X}

variable {c : Counter X}

variable {a₀ a₁ : Obj X}

variable {P₀ Q₀ : Place.Row X}

variable {y₀ : Obj X}

variable {o₀ : Obj X} {D₁ : Grid X} {A₁ : Place.Matrix X}

variable {k : Nat} {ρ : Fin k → Obj X} {b₁ : Bounded.Code (k+2)}

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

theorem everyReal [Charged 0] [Charged i] [Deep i] (h : Ground E i a) (v : View E i i M a.room π)
    (p₀ : Ready E i (Name i (localNames i M)) t)
    (r : Team E i a (Name i (localNames i M)) (Name i (localNames i M)) R)
    (j : Inputs E i M f g u y) (e : SoundChoice E i M u) (P : Bounded.Code (k+2)) :
    ∃ T b o W B A C D c d σ,
      let s := clerk M a π R T b o W B A C D
      Atlas E i M a π T b o W B A C D R ∧
      Loaded E i M W A C f g u y ∧ Recorded E i W B A (Name i (localNames i M)) t ∧
      Assembled E i s c d σ ∧
      EveryInstance E i i (localNames i M) (c.room i) (tableValues i s c)
        P (roster i s (sunrise i M)) := by
  obtain ⟨T,b,o,W,B,A,C,D,c,d,σ,k,j₀,m,r₀,z,_⟩ := everyMatrix h v p₀ r j e P
  exact ⟨T,b,o,W,B,A,C,D,c,d,σ,k,j₀,m,z,z.everyAt r₀⟩

end LocalFields
end AddressClosure
end Place

end Annotated.Layered.Mahlo

end

/-! Combine finitely many certificates for relativised collection into one guard. Its
reading holds under each open change of base at every position reached there. -/
namespace Annotated.Layered.Mahlo
open Canopy (Recipes WithTrees)
variable [Book] [Recipes] [WithTrees]
open Annotated.Write hiding U
open Annotated.Layered.Script Place
namespace VTree.Guard.Outer
open Menu AddressClosure AddressClosure.Registering AddressClosure.LocalFields
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open LocalTruth (Meant unitEnv unitAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Word)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem certs [Deep j] [Deep i] (t : Sense E i j F N D) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
    (S : Data) : Meant E i j F N D (stamp S) (unitEnv z) w ↔ Cols E i j F N D z S w := by
  induction S with
  | nil =>
    rw [stamp,Cols]
    exact ⟨fun h v p => (List.mem_singleton.mp p).symm ▸ h, fun h => h pad (.head _)⟩
  | cons v S ih =>
    rw [stamp,Relativized.joined t (unitAt z₀) w₀,ih]
    constructor
    · intro h a e
      rcases List.mem_cons.mp e with rfl|e
      · exact h.2 pad (.head _)
      rcases List.mem_cons.mp e with rfl|e
      · exact h.1
      exact h.2 a (.tail _ e)
    · intro h
      refine ⟨h v (.tail _ (.head _)),?_⟩
      intro a e
      rcases List.mem_cons.mp e with rfl|e
      · exact h pad (.head _)
      exact h a (.tail _ (.tail _ e))

def panel (i : Nat) (s : Booklet X) (S : Data) :=
  LocalTruth.insight i s.base (LocalTruth.rosterName i s) (stamp S)

theorem covers [Charged 0] [Deep i] (h : Assembled E i b c₁ D₁ σ) (S : Data)
    (v : OnFile E i b.base b.width b.names b.text (pad :: S)) :
    LocalTruth.completeAt E i b.base (c₁.room i) (anchorPath b c₁) (panel i b S) := by
  let m := h.lamp.ready.reader
  let g := Guard.read m
  let z := h.lamp.all.code
  apply (LocalTruth.completeAt.equivalent m z (stamp S)).mpr
  intro Y L r w a w₀
  refine (certs (g.pull a) (z.pull a) w₀ S).mpr ?_
  intro e j
  exact (LocalTruth.exactTest g z e.2).mpr (h.everyAt (v e j)) a w₀

end Folio
end VTree.Guard.Outer
end Annotated.Layered.Mahlo

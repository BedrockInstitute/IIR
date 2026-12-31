module

public import IIR.Rules.Signatures

@[expose] public section

set_option autoImplicit false

/-! Index and output binders are independent of the branching universe. The complete continuation of a recursive field binds the dependent function of results. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write
abbrev T := Write.Term

def sigD (i j k : Nat) (I O : T) :=
  C (.sig ⟨.indexed k,i,j⟩) ⬝ I ⬝ O

def ordinary (i j k : Nat) (I O A : T) :=
  let S := sigD i j k I O
  (A ⟶ S) ⟶ S

def observations (O A r : T) := pi A fun a => O ⬝ (r ⬝ a)

def recursive (i j k : Nat) (I O A : T) :=
  let S := sigD i j k I O
  pi (A ⟶ I) fun r => (observations O A r ⟶ S) ⟶ S

def methods (i j k : Nat) (I O P : T) :=
  let S := sigD i j k I O
  let q : Levels := ⟨.indexed k,i,j⟩
  let stop := pi I fun z => pi (O ⬝ z) fun o => P ⬝ (C (.stop q) ⬝ I ⬝ O ⬝ z ⬝ o)
  let step := pi (U i) fun A => pi (A ⟶ S) fun R =>
    (pi A fun a => P ⬝ (R ⬝ a)) ⟶ P ⬝ (C (.arg q) ⬝ I ⬝ O ⬝ A ⬝ R)
  let ask := pi (U i) fun A => pi (A ⟶ I) fun r => pi (observations O A r ⟶ S) fun R =>
    (pi (observations O A r) fun h => P ⬝ (R ⬝ h)) ⟶ P ⬝ (C (.recField q) ⬝ I ⬝ O ⬝ A ⬝ r ⬝ R)
  stop ⟶ step ⟶ ask ⟶ pi S fun s => P ⬝ s

def indexedType (j k : Nat) (t : T → T → T) :=
  run (pi (U k) fun I => pi (I ⟶ U j) fun O => t I O)

def check (s : Symbol) : Expr := (fixed.type s).erase

theorem tag (s : Symbol) : check s = run s.schema := Builder.faithful.declaration s

theorem sigCheck (i j k l : Nat) :
    let q : Levels := ⟨.indexed k,i,j⟩
    check (.sig q) = indexedType j k (fun _ _ => U (max (max (i+1) j) k)) ∧
    check (.stop q) = indexedType j k (fun I O => pi I fun z => O ⬝ z ⟶ sigD i j k I O) ∧
    check (.arg q) = indexedType j k (fun I O => pi (U i) (ordinary i j k I O)) ∧
    check (.recField q) = indexedType j k (fun I O => pi (U i) (recursive i j k I O)) ∧
    check (.fold q l) = indexedType j k (fun I O =>
      pi (sigD i j k I O ⟶ U l) (methods i j k I O)) := by
  dsimp only
  rw [tag,tag,tag,tag,tag]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem branchLevels (i j k l : Nat) :
    let q : Levels := ⟨.indexed k,i,j⟩
    q.data = max i k ∧ q.sig = max (max (i+1) j) k ∧ q.ih l = max i l := ⟨rfl,rfl,rfl⟩

end Audit.Cards

end GeneralIIR.CwF

/-! The two indexed folds, written without the source definitions of projections, transport, or reindexing. Endpoints use a lifted identity and data-dependent continuations use the complete family of outputs. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

def algebra (i j k l : Nat) (I O Q u s d S : T) :=
  C (.fold ⟨.indexed k,i,j⟩ l) ⬝ I ⬝ O ⬝ Q ⬝ u ⬝ s ⬝ d ⬝ S

def choose (a b : Nat) (A B : T) := C (.sigma a b) ⬝ A ⬝ B
def first (a b : Nat) (A B t : T) := C (.fst a b) ⬝ A ⬝ B ⬝ t
def second (a b : Nat) (A B t : T) := C (.snd a b) ⬝ A ⬝ B ⬝ t

def children (X A r : T) := pi A fun a => X ⬝ (r ⬝ a)
def gather (v r f : T) := Write.lam fun a => v ⬝ (r ⬝ a) ⬝ (f ⬝ a)

def E (i j k : Nat) (I O X v S : T) :=
  let d := max i k
  let P := Write.lam fun _ => pi I fun _ => U d
  let stop := Write.lam fun z => Write.lam fun _ => Write.lam fun y =>
    choose k i (C (.eq k) ⬝ I ⬝ z ⬝ y) (Write.lam fun _ => C (.unit i))
  let step := Write.lam fun A => Write.lam fun _ => Write.lam fun h => Write.lam fun z =>
    choose i d A (Write.lam fun a => h ⬝ a ⬝ z)
  let ask := Write.lam fun A => Write.lam fun r => Write.lam fun _ => Write.lam fun h => Write.lam fun z =>
    choose d d (children X A r) (Write.lam fun f => h ⬝ gather v r f ⬝ z)
  algebra i j k (d+1) I O P stop step ask S

def argument (i j k : Nat) (I O X v R z : T) :=
  Write.lam fun a => E i j k I O X v (R ⬝ a) ⬝ z

def continuation (i j k : Nat) (I O X v r R z : T) :=
  Write.lam fun f => E i j k I O X v (R ⬝ gather v r f) ⬝ z

def simple (i j k : Nat) (I O X v : T) :=
  Write.lam fun A => Write.lam fun R => Write.lam fun h => Write.lam fun z => Write.lam fun t =>
    let b := argument i j k I O X v R z
    h ⬝ first i (max i k) A b t ⬝ z ⬝ second i (max i k) A b t

def F (i j k : Nat) (I O X v S : T) :=
  let d := max i k
  let Q := Write.lam fun R => pi I fun z => E i j k I O X v R ⬝ z ⟶ O ⬝ z
  let stop := Write.lam fun z => Write.lam fun o => Write.lam fun y => Write.lam fun t =>
    let e := first k i (C (.eq k) ⬝ I ⬝ z ⬝ y) (Write.lam fun _ => C (.unit i)) t
    C (.path k j) ⬝ I ⬝ z ⬝ (Write.lam fun p => Write.lam fun _ => O ⬝ p) ⬝ o ⬝ y ⬝ e
  let ask := Write.lam fun A => Write.lam fun r => Write.lam fun R => Write.lam fun h => Write.lam fun z => Write.lam fun t =>
    let B := continuation i j k I O X v r R z
    let f := first d d (children X A r) B t
    let w := second d d (children X A r) B t
    h ⬝ gather v r f ⬝ z ⬝ w
  algebra i j k (max d j) I O Q stop (simple i j k I O X v) ask S

def atLevel (i j k : Nat) (I O : T) : Write.Params := ⟨⟨.indexed k,i,j⟩,I,O⟩

theorem EF (i j k : Nat) (I O X v S : T) :
    (atLevel i j k I O).E X v S = E i j k I O X v S ∧
    (atLevel i j k I O).F X v S = F i j k I O X v S := ⟨rfl,rfl⟩

end Audit.Cards

end GeneralIIR.CwF

/-! The types of recursive hypotheses and the actual pair of recursive calls, at arbitrary independent levels and an arbitrary signature. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

def pointwise (P A r f : T) := pi A fun a => P ⬝ (r ⬝ a) ⬝ (f ⬝ a)

def IH (i j k l : Nat) (I O X v S P : T) :=
  let d := max i k
  let H := max i l
  let Q := Write.lam fun R => pi I fun z => E i j k I O X v R ⬝ z ⟶ U H
  let stop := Write.lam fun _ => Write.lam fun _ => Write.lam fun _ => Write.lam fun _ => C (.unit H)
  let ask := Write.lam fun A => Write.lam fun r => Write.lam fun R => Write.lam fun h => Write.lam fun z => Write.lam fun t =>
    let B := continuation i j k I O X v r R z
    let f := first d d (children X A r) B t
    let w := second d d (children X A r) B t
    choose H H (pointwise P A r f) (Write.lam fun _ => h ⬝ gather v r f ⬝ z ⬝ w)
  algebra i j k (max d (H+1)) I O Q stop (simple i j k I O X v) ask S

def M (i j k l : Nat) (I O X v S P g : T) :=
  let d := max i k
  let H := max i l
  let Q := Write.lam fun R => pi I fun z =>
    pi (E i j k I O X v R ⬝ z) fun t => IH i j k l I O X v R P ⬝ z ⬝ t
  let stop := Write.lam fun _ => Write.lam fun _ => Write.lam fun _ => Write.lam fun _ => C (.star H)
  let ask := Write.lam fun A => Write.lam fun r => Write.lam fun R => Write.lam fun h => Write.lam fun z => Write.lam fun t =>
    let B := continuation i j k I O X v r R z
    let f := first d d (children X A r) B t
    let w := second d d (children X A r) B t
    let name := gather v r f
    let rest := IH i j k l I O X v (R ⬝ name) P ⬝ z ⬝ w
    C (.pair H H) ⬝ pointwise P A r f ⬝ (Write.lam fun _ => rest) ⬝
      gather g r f ⬝ (h ⬝ name ⬝ z ⬝ w)
  algebra i j k (max d H) I O Q stop (simple i j k I O X v) ask S

theorem IHMap (i j k l : Nat) (I O X v S P g : T) :
    (atLevel i j k I O).IH l X v S P = IH i j k l I O X v S P ∧
    (atLevel i j k I O).mapIH l X v S P g = M i j k l I O X v S P g := ⟨rfl,rfl⟩

end Audit.Cards

end GeneralIIR.CwF

/-! All four data declarations and their two computations use one and the same neutral S. No evaluation of S is involved. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

def indexedAlgebra (i j k l : Nat) (I O S P : T) :=
  let q : Levels := ⟨.indexed k,i,j⟩
  let X := C (.fam q) ⬝ I ⬝ O ⬝ S
  let v := C (.out q) ⬝ I ⬝ O ⬝ S
  let c := C (.intro q) ⬝ I ⬝ O ⬝ S
  pi I fun z => pi (E i j k I O X v S ⬝ z) fun t =>
    IH i j k l I O X v S P ⬝ z ⬝ t ⟶ P ⬝ z ⬝ (c ⬝ z ⬝ t)

theorem dataCheck (i j k l : Nat) :
    let q : Levels := ⟨.indexed k,i,j⟩
    let subject := fun (st : T → T → T → T → T → T) => indexedType j k (fun I O => pi (sigD i j k I O) fun S =>
      st I O S (C (.fam q) ⬝ I ⬝ O ⬝ S) (C (.out q) ⬝ I ⬝ O ⬝ S))
    check (.fam q) = subject (fun I _ _ _ _ => I ⟶ U (max i k)) ∧
    check (.intro q) = subject (fun I O S X v =>
      pi I fun z => E i j k I O X v S ⬝ z ⟶ X ⬝ z) ∧
    check (.out q) = subject (fun I O _ X _ => pi I fun z => X ⬝ z ⟶ O ⬝ z) ∧
    check (.elim q l) = subject (fun I O S X _ => pi (pi I fun z => X ⬝ z ⟶ U l) fun P =>
      indexedAlgebra i j k l I O S P ⟶ pi I fun z => pi (X ⬝ z) (fun w => P ⬝ z ⬝ w)) := by
  dsimp only
  rw [tag,tag,tag,tag]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem outCheck (i j k : Nat) :
    let q : Levels := ⟨.indexed k,i,j⟩
    let I := bound 0
    let O := bound 1
    let S := bound 2
    let X := C (.fam q) ⬝ I ⬝ O ⬝ S
    let v := C (.out q) ⬝ I ⬝ O ⬝ S
    let z := bound 3
    let t := bound 4
    let w := C (.intro q) ⬝ I ⬝ O ⬝ S ⬝ z ⬝ t
    States (.out q) ((v ⬝ z ⬝ w) 5)
      ((F i j k I O X v S ⬝ z ⬝ t) 5) ((O ⬝ z) 5) :=
  outIndexed i j k

theorem elimCheck (i j k l : Nat) :
    let q : Levels := ⟨.indexed k,i,j⟩
    let I := bound 0
    let O := bound 1
    let S := bound 2
    let X := C (.fam q) ⬝ I ⬝ O ⬝ S
    let v := C (.out q) ⬝ I ⬝ O ⬝ S
    let P := bound 3
    let b := bound 4
    let L := C (.elim q l) ⬝ I ⬝ O ⬝ S ⬝ P ⬝ b
    let z := bound 5
    let t := bound 6
    let w := C (.intro q) ⬝ I ⬝ O ⬝ S ⬝ z ⬝ t
    States (.elim q l) ((L ⬝ z ⬝ w) 7)
      ((b ⬝ z ⬝ t ⬝ (M i j k l I O X v S P L ⬝ z ⬝ t)) 7) ((P ⬝ z ⬝ w) 7) :=
  elimIndexed i j k l

end Audit.Cards

end GeneralIIR.CwF

module

public import IIR.Rules.Computation

@[expose] public section

set_option autoImplicit false

/-! Declarations of the thirteen base constants. J uses a two-variable motive and a reflexivity case. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

def types (i j : Nat) (f : T → T → T) :=
  run (pi (U i) fun A => pi (A ⟶ U j) fun B => f A B)

theorem sumCheck (i j : Nat) :
    check (.sigma i j) = types i j (fun _ _ => U (max i j)) ∧
    check (.pair i j) = types i j (fun A B => pi A fun x => B ⬝ x ⟶ choose i j A B) ∧
    check (.fst i j) = types i j (fun A B => choose i j A B ⟶ A) ∧
    check (.snd i j) = types i j (fun A B => pi (choose i j A B) fun z => B ⬝ first i j A B z) := by
  rw [tag,tag,tag,tag]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem valuesCheck (i : Nat) :
    check (.unit i) = Expr.U i ∧ check (.star i) = con (.unit i) ∧
    check .bool = Expr.U 0 ∧ check .yes = con .bool ∧ check .no = con .bool ∧
    check (.cases i) = run (pi (C .bool ⟶ U i) fun P =>
      P ⬝ C .yes ⟶ P ⬝ C .no ⟶ pi (C .bool) fun b => P ⬝ b) := by
  rw [tag,tag,tag,tag,tag,tag]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem equalityCheck (i j : Nat) :
    let eq := fun A x y => C (.eq i) ⬝ A ⬝ x ⬝ y
    check (.eq i) = run (pi (U i) fun A => A ⟶ A ⟶ U i) ∧
    check (.refl i) = run (pi (U i) fun A => pi A fun x => eq A x x) ∧
    check (.path i j) = run (pi (U i) fun A => pi A fun x =>
      pi (pi A fun y => eq A x y ⟶ U j) fun P =>
        P ⬝ x ⬝ (C (.refl i) ⬝ A ⬝ x) ⟶ pi A fun y => pi (eq A x y) fun e => P ⬝ y ⬝ e) := by
  dsimp only
  rw [tag,tag,tag]
  exact ⟨rfl,rfl,rfl⟩

end Audit.Cards

end GeneralIIR.CwF

/-! The ordinary non-indexed fold has exactly one parameter before the motive. All four extensions are object terms at a variable S. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

namespace Plain

def alg (i j l : Nat) (O Q u s d S : T) :=
  C (.fold ⟨.plain,i,j⟩ l) ⬝ O ⬝ Q ⬝ u ⬝ s ⬝ d ⬝ S

def gather₀ (v f : T) := Write.lam fun a => v ⬝ (f ⬝ a)

def E₀ (i j : Nat) (O X v S : T) :=
  let P := Write.lam fun _ => U i
  let stop := Write.lam fun _ => C (.unit i)
  let step := Write.lam fun A => Write.lam fun _ => Write.lam fun h =>
    choose i i A (Write.lam fun a => h ⬝ a)
  let ask := Write.lam fun A => Write.lam fun _ => Write.lam fun h =>
    choose i i (A ⟶ X) (Write.lam fun f => h ⬝ gather₀ v f)
  alg i j (i+1) O P stop step ask S

def ordinary₀ (i j : Nat) (O X v : T) :=
  Write.lam fun A => Write.lam fun R => Write.lam fun h => Write.lam fun t =>
    let B := Write.lam fun a => E₀ i j O X v (R ⬝ a)
    h ⬝ first i i A B t ⬝ second i i A B t

def recursive₀ (i j : Nat) (O X v : T) (k : T → T → T → T → T → T) :=
  Write.lam fun A => Write.lam fun R => Write.lam fun h => Write.lam fun t =>
    let B := Write.lam fun f => E₀ i j O X v (R ⬝ gather₀ v f)
    let f := first i i (A ⟶ X) B t
    let u := second i i (A ⟶ X) B t
    let rest := R ⬝ gather₀ v f
    k A f rest u (h ⬝ gather₀ v f ⬝ u)

def F₀ (i j : Nat) (O X v S : T) :=
  let P := Write.lam fun R => E₀ i j O X v R ⟶ O
  let stop := Write.lam fun o => Write.lam fun _ => o
  alg i j (max i j) O P stop (ordinary₀ i j O X v) (recursive₀ i j O X v (fun _ _ _ _ y => y)) S

def branches (A f P : T) := pi A fun a => P ⬝ (f ⬝ a)

def IH₀ (i j l : Nat) (O X v S P : T) :=
  let H := max i l
  let Q := Write.lam fun R => E₀ i j O X v R ⟶ U H
  let stop := Write.lam fun _ => Write.lam fun _ => C (.unit H)
  let ask := recursive₀ i j O X v fun A f _ _ y =>
    choose H H (branches A f P) (Write.lam fun _ => y)
  alg i j (max i (H+1)) O Q stop (ordinary₀ i j O X v) ask S

def M₀ (i j l : Nat) (O X v S P g : T) :=
  let H := max i l
  let Q := Write.lam fun R => pi (E₀ i j O X v R) fun u => IH₀ i j l O X v R P ⬝ u
  let stop := Write.lam fun _ => Write.lam fun _ => C (.star H)
  let ask := recursive₀ i j O X v fun A f R u y =>
    C (.pair H H) ⬝ branches A f P ⬝ (Write.lam fun _ => IH₀ i j l O X v R P ⬝ u) ⬝ gather₀ g f ⬝ y
  alg i j (max i H) O Q stop (ordinary₀ i j O X v) ask S

theorem four (i j l : Nat) (O X v S P g : T) :
    let q : Write.Params := ⟨⟨.plain,i,j⟩,C (.unit 0),O⟩
    q.E X v S = E₀ i j O X v S ∧ q.F X v S = F₀ i j O X v S ∧
      q.IH l X v S P = IH₀ i j l O X v S P ∧ q.mapIH l X v S P g = M₀ i j l O X v S P g :=
  ⟨rfl,rfl,rfl,rfl⟩

end Plain
end Audit.Cards

end GeneralIIR.CwF

/-! Ordinary signatures have no unit index arguments. Direct verification of all nine ordinary declaration types. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

namespace Audit.Cards
open IIR Write

namespace Plain

def methods₀ (i j : Nat) (O P : T) :=
  let q : Levels := ⟨.plain,i,j⟩
  let S := C (.sig q) ⬝ O
  let stop := pi O fun o => P ⬝ (C (.stop q) ⬝ O ⬝ o)
  let step := pi (U i) fun A => pi (A ⟶ S) fun R =>
    (pi A fun a => P ⬝ (R ⬝ a)) ⟶ P ⬝ (C (.arg q) ⬝ O ⬝ A ⬝ R)
  let ask := pi (U i) fun A => pi ((A ⟶ O) ⟶ S) fun R =>
    (pi (A ⟶ O) fun f => P ⬝ (R ⬝ f)) ⟶ P ⬝ (C (.recField q) ⬝ O ⬝ A ⬝ R)
  stop ⟶ step ⟶ ask ⟶ pi S fun s => P ⬝ s

theorem sigCheck₀ (i j l : Nat) :
    let q : Levels := ⟨.plain,i,j⟩
    let subject := fun (st : T → T → T) => run (pi (U j) fun O => st O (C (.sig q) ⬝ O))
    check (.sig q) = subject (fun _ _ => U (max (i+1) j)) ∧
    check (.stop q) = subject (fun O G => O ⟶ G) ∧
    check (.arg q) = subject (fun _ G => pi (U i) fun A => (A ⟶ G) ⟶ G) ∧
    check (.recField q) = subject (fun O G => pi (U i) fun A => ((A ⟶ O) ⟶ G) ⟶ G) ∧
    check (.fold q l) = subject (fun O G => pi (G ⟶ U l) (methods₀ i j O)) := by
  dsimp only
  rw [tag,tag,tag,tag,tag]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem dataCheck₀ (i j l : Nat) :
    let q : Levels := ⟨.plain,i,j⟩
    let subject := fun (st : T → T → T → T → T) => run (pi (U j) fun O =>
      pi (C (.sig q) ⬝ O) fun S => st O S (C (.fam q) ⬝ O ⬝ S) (C (.out q) ⬝ O ⬝ S))
    check (.fam q) = subject (fun _ _ _ _ => U i) ∧
    check (.intro q) = subject (fun O S X v => E₀ i j O X v S ⟶ X) ∧
    check (.out q) = subject (fun O _ X _ => X ⟶ O) ∧
    check (.elim q l) = subject (fun O S X v =>
      pi (X ⟶ U l) fun P =>
        let c := C (.intro q) ⬝ O ⬝ S
        (pi (E₀ i j O X v S) fun t => IH₀ i j l O X v S P ⬝ t ⟶ P ⬝ (c ⬝ t)) ⟶
          pi X fun t => P ⬝ t) := by
  dsimp only
  rw [tag,tag,tag,tag]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Plain
end Audit.Cards

end GeneralIIR.CwF

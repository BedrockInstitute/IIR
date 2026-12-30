import IIR.Arithmetic.Part11

set_option autoImplicit false

section
/-! 沿原程序表的列顺序拼接子图，逐个读出根。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)

open SetLogic (Ren)
open SetLogic.PR.Arith (push first rest count counts Table Def Defs roots takeHead takeTail)
variable {k : Nat}

def Placed (q : PR 2) (w : Endpoint.Place) (p : PR j) : Prop :=
  ∃ V : Fin (count p+1) → Element w, ∀ {n} (ρ : Args names n w) (u : Fin n) (r : Table p n),
    ρ u = omega w → (∀ i, ρ (r i) = V i) →
      ρ (r 0) = graph p w ∧ HoldsAt q w ρ (Def p u r)

theorem putMany (gs : Fin k → PR j) (ih : ∀ i, Placed q w (gs i)) :
    ∃ W : Fin (counts gs) → Element w,
    ∀ {n} (ρ : Args names n w) (u : Fin n) (r : Ren (counts gs) n),
      ρ u = omega w → (∀ i, ρ (r i) = W i) →
      FamilyAt ρ (roots gs r) gs ∧ HoldsAt q w ρ (Defs gs u r) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro n ρ u r _ _
    exact ⟨fun i => Fin.elim0 i, equality.mpr (refl q _)⟩
  | succ k rec =>
    obtain ⟨V, start⟩ := ih 0
    obtain ⟨W, end₀⟩ := rec (fun i => gs i.succ) (fun i => ih i.succ)
    refine ⟨push V W, ?_⟩
    intro n ρ u r o h
    obtain ⟨x,a⟩ := start ρ u (PR.Arith.first (count (gs 0)+1) r) o (takeHead h)
    obtain ⟨y,b⟩ := end₀ ρ u (rest (count (gs 0)+1) r) o (takeTail h)
    refine ⟨?_,a,b⟩
    intro i
    cases i using Fin.cases with
    | zero => exact x
    | succ i => exact y i

end NamesModel

end IIR

end

section
/-! 在每一处按原始递归程序的语法组装整张关系表，保留根对应。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)

open SetLogic (Ren)
open SetLogic.PR.Arith (push first rest count counts Table Def Defs roots takeHead takeTail)
variable {k : Nat}

theorem putProgram (q : PR 2) (w : Endpoint.Place) (p : PR j) : Placed q w p := by
  induction p with
  | @null j =>
    refine ⟨fun _ => graph .null (j := j) w, ?_⟩
    intro n ρ u r o h
    exact ⟨h 0, totalFunction .null o (h 0), nullLaw j o (h 0), equality.mpr (refl q _)⟩
  | next =>
    refine ⟨fun _ => graph .next w, ?_⟩
    intro n ρ u r o h
    exact ⟨h 0, totalFunction .next o (h 0), nextLaw o (h 0), equality.mpr (refl q _)⟩
  | var i =>
    refine ⟨fun _ => graph (.var i) w, ?_⟩
    intro n ρ u r o h
    exact ⟨h 0, totalFunction (.var i) o (h 0), varLaw i o (h 0), equality.mpr (refl q _)⟩
  | comp p gs hp hg =>
    obtain ⟨V, head⟩ := hp
    obtain ⟨W, tail⟩ := putMany gs hg
    refine ⟨cons (graph (.comp p gs) w) (push V W), ?_⟩
    intro n ρ u r o h
    let s : Ren (count (.comp p gs)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    obtain ⟨x,a⟩ := head ρ u (PR.Arith.first (count p+1) s) o (takeHead t)
    obtain ⟨y,b⟩ := tail ρ u (rest (count p+1) s) o (takeTail t)
    exact ⟨h 0, totalFunction (.comp p gs) o (h 0),
      compose (d := r 0) (f := r v₁) p y o (h 0) x, a,b⟩
  | prec z g hz hg =>
    obtain ⟨V, head⟩ := hz
    obtain ⟨W, tail⟩ := hg
    refine ⟨cons (graph (.prec z g) w) (push V W), ?_⟩
    intro n ρ u r o h
    let s : Ren (count (.prec z g)) n := fun i => r i.succ
    have t : ∀ i, ρ (s i) = push V W i := fun i => h i.succ
    obtain ⟨x,a⟩ := head ρ u (PR.Arith.first (count z+1) s) o (takeHead t)
    obtain ⟨y,b⟩ := tail ρ u (rest (count z+1) s) o (takeTail t)
    exact ⟨h 0, totalFunction (.prec z g) o (h 0),
      recursive (d := r 0) (f := r v₁) (b := rest (count z+1) s 0) z g o (h 0) x y, a,b⟩

end NamesModel

end IIR

end

section
/-! 把原演算的二元程序判零证据送入原集合论边公式。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)

open SetLogic (Ren)
open SetLogic.PR.Arith (push first rest count counts Table Def Defs roots takeHead takeTail)
variable {k : Nat}

theorem argsValues (y x : Index w) :
    raw (PR.args y x) = (fun u => PR.args (y.val u) (x.val u)) := by
  unfold PR.args
  rw [rawCons, rawCons]
  funext u
  apply congrArg (cons (y.val u))
  apply congrArg (cons (x.val u))
  funext i
  exact Fin.elim0 i

theorem edgeZero (q : PR 2) (y x : Index w) (t : Have w.base (holds q y.val x.val)) :
    Equals q w (number (zero w)) (number (evaluate q (PR.args y x))) := by
  apply sym
  apply numberEq
  change IsEqual w.base (programAt q (raw (PR.args y x))) _
  rw [argsValues]
  exact t

theorem readEdge (y x : Index w) (o : e m = omega w) (g : e d = graph q w)
    (a : e b = number y) (c₀ : e c = number x) (t : Have w.base (holds q y.val x.val)) :
    HoldsAt q w e (PR.Arith.Holds m d b c) := by
  apply someAt (number (zero w))
  · rw [o]
    exact includes q _
  constructor
  · apply (isEmpty (q := q) (w := w) (e := cons (number (zero w)) e) (d := 0)).mpr
    exact refl q (number (zero w))
  · have h : Given (cons (number (zero w)) e) (PR.args b.succ c.succ) (PR.args y x) := by
      intro k
      cases k using Fin.cases with
      | zero => exact a
      | succ i =>
        cases i using Fin.cases with
        | zero => exact c₀
        | succ i => exact Fin.elim0 i
    intro V a₁ h₁
    exact graphIn (d := d.succ) (f := 0) q h g (edgeZero q y x t) a₁ h₁

end NamesModel

end IIR

end

section
/-! 在基础位置逐项比较路径语义与不升层的局部集合语义。两侧未来位置的量词都保留。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons)
open VTree.Tower (World Step flat localDiagram At)
abbrev ground (q : PR 2) (w : Endpoint.Place) : World :=
  ⟨w.X,w.base,0,room q,site q w.base,w.term,w.num⟩

def Graded {q : PR 2} (p : (Endpoint.frame q names).Truth l) (t : (Tower.frame flat).Truth l) :=
  ∀ (w : Endpoint.Place) (e : Args names l w), p.atW (w := w) e ↔ t.atW (w := ground q w) e

variable {p p' : (Endpoint.frame q names).Truth l}
variable {t t' : (Tower.frame flat).Truth l}

theorem Graded.and (r : Graded p t) (s : Graded p' t') :
    Graded (p.meet p') (t.meet t') :=
  fun w e => and_congr (r w e) (s w e)

theorem Graded.deny (r : Graded p t) : Graded p.deny t.deny := by
  intro w e
  constructor
  · intro h v a
    apply Tower.single (w := ground q w) (v := v) a
      (fun v f => t.atW (w := v) (f ∘ e) → v.endAt)
    intro Y L m y b i u z
    let x : Endpoint.Place := ⟨Y,L,y,i⟩
    let c : Go q w x := ⟨m,b,u⟩
    exact h c ((r x (Endpoint.moveAt c e)).mpr z)
  · intro h v a y
    let t₁ : Step flat (ground q w) (ground q v) :=
      .along (ground q w) a.weakening v.num a.along
    exact h t₁ ((r v (Endpoint.moveAt a e)).mp y)

theorem Graded.each {p : (Endpoint.frame q names).Truth (l+1)}
    {t : (Tower.frame flat).Truth (l+1)} (r : Graded p t) : Graded p.each t.each := by
  intro w e
  constructor
  · intro h v a
    apply Tower.single (w := ground q w) (v := v) a
      (fun v f => ∀ x : v.D, t.atW (w := v) (cons x (f ∘ e)))
    intro Y L m y b i u z
    let x : Endpoint.Place := ⟨Y,L,y,i⟩
    let c : Go q w x := ⟨m,b,u⟩
    exact (r x (cons z (Endpoint.moveAt c e))).mp (h c z)
  · intro h v a y
    let t₁ : Step flat (ground q w) (ground q v) :=
      .along (ground q w) a.weakening v.num a.along
    exact (r v (cons y (Endpoint.moveAt a e))).mpr (h t₁ y)

theorem localAt (q : PR 2) (A : F l) :
    Graded ((basis q).val A) (localDiagram.val A) := by
  induction A with
  | mem | ad => exact fun _ _ => Iff.rfl
  | nmem x y =>
    exact Graded.deny (p := (basis q).val (.mem x y))
      (t := localDiagram.val (.mem x y)) (fun _ _ => Iff.rfl)
  | nad x =>
    exact Graded.deny (p := (basis q).val (.ad x))
      (t := localDiagram.val (.ad x)) (fun _ _ => Iff.rfl)
  | and _ _ h g => exact h.and g
  | or _ _ h g => exact (h.deny.and g.deny).deny
  | all _ h => exact h.each
  | ex _ h => exact h.deny.each.deny

end NamesModel

end IIR

end

section
/-! 为每个二元程序直接给出原公式及读回检验所需的整张表。 -/
namespace IIR

namespace NamesModel
open Write Script Script.Arithmetic Script.Arithmetic.Path Mahlo Mahlo.VTree
open SetLogic (PR)
open Beth Beth.Frame
open Endpoint (Go End Index Numerals Args writeAt shift here link Mem SameAt)
variable {X Y Z : Type} {E : Base X} {L : Base Y} {G : Base Z} {q : PR 2}
variable {a b c x y z i m n k : Obj X} {w v u : Endpoint.Place}
variable {P : Place.Row X} {R : Place.Row w.X} {l j : Nat}

open SetLogic (F cons ball bex subeq eqv tran)
open Beth.Diagram
open Endpoint (moveAt)
variable {e : Args names l w} {r s t : Element w} {d f : Fin l} {A B : F l}
open SetLogic.PR.Arith (Unordered PairOf)
open SetLogic.PR.Arith (Tuple up₂)
open SetLogic.PR.Arith (front skip block Total Single v₁ up₃ up₄)
open SetLogic.PR.Arith (At)

variable {xs : PR.Arith.Args j l} {x : Inputs w j}
variable {m n b c : Fin l}
open SetLogic.PR.Arith (Empty Next)

open SetLogic.PR.Arith (v₂ v₃ RecLaw)

open SetLogic (Ren)
open SetLogic.PR.Arith (push first rest count counts Table Def Defs roots takeHead takeTail)
variable {k : Nat}

theorem probe (q : PR 2) (o : e m = omega w) (g : e d = graph q w) (k : e b = test q w) :
    Endpoint.Test (basis q) (digits q) e m d b := by
  constructor
  · rw [o]
    exact standard q w
  · intro v a t h
    rw [o]
    rw [k] at h
    exact (selection q w).subset (standard q w) a t h
  · intro v a x
    rw [k]
    exact (selection q w).sign (ordinals q) a x
  · intro v a x y t
    let ρ := cons (number y) (cons (number x) (moveAt a e))
    intro u z h
    exact readEdge (q := q) (e := ρ) (m := up₂ m) (d := up₂ d) (b := 0) (c := v₁)
      y x (omegaLater a o) (nextGraph q a g) rfl rfl t z h

open Endpoint (GraphData start)
theorem realized (q : PR 2) : Nonempty (GraphData q (basis q)) := by
  obtain ⟨V,p⟩ := putProgram q start q
  let ρ := cons (omega start) V
  have t := p ρ 0 Fin.succ rfl (fun _ => rfl)
  have h : HoldsAt q start ρ (PR.Good q) :=
    ⟨natSet (q := q) (w := start) (e := ρ) (d := 0) rfl,t.2⟩
  let r := cons (test q start) ρ
  exact ⟨⟨ρ, test q start, digits q, h, probe (w := start) (e := r) (m := Fin.succ 0)
    (d := Fin.succ v₁) (b := 0) q rfl t.1 rfl⟩⟩

end NamesModel

end IIR

end

section
/-! 任意指定的有限张 Col 表，可在同一小闭包上登记各自全部开放实例。表项携不同外部参数数目。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

abbrev Row := Σ k : Nat, Code (k+2)
abbrev Data := List Row

def pad : Row := ⟨0,Estate.easy⟩

def OnFile (E : Base X) (i : Nat) (M : Room X) (W A C : Obj X) (S : Data) :=
  ∀ z ∈ S, CanAsk E i M W A C z.2

def file (i : Nat) (M : Room X) (S : Data) : Supplement X :=
  fun L m W _ A C => OnFile L i (M.to m) W A C S

theorem fileReady (h : Site E i M) (S : Data) : Supply E i M (file i M S) := by
  induction S with
  | nil =>
    intro O T V A C D p
    refine ((green h) p).deduce ?_
    intro Y L m W d _ _ _ z b
    exact False.elim (List.not_mem_nil b)
  | cons z S ih =>
    intro O T V A C D p
    refine ((Supply.add (prepare h z.2) ih) p).deduce ?_
    intro Y L m W d _ _ v t u
    obtain ⟨a,b⟩ := v (.refl L)
    obtain rfl|e := List.mem_cons.mp u
    · exact a
    · exact b _ e

def stamp : Data → Code 1
  | [] => Recite.certificate pad.2
  | t :: S => .meet (Recite.certificate t.2) (stamp S)

def Cols (E : Base X) (i j : Nat) (F : Obj X) (N : Room X) (D : Grid X) (z : Obj X)
    (S : Data) (w : Obj X) :=
  ∀ a ∈ pad :: S, Meant E i j F N D (Recite.certificate a.2) (unitEnv z) w

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 有限张相对收集证书合为一项守卫。对每个已发生的开放换基和实位置均成立。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem certs (t : Sense E i j F N D) (z₀ : TermAt E z (Name i F)) (w₀ : Here E N w)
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
  Recite.insight i s.base (Recite.rosterName i s) (stamp S)

theorem covers (h : Assembled E i b c₁ D₁ σ) (S : Data)
    (v : OnFile E i b.base b.width b.names b.text (pad :: S)) :
    Recite.completeAt E i b.base c₁.room (anchorPath b c₁) (panel i b S) := by
  let m := h.lamp.ready.reader
  let g := Guard.read m
  let z := h.lamp.all.code
  apply (Recite.completeAt.equivalent m z (stamp S)).mpr
  intro Y L r w a w₀
  refine (certs (g.pull a) (z.pull a) w₀ S).mpr ?_
  intro e j
  exact (Recite.exactTest g z e.2).mpr (h.everyAt (v e j)) a w₀

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 在同一保守扩张中同时保留首次回答清单和任意一项逐处成立的登记名。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

open Banner

theorem jointAny (a : Assembled E i b c₁ D₁ σ)
    (t : TermAt E x (localNames i b.base))
    (u : Recite.completeAt E i b.base c₁.room (anchorPath b c₁) x)
    (p : Tasks E i b H f) :
    ∃ e, Ground E i e ∧ Enlarges E i b.origin e c₁.home σ ∧
      Recite.Secured E i b.base e (anchorPath b c₁) x ∧
      Stands E i b e (anchorPath b c₁) (Place.raw c₁.home H) f := by
  let r := a.lamp.ready
  let k := r.booklet
  obtain ⟨d,g,j,h⟩ := sameRoom r.reader a.ground (p.typedAt k)
  let v := r.reader.compose j.down.view
  obtain ⟨e,y,t₁,q⟩ := rememberSeed v g t
  let z := j.down.compose t₁.down
  let y₀ := r.reader.compose z.view
  refine ⟨e,y,Duplex.stack a.enlarged (Duplex.stack j t₁),?_,?_⟩
  · exact Recite.completeAt.keepAll u q t₁.down
  · exact stand k p y₀ (reserve r p z (Understood.relay h t₁.down))

def receiptOf (i : Nat) (M : Room X) (W A : Obj X) (S : Data) :=
  Recite.insight i M (Outer.domain i M W A) (stamp S)

def bill (i : Nat) (M : Room X) (W A f y : Obj X) (S : Data) :=
  meetName i M (serves i M W A f y) (receiptOf i M W A S)

theorem available (s : View E i i M N π)
    (b : Branches E i W V A C (localNames i M)) (S : Data) :
    TermAt E (receiptOf i M W A S) (localNames i M) :=
  Recite.insightTyped s.source
    (make (localWords s.source).namesTy b.base.small
      (ignoreAt b.base.small (localWords s.source).namesTy (emptyAt (localWords s.source).syntaxTy))
      b.names)
    (stamp S)

theorem billMove (i : Nat) (M : Room X) (W A f y : Obj X) (S : Data) (m : Y → X) :
    bill i M W A f y S ∘ m = bill i (M.to m) (W ∘ m) (A ∘ m) (f ∘ m) (y ∘ m) S := by
  unfold bill receiptOf
  rw [meetMove,servesMove,Recite.insightMove,domainMove]

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 按本次首问和全部附带的域内收集要求，给同一现场的一张实际回复。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

def Due (E : Base X) (i : Nat) (M : Room X) (π : Place.Row X)
    (p : World X) (W A f : Obj X) (B : Data) :=
  ∃ e σ τ y, Ground E i e ∧ Enlarges E i p.field e σ τ ∧
    Survey.Dates.Entries E i W A (candidates i M) y ∧
    Condition E i M e (Place.raw σ (p.route π)) (Place.raw σ p.test)
      p.prior y (bill i M W A f y B)

variable {B : Data}
theorem ask (s : Valid E i M a π p)
    (h : Survey.Dates.Inputs E i M p.prior f (Outer.join i M) t)
    (j : Loaded E i M W A C p.prior f (Outer.join i M) t)
    (v : Assembled E i (recordBook i M π p f T b₀ o W V A C D₀) c₁ D₁ σ)
    (u : OnFile E i M W A C (pad :: B)) :
    Due E i M π p W A f B := by
  let b := recordBook i M π p f T b₀ o W V A C D₀
  let k := v.lamp.ready.booklet
  let r := k.book.names.toBranches
  let w := r.base.small
  let z := allSlots k
  obtain ⟨e,d,q,t,u₀⟩ := jointAny v (available s.view r B) (covers v B u) (plan s h j)
  let g := q.down
  let x := s.view.compose g.view
  have l : Owed E i M e (Place.raw c₁.home (p.route π)) (Place.raw c₁.home p.test)
      W A f p.prior (Banner.sheet i b) := owe (b:=b) (f:=f) (y:=p.prior) u₀
  refine ⟨e,c₁.home,_,_,d,q,z,?_⟩
  exact Coexist.together x (servesAt x w r.names h.ask z.typed) (available x r B)
    (Owed.full l x w r.names h.ask h.old z.typed (rawGrows g.view s.rising)) t

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 先给有限参数的实地址，再一次装入全部按外部或有界语法给出的分离与收集条件。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

theorem readers (s : Valid E i M a π p) (P : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : All E i M a π p (candidates i M) (script i M P ρ))
    (v : Ready E i (candidates i M) t) (B : Data) (S : List Index) :
    ∃ W V A C, Branches E i W V A C (localNames i M) ∧
      Recorded E i W V A (candidates i M) t ∧ Intact E i M W A S ∧
      Due E i M π p W A (script i M P ρ) B := by
  let k := inputs s P h
  let o₀ := s.view.source
  obtain ⟨T,b,o,W,V,A,C,D,d,j,z,l,y,q,g⟩ := makeAtlasWith s.localSite s.view v
    (All.team u s (Guard.read s.view).namesTy k.ask) k _
    (Supply.add (green o₀) (Supply.add (fileReady o₀ (pad :: B)) (intactReady o₀ S)))
  let m := recordBook i M π p (script i M P ρ) T b o W V A C D
  have d₀ : Built E i m := d
  obtain ⟨c,t,u,z₁⟩ := d₀.mounted j (sound i M) l y
  refine ⟨_,_,_,_,d₀.book.names.toBranches,z,g,?_⟩
  exact Folio.ask (V:=V) (T:=T) (b₀:=b) (o:=o) (D₀:=D) s k j z₁ q

theorem teamBill (s : Valid E i M a π p) (P : Code (k+2)) (h : Env E i (localNames i M) ρ)
    (u : All E i M a π p (candidates i M) (script i M P ρ)) (B : Data) (S : List Index) :
    ∃ W V A C, Branches E i W V A C (localNames i M) ∧
      Inscribed E i M W A ρ ∧ Intact E i M W A S ∧
      Due E i M π p W A (script i M P ρ) B := by
  let d := (Guard.read s.view).namesTy
  obtain ⟨q,q₀⟩ := emptyReply d
  obtain ⟨y,y₀,_,k⟩ := arguments d q₀ h
  obtain ⟨W,V,A,C,b,t,g⟩ := readers s P h u y₀ B S
  exact ⟨_,_,_,_,b,fun v => (k v).register t,g⟩

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

section
/-! 从当场的共同守卫读出传递性、首问全答和每张分量收集证。 -/
namespace IIR.Mahlo
open Write Script Place
namespace VTree.Guard.Outer
open Menu Survey Survey.Registering Survey.Dates
open Bounded (Code Env change)
namespace Folio
open Coexist Imprint
open Recite (Meant unitEnv unitAt)

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i j k l : Nat} {F I x y f g t w z : Obj X} {ρ : Fin k → Obj X}
variable {M N : Room X} {D : Grid X} {P Q π H θ σ τ : Place.Row X}
variable {a d e : Field X} {G : Grid X} {p q : World X} {c : Table X}
variable {W V A C T U : Obj X} {b₀ : Field (X × Term)} {o : Family X}
variable {R : Place.Matrix X} {D₀ : Obj X} {b : Booklet X} {D₁ : Cases X} {c₁ : Counter X}

structure Issued (E : Base X) (i : Nat) (M : Room X) (N : Room X) (G : Grid X)
    (R : Place.Matrix X) (ρ : Fin k → Obj X) (B : Data) (w W V A C : Obj X) : Prop where
  shape : Branches E i W V A C (localNames i M)
  args : Inscribed E i M W A ρ
  domain : TransitiveDomain E i (i+1) (localNames i M) N G (Outer.domain i M W A) ρ
  answers : AllSolved E i (i+1) (localNames i M) N G R
    (Outer.domain i M W A) (Outer.domain i M W A) w
  collected : Recite.Meant E i (i+1) (localNames i M) N G
    (stamp B) (Recite.unitEnv (Outer.domain i M W A)) w

variable {B : Data}

theorem Issued.select (u : Issued E i M N D R ρ B w W V A C)
    (s : Sense E i (i+1) (localNames i M) N D) (w₀ : Here E N w)
    (r : Row) (v : r ∈ pad :: B) : Actual E i M N D R ρ r.2 w W V A C :=
  ⟨u.shape,u.args,u.domain,u.answers,(certs s u.domain.typed w₀ B).mp u.collected r v⟩

theorem readAt (s : Interpretation E i M a π c G)
    (v : Branches E i W V A C (localNames i M))
    (h : TermAt E f (line (candidates i M) (queries i M)))
    (y₀ : Survey.Dates.Entries E i W A (candidates i M) y)
    (q₀ : Inquiry E i (i+1) M a π c (candidates i M) f R)
    (p₀ : Regular E i (i+1) (localNames i M) c.room G R)
    (h₀ : Env E i (localNames i M) ρ) (g : Inscribed E i M W A ρ)
    (w₀ : Here E c.room w)
    (b : Valid E i M a π p) (e : Step E i M a π p (c.entry w) σ)
    (z : Live E i M π p (bill i M W A f y B)) :
    Issued E i M c.room G R ρ B w W V A C := by
  let m := s.positions.actual w₀
  let x₀ := servesAt b.view v.base.small v.names h y₀.typed
  let t₀ := available b.view v B
  obtain ⟨hx,ht⟩ := splitMeet b x₀ t₀ z
  have d : TransitiveDomain E i (i+1) (localNames i M) c.room G (Outer.domain i M W A) ρ :=
    House.bundle s.names (s.lit b.origin.source) v h₀ g
  refine ⟨v,g,d,s.closed v h y₀ q₀ p₀ w₀ (e.force b m (liveForce b x₀ hx)),?_⟩
  exact (s.matrix (stamp B) (Recite.unitAt d.typed) w₀).mp
    (e.force b m (liveForce b t₀ ht))

end Folio
end VTree.Guard.Outer

end IIR.Mahlo

end

import IIR.Closure.Part08

set_option autoImplicit false

section
/-! 只问小码的原位付款，足以应对任意有发码证明的场和回投。反向由开放付款取实码。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {R₀ : Review X}

theorem presentOfScreen (u : Display E i d T b₀ l₀)
    (h : Form E W i) (k : TermAt E D (line W T))
    (v : screening i a b₀ D W B V A R₀ E id) :
    Present E i a T b₀ W B D V A R₀ := by
  intro Y L m x f r x₀ x₁ l
  obtain ⟨w,w₀,e⟩ := x₁
  let y₀ := use (h.wk r) (u.form.wk r) (k.pull r) w₀
  let c := Display.shuttle u r x₀ y₀ e.rev l
  let j := Copy.relink c.promote c.points l
  obtain ⟨t,t₀,u',v',z,q,q₀,b⟩ := v r w₀ j
  let g := use (h.wk r) (u.form.wk r) (k.pull r) t₀
  exact ⟨_,u',v',q,g,⟨_,t₀,g.same⟩,c.incoming z,q₀,b⟩

theorem screenOfPending (u : Display E i d T b₀ l₀)
    (h : Form E W i) (k : TermAt E D (line W T))
    (s : Form E A (i+1)) (q₀ : Refund E i a A R₀)
    (v : Pending E i a T b₀ W B D V A R₀) :
    screening i a b₀ D W B V A R₀ E id := by
  intro Y L m x f r x₀ l
  let b := use (h.wk r) (u.form.wk r) (k.pull r) x₀
  obtain ⟨y,t,z,q,y₀,⟨w,w₀,e⟩,p,j,g⟩ := v r b ⟨_,x₀,b.same⟩ l
  let a₀ := use (h.wk r) (u.form.wk r) (k.pull r) w₀
  let c := Display.shuttle u r y₀ a₀ e.rev (u.atLink r y₀)
  let p₀ := c.inherits p
  refine ⟨_,w₀,t,z,p₀,q,j,?_⟩
  have q₁ : Refund L i (a.to m) (A ∘ m) (after R₀ m) :=
    fun t => q₀ (r.comp t)
  exact localAnswer q₁ (s.wk r) (u.atSite r a₀) (l.obeys.compose p₀.link.obeys)
    j.typed (c.replay g)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 全体后继场上的履约条件在给定同一小域时可由原层小式表达。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

variable {R₀ : Review X}

def answered (i : Nat) (a : Field X) (T : Obj X) (b : Field (X × Term))
    (D W B V A : Obj X) (R₀ : Review X) : Question X :=
  fun L m => Pending L i (a.to m) (T ∘ m) (b.to (changed m))
    (W ∘ m) (B ∘ m) (D ∘ m) (V ∘ m) (A ∘ m) (after R₀ m)

theorem byScreening (u : Display E i d T b₀ l₀)
    (h : Form E W i) (k : TermAt E D (line W T))
    (s : Form E A (i+1)) (q : Refund E i a A R₀)
    (p : Say E i (screening i a b₀ D W B V A R₀))
    (v : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
      Present L i (a.to m) (T ∘ m) (b₀.to (changed m))
       (W ∘ m) (B ∘ m) (D ∘ m) (V ∘ m) (A ∘ m) (after R₀ m) →
      answered i a T b₀ D W B V A R₀ L m) :
    Say E i (answered i a T b₀ D W B V A R₀) := by
  refine p.congr ?_
  intro Y L m r
  have q' : Refund L i (a.to m) (A ∘ m) (after R₀ m) :=
    fun t => q (r.comp t)
  constructor
  · intro y
    refine v r ?_
    intro Z K n x f l x₀ x₁ b
    exact presentOfScreen (u.pull r) (h.wk r) (k.pull r) (R₀:=after R₀ m)
      y l x₀ x₁ b
  · intro y Z K n x f l x₀ b
    exact screenOfPending (u.pull r) (h.wk r) (k.pull r) (s.wk r) q'
      y l x₀ b

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在带小域的真实场中，即使终结判据需要任意大后继的全体重读，仍可在原层形成。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

theorem Logbook.answerAt {J₀ : Obj X} (c : Logbook E i M a π T b₀ l₀ W B J₀ C D R)
    (v : Projection E i a d σ) (k : Cabinet E i W B V A)
    (t : TermAt E f (question i M A)) (p : Scoped E i M W V C A f)
    (u : Fits E d.room i H) (w : Travels E d.room H) :
    Say E i (answered i d T b₀ D W B V A (submit i M (raw σ π) H A f)) := by
  let j := c.original.compose v.view
  have q : Refund E i d A (submit i M (raw σ π) H A f) :=
    (Registering.basis j k.data t).refund u w
  have s := smallScreening k c.display c.ages j v.dst t u
  refine byScreening c.display c.names.base.small c.ages k.data q s ?_
  intro Y L m r z Z K n x g h x₀ x₁ a₀
  let b := c.pull r
  exact normalize b.alerts b.blocks b.original (v.pull r) (k.data.wk r)
    (t.pull r) (p.pull r) (u.pull r) (w.pull r) z h x₀ x₁ a₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 申请表只用一条小函数。函数的输入和输出分别是候选地址与守卫地址。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering
open Place.Registry (pad up forget)

def deck (i : Nat) (W : Obj X) := pad i (i+1) W
def printCard (i : Nat) (W : Obj X) := abs (up i (i+1) (next W) Prod.snd)
def issue (i : Nat) (W C f : Obj X) := spread i (i+1) W (moves C f)

namespace Basis
variable (s : Basis E i W B)
include s

theorem menuType : Cabinet E i W B (printCard i W) (deck i W) := by
  let t := s.small
  let v := (timesForm t (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ _))
  exact ⟨s,v,funLam t v (Place.Registry.plus (j:=i+1) (t.wk t.drop) t.var)⟩

theorem printBeta (u : TermAt E x W) :
    EqAt E (act (printCard i W) x) (up i (i+1) W x) (deck i W) :=
  Script.beta s.small (s.menuType.data.wk s.small.drop)
    (Place.Registry.plus (j:=i+1) (s.small.wk s.small.drop) s.small.var) u

end Basis

namespace Branches
variable (c : Branches E i W B A C (localNames i M))
include c

theorem issueAt (r : TermAt E f (line W W)) :
    TermAt E (issue i W C f) (question i M (deck i W)) :=
  let h := c.base.small
  spreadAt h c.form (VTree.compose h h c.form c.expr r)

theorem issueBeta (r : TermAt E f (line W W)) (x₀ : TermAt E x (deck i W)) :
    EqAt E (act (issue i W C f) x)
      (act C (act f (forget i (i+1) W x))) (localNames i M) := by
  let k := c.base.small
  let y := project k (one E (i+1)) x₀
  let v := VTree.compose k k c.form c.expr r
  exact (spreadBeta k c.form v x₀).thenEq (composeBeta k k c.form c.expr r y)

theorem isScoped (r : TermAt E f (line W W)) :
    Scoped E i M W (printCard i W) C (deck i W) (issue i W C f) := by
  intro Y L m x u x₀ _
  let v := c.pull u
  let h := v.base.small
  let y := project h (one L (i+1)) x₀
  exact ⟨_,use h h (r.pull u) y, (v.issueBeta (r.pull u) x₀).rev⟩

end Branches
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 登记年龄的终结判据。对所有已登年龄和回投的量化保留，且允许任意后到的原场。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def claim (i : Nat) (M : Room X) (π H : Row X) (W C f : Obj X) : Review X :=
  submit i M π H (deck i W) (issue i W C f)

def last (i : Nat) (M : Room X) (a : Field X) (π H : Row X)
    (T : Obj X) (b : Field (X × Term)) (W B C D f : Obj X) : Question X :=
  answered i a T b D W B (printCard i W) (deck i W) (claim i M π H W C f)

theorem Logbook.terminal (c : Logbook E i M a π T b₀ l₀ W B A C D R)
    (p : Projection E i a d σ) (z : TermAt E f (line W W))
    (h : Fits E d.room i H) (w : Travels E d.room H) :
    Say E i (last i M d (raw σ π) H T b₀ W B C D f) :=
  c.answerAt p c.names.base.menuType (c.names.toBranches.issueAt z)
    (c.names.toBranches.isScoped z) h w

theorem Logbook.fromHere (c : Logbook E i M a π T b₀ l₀ W B A C D R)
    (p : Projection E i a d σ) (z : TermAt E f (line W W))
    (h : Fits E d.room i H) (w : Travels E d.room H)
    (v : Present E i d T b₀ W B D (printCard i W) (deck i W)
      (claim i M (raw σ π) H W C f)) :
    last i M d (raw σ π) H T b₀ W B C D f E id := by
  intro Y L m x g r x₀ x₁ s
  exact normalize c.alerts c.blocks c.original p c.names.base.menuType.data
    (c.names.toBranches.issueAt z) (c.names.toBranches.isScoped z)
    h w v r x₀ x₁ s

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一小域的登记增加任意一元、二元问题程序。登记参数限于原输入栏中有地址者。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

theorem Code.unary {U : Obj X}
    (p : Port E i O U A u) (q : Port E i O (localNames i M) C v)
    (r : TermAt E f (line U (localNames i M))) :
    Code E i O (fun L m W y =>
      Scoped L i (M.to m) W (answers (A ∘ m) y) (answers (C ∘ m) y) (U ∘ m) (f ∘ m)) := by
  let k := p.target
  let z := use (p.target.wk k.drop) (q.target.wk k.drop) (r.pull k.drop) k.var
  let b := Code.prev p (Code.birth (q.pull k.drop) z)
  refine b.deduce ?_
  intro Y L m W y _ _ e Z K n x a₀ x₀ j
  exact e a₀ x₀ j

def ScopedPair (E : Base X) (i : Nat) (M : Room X) (W V B C U F f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (U ∘ m) → Hull.Has L (U ∘ m) (W ∘ m) (V ∘ m) x →
      Scoped L i (M.to m) (W ∘ m) (B ∘ m) (C ∘ m) (F ∘ m) (act (f ∘ m) x)

theorem ScopedPair.pull {U : Obj X} (h : ScopedPair E i M W V B C U F f) (r : Arrow L E m) :
    ScopedPair L i (M.to m) (W ∘ m) (V ∘ m) (B ∘ m) (C ∘ m) (U ∘ m) (F ∘ m) (f ∘ m) :=
  fun h₀ => h (r.comp h₀)

theorem Code.binary {U : Obj X}
    (p : Port E i O U A u) (v₀ : Port E i O F B w)
    (q : Port E i O (localNames i M) C v)
    (r : TermAt E f (line U (line F (localNames i M)))) :
    Code E i O (fun L m W y =>
      ScopedPair L i (M.to m) W (answers (A ∘ m) y) (answers (B ∘ m) y)
        (answers (C ∘ m) y) (U ∘ m) (F ∘ m) (f ∘ m)) := by
  let k := p.target
  let a := (funSpace v₀.target q.target).level (Nat.max_self _)
  let z := use (p.target.wk k.drop) (a.wk k.drop) (r.pull k.drop) k.var
  let b := Code.prev p (Code.unary (M:=M.to Prod.fst) (v₀.pull k.drop) (q.pull k.drop) z)
  refine b.deduce ?_
  intro Y L m W y _ _ e Z K n x a₀ x₀ j
  exact e a₀ x₀ j

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从开放元的逐项登记取同层程序和逐点判断计算式。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

structure Compressed (E : Base X) (W F A C f g : Obj X) : Prop where
  small : TermAt E g (line W W)
  agrees : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m → TermAt L x (W ∘ m) →
    EqAt L (act (C ∘ m) (act (g ∘ m) x)) (act (f ∘ m) (act (A ∘ m) x)) (F ∘ m)

theorem Scoped.obtainSmall {U : Obj X}
    (l : Scoped E i M W A C U f) (k : Form E W i)
    (s : Form E U (i+1)) (t : Form E (localNames i M) (i+1))
    (n : TermAt E A (line W U)) (b : TermAt E C (line W (localNames i M))) :
    ∃ g, Compressed E W (localNames i M) A C f g := by
  let z := use (k.wk k.drop) (s.wk k.drop) (n.pull k.drop) k.var
  obtain ⟨j,j₀,j₁⟩ := l k.drop z ⟨_,k.var,z.same⟩
  let v := funLam k k j₀
  refine ⟨_,v,?_⟩
  intro Y L m x r x₀
  let w := k.wk r
  let q := Script.beta w ((k.wk k.drop).wk (r.pair k)) (j₀.pull (r.pair k)) x₀
  exact (arrowEq w (t.wk r) (b.pull r).same (use w w (v.pull r) x₀) q).thenEq
    (j₁.pull (Mahlo.along r k x₀))

theorem Branches.obtainUnary (s : Branches E i W B A C (localNames i M))
    (l : Scoped E i M W A C (Name i (localNames i M)) f) :
    ∃ g, Compressed E W (localNames i M) A C f g :=
  l.obtainSmall s.base.small (VTree.names s.form) s.form s.names s.expr

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 两份登记问题的合并，可用任意两参构造原式。无需在小域对程序判等。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def Agrees (E : Base X) (W C v f g z F : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (W ∘ m) →
      EqAt L (act (C ∘ m) (act (z ∘ m) x))
        (act (act (v ∘ m) (act (C ∘ m) (act (f ∘ m) x)))
          (act (C ∘ m) (act (g ∘ m) x))) (F ∘ m)

theorem Branches.pairAt (s : Branches E i W B A C (localNames i M))
    (l : ScopedPair E i M W C C C (localNames i M) (localNames i M) v)
    (x₀ : TermAt E f (line W W)) (y₀ : TermAt E g (line W W)) :
    ∃ z, TermAt E z (line W W) ∧ Agrees E W C v f g z (localNames i M) := by
  let k := s.base.small
  let u := k.wk k.drop
  let t := s.form.wk k.drop
  let a := use u u (x₀.pull k.drop) k.var
  let b := use u u (y₀.pull k.drop) k.var
  let j := use u t (s.expr.pull k.drop) a
  let p := use u t (s.expr.pull k.drop) b
  obtain ⟨h,h₀,h₁⟩ := l k.drop j ⟨_,a,j.same⟩ (.refl _) p ⟨_,b,p.same⟩
  let q := funLam k k h₀
  refine ⟨_,q,?_⟩
  intro Y L m x r x₁
  let w := k.wk r
  let e := Script.beta w ((k.wk k.drop).wk (r.pair k)) (h₀.pull (r.pair k)) x₁
  exact (arrowEq w (s.form.wk r) (s.expr.pull r).same (use w w (q.pull r) x₁) e).thenEq
    (h₁.pull (Mahlo.along r k x₁))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 所有已登记年龄的世界宽度、道路和原场覆盖的成员型均在本层分枝栏有实地址。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def Costs (E : Base X) (i : Nat) (a : Field X) (W B : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j v : Obj Y},
    Arrow L E m → TermAt L j (a.cases.ix ∘ m) → Here L (a.room.to m) v →
      Internal L i (W ∘ m) (B ∘ m) (cell (a.cases.hits ∘ m) j v)

def Roadmap (E : Base X) (i : Nat) (T : Obj X) (d : Field (X × Term)) (W B D : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
      Internal L i (W ∘ m) (B ∘ m) (component d m x).room.pt ∧
      ∀ {u v}, Here L (component d m x).room u → Here L (component d m x).room v →
        Internal L i (W ∘ m) (B ∘ m) (cell (component d m x).room.rel u v)

theorem Costs.pull (p : Costs E i a W B) (r : Arrow L E m) :
    Costs L i (a.to m) (W ∘ m) (B ∘ m) :=
  fun t => p (r.comp t)
theorem Roadmap.pull (p : Roadmap E i T b₀ W B D) (r : Arrow L E m) :
    Roadmap L i (T ∘ m) (b₀.to (changed m)) (W ∘ m) (B ∘ m) (D ∘ m) :=
  fun t => p (r.comp t)

theorem Code.costs (q : Port E i O (hold (U i)) B u) (h : InOrder E i a) :
    Code E i O (fun L m W y =>
      Costs L i (a.to m) W (answers (B ∘ m) y)) := by
  let k := h.quoted.bearing
  let v := h.site.points.wk k.drop
  let r := k.drop.comp v.drop
  let z := h.quoted.prices r (k.var.pull v.drop) v.var
  let b := Code.input q.big k (Code.input (q.big.wk k.drop) v (Code.birth (q.pull r) z))
  refine b.deduce ?_
  intro Y L m W y _ _ e Z K n j v h j₀ v₀
  exact e h j₀ v₀

theorem Code.roads (q : Port E i O (hold (U i)) B u) (p : Port E i O T D v)
    (h : Display E i a T b₀ l₀) :
    Code E i O (fun L m W y =>
      Roadmap L i (T ∘ m) (b₀.to (changed m)) W (answers (B ∘ m) y) (answers (D ∘ m) y)) := by
  let k := h.form
  let v := h.read.site.points
  let w := v.wk v.drop
  let r := v.drop.comp w.drop
  let z := h.read.site.passage r (v.var.pull w.drop) w.var
  let a₀ := q.big.wk k.drop
  let j := q.pull k.drop
  let b := Code.input a₀ v (Code.input (a₀.wk v.drop) w (Code.birth (j.pull r) z))
  let c := Code.prev p (Code.both a₀ (Code.birth j v) b)
  refine c.deduce ?_
  intro Y L m W y _ _ e Z K n x h x₀ a₁
  obtain ⟨u,j⟩ := e h x₀ a₁
  exact ⟨u,fun w v => j w v⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 每个已登记年龄在所有实际回投上，对每个已登记守卫的读数都有本层分枝码。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

def Readable (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Row X)
    (T : Obj X) (b : Field (X × Term)) (W B C D : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u t f v : Obj Y},
    Arrow L E m → TermAt L u (localNames i (M.to m)) →
    Hull.Has L (localNames i (M.to m)) (W ∘ m) (C ∘ m) u →
    TermAt L t (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) t →
    Link L i (a.to m) (component b m t) f → Here L (component b m t).room v →
      Internal L i (W ∘ m) (B ∘ m)
        (atW (meaning i (M.to m) (component b m t).room (raw (eval f) (π ∘ m)) u) v)

theorem Readable.pull (z : Readable E i M a π T b₀ W B C D) (r : Arrow L E m) :
    Readable L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (B ∘ m) (C ∘ m) (D ∘ m) := fun h => z (r.comp h)

theorem Code.readHere (h : Port E i O (hold (U i)) B w)
    (s : Ground E i d) (t : InOrder E i a) (u : View E i i M a.room π)
    (z : TermAt E x (localNames i M)) :
    Code E i O (fun L m W y =>
      ∀ {f v}, Link L i (a.to m) (d.to m) f → Here L (d.room.to m) v →
      Internal L i W (answers (B ∘ m) y)
        (atW (meaning i (M.to m) (d.room.to m) (raw (eval f) (π ∘ m)) (x ∘ m)) v)) := by
  let P : Request X := fun L m f W y =>
    ∀ {v}, Here L (d.room.to m) v →
      Internal L i W (answers (B ∘ m) y)
        (atW (meaning i (M.to m) (d.room.to m) (raw (eval f) (π ∘ m)) (x ∘ m)) v)
  suffices v : Code E i O (fun L m W y => ∀ {f}, Link L i (a.to m) (d.to m) f → P L m f W y) from by
    refine v.deduce ?_
    intro Y L m W y _ _ e f t j k
    exact e (.refl _) j k
  apply Code.via (P:=P) h.big t s
  intro Y L m f r k
  let j := (s.pull r).site.points
  let view := (u.pull r).compose k.obeys.view
  let g := (fixed (Guard.along (view.pull j.drop)) (z.pull (r.comp j.drop))).typed.use j.var
  exact Code.input (h.big.wk r) j (Code.birth (h.pull (r.comp j.drop)) g)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 小域对全部实际回投的读数及登记年龄的开销封闭。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {W D V T : Obj X} {b c : Field X} {b₀ : Field (X × Term)} {l₀ : Family X}

namespace Dates
open Grove
variable {h p : Family X}

variable {R : Rate X}
open Guard
variable {F O : Obj X}
open Registering

theorem Slots.allRead (p : Slots E i O (localNames i M) T B A C D)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W y =>
      Readable L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      W (answers (B ∘ m) y) (answers (C ∘ m) y) (answers (D ∘ m) y)) := by
  obtain ⟨_,q⟩ := p.branch
  obtain ⟨_,j⟩ := p.entry
  obtain ⟨_,v⟩ := p.whenAt
  let s := j.target
  let d := v.target.wk s.drop
  let r := s.drop.comp d.drop
  let c := Code.readHere (q.pull r) (h.atSite r d.var) (t.pull r) (u.pull r) (s.var.pull d.drop)
  refine (Code.prev j (Code.prev (v.pull s.drop) c)).deduce ?_
  intro Y L m W y _ _ e Z K n u t f z a₀ u₀ u₁ t₀ t₁ f₀ z₀
  exact e a₀ u₀ u₁ t₀ t₁ f₀ z₀

structure Charges (E : Base X) (i : Nat) (M : Room X) (a : Field X) (π : Row X)
    (T : Obj X) (b : Field (X × Term)) (W B C D : Obj X) : Prop where
  costs : Costs E i a W B
  roads : Roadmap E i T b W B D
  reads : Readable E i M a π T b W B C D

theorem Charges.pull (c : Charges E i M a π T b₀ W B C D) (r : Arrow L E m) :
    Charges L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (B ∘ m) (C ∘ m) (D ∘ m) :=
  ⟨Costs.pull c.costs r,Roadmap.pull c.roads r,Readable.pull c.reads r⟩

theorem Slots.charges (p : Slots E i O (localNames i M) T B A C D)
    (h : Display E i a T b₀ l₀) (t : InOrder E i a) (u : View E i i M a.room π) :
    Code E i O (fun L m W y =>
      Charges L i (M.to m) (a.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
        W (answers (B ∘ m) y) (answers (C ∘ m) y) (answers (D ∘ m) y)) := by
  obtain ⟨_,q⟩ := p.branch
  obtain ⟨_,v⟩ := p.whenAt
  let k := Code.both p.output (Code.costs q t) (Code.roads q v h)
  refine (Code.both p.output k (p.allRead h t u)).deduce ?_
  intro Y L m W y _ _ e
  obtain ⟨⟨a,b⟩,c⟩ := e (.refl _)
  exact ⟨a,b,c⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

import IIR.Closure.Part01

set_option autoImplicit false

section
/-! 所有已登记的分枝宽度上，任意逐项登记的守卫族和名字族都可造新名。
    携两份整族判断相等，不要求取同一向量的两种投影。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

/-- 任意新语境里的重组。 -/
structure Album (E : Base X) (i : Nat) (W B A C F : Obj X) : Prop
    extends Branches E i W B A C F where
  bundle : ∀ {Y : Type} {L : Base Y} {m : Y → X} {J f g : Obj Y},
    Arrow L E m → (k : Form L J i) → Internal L i (W ∘ m) (B ∘ m) J →
      TermAt L f (line J (F ∘ m)) → Hull.Each k (F ∘ m) (W ∘ m) (C ∘ m) f →
      TermAt L g (line J (Name i (F ∘ m))) →
      Hull.Each k (Name i (F ∘ m)) (W ∘ m) (A ∘ m) g →
      Hull.Has L (Name i (F ∘ m)) (W ∘ m) (A ∘ m) (node i (F ∘ m) J f g)

theorem Album.pull (p : Album E i W B A C F) (r : Arrow L E m) :
    Album L i (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (F ∘ m) :=
  ⟨p.toBranches.pull r,fun a => p.bundle (r.comp a)⟩

theorem Slots.album (p : Slots E i O F T B A C D) :
    Code E i O (fun L m W v =>
      Album L i W (answers (B ∘ m) v) (answers (A ∘ m) v) (answers (C ∘ m) v) (F ∘ m)) := by
  obtain ⟨_,k⟩ := p.branch
  obtain ⟨_,h⟩ := p.title
  obtain ⟨_,q⟩ := p.entry
  let a := q.target
  let r := k.target.drop
  have j : Form k.target.bind Prod.snd i := k.target.var
  let b := Hull.famTy (a.wk r) j
  let e := Hull.famTy (h.target.wk (r.comp b.drop)) (j.wk b.drop)
  let d := (r.comp b.drop).comp e.drop
  let t := make (a.wk d) (j.wk (b.drop.comp e.drop))
    (b.var.pull e.drop) e.var
  let y := Code.prev k (Code.many (q.pull r) j
    (Code.many (h.pull (r.comp b.drop)) (j.wk b.drop) (Code.birth (h.pull d) t)))
  refine (Code.both h.big p.branches y).deduce ?_
  intro Y L m W v u x g₀
  exact ⟨(g₀ (.refl _)).1,fun s t₀ b₀ f₀ f₁ g₀' g₁ =>
    (g₀ s).2 t₀ b₀ t₀ f₀ f₁ t₀ g₀' g₁⟩
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 名单的实际宽度和任一实际条目作为同一签名的输出保留。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

theorem Code.record (k : Port E i O (hold (U i)) B u) (a₀ : Port E i O F A v)
    (h : Ready E i F t) :
    Code E i O (fun L m W v =>
      Recorded L i W (answers (B ∘ m) v) (answers (A ∘ m) v)
        (F ∘ m) (t ∘ m)) := by
  let h₀ := VTree.arity a₀.target h
  let r := h₀.drop
  let d := Code.input k.big h₀
    (Code.birth (a₀.pull r) (Menu.itemAt (a₀.target.wk r) (h.pull r) h₀.var))
  refine (Code.both k.big (Code.birth k h₀) d).deduce ?_
  intro Y L m W D r _ H
  refine ⟨h.pull r,(H (.refl _)).1,?_⟩
  intro Z K l j e j₀
  exact (H e).2 j₀

/-- 同一程序可以接任意实际有效的小参数。只要求在该参数的真实语境给出后继。 -/
theorem Code.onDemand {P : Postcondition X} (o : Form E O (i+1))
    (h : Say E i Q)
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m → Q L m →
      Code L i (O ∘ m) (fun K n => P K (m ∘ n))) :
    Code E i O (fun L m W D => Q L m → P L m W D) := by
  obtain ⟨b,d⟩ := h
  let u := q d.form.drop ((d.read d.form.drop).mp ⟨_,d.form.var⟩)
  refine (Code.input o d.form u).deduce ?_
  intro Y L m W v r _ t h₀
  obtain ⟨_,j⟩ := (d.read r).mpr h₀
  exact t (.refl _) j

abbrev Request (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Obj Y → Obj Y → Obj Y → Prop

theorem Code.via {P : Request X} (o : Form E O (i+1))
    (s : InOrder E i a) (t : Ground E i d)
    (q : ∀ {Y : Type} {L : Base Y} {m : Y → X} {f : Obj Y}, Arrow L E m →
       Link L i (a.to m) (d.to m) f →
       Code L i (O ∘ m) (fun K n => P K (m ∘ n) (f ∘ n))) :
    Code E i O (fun L m W D =>
      ∀ {f}, Link L i (a.to m) (d.to m) f → P L m f W D) := by
  let h := (funSpace t.site.points s.site.points).level (Nat.max_self i)
  let r := h.drop
  let h₀ := inspectLink (s.pull r) (d := d.to Prod.fst)
    ⟨(t.name.pull r),(t.legends.pull r)⟩ h.var
  let u := Code.onDemand (P := fun L m => P L (Prod.fst ∘ m) (Prod.snd ∘ m))
    (o.wk r) h₀ (fun e k => q (r.comp e) k.2)
  refine (Code.input o h u).deduce ?_
  intro Y L m W v d₀ _ w f z
  exact w (.refl _) z.term ⟨t.pull d₀,z⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在共同输出中保存一次实际后继场。读取时只需实际解码的副本保留性。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

variable {O D W T : Obj X} {l₀ : Family X} {b₀ : Field (X × Term)}

def changed (m : Y → X) : Y × Term → X × Term := fun z => (m z.1,z.2)
theorem Display.pull (h : Display E i a T b₀ l₀) (r : Arrow L E m) :
    Display L i (a.to m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ (changed m)) :=
  ⟨h.form.wk r,h.read.pull (r.pair h.form),h.over.pull (r.pair h.form),
    fun s => h.embed (r.comp s)⟩
theorem Display.atSite (h : Display E i a T b₀ l₀)
    {x' : Obj Y} (r : Arrow L E m) (x₀ : TermAt L x' (T ∘ m)) :
    Ground L i (component b₀ m x') := h.read.pull (along r h.form x₀)
theorem Display.atLink (h : Display E i a T b₀ l₀)
    {x' : Obj Y} (r : Arrow L E m) (x₀ : TermAt L x' (T ∘ m)) :
    Link L i (a.to m) (component b₀ m x') (index l₀ m x') :=
  h.over.pull (along r h.form x₀)

namespace Dates

def Stored (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b : Field (X × Term)) (l : Family X) (W D : Obj X) (e : Field X) (f : Obj X) :=
  ∃ x, TermAt E x T ∧ Hull.Has E T W D x ∧
    ∀ {Y : Type} {L : Base Y} {m : Y → X} {y : Obj Y},
      Arrow L E m → TermAt L y (T ∘ m) → EqAt L (x ∘ m) y (T ∘ m) →
        Copy L i (a.to m) (e.to m) (component b m y) (f ∘ m) (index l m y)

theorem Stored.pull (k : Stored E i a T b₀ l₀ W D e f) (r : Arrow L E m) :
    Stored L i (a.to m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m)
      (W ∘ m) (D ∘ m) (e.to m) (f ∘ m) := by
  obtain ⟨_,t,⟨_,x₀,c⟩,u⟩ := k
  exact ⟨_,t.pull r,⟨_,x₀.pull r,c.pull r⟩,fun v => u (r.comp v)⟩

theorem Code.adopt (t : Port E i O T D u)
    (p : Display E i a T b₀ l₀) (g₀ : Ground E i e) (l : Link E i a e f) :
    Code E i O (fun L m W v =>
      Stored L i (a.to m) (T ∘ m) (b₀.to (changed m)) (l₀ ∘ changed m) W
        (answers (D ∘ m) v) (e.to m) (f ∘ m)) := by
  obtain ⟨_,x₀,k⟩ := p.embed (.refl _) g₀ l
  refine (Code.birth t x₀).deduce ?_
  intro Y L m W v r _ H
  exact ⟨_,x₀.pull r,H (.refl _),fun y => k (r.comp y)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 已在大场实收的当前请求，连应答的后继场、名单宽度与每个条目一起登记。
    登记不改变原有以后所有投影上履约的内容。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

def Issued (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B D A F : Obj X)
    (c : Field X) (f : Obj X) (R : Review X) : Prop :=
  ∃ y u v t, TermAt E y T ∧ Hull.Has E T W D y ∧
    Act E i a c (component d id y) F R f (index l id y) u v t ∧
    Recorded E i W B A F t

theorem Code.issue {R : Review X} (k : Port E i O (hold (U i)) B u)
    (b₀ : Port E i O T D v) (c₀ : Port E i O F A w)
    (p : Display E i a T d₀ o) (d₁ : Ground E i d) (l : Link E i a d f)
    (r : due i a F R E id) :
    Code E i O (fun L m W y =>
      Issued L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W (answers (B ∘ m) y) (answers (D ∘ m) y) (answers (A ∘ m) y) (F ∘ m) (d.to m)
        (f ∘ m) (after R m)) := by
  obtain ⟨e,g,_,_,_,h,b,t⟩ := response d₁ l r
  refine (Code.both k.big (Code.adopt b₀ p h b) (Code.record k c₀ t.menu)).deduce ?_
  intro Y L m W y η _ H
  obtain ⟨⟨_,x₀,q,z⟩,u⟩ := H (.refl _)
  exact ⟨_,_,_,_,x₀,q,(t.pull η).copy (z (.refl _) x₀ x₀.same),u⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一签名能对每个后到的实场、每个返回原场的实投影和每个后到的实名字应答。
    输入是原母场对整个名字型上的外部任务逐个收妥。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

theorem Code.process {R : Review X} (k : Port E i O (hold (U i)) B u)
    (b₀ : Port E i O T D v) (c₀ : Port E i O F A w)
    (p : Display E i a T d₀ o) (s₀ : InOrder E i a) (d₁ : Ground E i d)
    (r : due i a F R E id) :
    Code E i O (fun L m W y =>
      ∀ {f}, Link L i (a.to m) (d.to m) f →
      Issued L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W (answers (B ∘ m) y) (answers (D ∘ m) y) (answers (A ∘ m) y) (F ∘ m) (d.to m)
        f (after R m)) := by
  apply Code.via (P := fun L m f W y =>
      Issued L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W (answers (B ∘ m) y) (answers (D ∘ m) y) (answers (A ∘ m) y) (F ∘ m) (d.to m)
        f (after R m)) k.big s₀ d₁
  intro Y L m f η q
  have h : due i (a.to m) (F ∘ m) (after R m) L id := by
    intro Z K n c g ν
    exact r (η.comp ν)
  exact Code.issue (k.pull η) (b₀.pull η) (c₀.pull η)
    (p.pull η) (d₁.pull η) q h

def Service (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B D A F : Obj X) (R : Rate X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j x f : Obj Y}, Arrow L E m →
    TermAt L j (F ∘ m) → Hull.Has L (F ∘ m) (W ∘ m) (A ∘ m) j →
    TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component d m x) f →
    Issued L i (a.to m) (T ∘ m) (d.to (changed m)) (l ∘ changed m)
      (W ∘ m) (B ∘ m) (D ∘ m) (A ∘ m) (F ∘ m) (component d m x)
      f (task R m j)

def rateAt (R : Rate X) (m : Y → X) : Rate Y := fun K n => R K (m ∘ n)

theorem Code.service (k : Port E i O (hold (U i)) B u)
    (b₀ : Port E i O T D v) (c₀ : Port E i O F A w)
    (p : Display E i a T d₀ o) (s₀ : InOrder E i a)
    (r : Team E i a F F R) :
    Code E i O (fun L m W y =>
      Service L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W (answers (B ∘ m) y) (answers (D ∘ m) y) (answers (A ∘ m) y) (F ∘ m)
        (rateAt R m)) := by
  let h := c₀.target
  let t := b₀.target.wk h.drop
  let η := h.drop.comp t.drop
  let j := h.var.pull t.drop
  let g := Code.process (k.pull η) (b₀.pull η) (c₀.pull η) (p.pull η) (s₀.pull η)
    (p.atSite η t.var) (r η j)
  refine (Code.prev c₀ (Code.prev (b₀.pull h.drop) g)).deduce ?_
  intro Y L m W y _ _ u₀ Z K n j x f z j₀ j₁ x₀ x₁ v₀
  exact u₀ z j₀ j₁ x₀ x₁ v₀

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 域内四组数据的第一次同时构造。真实任务问到任一场及其任一投影后，
    下一个场与名单全部在原小层保留。没有要求对未发生的后继场先给小码。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

variable {F : Obj X}

structure RegisterList (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W B A C D F : Obj X) (R : Rate X) : Prop where
  home : Ground E i a
  display : Display E i a T d l
  ages : TermAt E D (line W T)
  names : Album E i W B A C F
  start : Stored E i a T d l W D a (graph unitRow)
  serve : Service E i a T d l W B D A (Name i F) R

theorem RegisterList.pull (h : RegisterList E i a T d₀ o W B A C D F R) (r : Arrow L E m) :
    RegisterList L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
      (W ∘ m) (B ∘ m) (A ∘ m) (C ∘ m) (D ∘ m) (F ∘ m) (rateAt R m) :=
  ⟨h.home.pull r,h.display.pull r,h.ages.pull r,h.names.pull r,h.start.pull r,
    fun s => h.serve (r.comp s)⟩

theorem Slots.roster (p : Slots E i O F T B A C D) (k : Display E i a T d₀ o)
    (s₀ : Ground E i a) (r : Team E i a (Name i F) (Name i F) R) :
    Code E i O (fun L m W y =>
      RegisterList L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
        W (answers (B ∘ m) y) (answers (A ∘ m) y) (answers (C ∘ m) y) (answers (D ∘ m) y)
        (F ∘ m) (rateAt R m)) := by
  obtain ⟨_,a₀⟩ := p.branch
  obtain ⟨_,j⟩ := p.title
  obtain ⟨_,l⟩ := p.whenAt
  let g := Code.service a₀ l j k s₀.toInOrder r
  let h := Code.adopt l k s₀ (.unit s₀.toInOrder)
  refine (Code.both p.output p.album (Code.both p.output h g)).deduce ?_
  intro Y L m W v u S g₀
  obtain ⟨b,c,d⟩ := g₀ (.refl _)
  exact ⟨s₀.pull u,k.pull u,((l.pull u).projected S).readout,b,c,d⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 编译合并场时不在对象语言里量化“判断相等”。只把三项密集性当作小层的条件。
    以后获得其证据时就能读回先前登记的场及三项真实覆盖。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ c : Cases X} {I₀ : Obj X}

def Enclosed (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (l : Family X) (W D : Obj X) (M : Room X) (c₁ c₂ c₃ : Cases X) :=
  Founded E M c₁ → Founded E M c₂ → Founded E M c₃ →
    ∃ c, Ground E i ⟨M,c⟩ ∧ Refines E M c₁ c ∧ Refines E M c₂ c ∧ Refines E M c₃ c ∧
      ∀ {f}, Link E i a ⟨M,c⟩ f → Stored E i a T d l W D ⟨M,c⟩ f

theorem Code.enclose (p : Port E i O T D f)
    (h : Display E i a T d₀ o) (a₀ : InOrder E i a)
    (q : MarkedRoom E i M) (s : Site E i M) (u : Registry E i M c₁)
    (v : Registry E i M c₂) (w : Registry E i M c₃) :
    Code E i O (fun L m W y =>
      Enclosed L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m) W
        (answers (D ∘ m) y) (M.to m) (c₁.to m) (c₂.to m) (c₃.to m)) := by
  let b := (askCover s u).pair ((askCover s v).pair (askCover s w))
  let j : Postcondition X := fun L m W y =>
    ∃ c, Ground L i ⟨M.to m,c⟩ ∧ Refines L (M.to m) (c₁.to m) c ∧
      Refines L (M.to m) (c₂.to m) c ∧ Refines L (M.to m) (c₃.to m) c ∧
      ∀ {t}, Link L i (a.to m) ⟨M.to m,c⟩ t →
        Stored L i (a.to m) (T ∘ m) (d₀.to (changed m)) (o ∘ changed m)
          W (answers (D ∘ m) y) ⟨M.to m,c⟩ t
  have z : Code E i O (fun L m W y =>
      (Survey.law M c₁ L m ∧ Survey.law M c₂ L m ∧ Survey.law M c₃ L m) → j L m W y) := by
    apply Code.onDemand (P := j) p.big b
    intro Y L m r h₀
    let b₀ := s.pull r
    obtain ⟨c,t,y,k₀,k₁,k₂⟩ := Bank.three ⟨b₀,u.pull r,h₀.1⟩
      ⟨b₀,v.pull r,h₀.2.1⟩ ⟨b₀,w.pull r,h₀.2.2⟩
    have g : Ground L i ⟨M.to m,c⟩ := ⟨t.order,q.pull r,y⟩
    let k : Request Y := fun K n f W z =>
      Stored K i (a.to (m ∘ n)) (T ∘ m ∘ n) (d₀.to (changed (m ∘ n))) (o ∘ changed (m ∘ n))
        W (answers (D ∘ m ∘ n) z) ⟨M.to (m ∘ n),c.to n⟩ f
    have u₀ := Code.via (P := k) (p.big.wk r) (a₀.pull r) g (fun d l =>
      Code.adopt (p.pull (r.comp d)) (h.pull (r.comp d)) (g.pull d) l)
    refine u₀.deduce ?_
    intro Z K n W z e _ u
    exact ⟨_,g.pull e,Refines.under k₀ e,Refines.under k₁ e,Refines.under k₂ e,
      fun l => u (.refl _) l⟩
  exact z.deduce fun _ _ u₀ b₀ b₁ b₂ => u₀ (.refl _) ⟨b₀,b₁,b₂⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 尚无首场相等证据或逐次真应答时，先表达调度场的移动与停止。
    其余保真、回退、应答等只在真正采用这座场时验证。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

structure Circuit (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) : Prop where
  home : Ground E i a
  small : Form E V i
  read : Ground small.bind i b
  over : Link small.bind i (a.to Prod.fst) b k

namespace Circuit
variable (c : Circuit E i a V d₀ o)
include c

theorem pull (r : Arrow L E m) :
    Circuit L i (a.to m) (V ∘ m) (d₀.to (changed m)) (o ∘ changed m) :=
  ⟨c.home.pull r,c.small.wk r,c.read.pull (r.pair c.small),c.over.pull (r.pair c.small)⟩

theorem pairing : Grove.Pairing E i (Office.all i V d₀) V d₀.room.pt :=
  Parcel.pairing c.small c.read.site.points

theorem seats {x : Obj Y} (r : Arrow L E m) (t : TermAt L x (Office.all i V d₀ ∘ m)) :
    Chosen L i (a.to m) (address i V d₀ o m x) :=
  let u := c.pairing.pull r
  ⟨c.over.pull (along r c.small (u.left t)),u.right t⟩

end Circuit

structure Route (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) (r s : Obj X) : Prop
    extends Circuit E i a V b k where
  moving : Binary E i (Office.all i V b) (Office.all i V b) r (travel i a V b k)
  stops : Unary E i (Office.all i V b) s (instant i V b k)

theorem Circuit.route (c : Circuit E i a V d₀ o) :
    ∃ r s, Route E i a V d₀ o r s := by
  let k := c.pairing.total
  obtain ⟨r,h⟩ := describeTwo (D := travel i a V d₀ o) k k fun e x₀ y₀ =>
    (c.seats e x₀).ask (c.seats e y₀)
  obtain ⟨s,l⟩ := describe (D := instant i V d₀ o) k fun e x₀ =>
    Say.embody ((c.seats e x₀).localSite.bottom (.refl _) (c.seats e x₀).localPt)
  exact ⟨_,_,c,h,l⟩

namespace Route
variable (c : Route E i a V d₀ o r₀ s₀)
include c
theorem pull (r : Arrow L E m) :
    Route L i (a.to m) (V ∘ m) (d₀.to (changed m)) (o ∘ changed m) (r₀ ∘ m) (s₀ ∘ m) :=
  ⟨c.toCircuit.pull r,⟨c.moving.formed.pull r,fun l => c.moving.read (r.comp l)⟩,
    ⟨c.stops.formed.pull r,fun l => c.stops.read (r.comp l)⟩⟩

theorem useHall (h : Office E i a V d₀ o) : Hall E i a V d₀ o r₀ s₀ :=
  ⟨h,c.moving,c.stops⟩

theorem fields : Terrain.Fields E i (Office.all i V d₀) r₀ s₀ :=
  ⟨c.pairing.total,c.moving.formed,c.stops.formed⟩

theorem site : Site E i (hall i V d₀ r₀ s₀) := by
  refine ⟨c.fields.unpack,?_,?_,?_⟩
  · intro Y L m x e h
    exact (c.moving.read e h h).mpr (.stay (c.seats e h))
  · intro Y L m x y z e h k l u v
    exact (c.moving.read e h l).mpr
      (Reaches.next (c.seats e h) (c.seats e k) (c.seats e l)
        ((c.moving.read e h k).mp u) ((c.moving.read e k l).mp v))
  · intro Y L m x y e h k l u
    exact (c.stops.read e k).mpr
      (Reaches.final (c.seats e h) (c.seats e k)
        ((c.moving.read e h k).mp l) ((c.stops.read e h).mp u))

theorem old : Registry E i (hall i V d₀ r₀ s₀) (receivedCases i a V d₀ o) :=
  ⟨c.home.quoted.bearing,fun e h k =>
    c.home.quoted.prices e h ((c.seats e k).given.obeys.view.maps (.refl _) (c.seats e k).localPt)⟩

end Route

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 原有地址处的旧覆盖可先写入调度场，后有初态时再证明密集性。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

theorem indexedRegistry {c : Cases (X × Term)}
    (h : Form E A i) (p : Registry h.bind i (M.to Prod.fst) c) :
    Registry E i M (blocks i A c) := by
  let k := Parcel.pairing h p.bearing
  refine ⟨k.total,?_⟩
  intro Y L m z x r z₀ x₀
  let a := k.pull r
  exact p.prices (along r h (a.left z₀)) (a.right z₀) x₀

structure Entry (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) (r s : Obj X)
    (p : Address X) (f g : Obj X) : Prop extends Route E i a V b k r s where
  held : Chosen E i a p
  condition : Unary E i (Office.all i V b) f (closedTo i a V b k p)
  hit : Binary E i p.site.cases.ix (Office.all i V b) g (issue i a V b k p)

namespace Entry
variable {addr : Address X}
variable (u₀ : Entry E i a V d₀ o r₀ s₀ addr f g)
include u₀

theorem pull (r : Arrow L E m) :
    Entry L i (a.to m) (V ∘ m) (d₀.to (changed m)) (o ∘ changed m)
      (r₀ ∘ m) (s₀ ∘ m) (addr.to m) (f ∘ m) (g ∘ m) :=
  ⟨u₀.toRoute.pull r,u₀.held.pull r,
    ⟨u₀.condition.formed.pull r,fun e => u₀.condition.read (r.comp e)⟩,
    ⟨u₀.hit.formed.pull r,fun e => u₀.hit.read (r.comp e)⟩⟩

theorem useAt (q₀ : Office E i a V d₀ o) : Locate E i a V d₀ o r₀ s₀ addr f g :=
  ⟨u₀.useHall q₀,u₀.held,u₀.condition,u₀.hit⟩

theorem typed :
    Registry E i (hall i V d₀ r₀ s₀) (spot i (hall i V d₀ r₀ s₀) addr f g) := by
  let h := recorded u₀.site u₀.held.given.obeys.dst.quoted.bearing u₀.hit.formed
  have b : Fits E (hall i V d₀ r₀ s₀) i (unary f) :=
    fun _ _ _ _ e y => mapType (u₀.site.points.wk e) (u₀.condition.formed.pull e) y
  exact ⟨h.bearing,fun e k v => coprodWell (h.prices e k v)
    ((u₀.site.fitsNo b e v).level (Nat.max_self _))⟩

end Entry

theorem Route.get (u : Route E i a V d₀ o r₀ s₀) {p : Address X} (h : Chosen E i a p) :
    ∃ f g, Entry E i a V d₀ o r₀ s₀ p f g := by
  let t := u.pairing.total
  obtain ⟨_,v⟩ := describe (D:=closedTo i a V d₀ o p) t fun e y =>
    (h.pull e).ask (u.seats e y)
  obtain ⟨_,w⟩ := describeTwo (D:=issue i a V d₀ o p)
    h.given.obeys.dst.quoted.bearing t fun e x y => (h.pull e).present x (u.seats e y)
  exact ⟨_,_,u,h,v,w⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在全部实际阶段与阶段内全部位置先确定覆盖。该项登记仅使用任意阶段的真实投影。 -/

namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X} {q p I J t : Obj X} {τ : Row X}

namespace Dates
variable {R : Rate X} {W D V T H₀ : Obj X}
  {d₀ : Field (X × Term)} {o : Obj (X × Term)} {s : Twin X} {p₀ : Family X}

variable {O : Obj X}

open Office
variable {r₀ s₀ G₀ : Obj X} {c₁ c₂ c₃ : Cases X} {I₀ : Obj X}

structure Planning (E : Base X) (i : Nat) (a : Field X)
    (V : Obj X) (b : Field (X × Term)) (k : Family X) (r s : Obj X) (c : Cases X) : Prop where
  registry : Registry E i (hall i V b r s) c
  active : ∀ {Y : Type} {L : Base Y} {m : Y → X}, Arrow L E m →
    Office L i (a.to m) (V ∘ m) (mapStage b m) (relabel k m) →
      Bank L i ((hall i V b r s).to m) (c.to m) ∧
      Focused L i (a.to m) (V ∘ m) (mapStage b m) (relabel k m)
        (r ∘ m) (s ∘ m) (c.to m)

theorem includedSpot {c : Cases ((X × Term) × Term)} (u : Hall E i a V d₀ o r₀ s₀)
    (k : Bank u.read.site.points.bind i
      ((hall i V d₀ r₀ s₀).to (Prod.fst ∘ Prod.fst)) c)
    (p : AtPoint u.read.site.points.bind i (a.to (Prod.fst ∘ Prod.fst))
      (again V) (mapStage d₀ (Prod.fst ∘ Prod.fst)) (relabel o (Prod.fst ∘ Prod.fst))
      (again r₀) (again s₀) (locate d₀ o (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd) c) :
    Bank E i (hall i V d₀ r₀ s₀) (blocks i V (blocks i d₀.room.pt c)) ∧
    Focused E i a V d₀ o r₀ s₀ (blocks i V (blocks i d₀.room.pt c)) := by
  let j := u.small
  let l := u.read.site.points
  let v := Bank.byIndex l (u.site.pull j.drop) k
  refine ⟨Bank.byIndex j u.site v,?_⟩
  intro Y L m w x e w₀ x₀
  let e₁ := along e j w₀
  let e₂ := along e₁ l x₀
  intro Z K n t b₀ l₀
  exact AtPoint.refine (AtPoint.pull p e₂)
    (Refines.chain (Bank.pick (M:=(hall i V d₀ r₀ s₀).to Prod.fst) l k e₁ x₀)
      (Bank.pick j v e w₀)) b₀ l₀

theorem Route.prepare (u : Route E i a V d₀ o r₀ s₀) :
    ∃ c, Planning E i a V d₀ o r₀ s₀ c := by
  let j := u.small
  let k := u.read.site.points
  let l := j.drop.comp k.drop
  have b : Chosen k.bind i (a.to (Prod.fst ∘ Prod.fst))
      (locate d₀ o (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) Prod.snd) :=
    ⟨u.over.pull k.drop,k.var⟩
  obtain ⟨_,_,h⟩ := (u.pull l).get b
  let t := indexedRegistry k (M := (hall i V d₀ r₀ s₀).to Prod.fst) h.typed
  refine ⟨_,indexedRegistry j t,?_⟩
  intro Y L m e c
  let w := (u.pull e).useHall c
  let g := ((e.pair j).pair k)
  let h₀ := (h.pull g).useAt (c.pull (c.small.drop.comp c.read.site.points.drop))
  exact includedSpot w h₀.bank h₀.useAt

end Dates
end Survey
end Place

end IIR.Mahlo

end

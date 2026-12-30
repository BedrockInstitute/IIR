import IIR.Closure.Part03

set_option autoImplicit false

section
/-! 对象表达式的函数值按判断 β 替换。新旧投影逐点相等，从而两侧均有实际投影和合规覆盖。 -/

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

theorem Link.redirect (s : Link E i a d f)
    (g₀ : TermAt E g (line d.room.pt a.room.pt))
    (c : EqualMap E a.room d.room (eval f) (eval g)) : Link E i a d g := by
  let p := s.obeys
  let r := s.obeys.src.site
  let t := s.obeys.dst.site
  have v : MapTo E a.room d.room (eval g) :=
    fun e h => use (t.points.wk e) (r.points.wk e) (g₀.pull e) h
  let u := otherView p.view v (eqPass r p.view.maps v c)
  refine ⟨g₀,⟨p.src,p.dst,u,?_⟩⟩
  intro Y L m x h k
  obtain ⟨y,b,z⟩ := p.passage h k
  refine ⟨y,b,?_⟩
  intro Z K n w j a₀ t₀
  let l := h.comp j
  let f := (p.src.quoted.pull l).fits (k.pull j)
  exact (z j a₀ t₀).byEq ((r.pull l).sameAt f (p.view.maps l a₀) (v l a₀) (c l a₀))

namespace Dates
open Grove

structure Transit (E : Base X) (i : Nat) (a b c : Field X) (f g : Obj X) : Prop where
  source : Link E i a b f
  target : Link E i a c g
  forth : Copy E i a b c f g
  back : Copy E i a c b g f

theorem Transit.pull (t : Transit E i a b c f g) (r : Arrow L E m) :
    Transit L i (a.to m) (b.to m) (c.to m) (f ∘ m) (g ∘ m) :=
  ⟨t.source.pull r,t.target.pull r,t.forth.pull r,t.back.pull r⟩

theorem alongTransit (h : Display E i d T b₀ l₀)
    (u : TermAt E x T) (v : TermAt E y T) (e : EqAt E x y T)
    (p : Link E i a (component b₀ id x) f)
    (g₀ : TermAt E g (line (component b₀ id y).room.pt a.room.pt))
    (w : EqAt E f g (line (component b₀ id y).room.pt a.room.pt)) :
    Transit E i a (component b₀ id x) (component b₀ id y) f g := by
  obtain ⟨l,l₁⟩ := h.changeAge (.refl _) u v e
  obtain ⟨j,j₁⟩ := h.changeAge (.refl _) v u e.rev
  let k := Copy.relink l l₁ p
  let s := k.obeys.src.site
  let t := k.obeys.dst.site
  have c : EqualMap E a.room (component b₀ id y).room (eval f) (eval g) :=
    fun e p => arrowEq (t.points.wk e) (s.points.wk e) (w.pull e) p p.same
  exact ⟨p,k.redirect g₀ c,⟨l,l₁,c⟩,
    ⟨j,j₁,fun r z => (c r (j.down.view.maps r z)).rev⟩⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 先实取每项的场和回投，再抽象成可供内部合并所需的两个函数。 -/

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

open Office

structure Image (E : Base X) (i : Nat) (I T : Obj X) (a : Field X) 
    (b : Field (X × Term)) (W D : Obj X) (h p : Family X) (y g : Obj X) : Prop where
  domain : Form E I i
  result : TermAt E y (line I T)
  filed : Hull.Each domain T W D y
  points : Ground domain.bind i (b.to (interpretation y))
  typed : TermAt E g (layouts I a (b.to (interpretation y)))
  move : Transit domain.bind i (a.to Prod.fst) (b.to fun z => (z.1,h z)) 
    (b.to (interpretation y)) p (consulted g)

theorem lambdaImage (k : Form E I i) (q : Display E i d T b₀ l₀)
    (s : TermAt k.bind h (next T))
    (t : Hull.Has k.bind (next T) (next W) (next D) h)
    (v : Link k.bind i (a.to Prod.fst) (b₀.to fun z => (z.1,h z)) p) :
    Image E i I T a b₀ W D h p (abs h) (abs p) := by
  let z := funLam k q.form s
  have u : EqAt k.bind h (consulted (abs h)) (next T) :=
    (Script.beta (k.wk k.drop) ((q.form.wk k.drop).wk (k.drop.pair k))
      (s.pull (k.drop.pair k)) k.var).rev
  let y₀ := use (k.wk k.drop) (q.form.wk k.drop) (z.pull k.drop) k.var
  let j := q.atSite k.drop y₀
  obtain ⟨c,l,e⟩ := t
  let q₁ := q.pull k.drop
  obtain ⟨u₀,e₀⟩ := q₁.changeAge (.refl _) s y₀ u
  let l' := Copy.relink u₀ e₀ v
  let ty := (funSpace j.site.points l'.obeys.src.site.points).level (Nat.max_self i)
  let g₀ := Script.lambda k ty l'.term
  let g₁ := applyTerm (k.wk k.drop) (ty.wk (k.drop.pair k)) (g₀.pull k.drop) k.var
  have w : EqAt k.bind p (consulted (abs p)) (line
      (b₀.to (interpretation (abs h))).room.pt (next a.room.pt)) :=
    (Script.beta (k.wk k.drop) (ty.wk (k.drop.pair k))
      (l'.term.pull (k.drop.pair k)) k.var).rev
  exact ⟨k,z,⟨_,l,e.thenEq u⟩,j,g₀,alongTransit q₁ s y₀ u v g₁ w⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从每份实际登记的受理结果，定出一项对所有登记场和所有输入作后续选择的原语法项。 -/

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

variable {R : Rate X} {s : Twin X}

def Declared (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f j : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component d m x) f → TermAt L j (I ∘ m) →
    ∃ y g u v t, TermAt L y (T ∘ m) ∧ Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) y ∧
      Link L i (a.to m) (component d m y) g ∧
      Act L i (a.to m) (component d m x) (component d m y) (A ∘ m) (task R m j)
        f g u v t ∧ Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t

def Drives (E : Base X) (i : Nat) (a : Field X) (d : Field (X × Term))
    (W B C A I V : Obj X) (h p : Family X) (R : Rate X) (s : Twin X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x j y : Obj Y},
    Arrow L E m → TermAt L x (V ∘ m) → TermAt L j (I ∘ m) →
    TermAt L y (V ∘ m) → EqAt L (onTwo s m x j) y (V ∘ m) →
    ∃ u v t, Act L i (a.to m) (component d m (index h m x)) (component d m (index h m y))
      (A ∘ m) (task R m j) (index p m x) (index p m y) u v t ∧
      Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t

theorem power (k : Directory E i a T b₀ W D V h p) (j : Form E I i)
    (q : Declared E i a T b₀ W B D C A I R) :
    ∃ s, TermAt (j.wk k.form.drop).bind s (again V) ∧ Drives E i a b₀ W B C A I V h p R s := by
  let u := k.form
  let v := j.wk u.drop
  let l := u.drop.comp v.drop
  obtain ⟨_,e,g⟩ := k.filed
  obtain ⟨_,_,_,_,_,y₀,c,t,z,h₀⟩ :=
    q l (k.current.pull v.drop) ⟨_,e.pull v.drop,g.pull v.drop⟩ (k.link.pull v.drop) v.var
  obtain ⟨_,w,f⟩ := k.embed l y₀ c t
  refine ⟨_,w,?_⟩
  intro Y L m x a y r x₀ a₀ v₁ e₀
  let s := along (along r u x₀) v a₀
  exact ⟨_,_,_,(z.pull s).copy (f s v₁ e₀),h₀.pull s⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在有限前缀上实际生成各场及全部回投。每个前缀上可直接使用，投影不需对所有地址预先选同一份代表。 -/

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

variable {R : Rate X} {s : Twin X}

structure Relay (E : Base X) (i : Nat) (a : Field X)
    (T : Obj X) (b : Field (X × Term)) (I V W D : Obj X)
    (h p : Family X) (x y g : Obj X) : Prop where
  width : Form E I i
  current : TermAt E x (line I V)
  files : TermAt E y (line I T)
  filed : Hull.Each width T W D y
  links : TermAt E g (layouts I a (b.to (interpretation y)))
  holds : Ground width.bind i (b.to (interpretation y))
  moves : ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    TermAt L u (I ∘ m) →
    let z := act (x ∘ m) u
    Transit L i (a.to m) (component b m (index h m z)) (component b m (act (y ∘ m) u))
      (index p m z) (act (g ∘ m) u)

theorem relay (k : Directory E i a T b₀ W D V h p)
    (d₁ : Display E i d T b₀ l₀) (u : Form E I i)
    (s : TermAt E x (line I V)) :
    ∃ y g, Relay E i a T b₀ I V W D h p x y g := by
  let m := along u.drop k.form (use (u.wk u.drop) (k.form.wk u.drop) (s.pull u.drop) u.var)
  obtain ⟨z,v,f⟩ := k.filed
  let w := lambdaImage (h:=h ∘ interpretation x) (p:=p ∘ interpretation x)
    (D:=D) (W:=W) u d₁ (k.current.pull m)
    ⟨z ∘ interpretation x,v.pull m,f.pull m⟩ (k.link.pull m)
  exact ⟨_,_,u,s,w.result,w.filed,w.typed,w.points,fun r t => w.move.pull (along r u t)⟩

theorem Relay.opened (l : Relay E i a T b₀ I V W D h p x y g)
    (u : Ground E i a) {f : Obj X} (f₀ : TermAt E f I)
    (c : Copy E i a a (component b₀ id (index h id (act x f)))
      (graph unitRow) (index p id (act x f))) :
    Office E i a I (b₀.to (interpretation y)) (consulted g) := by
  let b := l.moves (.refl E) f₀
  let j := l.moves l.width.drop l.width.var
  exact ⟨u,l.width,⟨_,f₀,c.seq b.forth⟩,l.holds,j.target⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 把按状态发放的实际答复逐前缀读回。问句只需具有从局部付款恢复的性质。 -/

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

variable {R : Rate X} {s : Twin X}

theorem Relay.paid (k : Directory E i a T b₀ W D V h p)
    (r : Form E I i) (v : TermAt (r.wk k.form.drop).bind s (again V))
    (x₀ : TermAt E z V)
    (l : Relay E i a T b₀ (Trails.list i I) V W D h p (Trails.path i i I V z s) y g)
    (u : Drives E i a b₀ W B C A I V h p R s)
    (k₀ : Form E A (i+1)) (v₀ : Reusable E i a A I R) :
    PaidAlong E i a A I R W B C (Trails.list i I)
      (b₀.to (interpretation y)) (consulted g) (consTrail i I) := by
  intro Y L m t j₀ t₀ e x
  let b := (Trails.listAt r).wk t₀
  let h' := use b (k.form.wk t₀) (l.current.pull t₀) e
  let d := Trails.consAt (r.wk t₀) e x
  let e' := use b (k.form.wk t₀) (l.current.pull t₀) d
  let a₁ := l.moves t₀ e
  let a₂ := l.moves t₀ d
  let q := Trails.continueAfter r k.form v x₀ t₀ e x
  obtain ⟨u',v',w,j',p⟩ := u t₀ h' x e' q.rev
  let w' := j'.rebase a₁.back a₁.source a₁.target (k₀.wk t₀) (v₀ t₀ x)
  exact ⟨_,_,_,w'.copy a₂.forth,p⟩

def Streaming (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (d : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) : Prop :=
  ∃ y g q, TermAt E y (line (Trails.list i I) T) ∧
    (∃ h : Form E I i, Hull.Each (Trails.listAt h) T W D y) ∧
    TermAt E g (layouts (Trails.list i I) a (d.to (interpretation y))) ∧
    Running E i a A I R (Trails.list i I) (d.to (interpretation y))
      (consulted g) (consTrail i I) q ∧ Recorded E i W B C A q

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 从给定的登记年龄出发，只调用已登记年龄上的单问。合并后的名单也有内部宽度。 -/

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

variable {R : Rate X} {s : Twin X}

theorem stream (d₁ : Display E i d T b₀ l₀) (s : TermAt E D (line W T))
    (w : Basis E i W B) (x₀ : TermAt E x T) (x₁ : Hull.Has E T W D x)
    (j : Form E I i) (l : Internal E i W B I) (h₀ : Form E A (i+1))
    (u : Declared E i (component b₀ id x) T b₀ W B D C A I R)
    (r : Reusable E i (component b₀ id x) A I R) :
    Streaming E i (component b₀ id x) T b₀ W B D C A I R := by
  let g := d₁.atSite (.refl E) x₀
  obtain ⟨V,h,p,k⟩ := directory d₁ g.toInOrder w.small s
  obtain ⟨z,z₀,v⟩ := k.embed (.refl _) x₀ x₁ (.unit g.toInOrder)
  obtain ⟨s,s₀,c⟩ := power k j u
  let q := Trails.pathAt j k.form s₀ z₀
  obtain ⟨y,f,m⟩ := relay k d₁ (Trails.listAt j) q
  let t := Trails.emptyAt j
  let b := v (.refl _) (use (Trails.listAt j) k.form q t)
    (Trails.startAt j k.form s₀ z₀).rev
  let o := m.opened g t b
  obtain ⟨_,f,p⟩ := atTrails w j l h₀ o (m.paid k j s₀ z₀ c h₀ r)
  exact ⟨_,_,_,m.files,⟨j,m.filed⟩,m.links,f,p⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在已登记的起场合并内部宽度的全部任务。结论包含一项实际新场、朝向起场的保守扩张，以及可在任何后续继续取用的答复。 -/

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

variable {R : Rate X} {s : Twin X}

def Credited (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) :=
  ∃ y u v q, TermAt E y T ∧ Hull.Has E T W D y ∧
    Extend E i a (component b₀ id y) u v ∧ Recorded E i W B C A q ∧
    Wages E i (component b₀ id y) I R (eval u) q

theorem assembledWork {p : Obj X} (z : Projection E i d a π) (R₀ : Reusable E i a A I R)
    (k : Form E A (i+1))
    (b : Ground E i e) (h : Enlarges E i a e σ τ)
    (u : Recorded E i W B C A p)
    (w : Wages E i e I R σ p)
    (p₀ : ∀ {f : Obj X}, Link E i d e f → Stored E i d T b₀ l₀ W D e f) :
    Credited E i a T b₀ W B D C A I R := by
  let n := h.asExtend
  obtain ⟨y,f,g,c⟩ := p₀ (z.compose h.down).asLink
  let c₀ := c (.refl E) f f.same
  refine ⟨_,_,_,_,f,g,c₀.inherits n,u,?_⟩
  intro Y L m j r j₀
  have e₀ : EqualMap E a.room e.room σ (eval (graph σ)) :=
    EqualMap.rev (expandGraph h.down.src.site b.site h.down.view.maps)
  intro Z K n₀ d' g' zz j' e'
  exact (c₀.pull r).replay
    (Refund.change (R:=task R m j) (R₀ r j₀) (k.wk r) (h.down.pull r) (n.link.obeys.pull r)
      (EqualMap.pull e₀ r) (u.typed.pull r) (w r j₀)) zz j' e'

theorem gathering (d₁ : Display E i d T b₀ l₀) (s : TermAt E D (line W T))
    (w : Basis E i W B) (x₀ : TermAt E x T) (x₁ : Hull.Has E T W D x)
    (j : Form E I i) (l : Internal E i W B I) (h₀ : Form E A (i+1))
    (u : Declared E i (component b₀ id x) T b₀ W B D C A I R)
    (r : Reusable E i (component b₀ id x) A I R)
    (q : Combines E i d T b₀ l₀ W B D) :
    Credited E i (component b₀ id x) T b₀ W B D C A I R := by
  obtain ⟨_,_,_,u₁,⟨_,u₂⟩,g,u₃,b⟩ := stream d₁ s w x₀ x₁ j l h₀ u r
  obtain ⟨_,_,_,_,_,p,v⟩ := q (.refl E) x₀ x₁ j l u₁ u₂ g u₃
  exact assembledWork (d₁.atLink (.refl E) x₀).obeys r h₀ p.complete p.start b (p.wages r) v

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 允许任一登记场作起点，检验任一实际回投。所有新答复及其宽度均登记于原小域。 -/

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

variable {R : Rate X} {s : Twin X}

def Pending (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x f : Obj Y},
    Arrow L E m → TermAt L x (T ∘ m) → Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) x →
    Link L i (a.to m) (component b₀ m x) f →
    ∃ y u v t, TermAt L y (T ∘ m) ∧ Hull.Has L (T ∘ m) (W ∘ m) (D ∘ m) y ∧
      Extend L i (component b₀ m x) (component b₀ m y) u v ∧
      Recorded L i (W ∘ m) (B ∘ m) (C ∘ m) (A ∘ m) t ∧
      bought i (component b₀ m y) (after R m) (raw (eval u) (eval f)) t L id

def DueEach (E : Base X) (i : Nat) (a : Field X) (T : Obj X)
    (b₀ : Field (X × Term)) (W B D C A I : Obj X) (R : Rate X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {j : Obj Y},
    Arrow L E m → TermAt L j (I ∘ m) →
    Pending L i (a.to m) (T ∘ m) (b₀.to (changed m))
      (W ∘ m) (B ∘ m) (D ∘ m) (C ∘ m) (A ∘ m) (task R m j)

theorem DueEach.declare (h : DueEach E i a T b₀ W B D C A I R) :
    Declared E i a T b₀ W B D C A I R := by
  intro Y L m x f j r x₀ k e j₀
  obtain ⟨_,_,_,_,y₀,v,p,t,c⟩ := h r j₀ (.refl _) x₀ k e
  let b := e.obeys.compose p.link.obeys
  exact ⟨_,_,_,_,_,y₀,v,b.asLink,
    ⟨p,expandGraph b.src.site b.dst.site b.view.maps,t.typed,c⟩,t⟩

variable {F : Obj X} {S₀ : Rate X}

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 每个单问按实到的已登记名字收回，整个族可取任一已登记名字的全体子名。 -/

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

variable {R : Rate X} {s : Twin X}
variable {F : Obj X}

theorem Clock.supply (c : Clock E i a T b₀ l₀ W B A C D F R)
    (z : TermAt E x (Name i F)) (w : Hull.Has E (Name i F) W A x) :
    Pending E i a T b₀ W B D A (Name i F) (task R id x) := by
  intro Y L m t f r t₀ k v
  obtain ⟨y,h,e⟩ := w
  obtain ⟨_,_,_,_,g,p,u,s⟩ := c.serve r (z.pull r) ⟨_,h.pull r,e.pull r⟩ t₀ k v
  exact ⟨_,_,_,_,g,p,u.enlarge,s,u.answer⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在同一小场上保留旧覆盖，另把单个实际守卫的所有所需检验登记进去。对任意后续开放代换和合规投影重读。 -/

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

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

def Understood (E : Base X) (i : Nat) (M : Room X) (d e : Field X)
    (π : Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {q : Field Y} {σ : Row Y},
    Arrow L E m → Ground L i q → Projection L i (e.to m) q σ →
    Kept L (d.room.to m) q.room σ i i
      (meaning i (M.to m) (d.room.to m) (π ∘ m) (x ∘ m))
      (meaning i (M.to m) q.room (raw σ (π ∘ m)) (x ∘ m))

theorem Understood.pull (v : Understood E i M d e π x) (r : Arrow L E m) :
    Understood L i (M.to m) (d.to m) (e.to m) (π ∘ m) (x ∘ m) :=
  fun s => v (r.comp s)

theorem Understood.relay {b : Field X} (v : Understood E i M d e π x)
    (t : Projection E i e b unitRow) : Understood E i M d b π x :=
  fun s h k => v s h ((t.pull s).compose k)

theorem rememberSeed (u : View E i i M d.room π) (t : Ground E i d)
    (x₀ : TermAt E x (localNames i M)) :
    ∃ e, Ground E i e ∧ Enlarges E i d e unitRow unitRow ∧
      Understood E i M d e π x := by
  obtain ⟨c,l,q,f⟩ := Guard.register u x₀
  let b : Bank E i d.room d.cases := ⟨t.site,t.quoted,t.dense⟩
  obtain ⟨v,g,b₁,j,h,_⟩ := b.three ⟨t.site,l,q⟩ b
  let e : Field X := ⟨d.room,v⟩
  have h₀ : Ground E i e := ⟨g.order,t.name,b₁⟩
  let s := Enlarges.refl t.toInOrder
  refine ⟨e,h₀,⟨⟨t.toInOrder,g.order,s.down.view,j⟩,s.start,s.back⟩,?_⟩
  intro Y L m d' σ r z k
  exact f r z k.view (Carry.seq (Refines.under h r) k.passage k.view.maps)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在真实要求提出时，用一次对象小域发码，将覆盖更新后的场登记回小域。 -/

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

variable {R : Rate X} {s : Twin X}
open Guard
variable {F O : Obj X}

def Remembered (E : Base X) (i : Nat) (M : Room X) (d : Field X) (π : Row X)
    (T : Obj X) (b : Field (X × Term)) (W D x : Obj X) :=
  ∃ y, TermAt E y T ∧ Hull.Has E T W D y ∧
    Enlarges E i d (component b id y) unitRow unitRow ∧
    Understood E i M d (component b id y) π x

theorem Enlarges.stacked (r : Enlarges E i b c unitRow unitRow)
    (s : Enlarges E i c d unitRow unitRow) : Enlarges E i b d unitRow unitRow :=
  ⟨r.down.compose s.down,s.start.compose r.start,r.back⟩

theorem Code.inSite (p : Port E i O T D v) (h : Display E i a T b₀ l₀)
    (s : Ground E i d) (u : View E i i M d.room π)
    (l : Link E i a d f) (z : TermAt E x (localNames i M)) :
    Code E i O (fun L m W y =>
      Remembered L i (M.to m) (d.to m) (π ∘ m) (T ∘ m) (b₀.to (changed m))
        W (answers (D ∘ m) y) (x ∘ m)) := by
  obtain ⟨b,g,r,k⟩ := rememberSeed u s z
  let l' := (l.obeys.compose r.down).asLink
  refine (Code.adopt p h g l').deduce ?_
  intro Y L m W y e _ H'
  obtain ⟨x,t₀,f₀,c⟩ := H' (.refl _)
  let j := c (.refl L) t₀ t₀.same
  exact ⟨_,t₀,f₀,Enlarges.stacked (r.pull e) j.promote,
    Understood.relay (Understood.pull k e) j.promote.down⟩

def attention (i : Nat) (M : Room X) (d : Field X) (π : Row X)
    (T : Obj X) (b₀ : Field (X × Term)) (D x : Obj X) : Postcondition X :=
  fun L m W y => Remembered L i (M.to m) (d.to m) (π ∘ m) (T ∘ m)
    (b₀.to (changed m)) W (answers (D ∘ m) y) (x ∘ m)

theorem Code.rememberAt (p : Port E i O T D v) (h : Display E i a T b₀ l₀)
    (s : Ground E i d) (t : InOrder E i a) (u : View E i i M a.room π)
    (z : TermAt E x (localNames i M)) :
    Code E i O (fun L m W y =>
      ∀ {f}, Link L i (a.to m) (d.to m) f →
      Remembered L i (M.to m) (d.to m) (raw (eval f) (π ∘ m)) (T ∘ m)
        (b₀.to (changed m)) W (answers (D ∘ m) y) (x ∘ m)) := by
  apply Code.via (P:=fun L m f W y =>
      Remembered L i (M.to m) (d.to m) (raw (eval f) (π ∘ m)) (T ∘ m)
        (b₀.to (changed m)) W (answers (D ∘ m) y) (x ∘ m)) p.big t s
  intro Y L m f r k
  change Code _ _ _ (attention i (M.to m) (d.to m) (raw (eval f) (π ∘ m)) (T ∘ m)
    (b₀.to (changed m)) (D ∘ m) (x ∘ m))
  exact inSite (p.pull r) (h.pull r) (s.pull r)
    ((u.pull r).compose k.obeys.view) k (z.pull r)

end Dates
end Survey
end Place

end IIR.Mahlo

end

import IIR.Reflection.Part02

set_option autoImplicit false

section
/-! 一个带实际坐标的场。覆盖的地址与逐个命中也在语法内；
    后来的代换不用重新选择这些坐标。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {c d : Cases X} {a e : Field X}

def MarkedRoom (E : Base X) (i : Nat) (M : Room X) :=
  ∃ A f g, Terrain.Fields E i A f g ∧ M = Terrain.build A f g
def MarkedCases (E : Base X) (i : Nat) (M : Room X) (c : Cases X) :=
  ∃ A f, Form E A i ∧ TermAt E f (line A (family i M.pt)) ∧ c = cases A f

structure Ground (E : Base X) (i : Nat) (a : Field X) : Prop extends InOrder E i a where
  name : MarkedRoom E i a.room
  legends : MarkedCases E i a.room a.cases

theorem MarkedRoom.pull (s : MarkedRoom E i M) (r : Arrow L E m) :
    MarkedRoom L i (M.to m) := by
  obtain ⟨A,f,g,h,rfl⟩ := s
  exact ⟨_,_,_,h.pull r,rfl⟩
theorem MarkedCases.pull (s : MarkedCases E i M c) (r : Arrow L E m) :
    MarkedCases L i (M.to m) (c.to m) := by
  obtain ⟨A,f,h,k,rfl⟩ := s
  exact ⟨_,_,h.wk r,k.pull r,rfl⟩
theorem Ground.pull (s : Ground E i a) (r : Arrow L E m) : Ground L i (a.to m) :=
  ⟨s.toInOrder.pull r,s.name.pull r,s.legends.pull r⟩

abbrev Topic (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Prop
def readAt (P : Topic X) (m : Y → X) (a : Field Y) : Question Y :=
  fun L n => P L (m ∘ n) (a.to n)
def universal (i : Nat) (P : Topic X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {a : Field Z}, Arrow K L n → Ground K i a →
    P K (m ∘ n) a
def particular (i : Nat) (P : Topic X) : Question X := fun L m =>
  ∃ a, Ground L i a ∧ P L m a

def Tests (E : Base X) (i : Nat) (P : Topic X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Field Y},
    Arrow L E m → Ground L i a → Say L (i+1) (readAt P m a)

variable {R : Topic X}

def atCases (i : Nat) (R : Topic X) : Terrain.Probe X := fun L m M =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {c : Cases Z}, Arrow K L n →
    Ground K i ⟨M.to n,c⟩ → R K (m ∘ n) ⟨M.to n,c⟩
def someCases (i : Nat) (R : Topic X) : Terrain.Probe X := fun L m M =>
  ∃ c, Ground L i ⟨M,c⟩ ∧ R L m ⟨M,c⟩

theorem askAllCases (k : Tests E i R) : Terrain.Tests E i (atCases i R) := by
  intro Y L m A f g r h s
  let M := Terrain.build A f g
  let u := univ L i
  let v := (funSpace u.var (famTy (s.points.wk u.drop))).level
    (Nat.max_eq_right (Nat.le_succ i))
  let n := u.drop.comp v.drop
  let c := cases (Prod.snd ∘ Prod.fst (α:=Y × Term) (β:=Term)) Prod.snd
  let a := Field.mk (M.to (Prod.fst ∘ Prod.fst)) c
  let d := recorded (s.pull n) (u.var.pull v.drop) v.var
  have q : Say v.bind (i+1) (Question.send (law a.room c) (readAt R (m ∘ (Prod.fst ∘ Prod.fst)) a)) := by
    apply Say.assuming (askCover (s.pull n) d) (Nat.le_succ i)
    intro Z K b j q₀
    let g₀ : Ground K i (a.to b) :=
      ⟨⟨s.pull (n.comp j),d.pull j,q₀⟩,⟨_,_,_,h.pull (n.comp j),rfl⟩,
        ⟨_,_,(u.var.pull v.drop).pull j,v.var.pull j,rfl⟩⟩
    exact k (r.comp (n.comp j)) g₀
  refine (Say.each u (Say.each v q (.refl)) (.refl)).congr ?_
  intro Z K b j
  constructor
  · intro p T D o c e t
    obtain ⟨w,y,b₀,y₀,e₀⟩ := t.legends
    dsimp only at e₀
    subst c
    exact p e b₀ (.refl _) y₀ (.refl _) t.dense
  · intro p T D o B e b₀ V U t y e₁ y₀ W J q₀ l z
    let z₁ := (e.comp e₁).comp l
    exact p z₁ ⟨⟨s.pull (j.comp z₁),recorded (s.pull (j.comp z₁))
      (b₀.pull (e₁.comp l)) (y₀.pull l),z⟩,⟨_,_,_,h.pull (j.comp z₁),rfl⟩,
      ⟨_,_,b₀.pull (e₁.comp l),y₀.pull l,rfl⟩⟩

theorem askSomeCases (k : Tests E i R) : Terrain.Tests E i (someCases i R) := by
  intro Y L m A f g r h s
  let M := Terrain.build A f g
  let u := univ L i
  let v := (funSpace u.var (famTy (s.points.wk u.drop))).level
    (Nat.max_eq_right (Nat.le_succ i))
  let n := u.drop.comp v.drop
  let c := cases (Prod.snd ∘ Prod.fst (α:=Y × Term) (β:=Term)) Prod.snd
  let a := Field.mk (M.to (Prod.fst ∘ Prod.fst)) c
  let d := recorded (s.pull n) (u.var.pull v.drop) v.var
  have q : Say v.bind (i+1) (Question.join (law a.room c) (readAt R (m ∘ (Prod.fst ∘ Prod.fst)) a)) := by
    apply Say.together (askCover (s.pull n) d) (Nat.le_succ i)
    intro Z K b j q₀
    let g₀ : Ground K i (a.to b) :=
      ⟨⟨s.pull (n.comp j),d.pull j,q₀⟩,⟨_,_,_,h.pull (n.comp j),rfl⟩,
        ⟨_,_,(u.var.pull v.drop).pull j,v.var.pull j,rfl⟩⟩
    exact k (r.comp (n.comp j)) g₀
  refine (Say.reply u (Say.reply v q (.refl)) (.refl)).congr ?_
  intro Z K b j
  constructor
  · rintro ⟨B,b₀,y,y₀,z,k₀⟩
    exact ⟨cases B y,⟨⟨s.pull j,recorded (s.pull j) b₀ y₀,z⟩,⟨_,_,_,h.pull j,rfl⟩,
      ⟨_,_,b₀,y₀,rfl⟩⟩,k₀⟩
  · rintro ⟨c,t,p⟩
    obtain ⟨w,y,b₀,y₀,e₀⟩ := t.legends
    dsimp only at e₀
    subst c
    exact ⟨w,b₀,y,y₀,t.dense,p⟩

theorem allFields (k : Tests E i R) :
    Say E (i+1) (universal i R) := by
  refine (Terrain.everyAt (askAllCases k)).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n a e g
    obtain ⟨M,c⟩ := a
    obtain ⟨A,f,u,b,h₀⟩ := g.name
    dsimp only at h₀
    subst M
    exact h e b g.site (.refl _) g
  · intro h Z K n A f u e b t T D o c s g
    exact h (e.comp s) g

theorem oneField (k : Tests E i R) :
    Say E (i+1) (particular i R) := by
  refine (Terrain.pickAt (askSomeCases k)).congr ?_
  intro Y L m r
  constructor
  · rintro ⟨A,f,u,b,t,c,g,q⟩
    exact ⟨_,g,q⟩
  · rintro ⟨⟨M,c⟩,g,h⟩
    obtain ⟨A,f,u,b,h₀⟩ := g.name
    dsimp only at h₀
    subst M
    exact ⟨A,f,u,b,g.site,c,g,h⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 身处给定的小场时，量化所有实际投影可达的后继。
    可以在知道后继的合法性和投影保持性以后，才构造其上的请求。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey

variable {a d : Field X}

abbrev Report (X : Type) := ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Obj Y → Prop

structure Link (E : Base X) (i : Nat) (a d : Field X) (f : Obj X) : Prop where
  term : TermAt E f (line d.room.pt a.room.pt)
  obeys : Projection E i a d (eval f)

theorem Link.pull (q : Link E i a d f) (r : Arrow L E m) :
    Link L i (a.to m) (d.to m) (f ∘ m) :=
  ⟨q.term.pull r,q.obeys.pull r⟩

def ever (i : Nat) (a : Field X) (R : Report X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {d : Field Z} {f : Obj Z}, Arrow K L n →
    Ground K i d → Link K i (a.to (m ∘ n)) d f → R K (m ∘ n) d f

def later (i : Nat) (a : Field X) (R : Report X) : Topic X := fun L m d =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {f : Obj Z}, Arrow K L n →
    Link K i (a.to (m ∘ n)) (d.to n) f → R K (m ∘ n) (d.to n) f

def atLink (R : Report X) (m : Y → X) (d : Field Y) (f : Obj Y) : Question Y :=
  fun K n => R K (m ∘ n) (d.to n) (f ∘ n)

def Tries (E : Base X) (i : Nat) (a : Field X) (R : Report X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {f : Obj Y},
    Arrow L E m → Ground L i d → Link L i (a.to m) d f → Say L (i+1) (atLink R m d f)

variable {R : Report X}

theorem onLarger (s : InOrder E i a) (q : Tries E i a R) :
    Tests E i (later i a R) := by
  intro Y L m d r t
  let c := (s.pull r).site
  let p := (funSpace t.site.points c.points).level (Nat.max_self _)
  let u := t.toInOrder.pull p.drop
  let e := r.comp p.drop
  let b := Projection.ask (s.pull e) u (byLine (s.pull e).site u.site p.var)
  have k : Say p.bind (i+1) (Question.send (Projection.valid i (a.to (m ∘ Prod.fst))
      (d.to Prod.fst) (eval Prod.snd)) (atLink R (m ∘ Prod.fst) (d.to Prod.fst) Prod.snd)) := by
    apply Say.assuming b (Nat.le_succ i)
    intro Z K n j h
    exact q (e.comp j) (t.pull (p.drop.comp j)) ⟨p.var.pull j,h⟩
  refine (Say.each p k (Nat.le_succ i)).congr ?_
  intro Z K n j
  constructor
  · intro h V U o f v g
    exact h v g.term (.refl _) g.obeys
  · intro h V U o f v g T D b l w
    exact h (v.comp l) ⟨g.pull l,w⟩

theorem allLinks (s : InOrder E i a) (q : Tries E i a R) :
    Say E (i+1) (ever i a R) := by
  refine (allFields (onLarger s q)).congr ?_
  intro Y L m r
  constructor
  · intro h Z K n d f e t v
    exact h e t (.refl _) v
  · intro h Z K n d e t T D o f l w
    exact h (e.comp l) (t.pull l) w

end Survey
end Place

end IIR.Mahlo

end

section
/-! 给定真实扩张及其两向实际函数以后才需填写回答。
    存在形式的解码不把回答改为仅有双重否定。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a d : Field X} {R : Report X}

structure Extend (E : Base X) (i : Nat) (a d : Field X) (f g : Obj X) : Prop where
  out : TermAt E f (line d.room.pt a.room.pt)
  enter : TermAt E g (line a.room.pt d.room.pt)
  back : Enlarges E i a d (eval f) (eval g)

theorem Extend.link (e : Extend E i a d f g) : Link E i a d f :=
  ⟨e.out,e.back.down⟩
theorem Extend.pull (e : Extend E i a d f g) (r : Arrow L E m) :
    Extend L i (a.to m) (d.to m) (f ∘ m) (g ∘ m) :=
  ⟨e.out.pull r,e.enter.pull r,e.back.pull r⟩

def gain (i : Nat) (a : Field X) (R : Report X) : Topic X := fun L m d =>
  ∃ f g, Extend L i (a.to m) d f g ∧ R L m d f
def hire (i : Nat) (a : Field X) (R : Report X) : Question X := particular i (gain i a R)

def Replies (E : Base X) (i : Nat) (a : Field X) (R : Report X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {f g : Obj Y},
    Arrow L E m → Ground L i d → Extend L i (a.to m) d f g → Say L (i+1) (atLink R m d f)

theorem onExtension (s : InOrder E i a) (q : Replies E i a R) :
    Tests E i (gain i a R) := by
  intro Y L m d r t
  let c := (s.pull r).site
  let p := (funSpace t.site.points c.points).level (Nat.max_self _)
  let v := ((funSpace c.points t.site.points).level (Nat.max_self _)).wk p.drop
  let o := p.drop.comp v.drop
  let u := t.toInOrder.pull o
  let e := r.comp o
  let b := Enlarges.ask (s.pull e) u (byLine (s.pull e).site u.site (p.var.pull v.drop))
    (byLine u.site (s.pull e).site v.var)
  have k := Say.together (Q:=atLink R (m ∘ Prod.fst ∘ Prod.fst)
      (d.to (Prod.fst ∘ Prod.fst)) (Prod.snd ∘ Prod.fst)) b (Nat.le_succ i)
    (fun j h => q (e.comp j) (t.pull (o.comp j))
      ⟨p.var.pull (v.drop.comp j),v.var.pull j,h⟩)
  refine (Say.reply p (Say.reply v k (Nat.le_succ i)) (Nat.le_succ i)).congr ?_
  intro Z K n j
  constructor
  · rintro ⟨f,p₀,g,v₀,z,w⟩
    exact ⟨f,g,⟨p₀,v₀,z⟩,w⟩
  · rintro ⟨f,g,z,w⟩
    exact ⟨f,z.out,g,z.enter,z.back,w⟩

theorem someExtension (s : InOrder E i a) (q : Replies E i a R) :
    Say E (i+1) (hire i a R) := oneField (onExtension s q)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 投影写成原对象函数。投影合成以后不要求函数 η，
    只用每个位置上的判断 β 搬运两向可达与覆盖命中。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey

def graph (π : Row X) := abs (fun y => π y.1 y.2)
def EqualMap (E : Base X) (M N : Room X) (π σ : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {u : Obj Y}, Arrow L E m →
    Here L (N.to m) u → EqAt L (atW (π ∘ m) u) (atW (σ ∘ m) u) (M.pt ∘ m)

theorem EqualMap.pull (h : EqualMap E M N π σ) (r : Arrow L E m) :
    EqualMap L (M.to m) (N.to m) (π ∘ m) (σ ∘ m) := fun e => h (r.comp e)

theorem EqualMap.rev (h : EqualMap E M N π σ) : EqualMap E M N σ π :=
  fun r a => (h r a).rev

variable (s : Site E i M) (t : Site E i N) (p : MapTo E M N π)
include s t p

theorem typedGraph : TermAt E (graph π) (line N.pt M.pt) :=
  lambda t.points (s.points.wk t.points.drop) (p t.points.drop t.points.var)

theorem expandGraph : EqualMap E M N (eval (graph π)) π := by
  intro Y L m u r u₀
  let a := t.points.wk r
  exact beta a (s.points.wk (r.comp a.drop)) (p (r.comp a.drop) a.var) u₀

theorem graphTo : MapTo E M N (eval (graph π)) :=
  byLine s t (typedGraph s t p)

omit p t in
theorem eqPass (q : MapTo E M N π) (h : MapTo E M N σ)
    (e : EqualMap E M N π σ) : Parallel E M N π σ := by
  constructor
  · intro Y L m u r u₀
    let b := s.pull r
    exact (b.stay (.refl _) (q r u₀)).byEq (b.sameAt (b.paths (q r u₀))
      (q r u₀) (h r u₀) (e r u₀))
  · intro Y L m u r u₀
    let b := s.pull r
    exact (b.stay (.refl _) (h r u₀)).byEq (b.sameAt (b.paths (h r u₀))
      (h r u₀) (q r u₀) (e r u₀).rev)

omit p s t in
theorem otherView (h : View E i i M N π) (q : MapTo E M N σ)
    (g : Parallel E M N π σ) : View E i i M N σ := by
  refine ⟨h.source,h.target,q,?_,?_⟩
  · intro Y L m u v r a b l
    have c := h.source.pull r
    exact c.chain (.refl _) (q r a) (h.maps r a) (q r b) (g.backward r a)
      (c.chain (.refl _) (h.maps r a) (h.maps r b) (q r b)
        (h.future r a b l) (g.forward r b))
  · intro Y L m u r a l
    exact h.finish r a (h.source.pass r (q r a) (h.maps r a) (g.backward r a) l)
end Survey
end Place

end IIR.Mahlo

end

section
/-! 语义投影和保守扩张进入原申请时，给出真实函数项。
    这也适用于两个实际投影的合成，以及小场自身的恒等投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
variable {a d e : Field X}

theorem Projection.asLink (p : Projection E i a d π) : Link E i a d (graph π) := by
  let r := p.src.site
  let s := p.dst.site
  let v : MapTo E a.room d.room (eval (graph π)) := graphTo r s p.view.maps
  let e : EqualMap E a.room d.room π (eval (graph π)) := EqualMap.rev (expandGraph r s p.view.maps)
  let u := otherView p.view v (eqPass r p.view.maps v e)
  refine ⟨typedGraph r s p.view.maps,⟨p.src,p.dst,u,?_⟩⟩
  intro Y L m x h k
  obtain ⟨y,b,t⟩ := p.passage h k
  refine ⟨y,b,?_⟩
  intro Z K n w j a₀ t₀
  let l := h.comp j
  let f := (p.src.quoted.pull l).fits (k.pull j)
  exact (t j a₀ t₀).byEq ((r.pull l).sameAt f (p.view.maps l a₀) (v l a₀) (e l a₀))

theorem Link.unit (s : InOrder E i a) :
    Link E i a a (graph (fun _ x => x)) := (Projection.unit s).asLink

theorem Enlarges.asExtend (p : Enlarges E i a d π σ) :
    Extend E i a d (graph π) (graph σ) := by
  let b := p.down.asLink
  let r := p.down.src.site
  let s := p.down.dst.site
  let u := p.down.view
  let m : MapTo E d.room a.room (eval (graph σ)) := graphTo s r p.start.maps
  let k := eqPass s p.start.maps m (EqualMap.rev (expandGraph s r p.start.maps))
  let v := otherView p.start m k
  let t := eqPass r u.maps b.obeys.view.maps (EqualMap.rev (expandGraph r s u.maps))
  refine ⟨b.term,typedGraph s r p.start.maps,⟨b.obeys,v,⟨?_,?_⟩⟩⟩
  · intro Y L n z h z₀
    let c := p.start.maps h z₀
    let d := m h z₀
    exact r.chain h (b.obeys.view.maps h d) (u.maps h d) z₀ (t.backward h d)
      (r.chain h (u.maps h d) (u.maps h c) z₀
        (u.future h d c (k.backward h z₀)) (p.back.forward h z₀))
  · intro Y L n z h z₀
    let c := p.start.maps h z₀
    let d := m h z₀
    exact r.chain h z₀ (u.maps h d) (b.obeys.view.maps h d)
      (r.chain h z₀ (u.maps h c) (u.maps h d) (p.back.backward h z₀)
        (u.future h c d (k.forward h z₀))) (t.forward h d)

theorem Extend.refl (s : InOrder E i a) :
    Extend E i a a (graph (fun _ x => x)) (graph (fun _ x => x)) :=
  (Enlarges.refl s).asExtend

end Survey
end Place

end IIR.Mahlo

end

section
/-! 小场上的拒绝请求。依次对所有投影、某一保守扩张、某一实菜单和
    所有后来的投影量化。菜单宽度在原小层而非扩张的上一层。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d e : Field X}
abbrev Review (X : Type) :=
  ∀ {Y : Type}, Base Y → (Y → X) → Field Y → Row Y → Obj Y → Prop

def readReview (R : Review X) (m : Y → X) (a : Field Y)
    (π : Row Y) (x : Obj Y) : Question Y :=
  fun K n => R K (m ∘ n) (a.to n) (π ∘ n) (x ∘ n)
def Checked (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (R : Review X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Row Y} {x : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π →
      Ready L i (A ∘ m) x → Say L (i+1) (readReview R m d π x)

def future (R : Review X) (π : Row X) (x : Obj X) : Report X :=
  fun K n a f => R K n a (Place.raw (eval f) (π ∘ n)) (x ∘ n)
def bought (i : Nat) (d : Field X) (R : Review X) (π : Row X)
    (x : Obj X) : Question X := ever i d (future R π x)
def after (R : Review X) (m : Y → X) : Review Y := fun L n => R L (m ∘ n)
def bring (i : Nat) (A : Obj X) (R : Review X) (π : Row X) : Report X :=
  fun K n a f => ∃ x, Ready K i (A ∘ n) x ∧
    bought i a (after R n) (Place.raw (eval f) (π ∘ n)) x K id
def challenge (i : Nat) (A : Obj X) (R : Review X) : Report X :=
  fun K n a f => hire i a (bring i (A ∘ n) (after R n) (eval f)) K id
def due (i : Nat) (a : Field X) (A : Obj X) (R : Review X) : Question X :=
  ever i a (challenge i A R)

variable {R : Review X}

theorem Checked.pull (q : Checked E i a A R) (r : Arrow L E m) :
    Checked L i (a.to m) (A ∘ m) (after R m) := fun j => q (r.comp j)

theorem boughtAt (q : Checked E i a A R) (p : Projection E i a d π)
    (x₀ : Ready E i A x) : Say E (i+1) (bought i d R π x) := by
  apply allLinks p.dst
  intro Y L m e f r t k
  exact q r t ((p.pull r).compose k.obeys) (x₀.pull r)

theorem bringAt (a₀ : Form E A (i+1)) (q : Checked E i a A R)
    (p : Projection E i a d π) : Replies E i d (bring i A R π) := by
  intro Y L m e f g r t k
  let b := (tags (a₀.wk r)).total
  let h := (p.pull r).compose k.back.down
  have s := boughtAt (Checked.pull q (r.comp b.drop)) (h.pull b.drop) b.var
  exact Say.reply b s (.refl)

theorem queryAt (a₀ : Form E A (i+1)) (q : Checked E i a A R) :
    Tries E i a (challenge i A R) := by
  intro Y L m d f r t h
  exact someExtension t.toInOrder (bringAt (a₀.wk r) (Checked.pull q r) h.obeys)

theorem dueAt (a₁ : InOrder E i a) (a₀ : Form E A (i+1))
    (q : Checked E i a A R) : Say E (i+1) (due i a A R) :=
  allLinks a₁ (queryAt a₀ q)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 最终位置检验采用本场的实际条件，并可附一族随目标位重读的拒绝。
    原码的小层与外部申请层之间的升降只靠配对和首投影。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

theorem Say.ascend (h : Say E i P) : Say E (i+1) P := by
  obtain ⟨A,t⟩ := h
  refine ⟨Registry.pad i (i+1) A,
    (timesForm t.form (one E (i+1))).level (Nat.max_eq_right (Nat.le_succ i)),?_⟩
  intro Y L m r
  exact (Registry.packProof (j:=i+1) (t.form.wk r)).trans (t.read r)

namespace Survey
open VTree Menu
variable {a d : Field X}
abbrev Refusals X := ∀ {Y : Type}, (Y → X) → Field Y → Row Y → Obj Y → Row Y

def denial (d : Field X) (π : Row X) (H B : Row X) : Question X := fun L m =>
  ∀ {Z : Type} {K : Base Z} {n : Z → _} {v : Obj Z},
    Arrow K L n → Here K (d.room.to (m ∘ n)) v →
    Has K (H ∘ m ∘ n) (atW (π ∘ m ∘ n) v) →
    Has K (B ∘ m ∘ n) v → Halt K (d.room.to (m ∘ n)) v

theorem denialAt {B : Row X} (t : InOrder E i d) (q : Projection E i a d π)
    (h : Fits E a.room i H) (k : Fits E d.room i B) :
    Say E i (denial d π H B) := by
  let x := t.site.points
  let u := h x.drop (q.view.maps x.drop x.var)
  let v := k x.drop x.var
  let w := t.site.bottom x.drop x.var
  let g := Say.each x (Say.embody ((funSpace u (funSpace v w)).level (by simp))) (.refl)
  refine g.congr ?_
  intro Y L m r
  constructor
  · intro z Z K n y e y₀
    let b := r.comp e
    exact (Question.sayTwo (h b (q.view.maps b y₀)) (k b y₀)
      (t.site.bottom b y₀)).mp (z e y₀) (.refl _)
  · intro z Z K n y e y₀
    let b := r.comp e
    apply (Question.sayTwo (h b (q.view.maps b y₀)) (k b y₀) (t.site.bottom b y₀)).mpr
    intro T D o j
    exact z (e.comp j) (y₀.pull j)

def resolve (H : Row X) (B : Refusals X) : Review X :=
  fun K n d π x => denial d π (H ∘ n) (B n d π x) K id

structure Handles (E : Base X) (i : Nat) (a : Field X) (A : Obj X) (B : Refusals X) :
    Prop where
  available : ∀ {Y : Type} {L : Base Y} {m : Y → X} {d : Field Y} {π : Row Y} {x : Obj Y},
    Arrow L E m → Ground L i d → Projection L i (a.to m) d π →
      Ready L i (A ∘ m) x → Fits L d.room i (B m d π x)
  compatible : ∀ {Y Z : Type} {m : Y → X} {d : Field Y} {π : Row Y} {x : Obj Y} (n : Z → Y),
    B (m ∘ n) (d.to n) (π ∘ n) (x ∘ n) = B m d π x ∘ n

theorem Checks {B : Refusals X} (h : Fits E a.room i H)
    (k : Handles E i a A B) : Checked E i a A (resolve H B) := by
  intro Y L m d π x r t e x₀
  have g := denialAt t.toInOrder e (Fits.pull h r) (k.available r t e x₀)
  refine g.ascend.congr ?_
  intro Z K n j
  dsimp only [readReview,resolve]
  rw [k.compatible n]
  exact Iff.rfl

theorem canResolve {B : Refusals X} (s : InOrder E i a) (b : Form E A (i+1))
    (h : Fits E a.room i H) (k : Handles E i a A B) :
    Say E (i+1) (due i a A (resolve H B)) :=
  dueAt s b (Checks h k)

end Survey
end Place

end IIR.Mahlo

end

section
/-! 实际反查空登记。任一新位置并不会自动终止。
    从初始场上的净要求，能在任意真实旧位置、任意后续代入取回旧终止。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Survey
open VTree Menu
variable {a d : Field X}

theorem unitWay (s : InOrder E i a) :
    Parallel E a.room a.room (fun _ x => x) (eval (graph (fun _ x => x))) := by
  have r : MapTo E a.room a.room (fun _ x => x) := fun _ h => h
  exact eqPass s.site r (Link.unit s).obeys.view.maps
    (EqualMap.rev (expandGraph s.site s.site r))

theorem begins (t : Extend E i a d f g) (x₀ : Here E a.room x) :
    Way E a.room x
      (atW (eval (graph (fun _ x => x)))
        (atW (eval f) (atW (eval (graph (fun _ x => x))) (atW (eval g) x)))) := by
  let u := t.back
  let s := u.down.src
  let k := u.down.dst
  let m := Arrow.refl E
  let y := u.start.maps m x₀
  let z := (Link.unit k).obeys.view.maps m y
  let v := u.down.view.maps m z
  exact s.site.chain m x₀ v ((Link.unit s).obeys.view.maps m v)
    (s.site.chain m x₀ (u.down.view.maps m y) v (u.back.backward m x₀)
      (u.down.view.future m y z ((unitWay k).forward m y))) ((unitWay s).forward m v)

theorem emptyReply (a₀ : Form E A (i+1)) :
    ∃ p, Ready E i A p :=
  ⟨_,tagAt a₀ (voidType E i) (trivializeAt i a₀)⟩

end Survey
end Place

end IIR.Mahlo

end

section
/-! 将含有相互依赖字段的一列开放实参编成一个对象类型。
    引出以后再应用只对每个实际字段要求判断换基，不比较函数的代码。 -/
namespace IIR.Mahlo
open Write Script
namespace Place

variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i j l : Nat}
variable {A B C u v w x y z f g b : Obj X} {P Q : Question X} {m : Y → X} {n : Z → Y}
variable {M N S : Room X} {π σ H : Row X} {G : Grid X}

namespace Parcel
open Grove

variable {T : Obj X} {D : Family X} {s : Y → X} {z : Obj Y} {d : X × Term → Y}

/-- 当时可带入整个远端语境的一个代码。β 保证每个实际字段的判断等价。 -/
structure Block (E : Base X) (i : Nat) (L : Base Y) (s : Y → X)
    (T : Obj X) (z : Obj Y) (d : X × Term → Y) : Prop where
  head : Form E T i
  back : Arrow L E s
  join : TermAt L z (T ∘ s)
  inspect : Arrow head.bind L d
  tail : ∀ p : X × Term, s (d p) = p.1
  beta : ∀ {Z : Type} {K : Base Z} {u : Z → Y} {n : Z → X} {w : Obj Z},
    Arrow K L u → Change K E (s ∘ u) n → TermAt K w (T ∘ n) →
    EqAt K (z ∘ u) w (T ∘ s ∘ u) → Change K L u (fun v => d (n v,w v))

theorem final (h : Form E A i) : Block E i h.bind Prod.fst A Prod.snd id :=
  ⟨h,h.drop,h.var,.refl _,fun _ => rfl,
    fun a c f g => c.more h (h.var.pull a) f g⟩

namespace Block
variable (p : Block E i L s T z d)
include p

theorem take {m : Z → X} (r : Arrow K E m) {w : Obj Z} (w₀ : TermAt K w (T ∘ m)) :
    Arrow K L (fun v => d (m v,w v)) :=
  p.inspect.comp (along r p.head w₀)

theorem taken {o : Z → Y} (r : Arrow K L o) {w : Obj Z}
    (w₀ : TermAt K w (T ∘ s ∘ o))
    (e : EqAt K (z ∘ o) w (T ∘ s ∘ o)) :
    Change K L o (fun v => d (s (o v),w v)) :=
  p.beta r (reflChange (p.back.comp r)) w₀ e

theorem run : Change L L id (fun v => d (s v,z v)) :=
  p.taken (.refl _) p.join p.join.same
end Block
end Parcel
end Place

end IIR.Mahlo

end

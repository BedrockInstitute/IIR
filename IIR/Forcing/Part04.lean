import IIR.Forcing.Part03

set_option autoImplicit false

section
/-! 真实基座组成的外部观察点。每条边可换语境及加强条件，
    到新层的边另要求投影到旧基座的未来位置。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

structure World where
  X : Type
  base : Base X
  height : Nat
  room : Room X
  site : Site base height room
  term : Obj X
  here : Here base room term

namespace World
variable (w : World)
abbrev F := family w.height w.room.pt
abbrev names := localNames w.height w.room
abbrev D := {x : Obj w.X // TermAt w.base x w.names}
abbrev endAt := Halt w.base w.room w.term
abbrev args (k : Nat) := Fin k → w.D
abbrev sees (P : Row w.X) := Has w.base P w.term

def after {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) : World :=
  ⟨Y,L,w.height,w.room.to m,w.site.pull r,t,u⟩
def expand {t : Obj w.X} (u : Here w.base (Inner.stage w.height w.room) t) : World :=
  ⟨w.X,w.base,w.height+1,Inner.stage w.height w.room,Inner.large w.site,t,u⟩

def defaultD : w.D := ⟨_,emptyAt (localWords w.site).syntaxTy⟩
def past {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) (x : w.D) :
    (w.after r u).D := ⟨x.val ∘ m,x.property.pull r⟩
def embed {t : Obj w.X} (u : Here w.base (Inner.stage w.height w.room) t) (x : w.D) :
    (w.expand u).D := ⟨_,Inner.lift w.site x.property⟩
end World

inductive Step (gate : World → Prop) : World → World → Type 1 where
  | stay (w : World) : Step gate w w
  | comp {w v u : World} (a : Step gate w v) (b : Step gate v u) : Step gate w u
  | along (w : World) {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t)
      (l : Way L (w.room.to m) (w.term ∘ m) t) : Step gate w (w.after r u)
  | lift (w : World) (g : gate w) {t : Obj w.X} (u : Here w.base (Inner.stage w.height w.room) t)
      (l : Way w.base w.room w.term (atW (Inner.projectAt w.height w.room) t)) :
      Step gate w (w.expand u)

variable {gate : World → Prop} {w v u : World} {k : Nat}

def send : {w v : World} → Step gate w v → w.D → v.D
  | _, _, .stay _, x => x
  | _, _, .comp a b, x => send b (send a x)
  | _, _, .along w r u _, x => w.past r u x
  | _, _, .lift w _ u _, x => w.embed u x

theorem pass (a : Step gate w v) : w.endAt → v.endAt := by
  induction a with
  | stay => exact id
  | comp _ _ h k => exact k ∘ h
  | along w r u l =>
    exact fun h => w.site.pass r (w.here.pull r) u l (h.pull r)
  | lift w g u l =>
    let q := Inner.reserved w.site
    exact fun h => q.finish (Arrow.refl _) u (w.site.pass (Arrow.refl _) w.here
      (q.maps (Arrow.refl _) u) l h)

def frame (gate : World → Prop) : Frame where
  World := World
  D := World.D
  Map := Step gate
  stay := .stay _
  comp := .comp
  send := send
  here _ := rfl
  path _ _ _ := rfl
  stop := World.endAt
  keep := pass
  seed := World.defaultD

end VTree.Tower

end IIR.Mahlo

end

section
/-! 开放有界式跨任意有限条实际边保持。升层时先走到投影位置，
    以原小断言的保持性前进，再用逐项 Kept 读入新位置。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {gate : World → Prop} {w v u : World} {k : Nat}
variable {ρ σ : w.args k} {x y : w.D}

open Bounded (Code)
def values (w : World) (ρ : w.args k) : Fin k → Obj w.X := fun z => (ρ z).val
theorem valuesAt (w : World) (ρ : w.args k) :
    Bounded.Env w.base w.height w.F (values w ρ) := fun t => (ρ t).property

def move (a : Step gate w v) (ρ : w.args k) : v.args k := fun t => send a (ρ t)
def test (w : World) (A : Code k) (ρ : w.args k) :=
  Bounded.val w.height w.height w.F w.room (words w.room) A (values w ρ)
abbrev reads (w : World) (A : Code k) (ρ : w.args k) := w.sees (test w A ρ)

theorem fixed (w : World) (A : Code k) (ρ : w.args k) :
    Fixed w.base w.room w.height (test w A ρ) :=
  (Bounded.semantics (localWords w.site) A).point (valuesAt w ρ)

theorem rolled {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (z : Here L (w.room.to m) t)
    (e : Way L (w.room.to m) (w.term ∘ m) t) (A : Code k) (ρ : w.args k) :
    test w A ρ ∘ m = test (w.after r z) A (move (Step.along (gate:=gate) w r z e) ρ) :=
  Bounded.shiftVal A (values w ρ) m

theorem pushed (A : Code k) (a : Step gate w v) (h : reads w A ρ) :
    reads v A (move a ρ) := by
  induction a with
  | stay => exact h
  | comp _ _ g k => exact k (g h)
  | along w r z e =>
    unfold reads
    rw [← rolled]
    exact (fixed w A ρ).move r (w.here.pull r) z e (h.pull r)
  | lift w g z e =>
    let q := Inner.reserved w.site
    let b := Bounded.portable w.height w.height (w.height+1) A (Inner.shift w.site)
      q (valuesAt w ρ)
    exact b.liftAt q.toView z (b.before.move (Arrow.refl _) w.here
      (q.maps (Arrow.refl _) z) e h)

theorem contradicted (w : World) (A : Code k) (ρ : w.args k)
    (h : reads w (.deny A) ρ) (p : reads w A ρ) : w.endAt :=
  w.site.against (fixed w A ρ).typed w.here h p

theorem absence (gate : World → Prop) (w : World) (A : Code k) (ρ : w.args k) :
    reads w (.deny A) ρ ↔
      ∀ {v : World} (a : Step gate w v), reads v A (move a ρ) → v.endAt := by
  constructor
  · intro p v a h
    exact contradicted v A _ (pushed _ a p) h
  · intro f
    refine w.site.dismiss (fixed w A ρ).typed w.here ?_
    intro Y L m t r z e h
    change Has L (test w A ρ ∘ m) t at h
    rw [rolled (gate:=gate) r z e] at h
    exact f (.along w r z e) h

theorem restore (A : Code k) (ρ : w.args k)
    (e : ∀ {v : World} (a : Step gate w v),
      (∀ {u : World} (b : Step gate v u), reads u A (move b (move a ρ)) → u.endAt) → v.endAt) :
    reads w A ρ :=
  (fixed w A ρ).extract w.here
    ((absence gate w (.deny A) ρ).mpr fun a h => e a ((absence gate _ A _).mp h))
end VTree.Tower

end IIR.Mahlo

end

section
/-! 有界存在的内外消去。世界可任意升层，但已有见证的取得只用当前层，
    故原小分枝上的存在与 Beth 全域存在给出完全相同的真值。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {gate : World → Prop} {w v u : World} {k : Nat}
variable {ρ σ : w.args k} {x y : w.D}
open Bounded (Code formula)
open SetLogic (cons)

def truth (gate : World → Prop) (A : Code k) : (frame gate).Truth k where
  atW := fun {w} ρ => reads w A ρ
  push := fun {_ _} a {_} h => pushed A a h
  stable := fun {_ _} h => restore (gate:=gate) A _ h

theorem valuesCons (x : w.D) (ρ : w.args k) :
    values w (cons x ρ) = cons x.val (values w ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem notAt (gate : World → Prop) (A : Code k) :
    truth gate (.deny A) = (truth gate A).deny :=
  Frame.Truth.equal fun ρ => absence gate _ A ρ

theorem bothAt (gate : World → Prop) (A B : Code k) :
    truth gate (.meet A B) = (truth gate A).meet (truth gate B) :=
  Frame.Truth.equal (fun {w} ρ => paired (fixed w A ρ) (fixed w B ρ) (World.here w))

def condition (d : Fin k) (A : Code (k+1)) := Code.meet (.mem 0 d.succ) A

theorem witness (d : Fin k) (A : Code (k+1)) (x : w.D)
    (h : reads w (condition d A) (cons x ρ)) : reads w (.seek d A) ρ := by
  let p := (Bounded.semantics (localWords w.site) A).scope (valuesAt w ρ)
  let u := (paired (fixed w (.mem 0 d.succ) (cons x ρ)) (fixed w A (cons x ρ)) w.here).mp h
  refine p.give (ρ d).property w.here x.property u.1 ?_
  rw [Bounded.entry,← valuesCons x]
  exact u.2

theorem use (gate : World → Prop) (d : Fin k) (A : Code (k+1))
    (h : reads w (.seek d A) ρ)
    (g : ∀ {v : World} (a : Step gate w v) (x : v.D),
      reads v (condition d A) (cons x (move a ρ)) → v.endAt) : w.endAt := by
  let p := (Bounded.semantics (localWords w.site) A).scope (valuesAt w ρ)
  refine p.useAt (ρ d).property w.here w.site.stopped h ?_
  intro Y L m t y r z e y₀ hy h₀
  let v := w.after r z
  let a := Step.along (gate:=gate) w r z e
  let x : v.D := ⟨y,y₀⟩
  let σ := cons x (move a ρ)
  apply g a x
  refine (paired (fixed v (.mem 0 d.succ) σ) (fixed v A σ) v.here).mpr ⟨hy,?_⟩
  rw [Bounded.shiftOpen,Bounded.entry] at h₀
  unfold test σ
  rw [valuesCons]
  exact h₀

theorem seekAt (gate : World → Prop) (d : Fin k) (A : Code (k+1)) :
    truth gate (.seek d A) = (truth gate (condition d A)).someAt := by
  apply Frame.Truth.equal
  intro w ρ
  constructor
  · intro h v a k₀
    exact use gate d A (w:=v) (ρ:=move a ρ) (pushed _ a h)
      (fun b x e => k₀ b x (Step.stay _) e)
  · intro h
    refine restore (gate:=gate) (.seek d A) ρ ?_
    intro v a e
    apply h a
    intro u b x o c jh
    have r := Frame.insert (M:=frame gate) c ((frame gate).move b ((frame gate).move a ρ)) x
    rw [r] at jh
    exact e (.comp b c) (witness d A _ jh)

end VTree.Tower

end IIR.Mahlo

end

section
/-! 不解释额外的一元谓词即可在任意延伸策略下得到原 SetLogic.Matrix 的读回与持久性。
    同一原式的不同解释码于是给出相同的外部断言。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {gate : World → Prop} {w v u : World} {k : Nat}
variable {ρ σ : w.args k} {x y : w.D}
open Bounded (Code formula)
open SetLogic (cons)
variable {ad : (frame gate).Truth 1}

def diagram (gate : World → Prop) (ad : (frame gate).Truth 1) :
    Diagram (frame gate) where
  mem := truth gate (.mem 0 1)
  ad := ad

theorem interpretation (ad : (frame gate).Truth 1) (A : Code k) :
    (diagram gate ad).val (formula A) = truth gate A := by
  induction A with
  | mem x y => rfl
  | deny t h => rw [formula,Diagram.opposite,h,notAt]
  | meet t u h g => rw [formula,Diagram.val,h,g,bothAt]
  | seek y t h =>
    rw [formula,SetLogic.bex,Diagram.val,Diagram.val,h,seekAt,condition,bothAt]
    rfl

abbrev Sat (ad : (frame gate).Truth 1) (w : World) (ρ : w.args k) (A : SetLogic.F k) :=
  (diagram gate ad).Holds (w:=w) ρ A

theorem matrixAt (ad : (frame gate).Truth 1) (w : World) (ρ : w.args k) (A : Code k) :
    Sat ad w ρ (formula A) ↔ reads w A ρ := by
  unfold Sat Diagram.Holds
  rw [interpretation]
  rfl

def blank (gate : World → Prop) : (frame gate).Truth 1 where
  atW := fun {_} _ => True
  push := fun {_ _} _ {_} _ => trivial
  stable := fun {_ _} _ => trivial

end VTree.Tower

end IIR.Mahlo

end

section
/-! 变动高度下的同名与成员。未来位置可以有真新增名，
    在原层全部开放代换上核过两个名字同成员，足以给所有未来位置同成员。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {gate : World → Prop} {w v u : World} {k : Nat}
variable {ρ σ : w.args k} {x y : w.D}
open Bounded (Code formula)
open SetLogic (cons)
variable {ad : (frame gate).Truth 1}

abbrev related (w : World) (x y : w.D) :=
  w.sees (similar w.height w.height w.F w.room (words w.room) x.val y.val)
abbrev inside (w : World) (x y : w.D) :=
  w.sees (member w.height w.height w.F w.room (words w.room) x.val y.val)
theorem persist (a : Step gate w v) (p : inside w x y) :
    inside v (send a x) (send a y) :=
  pushed (.mem 0 1) a (ρ:=cons x (fun _ : Fin 1 => y)) p

theorem relay (a : Step gate w v) (p : related w x y) :
    related v (send a x) (send a y) := by
  induction a with
  | stay => exact p
  | comp _ _ a b => exact b (a p)
  | along w r z e =>
    exact ((localWords w.site).similarAt x.property y.property).move r
      (w.here.pull r) z e (p.pull r)
  | lift w _ z e =>
    let q := Inner.reserved w.site
    let b := (Inner.shift w.site).equality q x.property y.property
    exact b.liftAt q.toView z (b.before.move (Arrow.refl _) w.here
      (q.maps (Arrow.refl _) z) e p)

theorem relatedRefl (x : w.D) : related w x x :=
  (localWords w.site).self x.property w.here

theorem resize {x' y' : w.D} (p : related w x x') (q : related w y y') :
    inside w x y ↔ inside w x' y' :=
  (localWords w.site).replace x.property y.property x'.property y'.property w.here p q

theorem extent (gate : World → Prop) (w : World) (x y : w.D) :
    related w x y ↔ ∀ {v : World} (a : Step gate w v) (z : v.D),
      (inside v z (send a x) ↔ inside v z (send a y)) := by
  constructor
  · exact fun p {_} a z => resize (relatedRefl z) (relay a p)
  · intro h
    refine ((localWords w.site).extension x.property y.property w.here).mpr ?_
    intro Y L m t u r z e u₀
    exact h (.along w r z e) ⟨u,u₀⟩

end VTree.Tower

end IIR.Mahlo

end

section
/-! 在不升层的局部试验中，任意多次连续换基等同于一次。
    对有界式，升层策略或一元谓词的选取均不影响当前值。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {gate : World → Prop} {w v u : World} {k : Nat}
variable {ρ σ : w.args k} {x y : w.D}
open Bounded (Code formula)
open SetLogic (cons)
variable {ad : (frame gate).Truth 1}

def flat (_ : World) : Prop := False

theorem single (a : Step flat w v)
    (P : (v : World) → (w.D → v.D) → Prop)
    (h : ∀ {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
      (r : Arrow L w.base m) (u : Here L (w.room.to m) t),
      Way L (w.room.to m) (w.term ∘ m) t → P (w.after r u) (w.past r u)) : P v (send a) := by
  induction a with
  | stay w => exact h (Arrow.refl _) w.here (w.site.stay (Arrow.refl _) w.here)
  | along w r z e => exact h r z e
  | lift _ g _ _ => exact g.elim
  | @comp w v u a b k l =>
    refine k (fun v f => ∀ {u : World} (g : v.D → u.D),
      (∀ (R : (t : World) → (v.D → t.D) → Prop),
        (∀ {Y : Type} {L : Base Y} {m : Y → v.X} {t : Obj Y}
          (r : Arrow L v.base m) (z : Here L (v.room.to m) t),
          Way L (v.room.to m) (v.term ∘ m) t → R (v.after r z) (v.past r z)) →
        R u g) → P u (g ∘ f)) ?_ (send b) l
    intro Y L m t r z e u g i
    apply i (fun u g => P u (g ∘ w.past r z))
    intro Z K n f d f₀ j
    exact h (r.comp d) f₀
      (w.site.chain (r.comp d) (w.here.pull (r.comp d)) (z.pull d) f₀ (e.pull d) j)

abbrev At (w : World) (ρ : w.args k) (A : SetLogic.F k) := Sat (blank flat) w ρ A

end VTree.Tower

end IIR.Mahlo

end

section
/-! 任意纯式在实有参数所界的域内，其原式真值已经完全由同高度的局部试验决定。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {gate : World → Prop} {w v u : World} {k : Nat}
variable {ρ σ : w.args k} {x y : w.D}
open Bounded (Code formula)
open SetLogic (cons)
variable {ad : (frame gate).Truth 1}

theorem restricted {A : SetLogic.F k} (h : SetLogic.Pure A) (d : Fin k) :
    SetLogic.Matrix (SetLogic.restrict d A) := by
  induction h with
  | pos => exact .pos
  | negative => exact .negated
  | both _ _ p q => exact .both (p d) (q d)
  | join _ _ p q => exact .either (p d) (q d)
  | each _ p => exact .every (p d.succ)
  | some _ p => exact .some (p d.succ)

theorem pureRen {A : SetLogic.F k} (h : SetLogic.Pure A) {n : Nat} (r : SetLogic.Ren k n) :
    SetLogic.Pure (SetLogic.ren r A) := by
  induction h generalizing n with
  | pos => exact .pos
  | negative => exact .negative
  | both _ _ p q => exact .both (p r) (q r)
  | join _ _ p q => exact .join (p r) (q r)
  | each _ p => exact .each (p (SetLogic.up r))
  | some _ p => exact .some (p (SetLogic.up r))

def limit (A : SetLogic.F k) := SetLogic.restrict 0 (SetLogic.wk A)

abbrev Real (w : World) (d : w.D) (ρ : w.args k) (A : SetLogic.F k) :=
  At w (cons d ρ) (limit A)

end VTree.Tower

end IIR.Mahlo

end

section
/-! 相对化、改名和参数代入，全部沿 SetLogic 的原始 de Bruijn 语法。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem upComp (a : Ren k n) (b : Ren n l) : up (b ∘ a) = up b ∘ up a := by
  funext t
  cases t using Fin.cases <;> rfl

theorem twice (a : Ren k n) (b : Ren n l) (A : F k) :
    ren b (ren a A) = ren (b ∘ a) A := by
  induction A generalizing n l with
  | mem | nmem | ad | nad => rfl
  | and _ _ h p | or _ _ h p => simp only [ren,h,p]
  | all _ h | ex _ h => simp only [ren,h,upComp]

theorem cutRename (d : Fin k) (f : Ren k n) (A : F k) :
    ren f (SetLogic.restrict d A) = SetLogic.restrict (f d) (ren f A) := by
  induction A generalizing n with
  | mem | nmem | ad | nad => rfl
  | and _ _ h p | or _ _ h p => simp only [ren,SetLogic.restrict,h,p]
  | all _ h | ex _ h =>
    simp only [ren,SetLogic.restrict,ball,bex,h]
    rfl

theorem cutNeg (d : Fin k) (A : F k) :
    SetLogic.restrict d (neg A) = neg (SetLogic.restrict d A) := by
  induction A with
  | mem | nmem | ad | nad => rfl
  | and _ _ h p | or _ _ h p => simp only [neg,SetLogic.restrict,h,p]
  | all _ h | ex _ h => simp only [neg,SetLogic.restrict,ball,bex,h]

theorem negRename (f : Ren k n) (A : F k) :
    ren f (neg A) = neg (ren f A) := by
  induction A generalizing n with
  | mem | nmem | ad | nad => rfl
  | and _ _ h p | or _ _ h p => simp only [neg,ren,h,p]
  | all _ h | ex _ h => simp only [neg,ren,h]

theorem limitNeg (A : F k) : limit (neg A) = neg (limit A) := by
  unfold limit SetLogic.wk
  rw [negRename,cutNeg]
theorem limitImpl (A B : F k) : limit (imp A B) = imp (limit A) (limit B) := by
  change SetLogic.F.or (limit (neg A)) (limit B) = _
  rw [limitNeg]
  rfl

theorem shiftLimit (a : Fin n) (f : Ren k n) (A : F k) :
    ren (cons a f) (limit A) = SetLogic.restrict a (ren f A) := by
  unfold limit SetLogic.wk
  rw [cutRename,twice]
  rfl

abbrev localDiagram := diagram flat (blank flat)

theorem namedAt (ρ : w.args n) (a : Fin n) (f : Ren k n) (A : F k) :
    At w ρ (SetLogic.restrict a (ren f A)) ↔ Real w (ρ a) (ρ ∘ f) A := by
  rw [← shiftLimit]
  have e : ρ ∘ cons a f = cons (ρ a) (ρ ∘ f) := by
    funext t
    cases t using Fin.cases <;> rfl
  change localDiagram.Holds (w:=w) ρ _ ↔ _
  unfold Diagram.Holds
  rw [Diagram.renamed]
  change At w (ρ ∘ cons a f) (limit A) ↔ _
  rw [e]

theorem realRename (d : w.D) (ρ : w.args n) (f : Ren k n) (A : F k) :
    Real w d ρ (ren f A) ↔ Real w d (ρ ∘ f) A := by
  change At w (cons d ρ) (SetLogic.restrict 0 (ren Fin.succ (ren f A))) ↔ _
  rw [twice]
  exact namedAt _ _ _ _

theorem added (d x : w.D) (ρ : w.args k) (A : F (k+1)) :
    At w (cons x (cons d ρ)) (SetLogic.restrict 1 (ren (up Fin.succ) A)) ↔
      Real w d (cons x ρ) A := by
  have e : cons x (cons d ρ) ∘ up Fin.succ = cons x ρ := by
    funext t
    cases t using Fin.cases <;> rfl
  rw [namedAt,e]
  rfl

end VTree.Tower

end IIR.Mahlo

end

section
/-! 域内各条量词的直接读法。每个变元都在实际成员处取值，
    否定、蕴涵和存在的消去仍须遍历全部同层后继。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

theorem pushAt (a : Step flat w v) (p : At w ρ A) :
    At v (move a ρ) A := (localDiagram.val A).push (w:=w) (v:=v) (ρ:=ρ) a p

theorem moveCons (a : Step flat w v) (x : w.D) (ρ : w.args k) :
    move a (cons x ρ) = cons (send a x) (move a ρ) := by
  funext t
  cases t using Fin.cases <;> rfl

theorem progress (a : Step flat w v) (p : Real w d ρ A) :
    Real v (send a d) (move a ρ) A := by
  let h := pushAt a (A:=limit A) (ρ:=cons d ρ) p
  rw [moveCons] at h
  exact h

theorem atNeg (w : World) (ρ : w.args k) (A : F k) :
    At w ρ (neg A) ↔ ∀ {v} (a : Step flat w v), At v (move a ρ) A → v.endAt := by
  change (localDiagram.val (neg A)).atW (w:=w) ρ ↔ _
  rw [Diagram.opposite]
  rfl

theorem realNeg (d : w.D) (ρ : w.args k) (A : F k) :
    Real w d ρ (neg A) ↔ ∀ {v} (a : Step flat w v),
      Real v (send a d) (move a ρ) A → v.endAt := by
  unfold Real
  rw [limitNeg,atNeg]
  simp only [moveCons]

theorem realImp (d : w.D) (ρ : w.args k) (A B : F k) :
    Real w d ρ (imp A B) ↔
      ∀ {v} (a : Step flat w v), Real v (send a d) (move a ρ) A →
        Real v (send a d) (move a ρ) B := by
  unfold Real
  rw [limitImpl]
  constructor
  · intro h v a
    have z : At v (move a (cons d ρ)) (imp (limit A) (limit B)) := pushAt (ρ:=cons d ρ) (A:=imp (limit A) (limit B)) a h
    rw [moveCons] at z
    exact Diagram.applyAt (d:=localDiagram) (w:=v) (A:=limit A) (B:=limit B)
      (ρ:=cons (send a d) (move a ρ)) z
  · intro g
    apply Diagram.imply (d:=localDiagram) (w:=w) (A:=limit A) (B:=limit B) (ρ:=cons d ρ)
    intro v a
    rw [Frame.insert (M:=frame flat) (w:=w) (v:=v) (ρ:=ρ) a d]
    exact g a

theorem realAll (d : w.D) (ρ : w.args k) (A : F (k+1)) :
    Real w d ρ (.all A) ↔ ∀ {v} (a : Step flat w v) (x : v.D),
      inside v x (send a d) → Real v (send a d) (cons x (move a ρ)) A := by
  let R := SetLogic.restrict 1 (ren (up Fin.succ) A)
  change At w (cons d ρ) (ball 0 R) ↔ _
  constructor
  · intro h v a x p
    have t : At v (move a (cons d ρ)) (ball 0 R) := pushAt (ρ:=cons d ρ) (A:=ball 0 R) a h
    rw [moveCons] at t
    exact (added (w:=v) (send a d) x (move a ρ) A).mp (Diagram.read (M:=frame flat) (d:=localDiagram) (w:=v) (x:=0)
      (ρ:=cons (send a d) (move a ρ)) (B:=R) t x p)
  · intro h
    refine Diagram.bounded (d:=localDiagram) (w:=w) (x:=0) (ρ:=cons d ρ) (B:=R) ?_
    intro v a x p
    rw [Frame.insert (M:=frame flat) (w:=w) (v:=v) (ρ:=ρ) a d]
    exact (added _ _ _ _).mpr (h a x p)

theorem realNow {C : F (k+1)} (p : Real w d ρ (.all C)) (x : w.D) (h : inside w x d) :
    Real w d (cons x ρ) C := (realAll d ρ C).mp p (.stay _) x h

end VTree.Tower

end IIR.Mahlo

end

section
/-! 内部存在用任一未来否定作为消去。这里没有选出对全部输入一致的真实见证。 -/
namespace IIR.Mahlo
open Write Script Beth
namespace VTree.Tower
open Place

variable {w v u : World} {k n l : Nat} {d x y z : w.D}
variable {ρ σ : w.args k} {A B : SetLogic.F k}
open SetLogic (F cons Ren up ren neg ball bex imp)
open Bounded (Code formula)

def Reject (w : World) (d : w.D) (ρ : w.args k) (C : F (k+1)) :=
  ∀ {v} (a : Step flat w v) (x : v.D), inside v x (send a d) →
    Real v (send a d) (cons x (move a ρ)) C → v.endAt

theorem missed (d : w.D) (ρ : w.args k) (C : F (k+1)) :
    Real w d ρ (.all (neg C)) ↔ Reject w d ρ C := by
  rw [realAll]
  constructor
  · intro p v a x e
    exact (realNeg _ _ _).mp (p a x e) (.stay _)
  · intro h v a x e
    apply (realNeg _ _ _).mpr
    intro u b
    rw [moveCons]
    exact h (.comp a b) (send b x) (persist b e)

theorem realEx (d : w.D) (ρ : w.args k) (C : F (k+1)) :
    Real w d ρ (.ex C) ↔ ∀ {v} (a : Step flat w v),
      Reject v (send a d) (move a ρ) C → v.endAt := by
  have e : SetLogic.F.ex C = neg (.all (neg C)) := by simp only [neg,Bounded.involution]
  rw [e,realNeg]
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr (missed _ _ _) Iff.rfl

end VTree.Tower

end IIR.Mahlo

end

import IIR.Collection.Part04

set_option autoImplicit false

section
/-! 把每个已登记地址上的问题装配成一条共同守卫。 -/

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

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

def entriesOf (i : Nat) (s : Booklet X) (f : Obj X) :=
  abs (approval i (s.to Prod.fst) (next f) (act (next s.names) Prod.snd))

def announcement (i : Nat) (s : Booklet X) (f : Obj X) :=
  Guard.universal i (family i s.base.pt) (bright i) s.width (entriesOf i s f)

theorem Tasks.part (p : Tasks E i s H f) (k : Built E i s) :
    TermAt k.baseOK.small.bind
      (approval i (s.to Prod.fst) (next f) (act (next s.names) Prod.snd))
      (next (localNames i s.base)) := by
  let b := k.baseOK.small
  let a := k.pull b.drop
  exact acceptedTyped a.book.original.source (data a)
    ((p.pull b.drop).onResident a (a.resident b.var)).1 (sheetAt a)

theorem Tasks.indexed (p : Tasks E i s H f) (k : Built E i s) :
    TermAt E (entriesOf i s f) (line s.width (localNames i s.base)) :=
  funLam k.baseOK.small (localWords k.book.original.source).namesTy (p.part k)

theorem Tasks.unfoldAt (p : Tasks E i s H f) (k : Built E i s) (t₀ : TermAt E t s.width) :
    EqAt E (act (entriesOf i s f) t) (approval i s f (act s.names t)) (localNames i s.base) :=
  Script.beta k.baseOK.small ((localWords k.book.original.source).namesTy.wk k.baseOK.small.drop)
    (p.part k) t₀

theorem Tasks.typedAt (p : Tasks E i s H f) (k : Built E i s) :
    TermAt E (announcement i s f) (localNames i s.base) :=
  universalAt (localWords k.book.original.source).syntaxTy
    (alwaysOn k.book.original.source).typed k.baseOK.small (p.indexed k)

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在同一个实际内场合并全部首题的许可。 -/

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

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

theorem Tasks.equalAt (p : Tasks E i s H f) (k : Built E i s)
    (u : View E i i s.base N π) (t₀ : TermAt E t s.width) (w₀ : Here E N w) :
    Has E (meaning i s.base N π (act (entriesOf i s f) t)) w ↔
    Has E (meaning i s.base N π (approval i s f (act s.names t))) w := by
  let h := p.onResident k (k.resident t₀)
  let a := use k.baseOK.small (localWords k.book.original.source).namesTy (p.indexed k) t₀
  let b := acceptedTyped k.book.original.source (data k) h.1 (sheetAt k)
  let e := (Guard.read u).guardEq a b (p.unfoldAt k t₀) w₀
  exact ⟨fun z => z.byEq e,fun z => z.byEq e.rev⟩

theorem Tasks.paid (a : Foyer E i s c) (p : Tasks E i s H f)
    (w₀ : Here E c.room w) (h : Has E H (atW c.home w)) :
    Has E (signAt i s c (announcement i s f)) w := by
  let k := a.booklet
  let v := a.reader
  let b := k.baseOK.small
  apply (Guard.every (Guard.along v) (litAlong v) b (p.indexed k) w₀).mpr
  apply ((Guard.read v).guards b (p.indexed k)).bring w₀
  intro Y L m x r x₀
  let k' := k.pull r
  let p' := p.pull r
  exact (p'.equalAt k' (v.pull r) x₀ (w₀.pull r)).mpr
    (Tasks.affirm (a.pull r) p' (k'.resident x₀) (w₀.pull r) (h.pull r))

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 永久登记一次合取，逐地址在任意换域读回单笔拒绝。 -/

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

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

def PaidIf (E : Base X) (i : Nat) (M : Room X) (d : Field X)
    (π H : Row X) (x : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {a : Field Y} {σ : Row Y} {v : Obj Y},
    Arrow L E m → Ground L i a → Projection L i (d.to m) a σ →
    Here L a.room v → Has L (H ∘ m) (atW σ v) →
    Has L (meaning i (M.to m) a.room (raw σ (π ∘ m)) (x ∘ m)) v

theorem announcementMove (i : Nat) (s : Booklet X) (f : Obj X) (m : Y → X) :
    announcement i s f ∘ m = announcement i (s.to m) (f ∘ m) := by
  rfl

theorem reserve (a : Foyer E i s c) (p : Tasks E i s H f)
    (w₀ : Projection E i ⟨c.room,d₀⟩ d unitRow)
    (v : Understood E i s.base ⟨c.room,d₀⟩ d (anchorPath s c) (announcement i s f)) :
    PaidIf E i s.base d (anchorPath s c) (raw c.home H) (announcement i s f) := by
  intro Y L m b σ u r g t u₀ h
  let y := ((w₀.pull r).compose t).view
  apply (v r g t).liftAt y u₀
  rw [announcementMove]
  exact Tasks.paid (a.pull r) (p.pull r) (y.maps (.refl _) u₀) h

theorem atSlot (a : Built E i s) (p : Tasks E i s H f)
    (l : View E i i s.base N π) (w₀ : Here E N w)
    (h : Has E (meaning i s.base N π (announcement i s f)) w) (x₀ : TermAt E x s.width)
    (z : Has E (reject i s.base N π (citizen i s) (act f (act s.names x)) (sheet i s)) w) :
    Halt E N w := by
  let b := a.baseOK.small
  let v := p.indexed a
  let m := ((Guard.read l).guards b v).apply w₀
    ((Guard.every (Guard.along l) (litAlong l) b v w₀).mp h) x₀
  let k := (p.equalAt a l x₀ w₀).mp m
  let j := p.onResident a (a.resident x₀)
  exact l.target.against (Registering.valid l (data a) j.1 (sheetAt a)).typed
    w₀ ((acceptedTruth l (data a) j.1 (sheetAt a) w₀).mp k) z

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 得到主场所需的一切地址与一切后继上的实际应答。 -/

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

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

def Stands (E : Base X) (i : Nat) (s : Booklet X) (d : Field X)
    (π H : Row X) (f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x : Obj Y}, Arrow L E m →
    TermAt L x (s.width ∘ m) →
  ∀ {Z : Type} {K : Base Z} {n : Z → Y} {a : Field Z} {σ : Row Z} {w : Obj Z},
    Arrow K L n → Ground K i a → Projection K i ((d.to m).to n) a σ →
    Here K a.room w → Has K (H ∘ m ∘ n) (atW σ w) →
    Has K (reject i ((s.base.to m).to n) a.room (raw σ (π ∘ m ∘ n))
      (citizen i s ∘ m ∘ n) (act (f ∘ m) (act (s.names ∘ m) x) ∘ n)
      (sheet i s ∘ m ∘ n)) w → Halt K a.room w

theorem stand (a : Built E i s) (p : Tasks E i s H f)
    (v : View E i i s.base d.room π)
    (h : PaidIf E i s.base d π τ (announcement i s f)) :
    Stands E i s d π τ f := by
  intro Y L m x r x₀ Z K n b σ w z g u w₀ j t
  let y := r.comp z
  let l := (v.pull y).compose u.view
  have v₁ := h y g u w₀ j
  rw [announcementMove] at v₁
  exact atSlot (a.pull y) (p.pull y) l w₀ v₁ (x₀.pull z) t

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 同一扩张保留域内收集与全部首题，无须先行选定共同回答名单。 -/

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

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

theorem sameRoom (u : View E i i M d.room π) (t : Ground E i d)
    (x₀ : TermAt E x (localNames i M)) :
    ∃ v, Ground E i ⟨d.room,v⟩ ∧ Enlarges E i d ⟨d.room,v⟩ unitRow unitRow ∧
      Understood E i M d ⟨d.room,v⟩ π x := by
  obtain ⟨c,l,q,f⟩ := Guard.register u x₀
  let b : Bank E i d.room d.cases := ⟨t.site,t.quoted,t.dense⟩
  obtain ⟨v,g,b₁,j,h,_⟩ := b.three ⟨t.site,l,q⟩ b
  let s := Enlarges.refl t.toInOrder
  refine ⟨v,⟨g.order,t.name,b₁⟩,⟨⟨t.toInOrder,g.order,s.down.view,j⟩,s.start,s.back⟩,?_⟩
  intro Y L m d' σ r z k
  exact f r z k.view (Carry.seq (Refines.under h r) k.passage k.view.maps)

theorem joint (a : Assembled E i s c d₀ σ)
    (h : EveryInstance E i i (localNames i s.base) c.room (tableValues i s c) b₁
      (Recite.rosterName i s)) (p : Tasks E i s H f) :
    ∃ e, Ground E i e ∧ Enlarges E i s.origin e c.home σ ∧
      Recite.Secured E i s.base e (anchorPath s c) (Recite.message i s b₁) ∧
      Stands E i s e (anchorPath s c) (raw c.home H) f := by
  let b := a.lamp.ready
  let k := b.booklet
  obtain ⟨d,g,j,h'⟩ := sameRoom b.reader a.ground (p.typedAt k)
  let v := b.reader.compose j.down.view
  let l := Recite.entryTyped a b₁
  obtain ⟨e,y,t,r⟩ := rememberSeed v g l
  let z := j.down.compose t.down
  let a₀ := a.enlarged
  let u := b.reader.compose z.view
  have g₀ : Recite.completeAt E i s.base c.room (anchorPath s c) (Recite.message i s b₁) :=
    (Recite.completeAt.equivalent b.reader a.lamp.all.code (Recite.certificate b₁)).mpr
      ((Recite.exactTest (Guard.read b.reader) a.lamp.all.code b₁).mpr h)
  refine ⟨e,y,Duplex.stack a₀ (Duplex.stack j t),?_,?_⟩
  · exact Recite.completeAt.keepAll g₀ r t.down
  · exact stand k p u (reserve b p z (Understood.relay h' t.down))

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 整册为一份外部合法名单，内部只按已到的小族消费。 -/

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

open Bounded (Env Align change binary)
variable {τ₀ : Fin k → Obj X} {d₀ : Cases X}

namespace Banner

theorem sheetSlots (k : Built E i s) {x : Obj Y} (r : Arrow L E m)
    (x₀ : TermAt L x (classOf i (citizen i s) (sheet i s) ∘ m)) :
    Hull.Has L (citizen i s ∘ m) (s.width ∘ m) (s.names ∘ m)
      (item i (citizen i s ∘ m) (sheet i s ∘ m) x) := by
  let a := k.pull r
  let b := a.baseOK.small
  let u := a.book.names.names
  let t := x₀.conv (tagBeta (data a) b u)
  exact ⟨_,t,(tagged (data a) b u t).rev⟩

end Banner
end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 两个可打包的开放语境可以直接相接。后半段允许依赖前半段的全部字段。 -/
namespace IIR

namespace Mahlo.Place.Parcel
open Write Script Grove
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i : Nat}
variable {A : Obj X} {B u : Obj Y} {v : Obj Z} {m : Y → X} {n : Z → Y}
variable {d : X × Term → Y} {e : Y × Term → Z}

theorem Block.glueNext (p : Block E i L m A u d) (q : Block L i K n B v e) :
    Code E i K (m ∘ n) := by
  let b := q.head.wk p.inspect
  let a := along (p.back.comp q.back) p.head (p.join.pull q.back)
  let z := q.join.conv ((p.run.atType q.head).pull q.back)
  let s := pairing p.head b
  let t := along (p.inspect.comp b.drop) q.head b.var
  refine ⟨_,_,(e ∘ fun r : (X × Term) × Term => (d r.1,r.2)) ∘ unpacked i A (B ∘ d),
    s.total,p.back.comp q.back,pairingHere p.head a b z,
    q.inspect.comp (t.comp s.unpacking),?_,?_⟩
  · intro r
    let w := unpacked i A (B ∘ d) r
    exact (congrArg m (q.tail (d w.1,w.2))).trans (p.tail w.1)
  · intro U J l o w r c y f
    let h := compared p.head (a.comp r) b (z.pull r) c y f
    let l₀ := b.drop.comp h.snd
    have k := p.beta (q.back.comp r) c (p.head.var.pull l₀)
      (h.onValue (p.head.wk (p.head.drop.comp b.drop)) (p.head.var.pull b.drop))
    exact q.beta r k (b.var.pull h.snd)
      ((h.onValue (b.wk b.drop) b.var).conv
        ((p.run.atType q.head).pull (q.back.comp r)).rev)

theorem Code.comp (p : Code E i L m) (q : Code L i K n) : Code E i K (m ∘ n) := by
  obtain ⟨_,_,_,h⟩ := p
  obtain ⟨_,_,_,j⟩ := q
  exact h.glueNext j

end Mahlo.Place.Parcel

end IIR

end

section
/-! 在打包的依赖语境上全称量化。每个未压缩的实际代入都由包的判断计算恢复。 -/
namespace IIR

namespace Mahlo.Place.Parcel
open Write Script Grove
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {i : Nat}
variable {A : Obj X} {B u : Obj Y} {v : Obj Z} {m : Y → X} {n : Z → Y}
variable {d : X × Term → Y} {e : Y × Term → Z}

def everywhere (L : Base Y) (m : Y → X) (P : Question Y) : Question X :=
  fun K n => ∀ {U : Type} {J : Base U} {o : U → _} {r : U → Y},
    Arrow J K o → Arrow J L r → m ∘ r = n ∘ o → P J r

variable {P : Question Y} {Q : Question X}

theorem Block.ask {A₀ : Obj Y} (p : Block E i L m A u d)
    (h : States L i A₀ P) : Say E i (everywhere L m P) := by
  have g : Say p.head.bind i (P.alongMap d) := ⟨_,h.pull p.inspect⟩
  refine (Say.each p.head g (.refl)).congr ?_
  intro Z K n r
  constructor
  · intro k U J o l b t e
    have a : TermAt J (u ∘ l) (A ∘ n ∘ o) := by
      rw [← e]
      exact p.join.pull t
    have c := k b a
    change P J (fun q => d ((n ∘ o) q,(u ∘ l) q)) at c
    rw [← e] at c
    let j := p.taken t (p.join.pull t) (p.join.pull t).same
    obtain ⟨_,z⟩ := (h.read j.snd).mpr c
    exact (h.read t).mp ⟨_,z.conv (j.atType h.form).rev⟩
  · intro k U J o x b f
    exact k b (p.take (r.comp b) f) (funext fun q => p.tail (n (o q),x q))

theorem Code.ask (c : Code E i L m) (h : Say L i P) : Say E i (everywhere L m P) := by
  obtain ⟨_,_,_,p⟩ := c
  obtain ⟨_,t⟩ := h
  exact p.ask t

end Mahlo.Place.Parcel

end IIR

end

section
/-! 只给同一座小场增补一张稠密表。两条投影均用真实 λ 项，同一扩张同时覆盖旧表与新增表。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

theorem insertCases {c : Cases X} (g : Ground E i d) (t : Registry E i d.room c)
    (s : Founded E d.room c) :
    ∃ e u v, Ground E i e ∧ Extend E i d e u v ∧ Carry E e.room c e.cases (eval u) := by
  let a : Bank E i d.room d.cases := ⟨g.site,g.quoted,g.dense⟩
  let b : Bank E i d.room c := ⟨g.site,t,s⟩
  obtain ⟨p,w,l,h⟩ := a.splice b
  obtain ⟨k,q,m,r⟩ := w.signed
  let e : Field X := ⟨d.room,k⟩
  have j : Ground E i e := ⟨q.order,g.name,m⟩
  let z := Enlarges.refl g.toInOrder
  let y : Enlarges E i d e unitRow unitRow :=
    ⟨⟨g.toInOrder,j.toInOrder,z.down.view,l.chain r⟩,z.start,z.back⟩
  let v : Projection E i ⟨d.room,c⟩ e unitRow := ⟨b.order,j.toInOrder,z.down.view,h.chain r⟩
  exact ⟨e,_,_,j,y.asExtend,v.asLink.obeys.passage⟩

theorem insertName (g : Ground E i d) (s : View E i i M d.room π)
    (x₀ : TermAt E x (localNames i M)) :
    ∃ e u v, Ground E i e ∧ Extend E i d e u v ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y},
        Arrow L E m → Ground L i l → Projection L i (e.to m) l σ →
        Kept L (d.room.to m) l.room (Place.raw σ (eval u ∘ m)) i i
          (meaning i (M.to m) (d.room.to m) (π ∘ m) (x ∘ m))
          (meaning i (M.to m) l.room (Place.raw (Place.raw σ (eval u ∘ m)) (π ∘ m)) (x ∘ m)) := by
  obtain ⟨c,k,t,a⟩ := register s x₀
  obtain ⟨e,u,v,e₀,b,j⟩ := insertCases g k t
  refine ⟨e,u,v,e₀,b,?_⟩
  intro Y L m l σ r l₀ z
  exact a r l₀ ((b.link.obeys.pull r).compose z).view
    (Carry.seq (Carry.pull j r) z.passage z.view.maps)

end Mahlo.VTree.Guard

end IIR

end

section
/-! 只要求一张给定名单在当前场的所有实位置上已付。一次实际保守扩张后可以沿任何投影重新查询。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

def Backed (E : Base X) (i : Nat) (M N : Room X) (π H : Place.Row X)
    (A f p : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (N.to m) w → Has L (H ∘ m) w →
    Has L (Place.no (N.to m) (reject i (M.to m) (N.to m) (π ∘ m)
      (A ∘ m) (f ∘ m) (p ∘ m))) w

theorem secured (g : Ground E i d) (s : View E i i M d.room π)
    (j : Form E A (i+1)) (h : TermAt E f (question i M A)) (p₀ : Ready E i A p)
    (q : Backed E i M d.room π H A f p) :
    ∃ e u v, Ground E i e ∧ Extend E i d e u v ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y} {w : Obj Y},
        Arrow L E m → Ground L i l → Projection L i (e.to m) l σ → Here L l.room w →
        Has L (H ∘ m) (atW (Place.raw σ (eval u ∘ m)) w) →
        Has L (reject i (M.to m) l.room (Place.raw (Place.raw σ (eval u ∘ m)) (π ∘ m))
          (A ∘ m) (f ∘ m) (p ∘ m)) w → Halt L l.room w := by
  obtain ⟨e,u,v,e₀,b,t⟩ := insertName g s (acceptedTyped s.source j h p₀)
  refine ⟨e,u,v,e₀,b,?_⟩
  intro Y L m l σ w r l₀ y w₀ hw z
  let a := ((b.link.obeys.pull r).compose y).view
  let k := (s.pull r).compose a
  let old := a.maps (.refl _) w₀
  let o := (acceptedTruth (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) old).mpr (q r old hw)
  let present := (t r l₀ y).liftAt a w₀ o
  let r' := (acceptedTruth k (j.wk r) (h.pull r) (p₀.pull r) w₀).mp present
  exact l₀.site.against (Registering.valid k (j.wk r) (h.pull r) (p₀.pull r)).typed w₀ r' z

end Mahlo.VTree.Guard

end IIR

end

section
/-! 对每座投影到的实场先在原地取一张有界名单，后续投影复查由登记补齐。 -/
namespace IIR

namespace Mahlo.VTree.Guard
open Write Script Place
variable {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}

open Menu Survey Survey.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

def Locally (E : Base X) (i : Nat) (d : Field X) (M : Room X)
    (π H : Place.Row X) (A f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {e : Field Y} {g : Obj Y},
  Arrow L E m → Ground L i e → Link L i (d.to m) e g →
    ∃ p, Ready L i (A ∘ m) p ∧
      Backed L i (M.to m) e.room (Place.raw (eval g) (π ∘ m))
        (Place.raw (eval g) (H ∘ m)) (A ∘ m) (f ∘ m) p

theorem dueAt (s : View E i i M d.room π)
    (j : Form E A (i+1)) (h : TermAt E f (question i M A))
    (q : Locally E i d M π H A f) : due i d A (submit i M π H A f) E id := by
  intro Y L m e g r e₀ z
  obtain ⟨p,p₀,a⟩ := q r e₀ z
  obtain ⟨t,u,v,t₀,b,k⟩ := secured e₀ ((s.pull r).compose z.obeys.view)
    (j.wk r) (h.pull r) p₀ a
  refine ⟨t,t₀,u,v,b,p,p₀,?_⟩
  intro Z K n l o y l₀ ho W D α w r' w₀ hw x
  let θ := Place.raw (Place.raw (eval o) (eval u ∘ n)) (eval g ∘ n)
  change Has D (reject i (M.to (m ∘ n)) l.room (Place.raw θ (π ∘ (m ∘ n)))
    (A ∘ m ∘ n) (f ∘ m ∘ n) (p ∘ n) ∘ α) w at x
  rw [moveReject] at x
  exact k (y.comp r') (l₀.pull r') (ho.obeys.pull r') w₀ hw x

end Mahlo.VTree.Guard

end IIR

end

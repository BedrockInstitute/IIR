import IIR.Subdomain.Part13

set_option autoImplicit false

section
/-! 每个登记名字确实是整表的成员。按名单宽度族合成的名字也获得表内地址。 -/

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

theorem Resident.member (h : Resident E i s x) (b : LitRoom E i s c D₁ o₀)
    (w₀ : Here E c.room w) :
    Has E (VTree.member i i (localNames i s.base) c.room D₁ x (roster i s o₀)) w := by
  obtain ⟨_,l,e⟩ := h.code
  exact b.sense.each b.lit b.ready.booklet.baseOK.small b.ready.booklet.book.names.names
    w₀ l h.typed e

theorem LitRoom.bundle (h : LitRoom E i s c D₁ o₀) (b : Form E I i)
    (d : Internal E i s.width s.kinds I) (g₀ : TermAt E g (line I (citizen i s)))
    (v : Hull.Each b (citizen i s) s.width s.names g) :
    Resident E i s (plainFamily i (localNames i s.base) o₀ I g) := by
  let a := h.ready.booklet.book.names
  let t := h.stored.typed
  let l := funLam b a.form (t.pull b.drop)
  refine ⟨(h.sense.entire h.lit b g₀).code,a.bundle (.refl _) b d l ?_ g₀ v⟩
  let j := b.wk b.drop
  let e := Script.beta j (a.form.wk (b.drop.comp j.drop)) (t.pull (b.drop.comp j.drop)) b.var
  exact transfer (h.stored.pull b.drop).code e.rev

def selections (i : Nat) (s : Booklet X) (q : Obj X) :=
  abs (act (next s.names) (cardAt i (s.to Prod.fst) (next q) Prod.snd))

def pouch (i : Nat) (s : Booklet X) (t q : Obj X) :=
  plainFamily i (localNames i s.base) t (itemsIn i s q) (selections i s q)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 解码一张实取名单为登记集合，逐条保留其原名。 -/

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

theorem Listed.positions (h : Listed E i s q) (b : Built E i s) :
    Form E (itemsIn i s q) i ∧ Internal E i s.width s.kinds (itemsIn i s q) := by
  let l := (show Recorded _ _ _ _ _ _ _ from h)
  exact ⟨arity b.baseOK.menuType.data l.typed,l.width⟩

theorem Listed.selections (h : Listed E i s q) (b : Built E i s) :
    TermAt E (Dates.selections i s q) (line (itemsIn i s q) (citizen i s)) := by
  let v := (h.positions b).1
  let u := b.pull v.drop
  exact funLam v (names b.book.names.form)
    (Built.resident u (Listed.card (Listed.pull h v.drop) u v.var)).typed

theorem Listed.convert (h : Listed E i s q) (b : Built E i s)
    (t₀ : TermAt E t (itemsIn i s q)) :
    EqAt E (act (Dates.selections i s q) t) (act s.names (cardAt i s q t)) (citizen i s) := by
  let v := (h.positions b).1
  let u := b.pull v.drop
  let k := (Built.resident u (Listed.card (Listed.pull h v.drop) u v.var)).typed
  exact Script.beta v ((names b.book.names.form).wk v.drop) k t₀

theorem Listed.packed (h : Listed E i s q) (a : LitRoom E i s c D₁ o₀) :
    Resident E i s (pouch i s o₀ q) := by
  let b := a.ready.booklet
  obtain ⟨v,d⟩ := h.positions b
  let g := b.pull v.drop
  let k := Listed.pull h v.drop
  exact a.bundle v d (h.selections b)
    (transfer (g.resident (Listed.card k g v.var)).code (Listed.convert k g v.var).rev)

theorem Listed.enclosed (h : Listed E i s q) (a : LitRoom E i s c D₁ o₀)
    (w₀ : Here E c.room w) (t₀ : TermAt E t (itemsIn i s q)) :
    Has E (VTree.member i i (localNames i s.base) c.room D₁
      (act s.names (cardAt i s q t)) (pouch i s o₀ q)) w := by
  let b := a.ready.booklet
  let u := b.resident (h.card b t₀)
  exact a.sense.each a.lit (h.positions b).1 (h.selections b) w₀ t₀ u.typed (h.convert b t₀)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 固定一份实际登记的二元询问。语义条件只在同时已登记的参数上使用。 -/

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

structure LocalAsk (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (D : Grid X) (o : Obj X) (A : Place.Matrix X) (f : Obj X) : Prop where
  room : LitRoom E i s c D o
  verdict : Regular E i i (localNames i s.base) c.room D A
  typed : TermAt E f (line (citizen i s) (line (citizen i s) (localNames i s.base)))
  installed : ScopedPair E i s.base s.width s.names s.names s.text (citizen i s) (citizen i s) f
  read : ∀ {Y : Type} {L : Base Y} {m : Y → X} {x y w : Obj Y}, Arrow L E m →
    Resident L i (s.to m) x → Resident L i (s.to m) y → Here L (c.room.to m) w →
    (Has L (signAt i (s.to m) (c.to m) (act (act (f ∘ m) x) y)) w ↔
      Has L (holds (A ∘ m) x y) w)

theorem LocalAsk.pull (h : LocalAsk E i s c D₁ o₀ A₁ f) (r : Arrow L E m) :
    LocalAsk L i (s.to m) (c.to m) (D₁ ∘ m) (o₀ ∘ m) (A₁ ∘ m) (f ∘ m) :=
  ⟨h.room.pull r,h.verdict.pull r,h.typed.pull r,ScopedPair.pull h.installed r,fun k => h.read (r.comp k)⟩

def SmallAnswer (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (A : Place.Matrix X) (x g : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t w : Obj Y}, Arrow L E m →
    TermAt L t (s.width ∘ m) → Here L (c.room.to m) w →
    (Has L (heardAt i (s.to m) (c.to m) (g ∘ m) t) w ↔
      Has L (holds (A ∘ m) (x ∘ m) (act (s.names ∘ m) t)) w)

theorem LocalAsk.one (a : LocalAsk E i s c D₁ o₀ A₁ f)
    (x₀ : Resident E i s x) :
    ∃ g, TermAt E g (line s.width s.width) ∧ SmallAnswer E i s c A₁ x g := by
  let b := a.room.ready.booklet.book.names.toBranches
  obtain ⟨g,v⟩ := b.obtainUnary (a.installed (.refl E) x₀.typed x₀.code)
  refine ⟨_,v.small,?_⟩
  intro Y L m t w r t₀ w₀
  let z := a.pull r
  let p := z.room.ready.booklet.resident t₀
  let l := z.room.sense
  let y := l.namesTy
  let u := l.syntaxTy
  let j := use y (funSpace y u) z.typed (x₀.typed.pull r)
  let e := l.guardEq ((b.pull r).code (v.small.pull r) t₀) (use y u j p.typed)
    (v.agrees r t₀) w₀
  have q := a.read r (x₀.pull r) p w₀
  have k := z.room.owner
  rw [k] at e
  exact Iff.trans ⟨fun t => t.byEq e,fun t => t.byEq e.rev⟩ q

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 输入的可见性作为条件加入询问。若输入不可见，该行可以使用任一已登记位置。 -/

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

theorem Together.rightIf (h : Together E i s f g v) (a : Foyer E i s c)
    (t₀ : TermAt E t s.width) (w₀ : Here E c.room w)
    (p : Has E (Place.no c.room (heardAt i s c f t)) w)
    (q : Has E (heardAt i s c v t) w) :
    Has E (heardAt i s c g t) w := by
  let z := a.count.site
  let l := a.decision h.extra t₀
  let d := a.decision h.result t₀
  refine l.extract w₀ (z.dismiss (z.fitsNo l.typed) w₀ ?_)
  intro Y L m y r y₀ b e
  let k := a.pull r
  let u := z.goNo (a.decision h.prior t₀).typed r (w₀.pull r) y₀ b (p.pull r)
  let v₁ := d.move r (w₀.pull r) y₀ b (q.pull r)
  change Has L (Place.no (c.room.to m) (heardAt i s c f t ∘ m)) y at u
  change Has L (Place.no (c.room.to m) (heardAt i s c g t ∘ m)) y at e
  rw [heardMove] at u e v₁
  exact k.count.site.against (k.decision (h.result.pull r) (t₀.pull r)).typed y₀
    ((h.pull r).refuse k.booklet k.reader (t₀.pull r) y₀ u e) v₁

def Masked (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (A : Place.Matrix X) (x t g : Obj X) :=
  ∃ f u, Together E i s f u g ∧
    Copies E i s (reverseOf i s (condition i s x t)) f ∧
    SmallAnswer E i s c A (offspring i s x t) u

theorem Masked.pull (p : Masked E i s c A₁ x t g) (r : Arrow L E m) :
    Masked L i (s.to m) (c.to m) (A₁ ∘ m) (x ∘ m) (t ∘ m) (g ∘ m) := by
  obtain ⟨_,_,k,v,b⟩ := p
  exact ⟨_,_,k.pull r,v.pull r,fun j => b (r.comp j)⟩

theorem Masked.typed (p : Masked E i s c A₁ x t g) :
    TermAt E g (line s.width s.width) :=
  p.elim fun _ h => h.elim fun _ e => e.1.result

theorem LocalAsk.masked (h : LocalAsk E i s c D₁ o₀ A₁ f)
    (p : Resident E i s x) (t₀ : TermAt E t (folio i s x)) :
    ∃ g, Masked E i s c A₁ x t g := by
  let a := h.room.ready
  obtain ⟨l,u⟩ := p.unpack a.booklet t₀
  obtain ⟨_,k⟩ := (u.opposite a.booklet).asConstant a.booklet
  obtain ⟨_,y,z⟩ := h.one l
  obtain ⟨_,v⟩ := a.branch
  obtain ⟨_,j⟩ := v.collect a.booklet k.fixed y
  exact ⟨_,_,_,j,k,z⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 拒绝可见性的读数逐候选相同。可见时，从新答复直接取得原答复。 -/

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

theorem Copies.suppose (u : Copies E i s (reverseOf i s (condition i s x t)) g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E c.room w) :
    Has E (heardAt i s c g y) w ↔
    Has E (Place.no c.room (visible i (localNames i s.base) D₁ x t)) w := by
  let r := h.ready
  let a := h.ready.clause u.fixed y'
  let l := (k.unpack r.booklet t₀).2
  let e := (Guard.read r.reader).guardEq a.typed u.form (u.same (.refl E) y') w₀
  rw [h.owner]
  exact Iff.trans ⟨fun j => j.byEq e,fun j => j.byEq e.rev⟩ (l.negated r.reader w₀)

theorem inverseAt (s : Site E i M) (p : Fixed E M i P₀) (q : Fixed E M i Q₀)
    (w₀ : Here E M w) (h : Has E P₀ w)
    (e : ∀ {Y : Type} {L : Base Y} {m : Y → X} {v : Obj Y},
      Arrow L E m → Here L (M.to m) v →
      Has L (Q₀ ∘ m) v → Has L (Place.no (M.to m) (P₀ ∘ m)) v) :
    Has E (Place.no M Q₀) w := by
  refine s.dismiss q.typed w₀ ?_
  intro Y L m v r v₀ j t
  exact (s.pull r).against (p.typed.pull r) v₀ (e r v₀ t)
    (p.move r (w₀.pull r) v₀ j (h.pull r))

theorem maskMove (i : Nat) (s : Booklet X) (x t : Obj X) (m : Y → X) :
    reverseOf i s (condition i s x t) ∘ m =
      reverseOf i (s.to m) (condition i (s.to m) (x ∘ m) (t ∘ m)) := by
  exact Guard.negateMove i (family i s.base.pt) (bright i) (condition i s x t) m

theorem visibleMove (i : Nat) (F : Obj X) (G : Grid X) (x t : Obj X) (m : Y → X) :
    visible i F G x t ∘ m = visible i (F ∘ m) (G ∘ m) (x ∘ m) (t ∘ m) := rfl

theorem Copies.conflict (u : Copies E i s (reverseOf i s (condition i s x t)) g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E c.room w)
    (m₀ : Has E (visible i (localNames i s.base) D₁ x t) w) :
    Has E (Place.no c.room (heardAt i s c g y)) w := by
  refine inverseAt h.ready.count.site (h.sense.visibleAt k.typed t₀)
    (h.ready.decision u.fixed y') w₀ m₀ ?_
  intro Y L m z r z' q
  rw [heardMove] at q
  rw [visibleMove]
  have l := u.pull r
  rw [maskMove] at l
  exact (l.suppose (h.pull r) (k.pull r) (t₀.pull r) (y'.pull r) z').mp q

theorem Masked.reflect (u : Masked E i s c A₁ x t g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E c.room w)
    (m₀ : Has E (visible i (localNames i s.base) D₁ x t) w)
    (v : Has E (heardAt i s c g y) w) :
    Has E (holds A₁ (offspring i s x t) (act s.names y)) w := by
  obtain ⟨_,_,a,b,k'⟩ := u
  exact (k' (.refl E) y' w₀).mp (a.rightIf h.ready y' w₀ (b.conflict h k t₀ y' w₀ m₀) v)

theorem Masked.issue (u : Masked E i s c A₁ x t g)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (y' : TermAt E y s.width) (w₀ : Here E c.room w)
    (m₀ : Has E (Place.no c.room (visible i (localNames i s.base) D₁ x t)) w ∨
      Has E (holds A₁ (offspring i s x t) (act s.names y)) w) :
    Has E (heardAt i s c g y) w := by
  obtain ⟨_,_,a,b,k'⟩ := u
  exact a.choose h.ready.booklet h.ready.reader y' w₀
    (m₀.imp (b.suppose h k t₀ y' w₀).mpr (k' (.refl E) y' w₀).mpr)

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 在拒绝一切答复的后继位置，输入必已可见。这里的默认候选取该位置自带的地址。 -/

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

theorem NoAnswer.activates (d : NoAnswer E i s c g w)
    (h : LitRoom E i s c D₁ o₀) (k : Resident E i s x) (t₀ : TermAt E t (folio i s x))
    (u : Masked E i s c A₁ x t g) (w₀ : Here E c.room w) :
    Has E (visible i (localNames i s.base) D₁ x t) w := by
  let a := h.sense.visibleAt k.typed t₀
  let p := h.ready.count
  obtain ⟨y,y',_⟩ := (p.actual w₀).booked
  refine a.extract w₀ (p.site.dismiss (p.site.fitsNo a.typed) w₀ ?_)
  intro Y L m v r v₀ e g'
  change Has L (Place.no (c.room.to m) (visible i (localNames i s.base) D₁ x t ∘ m)) v at g'
  rw [visibleMove] at g'
  exact d r v₀ e (y'.pull r)
    (Masked.issue (Masked.pull u r) (h.pull r) (k.pull r) (t₀.pull r)
      (y'.pull r) v₀ (.inl g'))

theorem NoAnswer.chosen (d : NoAnswer E i s c g w)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (u : Masked E i s c A₁ x t g) (w₀ : Here E c.room w)
    (y' : TermAt E y (citizen i s))
    (z : Has E (VTree.member i i (localNames i s.base) c.room D₁ y (roster i s o₀)) w)
    (a : Has E (holds A₁ (offspring i s x t) y) w) :
    Halt E c.room w := by
  let j := h.room.sense
  let p := j.sub k.typed t₀
  let l := h.verdict.atPoint p y'
  refine h.room.all.casesAt j y' w₀ j.site.stopped z ?_
  intro Y L m v e r v₀ b e₀ _ g₀
  let a' := h.room.ready.booklet.pull r
  let s' := h.room.sense.pull r
  let q := h.verdict.respect r (p.pull r) (y'.pull r) (p.pull r)
    (a'.resident e₀).typed v₀ (s'.self (p.pull r) v₀) g₀
    (l.move r (w₀.pull r) v₀ b (a.pull r))
  exact d r v₀ b e₀
    (Masked.issue (Masked.pull u r) (h.room.pull r) (k.pull r) (t₀.pull r)
      e₀ v₀ (.inr q))

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 实际原式的全答前件直接给出内场问答，不对未显露的输入索要实答。 -/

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

theorem NoAnswer.follows (u : NoAnswer E i s c g w) (a : Foyer E i s c)
    (w₀ : Here E c.room w) (r : Arrow L E m) {z : Obj Y} (z₀ : Here L (c.room.to m) z)
    (o : Way L (c.room.to m) (w ∘ m) z) :
    NoAnswer L i (s.to m) (c.to m) (g ∘ m) z := by
  intro Z K n v t j v₀ l
  let k := r.comp j
  exact u k v₀ (a.count.site.chain k (w₀.pull k) (z₀.pull j) v₀ (o.pull j) l)

theorem Masked.must (u : Masked E i s c A₁ x t g)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x))
    (p : AllSolved E i i (localNames i s.base) c.room D₁ A₁ x (roster i s o₀) w) :
    DemandAt E i s c g w := by
  intro Y L m v r v₀ j d
  let h' := h.pull r
  let k' := k.pull r
  let a := h'.room.sense
  let t' := t₀.pull r
  have u' := Masked.pull u r
  let y := NoAnswer.activates d h'.room k' t' u' v₀
  let b := a.given k'.typed v₀ t' y
  let c₀ := a.sub k'.typed t'
  refine h'.verdict.useChoice c₀ h'.room.all.code v₀ (p r v₀ j c₀ b)
    a.site.stopped ?_
  intro Z K n z l b' z₀ o l₀ e g'
  exact NoAnswer.chosen (NoAnswer.follows d h'.room.ready v₀ b' z₀ o)
    (h'.pull b') (k'.pull b') (t'.pull b') (Masked.pull u' b') z₀ l₀ e g'

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 对成员指标取通用变量，一次取得其余所有开放代换所需的询问。 -/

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

def FileOn (E : Base X) (i : Nat) (s : Booklet X) (c : Counter X)
    (A : Place.Matrix X) (x : Obj X) (H : Row X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {t : Obj Y}, Arrow L E m →
    TermAt L t (folio i s x ∘ m) →
      Masked L i (s.to m) (c.to m) (A ∘ m) (x ∘ m) t (atW (H ∘ m) t)

theorem FileOn.pull (a : FileOn E i s c A₁ x H) (r : Arrow L E m) :
    FileOn L i (s.to m) (c.to m) (A₁ ∘ m) (x ∘ m) (H ∘ m) :=
  by
    intro Z K n t b u
    exact a (r.comp b) u

theorem LocalAsk.openFile (h : LocalAsk E i s c D₁ o₀ A₁ f)
    (k : Resident E i s x) : ∃ H, FileOn E i s c A₁ x H := by
  let u := (k.folio h.room.ready.booklet).1
  obtain ⟨v,e⟩ := (h.pull u.drop).masked (k.pull u.drop) u.var
  refine ⟨fun r w => v (r,w),?_⟩
  intro Y L m t r t₀
  exact Masked.pull e (Mahlo.along r u t₀)

theorem FileOn.requests (a : FileOn E i s c A₁ x H)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (p : AllSolved E i i (localNames i s.base) c.room D₁ A₁ x (roster i s o₀) w) :
    EveryAnswer E i s c (folio i s x) H w := by
  obtain ⟨l,j⟩ := k.folio h.room.ready.booklet
  exact ⟨l,j,fun r t₀ => (a r t₀).typed,fun r t₀ =>
    (a r t₀).must (h.pull r) (k.pull r) t₀ (p.pull r)⟩

end Dates
end Survey
end Place

end IIR.Mahlo

end

section
/-! 使用同一名单，对任意更强位置的实际成员给出表内答复。 -/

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

theorem Masked.solved (u : Masked E i s c A₁ x t g)
    (h : LocalAsk E i s c D₁ o₀ A₁ f) (k : Resident E i s x)
    (t₀ : TermAt E t (folio i s x)) (w₀ : Here E c.room w)
    (l : Listed E i s q) (d : OnList E i s c q g w) (y' : TermAt E y (citizen i s))
    (m₀ : Has E (visible i (localNames i s.base) D₁ x t) w)
    (e : Has E (similar i i (localNames i s.base) c.room D₁ y (offspring i s x t)) w) :
    Has E (solves i i (localNames i s.base) c.room D₁ A₁ y (pouch i s o₀ q)) w := by
  let s₀ := h.room.sense
  let b := (l.packed h.room).typed
  let j := s₀.sub k.typed t₀
  refine d (h.verdict.answered y' b) ?_
  intro Y L m v z r v₀ o z₀ a
  let h' := h.pull r
  let l' := Listed.pull l r
  let n := h'.room.sense
  let y₀ := h'.room.ready.booklet
  let u₀ := Listed.card l' y₀ z₀
  let p := (y₀.resident u₀).typed
  let a₀ := (s₀.visibleAt k.typed t₀).move r (w₀.pull r) v₀ o (m₀.pull r)
  let e₀ := (s₀.similarAt y' j).move r (w₀.pull r) v₀ o (e.pull r)
  let d₀ := Masked.reflect (Masked.pull u r) h'.room (k.pull r) (t₀.pull r)
    u₀ v₀ a₀ a
  let r₀ := n.sym (y'.pull r) (j.pull r) v₀ e₀
  let a₁ := h.verdict.respect r (j.pull r) p (y'.pull r) p v₀ r₀ (n.self p v₀) d₀
  exact h'.verdict.place (y'.pull r) (b.pull r) v₀ p
    (Listed.enclosed l' h'.room v₀ z₀) a₁

end Dates
end Survey
end Place

end IIR.Mahlo

end

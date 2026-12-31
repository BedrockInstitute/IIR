module

public import IIR.Tests.Product

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered
namespace Mahlo.VTree.Guard
open Canopy (Recipes WithTrees)
open Annotated.Write hiding U
open Annotated.Layered.Script Place

section
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}

section
/-! Refusal of a small list means that after every change of base, a positive reply at
any entry forces stopping at the later position. -/
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Bounded (Code Env change)
variable {k j : Nat} {ρ : Fin k → Obj X} {u : Family X}
open Menu AddressClosure AddressClosure.Registering
variable {p : Obj X}

def Absent (E : Base X) (i : Nat) (M N : Room X) (π : Place.Row X)
    (A f p w : Obj X) : Prop :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {x v : Obj Y}, Arrow L E m →
    TermAt L x (classOf i A p ∘ m) → Here L (N.to m) v → Way L (N.to m) (w ∘ m) v →
    Has L (meaning i (M.to m) (N.to m) (π ∘ m)
      (call (A ∘ m) (localNames i M ∘ m) (f ∘ m) (item i (A ∘ m) (p ∘ m) x))) v → Halt L (N.to m) v

theorem absent [Deep i] {A : Obj X} (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (p₀ : Ready E i A p) (w₀ : Here E N w) :
    Has E (reject i M N π A f p) w ↔ Absent E i M N π A f p w := by
  constructor
  · intro q Y L m x v r x₀ v₀ j e
    have l : Has L (reject i (M.to m) (N.to m) (π ∘ m) (A ∘ m) (f ∘ m) (p ∘ m)) (w ∘ m) := by
      rw [← moveReject]
      exact q.pull r
    let u := Registering.take (s.pull r) (b.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) l x₀
    let t := use (b.wk r) ((read s).syntaxTy.wk r) (h.pull r) (itemAt (b.wk r) (p₀.pull r) x₀)
    exact (s.pull r).target.refute ((read (s.pull r)).light (.refl _) t).typed
      (w₀.pull r) u v₀ j e
  · intro q
    refine Registering.introduce s b h p₀ w₀ ?_
    intro Y L m x r x₀
    let t := use (b.wk r) ((read s).syntaxTy.wk r) (h.pull r) (itemAt (b.wk r) (p₀.pull r) x₀)
    refine (s.pull r).target.dismiss ((read (s.pull r)).light (.refl _) t).typed (w₀.pull r) ?_
    intro Z K n v j v₀ y g
    change Has K (meaning i (M.to m) (N.to m) (π ∘ m)
      (call (A ∘ m) (localNames i M ∘ m) (f ∘ m) (item i (A ∘ m) (p ∘ m) x)) ∘ n) v at g
    rw [meaningMove] at g
    exact q (r.comp j) (x₀.pull j) v₀ y g

end

section
/-! Compile refusal of a given small list into one name of the original field. The
equation relating application at an entry to composition with its enumeration follows
by β. -/
variable {i : Nat} {F I x y a f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

def listedAt (i : Nat) (M : Room X) (A f p : Obj X) :=
  Canopy.chain (classOf i A p) A (localNames i M) f (guardAt i A p)

def refusal (i : Nat) (M : Room X) (A f p : Obj X) :=
  plainFamily i (family i M.pt) (bright i M) (classOf i A p) (listedAt i M A f p)

def accepted (i : Nat) (M : Room X) (A f p : Obj X) :=
  negate i (family i M.pt) (bright i M) (refusal i M A f p)

variable (s : Site E i M) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (p₀ : Ready E i A p)
include s b h p₀

theorem listedTyped [Deep i] :
    TermAt E (listedAt i M A f p) (line (classOf i A p) (localNames i M)) :=
  VTree.compose (arity b p₀) b (localWords s).namesTy h (gateAt b p₀)

theorem listedBeta [Deep i] (x₀ : TermAt E x (classOf i A p)) :
    EqAt E (call (classOf i A p) (localNames i M) (listedAt i M A f p) x) (call A (localNames i M) f (item i A p x)) (localNames i M) :=
  composeBeta (arity b p₀) b (localWords s).namesTy h (gateAt b p₀) x₀

theorem refusalTyped [Deep i] : TermAt E (refusal i M A f p) (localNames i M) :=
  let a := localWords s
  make a.syntaxTy (arity b p₀) (ignoreAt (arity b p₀) a.syntaxTy (alwaysOn s).typed)
    (listedTyped s b h p₀)

theorem acceptedTyped [Deep i] : TermAt E (accepted i M A f p) (localNames i M) :=
  negateAt (localWords s).syntaxTy (alwaysOn s).typed (refusalTyped s b h p₀)

end

section
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering

section
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}

section
/-! Under any valid projection, refusal of the list and the encoded refusal have the
same reading. -/
variable (s : View E i i M N π) (j : Form E A (i+1))
    (h : TermAt E f (question i M A)) (p₀ : Ready E i A p)
include s j h p₀

theorem listedItem [Deep i] (w₀ : Here E N w) (x₀ : TermAt E x (classOf i A p)) :
    Has E (Place.no N (meaning i M N π (call (classOf i A p) (localNames i M) (listedAt i M A f p) x))) w ↔
    Has E (Place.no N (meaning i M N π (call A (localNames i M) f (item i A p x)))) w := by
  let v := (read s).syntaxTy
  exact Registering.change s (use (arity j p₀) v (listedTyped s.source j h p₀) x₀)
    (use j v h (itemAt j p₀ x₀)) (listedBeta s.source j h p₀ x₀) w₀

theorem refusalTruth [Deep i] (w₀ : Here E N w) :
    Has E (meaning i M N π (refusal i M A f p)) w ↔
      Has E (reject i M N π A f p) w := by
  let k := arity j p₀
  let a := listedTyped s.source j h p₀
  let v := ((read s).guards k a).stops s.target
  refine (stopRule (along s) (litAlong s) k a w₀).trans ?_
  constructor
  · intro t
    refine Registering.introduce s j h p₀ w₀ ?_
    intro Y L m x r x₀
    let l := (v.pull r).apply (w₀.pull r) (t.pull r) x₀
    change Has L (Place.no (N.to m)
      (Place.right (values i (family i M.pt) N (forwards N π (words i M)) ∘ m)
        (call (classOf i A p ∘ m) (localNames i M ∘ m) (listedAt i M A f p ∘ m) x))) (w ∘ m) at l
    rw [valueMove] at l
    exact (listedItem (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) x₀).mp l
  · intro t
    refine v.bring w₀ ?_
    intro Y L m x r x₀
    have g : Has L (reject i M N π A f p ∘ m) (w ∘ m) := t.pull r
    rw [moveReject] at g
    let e := Registering.take (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) g x₀
    change Has L (Place.no (N.to m)
      (Place.right (values i (family i M.pt) N (forwards N π (words i M)) ∘ m)
        (call (classOf i A p ∘ m) (localNames i M ∘ m) (listedAt i M A f p ∘ m) x))) (w ∘ m)
    rw [valueMove]
    exact (listedItem (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) (w₀.pull r) x₀).mpr e

omit [Book] [WithTrees] s j h p₀ in
theorem refusalMove (i : Nat) (M : Room X) (A f p : Obj X) (m : Y → X) :
    refusal i M A f p ∘ m = refusal i (M.to m) (A ∘ m) (f ∘ m) (p ∘ m) := rfl

theorem refusalOn [Deep i] {v : Obj Y} (r : Arrow L E m) (v₀ : Here L (N.to m) v) :
    Has L (meaning i M N π (refusal i M A f p) ∘ m) v ↔
      Has L (reject i M N π A f p ∘ m) v := by
  rw [meaningMove,moveReject,refusalMove]
  exact refusalTruth (s.pull r) (j.wk r) (h.pull r) (p₀.pull r) v₀

theorem acceptedTruth [Deep i] (w₀ : Here E N w) :
    Has E (meaning i M N π (accepted i M A f p)) w ↔
      Has E (Place.no N (reject i M N π A f p)) w := by
  let a := refusalTyped s.source j h p₀
  have b₀ : Place.Fits E N i (meaning i M N π (refusal i M A f p)) :=
    ((read s).light (GeneralIIR.Tight.Section.Arrow.refl _) a).typed
  exact (negative (along s) (litAlong s) a w₀).trans
    (s.target.exchange b₀ (Registering.valid s j h p₀).typed w₀ (refusalOn s j h p₀))

end

section
/-! Add one dense table to the same small field. Both projections are λ-terms. The
same extension covers the old table and the additional one. -/
omit [Recipes] [WithTrees] in
theorem insertCases [Deep i] {c : Cases X} (g : Ground E i d) (t : Registry E i d.room c)
    (s : Founded E d.room c) :
    ∃ e u v, Ground E i e ∧ Extend E i d e u v ∧ Carry E e.room c e.cases (via d e u) := by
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

theorem insertName [Deep i] (g : Ground E i d) (s : View E i i M d.room π)
    (x₀ : TermAt E x (localNames i M)) :
    ∃ e u v, Ground E i e ∧ Extend E i d e u v ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y},
        Arrow L E m → Ground L i l → Projection L i (e.to m) l σ →
        Kept L (d.room.to m) l.room (Place.raw σ (via d e u ∘ m)) i i
          (meaning i (M.to m) (d.room.to m) (π ∘ m) (x ∘ m))
          (meaning i (M.to m) l.room (Place.raw (Place.raw σ (via d e u ∘ m)) (π ∘ m)) (x ∘ m)) := by
  obtain ⟨c,k,t,a⟩ := register s x₀
  obtain ⟨e,u,v,e₀,b,j⟩ := insertCases g k t
  refine ⟨e,u,v,e₀,b,?_⟩
  intro Y L m l σ r l₀ z
  exact a r l₀ ((b.link.obeys.pull r).compose z).view
    (Carry.seq (Carry.pull j r) z.passage z.view.maps)

end

section
/-! Require the list to work at every position of the current field. A single
conservative extension then allows the question to be asked again along any
projection. -/
def Backed (E : Base X) (i : Nat) (M N : Room X) (π H : Place.Row X)
    (A f p : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {w : Obj Y}, Arrow L E m →
    Here L (N.to m) w → Has L (H ∘ m) w →
    Has L (Place.no (N.to m) (reject i (M.to m) (N.to m) (π ∘ m)
      (A ∘ m) (f ∘ m) (p ∘ m))) w

theorem secured [Deep i] (g : Ground E i d) (s : View E i i M d.room π)
    (j : Form E A (i+1)) (h : TermAt E f (question i M A)) (p₀ : Ready E i A p)
    (q : Backed E i M d.room π H A f p) :
    ∃ e u v, Ground E i e ∧ Extend E i d e u v ∧
      ∀ {Y : Type} {L : Base Y} {m : Y → X} {l : Field Y} {σ : Place.Row Y} {w : Obj Y},
        Arrow L E m → Ground L i l → Projection L i (e.to m) l σ → Here L l.room w →
        Has L (H ∘ m) (atW (Place.raw σ (via d e u ∘ m)) w) →
        Has L (reject i (M.to m) l.room (Place.raw (Place.raw σ (via d e u ∘ m)) (π ∘ m))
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

end

section
/-! First take a bounded list locally in each field supplied with a projection.
Registration provides the checks along all subsequent projections. -/
def Locally (E : Base X) (i : Nat) (d : Field X) (M : Room X)
    (π H : Place.Row X) (A f : Obj X) :=
  ∀ {Y : Type} {L : Base Y} {m : Y → X} {e : Field Y} {g : Obj Y},
  Arrow L E m → Ground L i e → Link L i (d.to m) e g →
    ∃ p, Ready L i (A ∘ m) p ∧
      Backed L i (M.to m) e.room (Place.raw (via (d.to m) e g) (π ∘ m))
        (Place.raw (via (d.to m) e g) (H ∘ m)) (A ∘ m) (f ∘ m) p

theorem dueAt [Deep i] (s : View E i i M d.room π)
    (j : Form E A (i+1)) (h : TermAt E f (question i M A))
    (q : Locally E i d M π H A f) : due i d A (submit i M π H A f) E id := by
  intro Y L m e g r e₀ z
  obtain ⟨p,p₀,a⟩ := q r e₀ z
  obtain ⟨t,u,v,t₀,b,k⟩ := secured e₀ ((s.pull r).compose z.obeys.view)
    (j.wk r) (h.pull r) p₀ a
  refine ⟨t,t₀,u,v,b,p,p₀,?_⟩
  intro Z K n l o y l₀ ho W D α w r' w₀ hw x
  let θ := Place.raw (Place.raw (via (t.to n) l o) (via e t u ∘ n)) (via (d.to m) e g ∘ n)
  change Has D (reject i (M.to (m ∘ n)) l.room (Place.raw θ (π ∘ (m ∘ n)))
    (A ∘ m ∘ n) (f ∘ m ∘ n) (p ∘ n) ∘ α) w at x
  rw [moveReject] at x
  exact k (y.comp r') (l₀.pull r') (ho.obeys.pull r') w₀ hw x

end

end

section
/-! To extract a small list covering the old positions from existence over all
candidates in a free extension, first form the row of offers. Its individual readings
are small even when the candidate type lies one level higher. -/
variable {p A : Obj X} {R R' : Place.Row X} {G G' : Grid X}

def offered (i : Nat) (M N : Room X) (π : Place.Row X) (A f : Obj X) :=
  hi (Registering.tests i M N π) A (localNames i M) f

theorem offeredAt [Deep i] (s : View E i i M N π) (j : Form E A (i+1))
    (h : TermAt E f (question i M A)) :
    Batch E N (i+1) i A (offered i M N π A f) := by
  let d := read s
  refine ⟨j,?_⟩
  intro Y L m x r x₀
  exact d.light r (use (j.wk r) (d.syntaxTy.wk r) (h.pull r) x₀)

end

section
/-! Encode the current refusal and the new request in one name. At each original
position interpret their disjunction by denying the conjunction of their denials. -/
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}
variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def eitherGuard (i : Nat) (M : Room X) (x y : Obj X) :=
  let F := family i M.pt
  let t := bright i M
  negate i F t (conjoin i F t (negate i F t x) (negate i F t y))

def optionRow (i : Nat) (M : Room X) (P Q : Place.Row X) :=
  Place.no M (both i (Place.no M P) (Place.no M Q))

theorem original [Deep i] (s : View E i i M N π) (x₀ : TermAt E x (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words i M)) x (meaning i M N π x) :=
  ⟨x₀,fixed (along s) x₀,fun ⦃_ _ _ _⦄ _ _ => Iff.rfl⟩

theorem eitherAt [Deep i] (s : View E i i M N π)
    (x₀ : TermAt E x (localNames i M)) (y₀ : TermAt E y (localNames i M)) :
    Represents E i (family i M.pt) N (forwards N π (words i M)) (eitherGuard i M x y)
      (optionRow i N (meaning i M N π x) (meaning i M N π y)) :=
  let z := along s
  let h := litAlong s
  (((original s x₀).not z h).and z h ((original s y₀).not z h)).not z h

end

end

end

section
/-! Give the two introduction rules for a disjunction of guards and its elimination
into any stable assertion. -/
variable [Book] [Recipes] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}
variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}
variable {R : Place.Row X}

omit [Recipes] in
theorem grant [Layered.Fits i] (s : Site E i M) (p₀ : Fixed E M i P) (q₀ : Fixed E M i Q)
    (w₀ : Here E M w) (v : Has E P w ∨ Has E Q w) :
    Has E (optionRow i M P Q) w := by
  let h := p₀.flip s
  let t := q₀.flip s
  refine s.dismiss (s.meetAt h t).typed w₀ ?_
  intro Y L m y l y₀ e z
  obtain ⟨a,b⟩ := (paired (h.pull l) (t.pull l) y₀).mp z
  rcases v with u | u
  · exact (s.pull l).against (p₀.typed.pull l) y₀ a (p₀.move l (w₀.pull l) y₀ e (u.pull l))
  · exact (s.pull l).against (q₀.typed.pull l) y₀ b (q₀.move l (w₀.pull l) y₀ e (u.pull l))

end

section
/-! Test both conditions at each candidate. The same open formula accepts candidates
obtained later by substitution. -/
variable [Book] [Recipes] [WithTrees] {X Y Z : Type} {E : Base X} {L : Base Y} {K : Base Z} {m : Y → X} {n : Z → Y}
variable {i : Nat} {F I x y a b f g t w z : Obj X}
variable {M N : Room X} {D : Grid X} {P Q π : Place.Row X}
open Menu AddressClosure AddressClosure.Registering
variable {p A : Obj X} {H θ : Place.Row X} {d : Field X}
variable {G : Grid X} {j l : Nat}
open Bounded (Code Env change)
variable {k : Nat} {ρ : Fin k → Obj X} {u : Family X} {c : Code (k+1)}

def mixLine (i : Nat) (M : Room X) (A f g : Obj X) :=
  funOf A (localNames i M) (eitherGuard i (M.to Prod.fst) (call (next A) (next (localNames i M)) (next f) Prod.snd) (call (next A) (next (localNames i M)) (next g) Prod.snd))

theorem mixAt [Deep i] (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (v : TermAt E g (question i M A)) :
    TermAt E (mixLine i M A f g) (question i M A) := by
  let c := (localWords s.source).namesTy
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  let z := use (b.wk b.drop) (c.wk b.drop) (v.pull b.drop) b.var
  exact funLam b c (eitherAt (s.pull b.drop) k z).code

theorem mixedAt [Deep i] (s : View E i i M N π) (b : Form E A (i+1))
    (h : TermAt E f (question i M A)) (v : TermAt E g (question i M A))
    (x₀ : TermAt E x A) :
    Represents E i (family i M.pt) N (forwards N π (words i M)) (call A (localNames i M) (mixLine i M A f g) x)
      (optionRow i N (meaning i M N π (call A (localNames i M) f x)) (meaning i M N π (call A (localNames i M) g x))) := by
  let c := (localWords s.source).namesTy
  let k := use (b.wk b.drop) (c.wk b.drop) (h.pull b.drop) b.var
  let z := use (b.wk b.drop) (c.wk b.drop) (v.pull b.drop) b.var
  exact (eitherAt s (use b c h x₀) (use b c v x₀)).recode (along s)
    (use b c (mixAt s b h v) x₀) (Script.beta b (c.wk b.drop)
      (eitherAt (s.pull b.drop) k z).code x₀)

end

end Mahlo.VTree.Guard
end Annotated.Layered

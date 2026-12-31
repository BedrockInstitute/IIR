module

public import IIR.LeastHeight.Computation

@[expose] public section

set_option autoImplicit false

namespace Annotated.Layered.Ground.Numerical
open Write Annotated.Layered.Script Annotated.Layered.Mahlo.Place IIR.Beth
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Ground.Canopy (Recipes WithTrees)
open Annotated.Layered.Ground.Width Annotated.Layered.Ground.Width.SameLevel
open GeneralIIR.Tight.Section (Arrow)
variable [Book] [Recipes]
open Annotated.Layered.Mahlo (line)
variable [WithComputation] [WithTrees] {w v u : World}

section
namespace World
variable (w : World)

def NumProjection := feed w.P (proj 0 w.C)
def BitProjection := feed w.Q (proj 0 w.C)
omit [WithTrees] in
theorem spread :
    Split (full w.c₀) (nat w.base) w.NumProjection (feed (sect 0 w.C) w.S) :=
  (extract w.c₀).chain w.nums
omit [WithTrees] in
theorem choose :
    Split (full w.c₀) (bit w.base) w.BitProjection (feed (sect 0 w.C) w.R) :=
  (extract w.c₀).chain w.bits

def light : Family w.X := w.s.light ∘ Prod.fst

omit [WithTrees] in
theorem lit {A : Obj w.X} (h : Form w.base A 0) : TermAt h.bind w.light (w.T ∘ Prod.fst) :=
  w.view.syntaxAt.light.pull h.drop

def seq := SmallHistory.listOf w.names
theorem seqAt : Form w.base w.seq 0 := SmallHistory.listForm w.tree

def union (f : Obj w.X) :=
  picture w.C w.T (K Counting.ℕᵢ) f w.NumProjection w.light

def joiner :=
  funOf w.seq w.names
    (picture (w.C ∘ Prod.fst) (w.T ∘ Prod.fst) (K Counting.ℕᵢ) Prod.snd
      (rebase w.NumProjection Prod.fst) (rebase w.light Prod.fst))

theorem body :
    TermAt w.seqAt.bind
      (picture (w.C ∘ Prod.fst) (w.T ∘ Prod.fst) (K Counting.ℕᵢ) Prod.snd
        (rebase w.NumProjection Prod.fst) (rebase w.light Prod.fst)) (w.names ∘ Prod.fst) :=
  let r := w.seqAt.drop
  pictureAt (w.c₀.wk r) (w.t₀.wk r) (nat _) (w.spread.pull r)
    ((w.lit (nat w.base)).pull (r.pair (nat w.base))) w.seqAt.var

theorem joins : TermAt w.base w.joiner (SmallHistory.joiner w.names) :=
  funLam w.seqAt w.tree w.body

theorem joinsEq {f : Obj w.X} (p : TermAt w.base f w.seq) :
    EqAt w.base (SmallHistory.unionOf w.names w.joiner f) (w.union f) w.names :=
  beta w.seqAt (w.tree.wk w.seqAt.drop) w.body p

abbrev Index := {x : Obj w.X // Num w.base x}
abbrev zero : w.Index := ⟨_,start w.base⟩
def allDigits := SmallHistory.digits w.names w.dark.val w.joiner

theorem digits : TermAt w.base w.allDigits w.seq :=
  SmallHistory.digitsAt w.tree w.dark.property w.joins

def omega := draw w (nat w.base) w.spread (w.lit _) w.digits

end World
variable {n k : w.Index}
def shift (a : Step w v) (n : w.Index) : v.Index := by
  cases a with
  | along r _ _ => exact ⟨_,n.property.pull r⟩

def next (n : w.Index) : w.Index := ⟨_,increment n.property⟩
def num (n : w.Index) : w.D :=
  ⟨_,SmallHistory.codeAt w.tree w.dark.property w.joins n.property⟩
def history (n : w.Index) : Obj w.X :=
  SmallHistory.history w.names w.dark.val w.joiner n.val
def item (n k : w.Index) : w.D :=
  ⟨_,SmallHistory.valueAt w.tree w.dark.property w.joins n.property k.property⟩
def precedes (n : w.Index) : w.D :=
  draw w (nat w.base) w.spread (w.lit _)
    (SmallHistory.historyAt w.tree w.dark.property w.joins n.property)

theorem tableEq (n : w.Index) : same w (num (next n)) (precedes n) :=
  let t := SmallHistory.historyAt w.tree w.dark.property w.joins n.property
  fromEq ((SmallHistory.successorAt w.tree w.dark.property w.joins n.property).thenEq
    (w.joinsEq t))

theorem zeroEq (w : World) : same w (num w.zero) w.dark :=
  fromEq (SmallHistory.nilAt w.tree w.dark.property w.joins (start w.base))

theorem numberEq (p : IsEqual w.base n.val k.val) : same w (num n) (num k) :=
  direct (SmallHistory.respect w.tree w.dark.property w.joins n.property k.property p)

theorem numMove (a : Step w v) (n : w.Index) : send a (num n) = num (shift a n) := by
  cases a
  rfl

theorem omegaMove (a : Step w v) : send a w.omega = v.omega := by
  cases a
  rfl

end

section
variable {x y z : w.D} {n k : w.Index}

section
abbrev Less (m n : w.Index) := Range.Lt w.base m.val n.val
abbrev agrees (m n : w.Index) := IsEqual w.base m.val n.val
def sub (k n : w.Index) : w.Index := ⟨_,Arithmetic.diff k.property n.property⟩

omit [WithTrees] in
def World.lower (w : World) {Y : Type} {L : Base Y} {m : Y → w.X} (r : Arrow L w.base m) :=
  w.after r (w.here.pull r)

def Step.wk (w : World) {Y : Type} {L : Base Y} {m : Y → w.X} (r : Arrow L w.base m) :
    Step w (w.lower r) := .along w r (w.here.pull r) (w.site.stay r (w.here.pull r))

omit [WithTrees] in
theorem stopType (w : World) : Form w.base (atW w.room.stop w.term) 0 :=
  w.site.bottom (.refl _) w.here

omit [WithTrees]
section

theorem shifted (a : Step w v) (b : Step v u) (n : w.Index) :
    shift (a.comp b) n = shift b (shift a n) := by cases a; cases b; rfl
theorem later (a : Step w v) (b : Step v u) (x : w.D) :
    send (a.comp b) x = send b (send a x) := frame.path a b x
theorem nextAt (a : Step w v) (n : w.Index) : shift a (next n) = next (shift a n) := by cases a; rfl
theorem atZero (a : Step w v) : shift a w.zero = v.zero := by cases a; rfl
theorem lessLater (a : Step w v) (h : Less n k) : Less (shift a n) (shift a k) := by
  cases a with
  | along r _ _ => exact h.pull r
theorem agreeLater (a : Step w v) (h : agrees n k) : agrees (shift a n) (shift a k) := by
  cases a with
  | along r _ _ => exact h.pull r

theorem inspect (n : w.Index)
    (zero : ∀ {v} (a : Step w v), agrees (shift a n) v.zero → v.endAt)
    (succ : ∀ {v} (a : Step w v) (k : v.Index), agrees (shift a n) (next k) → v.endAt) :
    w.endAt := by
  refine Range.casesAt n.property (stopType w) ?_ ?_
  · intro Y L f r p
    exact zero (Step.wk w r) p
  · intro Y L f y r h p
    exact succ (Step.wk w r) ⟨y,h⟩ p

theorem compare (i j : w.Index)
    (lt : ∀ {v} (a : Step w v), Less (shift a i) (shift a j) → v.endAt)
    (eq : ∀ {v} (a : Step w v), agrees (shift a i) (shift a j) → v.endAt)
    (gt : ∀ {v} (a : Step w v), Less (shift a j) (shift a i) → v.endAt) :
    w.endAt :=
  Path.compareOpen i.property j.property (stopType w)
    (fun r => lt (Step.wk w r)) (fun r => eq (Step.wk w r)) (fun r => gt (Step.wk w r))

theorem cut (i j : w.Index) (h : Less i (next j))
    (eq : ∀ {v} (a : Step w v), agrees (shift a i) (shift a j) → v.endAt)
    (lt : ∀ {v} (a : Step w v), Less (shift a i) (shift a j) → v.endAt) : w.endAt :=
  Range.cut i.property j.property (stopType w) h
    (fun r => eq (Step.wk w r)) (fun r => lt (Step.wk w r))
end

end

section
theorem enact (e : same w x y) (p : inside w x z) : inside w y z :=
  (transpose e (self z)).mp p

theorem swap (e : same w y z) (p : inside w x y) : inside w x z :=
  (transpose (self x) e).mp p

theorem prove (h : ∀ {v} (a : Step w v),
    (∀ {u} (b : Step v u), inside u (send b (send a x)) (send b (send a y)) → u.endAt) →
    v.endAt) : inside w x y :=
  diagram.mem.stable (w:=w) (ρ:=SetLogic.cons x (fun _ => y)) (fun a k => h a (fun b => k b))

theorem itemEq (n k : w.Index) : same w (item n k) (num (sub k n)) :=
  direct (SmallHistory.actual w.tree w.dark.property w.joins n.property k.property)

theorem occurrence (n k : w.Index) : inside w (item n k) (precedes n) :=
  add (x:=item n k) w (nat w.base) w.spread (w.lit _)
    (SmallHistory.historyAt w.tree w.dark.property w.joins n.property) k.property
    (w.view.light (.refl _) w.here) (item n k).property.same

theorem includes (n : w.Index) : inside w (num n) w.omega :=
  add (x:=num n) w (nat w.base) w.spread (w.lit _) w.digits n.property
    (w.view.light (.refl _) w.here) (SmallHistory.digitsEq w.tree w.dark.property w.joins n.property)

theorem locate (i j : w.Index) (h : Less i (next j)) : inside w (num i) (num (next j)) := by
  obtain ⟨_,t,p⟩ := Range.locate i.property j.property h
  let n : w.Index := ⟨_,t⟩
  let e := numberEq (n:=i) (k:=sub n j) p
  exact swap (flip (tableEq j)) (enact (chain (itemEq _ _) (flip e)) (occurrence j n))

theorem empty (p : inside w x (num w.zero)) : w.endAt :=
  w.closed (swap (zeroEq w) p)

theorem order (i j : w.Index) (p : Less i j) : inside w (num i) (num j) := by
  refine prove (x:=num i) (y:=num j) ?_
  intro v a r
  refine inspect (shift a j) ?_ ?_
  · intro u b z
    let t := shift b (shift a i)
    let n := shift b (shift a j)
    exact smaller.bottom t.property (stopType u)
      (Range.atRight t.property n.property (start _) z (lessLater b (lessLater a p)))
  · intro u b n h
    let t := shift b (shift a i)
    let m := shift b (shift a j)
    apply r b
    rw [numMove,numMove,numMove,numMove]
    exact swap (flip (numberEq (n:=m) (k:=next n) h))
      (locate t n (Range.atRight t.property m.property (next n).property h
        (lessLater b (lessLater a p))))

end

section
theorem unpackNext (n : w.Index) (p : inside w x (num (next n)))
    (k : ∀ {v} (a : Step w v) (i : v.Index), Less i (next (shift a n)) →
      same v (send a x) (num i) → v.endAt) : w.endAt := by
  let o := SmallHistory.historyAt w.tree w.dark.property w.joins n.property
  refine unpack w (nat w.base) w.spread (w.lit _) o (x:=x) (swap (tableEq n) p) ?_
  intro Y L m t a r u e c _ y z h
  let v := w.after r u
  let d := Step.along w r u e
  let i : v.Index := ⟨_,c⟩
  let j : v.Index := shift d n
  have b : y = item j i := Subtype.ext z
  rw [b] at h
  exact k d (sub i j) (Range.bound i.property j.property) (chain h (itemEq j i))

theorem digitEq (i : w.Index) :
    EqAt w.base (call (K Counting.ℕᵢ) w.names w.allDigits i.val) (num i).val w.names :=
  SmallHistory.digitsEq w.tree w.dark.property w.joins i.property

omit [WithTrees] in
theorem namePull {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    w.names ∘ m = (w.after r u).names := rfl

theorem digitPull {Y : Type} {L : Base Y} {m : Y → w.X} {t : Obj Y}
    (r : Arrow L w.base m) (u : Here L (w.room.to m) t) :
    w.allDigits ∘ m = (w.after r u).allDigits := rfl

theorem unpackOmega (p : inside w x w.omega)
    (k : ∀ {v} (a : Step w v) (i : v.Index), same v (send a x) (num i) → v.endAt) :
    w.endAt := by
  refine unpack w (nat w.base) w.spread (w.lit _) w.digits (x:=x) p ?_
  intro Y L m t a r u e c _ y z h
  let v := w.after r u
  let d := Step.along w r u e
  let i : v.Index := ⟨_,c⟩
  have b : EqAt v.base y.val (num i).val v.names := by
    rw [z, digitPull (w:=w) r u,namePull (w:=w) r u]
    exact digitEq i
  exact k d i (chain h (fromEq (w:=v) (x:=y) (y:=num i) b))

theorem cases (n : w.Index) (h : inside w x (num n))
    (k : ∀ {v} (a : Step w v) (i : v.Index), Less i (shift a n) →
      same v (send a x) (num i) → v.endAt) : w.endAt := by
  refine inspect n ?_ ?_
  · intro v a e
    have z := extend a h
    rw [numMove] at z
    exact empty (swap (numberEq (n:=shift a n) (k:=v.zero) e) z)
  · intro v a s e
    have z := extend a h
    rw [numMove] at z
    refine unpackNext s (swap (numberEq (n:=shift a n) (k:=next s) e) z) ?_
    intro u b i t m
    apply k (a.comp b) i
    · have g := agreeLater b (n:=shift a n) (k:=next s) e
      rw [nextAt] at g
      rw [shifted]
      let u₀ := (shift b (shift a n)).property
      let u₁ := (next (shift b s)).property
      exact Range.atRight i.property u₁ u₀ (Multiple.reversePath u₀ u₁ g) t
    · rw [later]
      exact m

theorem lower (e : Less n k) (h : inside w x (num n)) : inside w x (num k) := by
  apply prove
  intro v a f
  let m := extend a h
  rw [numMove] at m
  refine cases (shift a n) m ?_
  intro u b i t z
  apply f b
  rw [numMove,numMove]
  exact enact (flip z) (order i (shift b (shift a k))
    (Range.trans i.property (shift b (shift a n)).property (shift b (shift a k)).property
      t (lessLater b (lessLater a e))))

theorem below (h : inside w x (num n)) : inside w x w.omega := by
  apply prove
  intro v a f
  have m := extend a h
  rw [numMove] at m
  refine cases (shift a n) m ?_
  intro u b i _ z
  apply f b
  rw [omegaMove,omegaMove]
  exact enact (flip z) (includes i)

end

section
def guard (w : World) : Grid w.X :=
  fun r a => Mahlo.Place.no w.room
    (belongs 0 w.C w.T w.s w.deck (K a) (K a)) r

theorem noLoop (x : w.D) (h : inside w x x) : w.endAt := by
  apply w.site.against (belongsAt w.view x.property x.property).typed w.here _ h
  refine openMotive (j:=0) (H:=guard w) w.view ?_ x.property w.here ?_
  · intro Y L m y r s
    exact (w.site.pull r).fitsNo (belongsAt (w.view.pull r) s s).typed
  intro Y L m y v r s t k
  let d := w.view.pull r
  refine d.site.dismiss (belongsAt d s s).typed t ?_
  intro Z J n z j u _ p
  let a := d.pull j
  let b := s.pull j
  refine SameLevel.useAt a b b u a.site.stopped p ?_
  intro U G m' t' f g w₀ _ f₀ l e
  let r' := j.comp g
  let d' := d.pull r'
  let b' := s.pull r'
  let c := childAt d'.syntaxAt.content d'.syntaxAt.syntaxTy b' f₀
  let y' := registered d' b' w₀ f₀ l
  let m := changeSet d' c b' c w₀ e y'
  exact d'.site.against (belongsAt d' c c).typed w₀ (k r' w₀ f₀) m

theorem reflect (h : same w (num n) (num k))
    (t : ∀ {v} (a : Step w v), agrees (shift a n) (shift a k) → v.endAt) : w.endAt := by
  refine compare n k ?_ t ?_
  · intro v a l
    have p := renew a h
    rw [numMove,numMove] at p
    exact noLoop _ (enact p (order _ _ l))
  · intro v a l
    have p := renew a h
    rw [numMove,numMove] at p
    exact noLoop _ (enact (flip p) (order _ _ l))

end

end

section
open SetLogic (F cons ball bex subeq eqv tran)
open SetLogic.PR.Arith (Empty Next Ordinal NatSet v₁)
variable {l : Nat} {e : w.args l} {d f : Fin l} {A B : F l}

section
abbrev terms (a : Step w v) (e : w.args l) : v.args l := fun i => send a (e i)

theorem focus (h : ∀ {v} (a : Step w v), (∀ {u} (b : Step v u),
    At u (terms b (terms a e)) A → u.endAt) → v.endAt) : At w e A :=
  (diagram.val A).stable (w:=w) (ρ:=e) h

theorem bounded {C : F (l+1)}
    (h : ∀ {v} (a : Step w v) (x : v.D), inside v x (send a (e d)) →
      At v (cons x (terms a e)) C) : At w e (ball d C) :=
  @Diagram.bounded l frame w e diagram C d @h

theorem put {C : F (l+1)} (x : w.D) (p : inside w x (e d))
    (h : At w (cons x e) C) : At w e (bex d C) :=
  GeneralIIR.Subgraph.Open.put (M:=frame) (d:=diagram) (w:=w) x p h

theorem first (p : At w e A) : At w e (.or A B) :=
  GeneralIIR.Subgraph.Open.left (d:=diagram) (w:=w) (A:=A) (B:=B) p
theorem second (p : At w e B) : At w e (.or A B) :=
  GeneralIIR.Subgraph.Open.right (d:=diagram) (w:=w) (A:=A) (B:=B) p

theorem mem : At w e (.mem d f) ↔ inside w (e d) (e f) :=
  Diagram.lookup (d:=diagram) (w:=w) e d f

theorem equality : At w e (eqv d f) ↔ same w (e d) (e f) :=
  (move w e (eqv d f)).trans
    ((@StableTest.Rise.boundedEqual NextDomain.frame w.point l NextDomain.localDiagram e d f).trans
      (NextDomain.extent w.point (e d) (e f)).symm)

theorem part (p : ∀ {v} (a : Step w v) (x : v.D), inside v x (send a (e d)) →
    inside v x (send a (e f))) : At w e (subeq d f) := by
  apply bounded (C:=.mem 0 f.succ)
  intro v a x h
  exact mem.mpr (p a x h)

omit [WithTrees] in
theorem listed (x : w.D) (a : Step w v) :
    terms a (cons x e) = cons (send a x) (terms a e) :=
  by
    funext j
    cases j using Fin.cases <;> rfl

end

section
theorem naturalTran (n : w.Index) (h : e d = num n) : At w e (tran d) := by
  apply bounded (C:=subeq 0 d.succ)
  intro v a x p
  rw [h,numMove] at p
  apply part
  intro u b y t
  change inside _ y (send b (send a (e d)))
  rw [h,numMove,numMove]
  apply prove
  intro z c k
  have m := extend c (extend b p)
  rw [numMove,numMove] at m
  refine cases _ m ?_
  intro V g i l r
  apply k g
  rw [numMove,numMove]
  exact lower l (swap r (extend g (extend c t)))

theorem omegaTran (h : e d = w.omega) : At w e (tran d) := by
  apply bounded (C:=subeq 0 d.succ)
  intro v a x p
  rw [h,omegaMove] at p
  apply part
  intro u b y t
  change inside _ y (send b (send a (e d)))
  rw [h,omegaMove,omegaMove]
  apply prove
  intro z c k
  have m := extend c (extend b p)
  rw [omegaMove,omegaMove] at m
  refine unpackOmega m ?_
  intro V g i r
  apply k g
  rw [omegaMove,omegaMove]
  exact below (swap r (extend g (extend c t)))

theorem badFrom {x : w.D} (b : Step w v) (p : inside w x (num w.zero)) : v.endAt := by
  have r := extend b p
  rw [numMove,atZero] at r
  exact empty r

theorem emptyAt (h : e d = num w.zero) : At w e (Empty d) := by
  apply bounded (C:=.nmem 0 d.succ)
  intro v a x p u b _
  rw [h,numMove,atZero] at p
  exact badFrom b p

theorem follows (n : w.Index) (h : e d = num n) (t : e f = num (next n)) :
    At w e (Next d f) := by
  refine ⟨?_,?_,?_⟩
  · apply mem.mpr
    rw [h,t]
    exact order n (next n) (Range.before n.property)
  · apply part
    intro v a x p
    rw [h,numMove] at p
    rw [t,numMove,nextAt]
    exact lower (Range.before (shift a n).property) p
  apply bounded (C:=.or (.mem 0 d.succ) (eqv 0 d.succ))
  intro v a x p
  rw [t,numMove,nextAt] at p
  apply focus
  intro u b k
  have q := extend b p
  rw [numMove,nextAt] at q
  refine unpackNext _ q ?_
  intro z c i l m
  refine cut _ _ l ?_ ?_
  · intro Y s q₀
    apply k (c.comp s)
    apply second
    apply equality.mpr
    change same Y (send (c.comp s) (send b x)) (send (c.comp s) (send b (send a (e d))))
    rw [h,later,later,numMove,numMove,numMove,numMove]
    have u := renew s m
    rw [numMove] at u
    exact chain u (numberEq q₀)
  · intro Y s lt
    apply k (c.comp s)
    apply first
    apply mem.mpr
    change inside Y (send (c.comp s) (send b x)) (send (c.comp s) (send b (send a (e d))))
    rw [h,later,later,numMove,numMove,numMove,numMove]
    have u := renew s m
    rw [numMove] at u
    exact enact (flip u) (order _ _ lt)

end

section
omit [WithTrees] in
theorem termsLater (a : Step w v) (b : Step v u) (e : w.args l) :
    terms (a.comp b) e = terms b (terms a e) :=
  funext (fun j => later a b (e j))

theorem omegaAll {C : F (l+1)} (h : e d = w.omega)
    (p : ∀ {v} (a : Step w v) (n : v.Index),
      At v (cons (num n) (terms a e)) C) : At w e (ball d C) := by
  apply bounded
  intro v a t m
  rw [h,omegaMove] at m
  apply focus
  intro u b k
  have q := extend b m
  rw [omegaMove] at q
  refine unpackOmega q ?_
  intro V c n y
  apply k c
  rw [listed,listed]
  apply revise (flip y) _
  have i := p ((a.comp b).comp c) n
  rwa [termsLater,termsLater] at i

theorem compareAt (i j : w.Index) (m : e d = num i) (n : e f = num j) :
    At w e (.or (.mem d f) (.or (eqv d f) (.mem f d))) := by
  apply focus
  intro v a k
  refine compare (shift a i) (shift a j) ?_ ?_ ?_
  · intro Y b lt
    apply k b
    apply first
    apply mem.mpr
    change inside Y (send b (send a (e d))) (send b (send a (e f)))
    rw [m,n,numMove,numMove,numMove,numMove]
    exact order _ _ lt
  · intro Y b eq
    apply k b
    apply second
    apply first
    apply equality.mpr
    change same Y (send b (send a (e d))) (send b (send a (e f)))
    rw [m,n,numMove,numMove,numMove,numMove]
    exact numberEq eq
  · intro Y b gt
    apply k b
    apply second
    apply second
    apply mem.mpr
    change inside Y (send b (send a (e f))) (send b (send a (e d)))
    rw [m,n,numMove,numMove,numMove,numMove]
    exact order _ _ gt

theorem ordinalAt (h : e d = w.omega) : At w e (Ordinal d) := by
  refine ⟨?_,?_,?_⟩
  · exact omegaTran h
  · apply omegaAll h
    intro v a i
    apply naturalTran i
    rfl
  · apply omegaAll h
    intro v a i
    apply omegaAll
    · change send a (e d) = _
      rw [h,omegaMove]
    intro u b j
    apply compareAt (shift b i) j
    · exact numMove b i
    · rfl

end

end

end Annotated.Layered.Ground.Numerical

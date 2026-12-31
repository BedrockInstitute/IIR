module

public import IIR.Audit.Rules

@[expose] public section

set_option autoImplicit false

section
namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def ixLevel (r : Levels) := match r.shape with
  | .plain => 0
  | .indexed k => k

def familyAt (r : Levels) (I : Obj X) (l : Nat) : Obj X :=
  fun x => match r.shape with
  | .plain => U l
  | .indexed _ => I x ⟶ U l

def spec (r : Levels) (I O : Obj X) := fun x => Params.mk r (I x) (O x)
def ix (r : Levels) (f v : Obj X) : Obj X :=
  fun x => match r.shape with
  | .plain => f x
  | .indexed _ => f x ⬝ v x

structure Index (E : Base X) (r : Levels) (I : Obj X) : Prop where
  ty : Form E I (ixLevel r)
  skip : r.shape = .plain → I = fun _ => unit 0

structure Scheme (E : Base X) (r : Levels) (I O : Obj X) : Prop extends Index E r I where
  outputs : TermAt E O (familyAt r I r.j)

theorem Index.pull {m : Y → X} (h : Index E r I) (p : Arrow F E m) :
    Index F r (I ∘ m) := ⟨h.ty.wk p,fun k => by rw [h.skip k]; rfl⟩

theorem Scheme.pull {m : Y → X} (h : Scheme E r I O) (p : Arrow F E m) :
    Scheme F r (I ∘ m) (O ∘ m) :=
  ⟨h.toIndex.pull p,h.outputs.pull p⟩

theorem Index.family (h : Index E r I) (l : Nat) :
    Form E (familyAt r I l) (max (ixLevel r) (l+1)) := by
  rcases r with ⟨_|k,i,j⟩
  · simp only [ixLevel, Nat.zero_max]
    exact univ E l
  · exact funSpace h.ty (univ E l)

theorem Index.read {l} (h : Index E r I) (f : TermAt E O (familyAt r I l))
    (s : TermAt E v I) : Form E (ix r O v) l := by
  rcases r with ⟨_|k,i,j⟩
  · exact f
  · exact mapType h.ty f s

theorem Scheme.output (h : Scheme E r I O) (s : TermAt E v I) :
    Form E (fun x => (spec r I O x).output (v x)) r.j :=
  h.read h.outputs s

theorem Scheme.basic (i : Nat) (q : Form E O j) :
    Scheme E ⟨.plain,i,j⟩ (fun _ => unit 0) O :=
  ⟨⟨one E 0,fun _ => rfl⟩,q⟩

theorem Scheme.full (i : Nat) (p : Form E I k) (q : TermAt E O (fun x => I x ⟶ U j)) :
    Scheme E ⟨.indexed k,i,j⟩ I O :=
  ⟨⟨p,fun e => by cases e⟩,q⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def capped (r : Levels) (n m : Nat) := match r.shape with
  | .plain => m
  | .indexed _ => max n m

def optional (r : Levels) (a e : Obj X) (D : Family X) : Obj X :=
  fun x => match r.shape with
  | .plain => D (x,e x)
  | .indexed _ => pi (a x) fun t => D (x,t)

def optionalLam (r : Levels) (e : Obj X) (D : Family X) : Obj X :=
  fun x => match r.shape with
  | .plain => D (x,e x)
  | .indexed _ => lam fun t => D (x,t)

structure Binder (E : Base X) (r : Levels) (a e : Obj X) (l : Nat) : Prop where
  domain : Form E a l
  trivial : r.shape = .plain → TermAt E e a ∧ ∀ {u}, TermAt E u a → EqAt E e u a

theorem Index.binder (s : Index E r I) :
    Binder E r I (fun _ => star 0) (ixLevel r) := by
  refine ⟨s.ty,?_⟩
  intro b
  rw [s.skip b]
  exact ⟨sole _ _,fun t => ((unique E 0).arg t).eq.rev⟩

theorem unitArr (h : Form E a i) (s : TermAt E f (fun x => a x ⟶ unit 0)) :
    EqAt E (fun _ => lam fun _ => star 0) f (fun x => a x ⟶ unit 0) := by
  intro Γ x p
  have m := h.fresh p
  have v := s.has p
  have e := (one E 0).pull h.drop
  let t : TermAt h.bind (fun q => f q.1 ⬝ q.2) (fun _ => unit 0) :=
    use (h.wk h.drop) (one _ 0) (s.pull h.drop) h.var
  have l := ((unique _ 0).arg t).eq.rev m
  change Checked (.tm (atΓ Γ a x :: Γ) (.const (.star 0))
    (.app (f x (atΓ Γ a x :: Γ).length) (bound Γ.length (atΓ Γ a x :: Γ).length))
    (.const (.unit 0))) at l
  rw [newest] at l
  have j := (s.sub (E.proj p (h.has p))).sym
  have q := h.var.has m
  change Checked (.has _ (bound Γ.length (atΓ Γ a x :: Γ).length) _) at q
  rw [newest] at q
  let z := h.wk h.drop
  have k := Checked.snoc (z.has m) (.identity (h.bind.valid m)) (q.conv (z.sub (h.bind.refl m)).sym)
  have u := (Checked.app j q).conv (Checked.constSub (.unit 0) k (.univ 0 (Regular.boundaries k).2) (.univSub 0 k))
  exact (Checked.lam (h.has p) (e.has m) (l.trans u)).trans v.eta

theorem Index.mapper (s : Index E r I) (h : Form E a i) :
    Binder E r (fun x => a x ⟶ I x) (fun _ => lam fun _ => star 0)
      (max i (ixLevel r)) := by
  refine ⟨funSpace h s.ty,?_⟩
  intro b
  rw [s.skip b]
  exact ⟨funLam h (one _ 0) (sole _ 0),fun t => unitArr h t⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {D L : Family X} {e : Obj X} {l : Nat}

theorem sameFill (h : Form E a i) (b : Form h.bind D j)
    (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    Same E (fill D f) (fill D g) j := by
  intro Γ x p
  have m := h.fresh p
  have k := Checked.snoc (h.has p) (.identity (E.valid p)) ((q p).conv (h.sub (E.refl p)).sym)
  exact (b.sub (h.visit p s)).sym.trans (((b.has m).tySub k).trans (b.sub (h.visit p t)))

theorem sameBody (h : Form E a i) (b : Form h.bind D j) (c : TermAt h.bind L D)
    (s : TermAt E f a) (t : TermAt E g a) (q : EqAt E f g a) :
    EqAt E (fill L f) (fill L g) (fill D f) := by
  intro Γ x p
  have m := h.fresh p
  have k := Checked.snoc (h.has p) (.identity (E.valid p)) ((q p).conv (h.sub (E.refl p)).sym)
  have u := ((c.has m).subst k).conv (b.sub (h.visit p s))
  have o := (c.sub (h.visit p t)).conv ((sameFill h b s t q).rev p)
  exact (c.sub (h.visit p s)).sym.trans (u.trans o)

theorem Binder.form (h : Binder E r a e i) (b : Form h.domain.bind D j) :
    Form E (optional r a e D) (capped r i j) := by
  rcases r with ⟨_|k,l,m⟩
  · exact b.pull ((h.trivial rfl).1.insert h.domain)
  · exact makePi h.domain b

theorem Binder.intro (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (c : TermAt h.domain.bind L D) :
    TermAt E (optionalLam r e L) (optional r a e D) := by
  rcases r with ⟨_|k,l,m⟩
  · exact specialize h.domain c (h.trivial rfl).1
  · exact lambda h.domain b c

theorem Binder.apply (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (s : TermAt E f (optional r a e D)) (t : TermAt E g a) :
    TermAt E (ix r f g) (fill D g) := by
  rcases r with ⟨_|k,l,m⟩
  · obtain ⟨u,v⟩ := h.trivial rfl
    exact s.conv (sameFill h.domain b u t (v t))
  · exact applyTerm h.domain b s t

theorem Binder.beta (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (c : TermAt h.domain.bind L D) (t : TermAt E g a) :
    EqAt E (ix r (optionalLam r e L) g) (fill L g) (fill D g) := by
  rcases r with ⟨_|k,l,m⟩
  · obtain ⟨u,v⟩ := h.trivial rfl
    exact (sameBody h.domain b c u t (v t)).conv (sameFill h.domain b u t (v t))
  · exact Script.beta h.domain b c t

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {n : Nat}

def arity (r : Levels) (n : Nat) : Nat :=
  match r.shape with
  | .plain => n
  | .indexed _ => n+1

def parameters (r : Levels) (t : Params → Tele n) : Tele (arity r n+1) :=
  match r with
  | ⟨.plain,i,j⟩ => slot (U j) fun O => t ⟨⟨.plain,i,j⟩,unit 0,O⟩
  | ⟨.indexed k,i,j⟩ => slot (U k) fun I => slot (I ⟶ U j) fun O => t ⟨⟨.indexed k,i,j⟩,I,O⟩

def parameterLaw (r : Levels) (t : Params → Cases n) : Cases (arity r n+1) :=
  match r with
  | ⟨.plain,i,j⟩ => each (U j) fun O => t ⟨⟨.plain,i,j⟩,unit 0,O⟩
  | ⟨.indexed k,i,j⟩ => each (U k) fun I => each (I ⟶ U j) fun O => t ⟨⟨.indexed k,i,j⟩,I,O⟩

theorem beginHead (E : Base X) (r : Levels) (t : Params → Tele n)
    (valid : ∀ {Y : Type} {F : Base Y} {I O}, Scheme F r I O →
      Valid F (fun y => t (spec r I O y))) :
    Valid E (fun _ => parameters r t) := by
  rcases r with ⟨_|k,i,j⟩
  · let h := univ E j
    exact next h (valid (Scheme.basic i (show Form h.bind Prod.snd j from h.var)))
  · let h := univ E k
    let a : Form h.bind Prod.snd k := h.var
    let b := funSpace a (univ _ j)
    exact next h (next b (valid (Scheme.full i (a.wk b.drop) b.var)))

theorem beginLaw (E : Base X) (r : Levels) (t : Params → Cases n)
    (valid : ∀ {Y : Type} {F : Base Y} {I O}, Scheme F r I O →
      Checks F (fun y => t (spec r I O y))) :
    Checks E (fun _ => parameterLaw r t) := by
  rcases r with ⟨_|k,i,j⟩
  · let h := univ E j
    exact more h (valid (Scheme.basic i (show Form h.bind Prod.snd j from h.var)))
  · let h := univ E k
    let a : Form h.bind Prod.snd k := h.var
    let b := funSpace a (univ _ j)
    exact more h (more b (valid (Scheme.full i (a.wk b.drop) b.var)))

theorem Scheme.tag (h : Scheme E r I O) {s : Symbol} {t : Params → Tele n}
    (c : Head E s (fun _ => parameters r t)) :
    Spine E (fun x => (spec r I O x).tag s) (fun x => t (spec r I O x)) := by
  rcases r with ⟨_|k,i,j⟩
  · obtain rfl := h.skip rfl
    exact c.app h.outputs
  · exact (c.app h.ty).app h.outputs

theorem Scheme.begin (h : Scheme E r I O) {s : Rule} {t : Params → Cases n}
    (c : Equation E s (parameterLaw r t)) :
    LawAt E (fun x => t (spec r I O x)) := by
  rcases r with ⟨_|k,i,j⟩
  · obtain rfl := h.skip rfl
    exact c.arg h.outputs
  · exact (c.arg h.ty).arg h.outputs

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {n : Nat}

def accepted (r : Levels) (a e : Term) (t : Term → Tele n) : Tele (arity r n) :=
  match r with
  | ⟨.plain,_,_⟩ => t e
  | ⟨.indexed _,_,_⟩ => slot a t

def admitted (r : Levels) (a e : Term) (t : Term → Cases n) : Cases (arity r n) :=
  match r with
  | ⟨.plain,_,_⟩ => t e
  | ⟨.indexed _,_,_⟩ => each a t

variable {e : Obj X}

theorem Binder.next (h : Binder E r a e i) {D : X × Term → Tele n}
    (b : Valid h.domain.bind D) :
    Valid E (fun x => accepted r (a x) (e x) fun v => D (x,v)) := by
  rcases r with ⟨_|k,l,m⟩
  · exact b.pull ((h.trivial rfl).1.insert h.domain)
  · exact Script.next h.domain b

theorem Binder.more (h : Binder E r a e i) {D : X × Term → Cases n}
    (b : Checks h.domain.bind D) :
    Checks E (fun x => admitted r (a x) (e x) fun v => D (x,v)) := by
  rcases r with ⟨_|k,l,m⟩
  · exact b.pull ((h.trivial rfl).1.insert h.domain)
  · exact Script.more h.domain b

theorem Binder.take (h : Binder E r a e i) (D : X → Term → Tele n)
    (t : Spine E f (fun x => accepted r (a x) (e x) (D x))) (s : TermAt E v a)
    (c : r.shape = .plain → ∀ x, D x (e x) = D x (v x)) :
    Spine E (ix r f v) (fun x => D x (v x)) := by
  rcases r with ⟨_|k,l,m⟩
  · have q : (fun x => D x (v x)) = fun x => D x (e x) := (funext (c rfl)).symm
    rw [q]
    exact t
  · exact t.app s

theorem Binder.feed (h : Binder E r a e i) (D : X → Term → Cases n)
    (t : LawAt E (fun x => admitted r (a x) (e x) (D x))) (s : TermAt E v a)
    (c : r.shape = .plain → ∀ x, D x (e x) = D x (v x)) :
    LawAt E (fun x => D x (v x)) := by
  rcases r with ⟨_|k,l,m⟩
  · have q : (fun x => D x (v x)) = fun x => D x (e x) := (funext (c rfl)).symm
    rw [q]
    exact t
  · exact t.arg s

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def sigTy (r : Levels) (I O : Obj X) : Obj X := fun x => (spec r I O x).sig

def sigPlan (r : Levels) := parameters r fun _ => endAt (U r.sig)

theorem sigHead (E : Base X) (r : Levels) :
    Head E (.sig r) (fun _ => sigPlan r) := by
  apply fromConst
  · apply beginHead E r (fun _ => endAt (U r.sig))
    intro Y F I O _
    exact final (univ F _)
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Write.run,parameters,sigPlan,slot,endAt,
        top,rest,arity,Tele.write,pi,arrow,bound,U]

theorem Scheme.sig (p : Scheme E r I O) : Form E (sigTy r I O) r.sig :=
  (p.tag (t := fun _ => endAt (U r.sig)) (sigHead E r)).typing

def endTail (p : Params) (z : Term) := slot (p.output z) fun _ => endAt p.sig
def endPlan (r : Levels) (p : Params) := accepted r p.I (star 0) (endTail p)

theorem endHead (E : Base X) (r : Levels) :
    Head E (.stop r) (fun _ => parameters r (endPlan r)) := by
  apply fromConst
  · apply beginHead
    intro Y F I O h
    let q := h.pull h.ty.drop
    let d := q.output h.ty.var
    exact h.binder.next (D := fun x => endTail (spec r I O x.1) x.2)
      (next d (final (q.sig.wk d.drop)))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.stopType,Params.bindIx,Params.output,
        Params.atIndex,Params.sig,Params.tag,Write.run,parameters,accepted,endPlan,endTail,
        slot,endAt,top,rest,arity,Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.stop (p : Scheme E r I O) (g : TermAt E z I)
    (t : TermAt E v (ix r O z)) :
    TermAt E (fun x => (spec r I O x).stop (z x) (v x)) (sigTy r I O) := by
  have w := p.binder.take (fun x => endTail (spec r I O x)) (p.tag (endHead E r)) g
    (fun e _ => by unfold endTail Params.output Params.atIndex; simp only [spec,e])
  exact w.finish t

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def argPlan (p : Params) :=
  slot (U p.r.i) fun A => slot (A ⟶ p.sig) fun _ => endAt p.sig

theorem argHead (E : Base X) (r : Levels) :
    Head E (.arg r) (fun _ => parameters r argPlan) := by
  apply fromConst
  · apply beginHead
    intro Y F I O h
    let a := univ F r.i
    let d := funSpace a.var (h.sig.wk a.drop)
    exact next a (next d (final (h.sig.wk (a.drop.comp d.drop))))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.argType,Params.atIndex,Params.sig,
        Params.tag,Write.run,parameters,argPlan,slot,endAt,top,rest,arity,
        Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.arg (p : Scheme E r I O) (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ (spec r I O x).sig)) :
    TermAt E (fun x => (spec r I O x).arg (a x) (S x)) (sigTy r I O) :=
  ((p.tag (argHead E r)).app h).finish t

def branchOut (r : Levels) (I O a u : Obj X) : Obj X :=
  fun x => (spec r I O x).results (a x) (u x)

theorem Scheme.results (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x)) :
    Form E (branchOut r I O a u) (max r.i r.j) := by
  let q := p.pull h.drop
  exact makePi h (q.output (use (h.wk h.drop) q.ty (m.pull h.drop) h.var))

def recTail (p : Params) (A idx : Term) :=
  slot (p.results A idx ⟶ p.sig) fun _ => endAt p.sig

def recPlan (r : Levels) (p : Params) :=
  slot (U r.i) fun A => accepted r (A ⟶ p.I) (lam fun _ => star 0) (recTail p A)

theorem checkRec (p : Scheme E r I O) (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x)) :
    Valid E (fun x => recTail (spec r I O x) (a x) (u x)) := by
  let d := funSpace (p.results h m) p.sig
  exact next d (final (p.sig.wk d.drop))

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem recHead (E : Base X) (r : Levels) :
    Head E (.recField r) (fun _ => parameters r (recPlan r)) := by
  apply fromConst
  · apply beginHead
    intro Y F I O h
    let t := univ F r.i
    let p := h.pull t.drop
    let a : Form t.bind Prod.snd r.i := t.var
    let v := p.mapper a
    refine next t (v.next (D := fun u => recTail (spec r I O u.1.1) u.1.2 u.2) ?_)
    exact checkRec (p.pull v.domain.drop) (a.wk v.domain.drop) v.domain.var
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.recType,Params.bindMap,Params.output,
        Params.results,Params.atIndex,Params.sig,Params.tag,Write.run,parameters,
        accepted,recPlan,recTail,slot,endAt,top,rest,arity,
        Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.recField (p : Scheme E r I O) (h : Form E a r.i)
    (m : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    TermAt E (fun x => (spec r I O x).recField (a x) (u x) (S x)) (sigTy r I O) := by
  have w := (p.mapper h).take (fun x => recTail (spec r I O x) (a x))
    ((p.tag (recHead E r)).app h) m (fun e _ => by
      unfold recTail Params.results Params.output Params.atIndex
      simp only [spec,e])
  exact w.finish t

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def overSig (r : Levels) (I O : Obj X) (l : Nat) : Obj X :=
  fun x => sigTy r I O x ⟶ U l

def through (a P S : Obj X) : Obj X :=
  fun x => pi (a x) fun z => P x ⬝ (S x ⬝ z)

variable {l : Nat}

theorem Scheme.readSig (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (t : TermAt E S (sigTy r I O)) : Form E (act P S) l :=
  mapType p.sig m t

theorem Scheme.allSig (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    Form E (through a P S) (max i l) := by
  let q := p.pull h.drop
  exact makePi h (q.readSig (m.pull h.drop)
    (use (h.wk h.drop) q.sig (t.pull h.drop) h.var))

def stopLevel (r : Levels) (l : Nat) := capped r (ixLevel r) (max r.j l)
def stopStep (r : Levels) (I O P z : Obj X) : Obj X :=
  fun x => pi (ix r O z x) fun t => P x ⬝ (spec r I O x).stop (z x) t

theorem Scheme.stopStepType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (s : TermAt E z I) : Form E (stopStep r I O P z) (max r.j l) := by
  let a := p.output s
  let q := p.pull a.drop
  exact makePi a (q.readSig (m.pull a.drop) (q.stop (s.pull a.drop) a.var))

theorem Scheme.stopCase (p : Scheme E r I O) (m : TermAt E P (overSig r I O l)) :
    Form E (fun x => (spec r I O x).stopCase (P x)) (stopLevel r l) :=
  p.binder.form ((p.pull p.ty.drop).stopStepType (m.pull p.ty.drop) p.ty.var)

def argLevel (r : Levels) (l : Nat) := max (r.i+1) (max (max r.i r.sig) (max (max r.i l) l))
def argStep (p : Params) (P A S : Term) :=
  (pi A fun x => P ⬝ (S ⬝ x)) ⟶ P ⬝ p.arg A S

theorem Scheme.argCase (p : Scheme E r I O) (m : TermAt E P (overSig r I O l)) :
    Form E (fun x => (spec r I O x).argCase (P x)) (argLevel r l) := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let u := funSpace a (p.sig.wk h.drop)
  let r₀ := h.drop.comp u.drop
  let q := p.pull r₀
  let v := m.pull r₀
  exact makePi h (makePi u (funSpace (q.allSig v (a.wk u.drop) u.var)
    (q.readSig v (q.arg (a.wk u.drop) u.var))))

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}

def endLevel (r : Levels) (l : Nat) := max (max (max r.i r.j) r.sig) (max (max (max r.i r.j) l) l)
def recLevel (r : Levels) (l : Nat) := max (r.i+1) (capped r (max r.i (ixLevel r)) (endLevel r l))

def recStep (p : Params) (P A idx : Term) :=
  pi (p.results A idx ⟶ p.sig) fun S =>
    (pi (p.results A idx) fun a => P ⬝ (S ⬝ a)) ⟶ P ⬝ p.recField A idx S

theorem Scheme.recStepType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) (s : TermAt E u (fun x => a x ⟶ I x)) :
    Form E (fun x => recStep (spec r I O x) (P x) (a x) (u x)) (endLevel r l) := by
  let d := p.results h s
  let t := funSpace d p.sig
  let q := p.pull t.drop
  let v := m.pull t.drop
  exact makePi t (funSpace (q.allSig v (d.wk t.drop) t.var)
    (q.readSig v (q.recField (h.wk t.drop) (s.pull t.drop) t.var)))

theorem Scheme.recCase (p : Scheme E r I O) (m : TermAt E P (overSig r I O l)) :
    Form E (fun x => (spec r I O x).recCase (P x)) (recLevel r l) := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let v := (p.pull h.drop).mapper a
  let b := v.domain
  let w := h.drop.comp b.drop
  exact makePi h (v.form ((p.pull w).recStepType (m.pull w) (a.wk b.drop) b.var))

def sectionFn (a P : Obj X) : Obj X :=
  fun x => pi (a x) fun z => P x ⬝ z

theorem sectionForm (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U l)) :
    Form E (sectionFn a P) (max i l) :=
  makePi h (mapType (h.wk h.drop) (p.pull h.drop) h.var)

theorem atSection (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U l))
    (s : TermAt E S (sectionFn a P)) (m : TermAt E f a) :
    TermAt E (act S f) (act P f) :=
  applyTerm h (mapType (h.wk h.drop) (p.pull h.drop) h.var) s m

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def foldPlan (l : Nat) (p : Params) :=
  slot (p.sig ⟶ U l) fun P => slot (p.stopCase P) fun _ => slot (p.argCase P) fun _ =>
  slot (p.recCase P) fun _ => slot p.sig fun S => endAt (P ⬝ S)

theorem planFold (p : Scheme E r I O) (l : Nat) :
    Valid E (fun x => foldPlan l (spec r I O x)) := by
  let h := funSpace p.sig (univ _ l)
  let q := p.pull h.drop
  let d := q.stopCase h.var
  let a := (q.argCase h.var).wk d.drop
  let t := (q.recCase h.var).wk (d.drop.comp a.drop)
  let s := (d.drop.comp a.drop).comp t.drop
  let e := q.sig.wk s
  let v := s.comp e.drop
  exact next h (next d (next a (next t (next e (final
    ((q.pull v).readSig (h.var.pull v) e.var))))))

set_option maxHeartbeats 1500000 in
theorem foldHead (E : Base X) (r : Levels) (l : Nat) :
    Head E (.fold r l) (fun _ => parameters r (foldPlan l)) := by
  apply fromConst
  · exact beginHead E r (foldPlan l) fun p => planFold p l
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.foldType,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,
        Write.run,parameters,foldPlan,slot,endAt,top,rest,arity,Tele.write,
        pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

structure Algebra (E : Base X) (r : Levels) (I O P z y d : Obj X) (l : Nat) : Prop where
  pred : TermAt E P (overSig r I O l)
  done : TermAt E z (fun x => (spec r I O x).stopCase (P x))
  arg : TermAt E y (fun x => (spec r I O x).argCase (P x))
  later : TermAt E d (fun x => (spec r I O x).recCase (P x))

variable {l : Nat}

theorem Algebra.pull {m : Y → X} (h : Algebra E r I O P z y d l) (p : Arrow F E m) :
    Algebra F r (I ∘ m) (O ∘ m) (P ∘ m) (z ∘ m) (y ∘ m) (d ∘ m) l :=
  ⟨h.pred.pull p,h.done.pull p,h.arg.pull p,h.later.pull p⟩

def runFold (r : Levels) (l : Nat) (I O P z y d : Obj X) : Obj X :=
  fun x => (spec r I O x).fold l (P x) (z x) (y x) (d x)

theorem Scheme.fold (p : Scheme E r I O) (m : Algebra E r I O P z y d l) :
    TermAt E (runFold r l I O P z y d) (sectionFn (sigTy r I O) P) :=
  (((((p.tag (foldHead E r l)).app m.pred).app m.done).app m.arg).app m.later).typing

end Script

end IIR.Audited

end

section
namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {n l : Nat}
def methods (p : Params) (l : Nat) (k : Term → Term → Term → Term → Cases n) :=
  each (p.sig ⟶ U l) fun P => each (p.stopCase P) fun i => each (p.argCase P) fun s =>
    each (p.recCase P) fun d => k P i s d

def underFold (r : Levels) (l : Nat) (k : Params → Term → Term → Term → Term → Cases n) :=
  parameterLaw r fun p => methods p l (k p)

theorem beginFold (E : Base X) (r : Levels) (l : Nat)
    (t : Params → Term → Term → Term → Term → Cases n)
    (valid : ∀ {Y : Type} {F : Base Y} {I O P z y d}, Scheme F r I O →
      Algebra F r I O P z y d l →
      Checks F (fun x => t (spec r I O x) (P x) (z x) (y x) (d x))) :
    Checks E (fun _ => underFold r l t) := by
  apply beginLaw
  intro Y F I O p
  let h := funSpace p.sig (univ _ l)
  let q := p.pull h.drop
  let a := q.stopCase h.var
  let b := (q.argCase h.var).wk a.drop
  let c := (q.recCase h.var).wk (a.drop.comp b.drop)
  let v := b.drop.comp c.drop
  let u := a.drop.comp v
  refine more h (more a (more b (more c ?_)))
  exact valid (q.pull u) ⟨h.var.pull u,a.var.pull v,b.var.pull c.drop,c.var⟩

theorem Algebra.start (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    {s : Rule} {t : Params → Term → Term → Term → Term → Cases n}
    (c : Equation E s (underFold r l t)) :
    LawAt E (fun x => t (spec r I O x) (P x) (z x) (y x) (d x)) :=
  ((((p.begin c).arg m.pred).arg m.done).arg m.arg).arg m.later

def FixedLaw (t : Law) := ∀ d, t.lhs 0 = t.lhs d ∧ t.rhs 0 = t.rhs d ∧ t.ty 0 = t.ty d

theorem originalEq {v : Cases n} (r : Rule) (u : ∀ {Y : Type} (F : Base Y), Checks F (fun _ => v))
    (a : r.law = state v) (c : FixedLaw r.law) : Equation E r v := by
  apply constLaw r u
  rw [← a]
  exact c

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem leftSide (a : Term) (k : Term → Law) :
    (Write.bind a k).lhs = lam fun x => (k x).lhs := rfl

theorem rightSide (a : Term) (k : Term → Law) :
    (Write.bind a k).rhs = lam fun x => (k x).rhs := rfl

theorem typeSide (a : Term) (k : Term → Law) :
    (Write.bind a k).ty = pi a fun x => (k x).ty := rfl

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}
def argLawPlan (l : Nat) (p : Params) (P i s d : Term) :=
  each (U p.r.i) fun A => each (A ⟶ p.sig) fun S =>
    let t := p.arg A S
    let u := p.fold l P i s d
    claim (P ⬝ t) (u ⬝ t) (s ⬝ A ⬝ S ⬝ lam fun a => u ⬝ (S ⬝ a))

def continued (u S : Obj X) : Obj X :=
  fun x => lam fun v => u x ⬝ (S x ⬝ v)

theorem mapped (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    TermAt E (continued (runFold r l I O P z y d) S) (through a P S) := by
  let w := p.pull h.drop
  let v := use (h.wk h.drop) w.sig (t.pull h.drop) h.var
  let b := m.pull h.drop
  exact lambda h (w.readSig b.pred v) (atSection w.sig b.pred (w.fold b) v)

theorem argAt (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    Form E (fun x => argStep (spec r I O x) (P x) (a x) (S x)) (max (max r.i l) l) :=
  funSpace (p.allSig m h t) (p.readSig m (p.arg h t))

theorem argAtType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) :
    Form E (fun x => pi (a x ⟶ sigTy r I O x) fun S =>
      argStep (spec r I O x) (P x) (a x) S) (max (max r.i r.sig) (max (max r.i l) l)) := by
  let s := funSpace h p.sig
  exact makePi s (argAt (p.pull s.drop) (m.pull s.drop) (h.wk s.drop) s.var)

theorem argResult (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    TermAt E (act (act (act y a) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).arg (a x) (S x))) := by
  let b := univ E r.i
  let v := applyTerm b (argAtType (p.pull b.drop) (m.pred.pull b.drop) b.var) m.arg h
  let s := funSpace h p.sig
  let w := applyTerm s (argAt (p.pull s.drop) (m.pred.pull s.drop) (h.wk s.drop) s.var) v t
  exact use (p.allSig m.pred h t) (p.readSig m.pred (p.arg h t)) w (mapped p m h t)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}

def deltaCase (p : Params) (P A u S : Term) :=
  (pi (p.results A u) fun v => P ⬝ (S ⬝ v)) ⟶ P ⬝ p.recField A u S

theorem deltaType (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    Form E (fun x => deltaCase (spec r I O x) (P x) (a x) (u x) (S x))
      (max (max (max r.i r.j) l) l) :=
  funSpace (p.allSig m (p.results h g) t) (p.readSig m (p.recField h g t))

theorem afterDelta (p : Scheme E r I O) (m : TermAt E P (overSig r I O l))
    (h : Form E a r.i) :
    Form E (fun x => (spec r I O x).bindMap (a x) fun idx =>
      recStep (spec r I O x) (P x) (a x) idx)
      (capped r (max r.i (ixLevel r)) (endLevel r l)) := by
  let e := p.mapper h
  let s := e.domain.drop
  exact e.form ((p.pull s).recStepType (m.pull s) (h.wk s) e.domain.var)

theorem deltaResult (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    TermAt E (act (act (ix r (act d a) u) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).recField (a x) (u x) (S x))) := by
  let b := univ E r.i
  let z := applyTerm b (afterDelta (p.pull b.drop) (m.pred.pull b.drop) b.var) m.later h
  let e := p.mapper h
  let s := e.domain.drop
  let v := e.apply ((p.pull s).recStepType (m.pred.pull s) (h.wk s) e.domain.var) z g
  let w := funSpace (p.results h g) p.sig
  let q := w.drop
  let k := applyTerm w (deltaType (p.pull q) (m.pred.pull q) (h.wk q) (g.pull q) w.var) v t
  exact use (p.allSig m.pred (p.results h g) t) (p.readSig m.pred (p.recField h g t))
    k (mapped p m (p.results h g) t)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}

def stopLawAt (l : Nat) (p : Params) (P i s d z : Term) :=
  each (p.output z) fun o =>
    let t := p.stop z o
    claim (P ⬝ t) (p.fold l P i s d ⬝ t) (p.atIndex i z ⬝ o)

def stopLawPlan (r : Levels) (l : Nat) (p : Params) (P i s d : Term) :=
  admitted r p.I (star 0) (stopLawAt l p P i s d)

theorem checkStop (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (s : TermAt E u I) :
    Checks E (fun x => stopLawAt l (spec r I O x) (P x) (z x) (y x) (d x) (u x)) := by
  let a := p.output s
  let q := p.pull a.drop
  let h := m.pull a.drop
  let t := s.pull a.drop
  let w := q.stop t a.var
  let b := p.binder.apply ((p.pull p.ty.drop).stopStepType (m.pred.pull p.ty.drop)
    p.ty.var) m.done s
  let c := q.readSig h.pred (q.stop t a.var)
  exact more a (ends c (atSection q.sig h.pred (q.fold h) w)
    (applyTerm (a.wk a.drop) ((q.pull (a.wk a.drop).drop).readSig
      (h.pred.pull (a.wk a.drop).drop)
      ((q.pull (a.wk a.drop).drop).stop (t.pull (a.wk a.drop).drop) (a.wk a.drop).var))
      (b.pull a.drop) a.var))

set_option maxHeartbeats 1200000 in
theorem stopLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.stop r l) (underFold r l (stopLawPlan r l)) := by
  apply originalEq
  · intro X E
    apply beginFold
    intro Y F I O P z y d p m
    exact p.binder.more (D := fun q => stopLawAt l (spec r I O q.1) (P q.1) (z q.1)
      (y q.1) (d q.1) q.2)
      (checkStop (p.pull p.ty.drop) (m.pull p.ty.drop) p.ty.var)
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 100000}) [stopEq,Params.ixLaw,Rule.law,signatureLaw,over,leftSide,rightSide,typeSide,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,Params.fold,pi,arrow,lam,bound,U,Write.C,Write.app,Nat.add_assoc]

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}
set_option maxHeartbeats 1600000 in
theorem argLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.arg r l) (underFold r l (argLawPlan l)) := by
  apply originalEq
  · intro X E
    apply beginFold
    intro Y F I O P z y d p m
    let b := univ F r.i
    let a : Form b.bind Prod.snd r.i := b.var
    let t := funSpace a (p.sig.wk b.drop)
    let u := b.drop.comp t.drop
    let q := p.pull u
    let v := m.pull u
    let e := q.arg (a.wk t.drop) t.var
    exact more b (more t (ends (q.readSig v.pred e)
      (atSection q.sig v.pred (q.fold v) e) (argResult q v (a.wk t.drop) t.var)))
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 100000}) [argEq,Rule.law,signatureLaw,over,leftSide,rightSide,typeSide,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,Params.fold,pi,arrow,lam,bound,U,Write.C,Write.app,Nat.add_assoc]

theorem Algebra.argBeta (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    EqAt E (act (runFold r l I O P z y d) (fun x => (spec r I O x).arg (a x) (S x)))
      (act (act (act y a) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).arg (a x) (S x))) :=
  (((m.start p (argLaw E r l)).arg h).arg t).eq

theorem Algebra.endBeta (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    (g : TermAt E a I) (t : TermAt E b (ix r O a)) :
    EqAt E (act (runFold r l I O P z y d) (fun x => (spec r I O x).stop (a x) (b x)))
      (act (ix r z a) b) (act P (fun x => (spec r I O x).stop (a x) (b x))) := by
  rcases r with ⟨_|k,i,j⟩
  · exact ((m.start p (stopLaw E _ l)).arg t).eq
  · exact (((m.start p (stopLaw E _ l)).arg g).arg t).eq

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {l : Nat}
def deltaAt (l : Nat) (p : Params) (P i s d A u : Term) :=
  each (p.results A u ⟶ p.sig) fun S =>
    let t := p.recField A u S
    let f := p.fold l P i s d
    claim (P ⬝ t) (f ⬝ t) (p.atIndex (d ⬝ A) u ⬝ S ⬝ lam fun v => f ⬝ (S ⬝ v))

def deltaPlan (r : Levels) (l : Nat) (p : Params) (P i s d : Term) :=
  each (U r.i) fun A => admitted r (A ⟶ p.I) (lam fun _ => star 0) (deltaAt l p P i s d A)

theorem deltaEnds (p : Scheme E r I O) (m : Algebra E r I O P z y d l)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x)) :
    Checks E (fun x => deltaAt l (spec r I O x) (P x) (z x) (y x) (d x) (a x) (u x)) := by
  let k := funSpace (p.results h g) p.sig
  let q := p.pull k.drop
  let v := m.pull k.drop
  let e := q.recField (h.wk k.drop) (g.pull k.drop) k.var
  exact more k (ends (q.readSig v.pred e) (atSection q.sig v.pred (q.fold v) e)
    (deltaResult q v (h.wk k.drop) (g.pull k.drop) k.var))

set_option maxHeartbeats 1600000 in
theorem deltaLaw (E : Base X) (r : Levels) (l : Nat) :
    Equation E (.recField r l) (underFold r l (deltaPlan r l)) := by
  apply originalEq
  · intro X E
    apply beginFold
    intro Y F I O P z y d p m
    let b := univ F r.i
    let a : Form b.bind Prod.snd r.i := b.var
    let u := (p.pull b.drop).mapper a
    let w := b.drop.comp u.domain.drop
    exact more b (u.more (D := fun q => deltaAt l (spec r I O q.1.1) (P q.1.1)
      (z q.1.1) (y q.1.1) (d q.1.1) q.1.2 q.2)
      (deltaEnds (p.pull w) (m.pull w) (a.wk u.domain.drop) u.domain.var))
  · rcases r with ⟨_|k,i,j⟩ <;> rfl
  · intro d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp (config := {maxSteps := 100000}) [recEq,Params.mapLaw,Rule.law,signatureLaw,over,leftSide,rightSide,typeSide,Params.atIndex,Params.sig,Params.tag,Params.stop,Params.arg,Params.recField,Params.results,Params.output,Params.bindIx,Params.bindMap,Params.stopCase,Params.argCase,Params.recCase,Params.fold,pi,arrow,lam,bound,U,Write.C,Write.app,Nat.add_assoc]

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem Algebra.recBeta {l} (m : Algebra E r I O P z y d l) (p : Scheme E r I O)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    EqAt E (act (runFold r l I O P z y d)
      (fun x => (spec r I O x).recField (a x) (u x) (S x)))
      (act (act (ix r (act d a) u) S) (continued (runFold r l I O P z y d) S))
      (act P (fun x => (spec r I O x).recField (a x) (u x) (S x))) := by
  rcases r with ⟨_|k,i,j⟩
  · exact (((m.start p (deltaLaw E _ l)).arg h).arg t).eq
  · exact ((((m.start p (deltaLaw E _ l)).arg h).arg g).arg t).eq

theorem sigTypes (r : Levels) (l : Nat) :
    Declared (.sig r) ∧ Declared (.stop r) ∧ Declared (.arg r) ∧
    Declared (.recField r) ∧ Declared (.fold r l) :=
  ⟨(sigHead point r).declare,(endHead point r).declare,(argHead point r).declare,
    (recHead point r).declare,(foldHead point r l).declare⟩

theorem sigLaws (r : Levels) (l : Nat) :
    Computed (.stop r l) ∧ Computed (.arg r l) ∧ Computed (.recField r l) :=
  ⟨(stopLaw point r l).check,(argLaw point r l).check,(deltaLaw point r l).check⟩

end Script

end IIR.Audited

end

section
namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Flex (E : Base X) (r : Levels) (a e : Obj X) (i : Nat) : Prop
    extends Binder E r a e i where
  across : ∀ {Y : Type} {F : Base Y} {m : Y → X}, Arrow F E m →
    Binder F r (a ∘ m) (e ∘ m) i

theorem Flex.pull {m : Y → X} (h : Flex E r a g i) (p : Arrow F E m) :
    Flex F r (a ∘ m) (g ∘ m) i :=
  ⟨h.across p,fun t => h.across (p.comp t)⟩

theorem Index.flex (p : Index E r I) :
    Flex E r I (fun _ => star 0) (ixLevel r) :=
  ⟨p.binder,fun u => (p.pull u).binder⟩

theorem Index.flexMap (p : Index E r I) (h : Form E a i) :
    Flex E r (fun x => a x ⟶ I x) (fun _ => lam fun _ => star 0) (max i (ixLevel r)) :=
  ⟨p.mapper h,fun u => (p.pull u).mapper (h.wk u)⟩

inductive Body : Type → Type 1 where
  | ret {X : Type} (T t : Obj X) : Body X
  | param {X : Type} (a : Obj X) (c : Body (X × Term)) : Body X
  | opt {X : Type} (r : Levels) (a e : Obj X) (c : Body (X × Term)) : Body X

namespace Body

def term : {X : Type} → Body X → Obj X
  | _, .ret _ t => t
  | _, .param _ b => abs b.term
  | _, .opt r _ e b => optionalLam r e b.term

def type : {X : Type} → Body X → Obj X
  | _, .ret T _ => T
  | _, .param a b => prod a b.type
  | _, .opt r a e b => optional r a e b.type

def Ready : {X : Type} → Body X → Base X → Prop
  | _, .ret T t, E => ∃ i, Form E T i ∧ TermAt E t T
  | _, .param a b, E => ∃ i, ∃ h : Form E a i, b.Ready h.bind
  | _, .opt r a e b, E => ∃ i, ∃ h : Flex E r a e i, b.Ready h.domain.bind

theorem give (h : Form E a i) (t : TermAt E f a) : (ret a f).Ready E := ⟨_,h,t⟩
theorem atParam {b : Body (X × Term)} (h : Form E a i) (t : b.Ready h.bind) :
    (param a b).Ready E := ⟨_,h,t⟩
theorem atOpt {b : Body (X × Term)} (h : Flex E r a g i) (t : b.Ready h.domain.bind) :
    (opt r a g b).Ready E := ⟨_,h,t⟩

theorem Ready.out {p : Body X} (s : p.Ready E) :
    ∃ i, Form E p.type i ∧ TermAt E p.term p.type := by
  induction p with
  | ret => exact s
  | param a p ih =>
    obtain ⟨_,h,b⟩ := s
    obtain ⟨_,d,w⟩ := ih b
    exact ⟨_,makePi h d,lambda h d w⟩
  | opt r a e p ih =>
    obtain ⟨_,h,b⟩ := s
    obtain ⟨_,d,w⟩ := ih b
    exact ⟨_,h.form d,h.intro d w⟩

theorem Ready.has {p : Body X} (s : p.Ready E) : TermAt E p.term p.type := by
  obtain ⟨_,_,q⟩ := s.out
  exact q
end Body

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

namespace Body

def reindex : {X Y : Type} → Body Y → (X → Y) → Body X
  | _,_, .ret T t, m => .ret (T ∘ m) (t ∘ m)
  | _,_, .param a b, m => .param (a ∘ m) (b.reindex fun p => (m p.1,p.2))
  | _,_, .opt r a e b, m => .opt r (a ∘ m) (e ∘ m) (b.reindex fun p => (m p.1,p.2))

theorem term_reindex (p : Body Y) (m : X → Y) : (p.reindex m).term = p.term ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,term,ih]; rfl
  | opt r a e b ih => rw [reindex,term,ih]; rfl

theorem type_reindex (p : Body Y) (m : X → Y) : (p.reindex m).type = p.type ∘ m := by
  induction p generalizing X with
  | ret => rfl
  | param a b ih => rw [reindex,type,ih]; rfl
  | opt r a e b ih => rw [reindex,type,ih]; rfl

theorem Ready.pull {s : X → Y} {p : Body Y} (h : p.Ready F) (a : Arrow E F s) :
    (p.reindex s).Ready E := by
  induction p generalizing X with
  | ret =>
    obtain ⟨i,q,b⟩ := h
    exact give (q.wk a) (b.pull a)
  | param b c ih =>
    obtain ⟨i,q,b⟩ := h
    exact atParam (q.wk a) (ih b (a.pair q))
  | opt r b e c ih =>
    obtain ⟨i,q,b⟩ := h
    exact atOpt (q.pull a) (ih b (a.pair q.domain))

def place (b : Body (X × Term)) (t : Obj X) := b.reindex fun x => (x,t x)
end Body

structure Reduces (E : Base X) (f : Obj X) (b : Body X) : Prop where
  ready : b.Ready E
  equal : EqAt E f b.term b.type

theorem Body.Ready.identity {q : Body X} (h : q.Ready E) :
    Reduces E q.term q := ⟨h,h.has.same⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {D : Family X} {e : Obj X}
theorem Binder.congr (h : Binder E r a e i) (b : Form h.domain.bind D j)
    (s : EqAt E f g (optional r a e D)) (t : TermAt E v a) :
    EqAt E (ix r f v) (ix r g v) (fill D v) := by
  rcases r with ⟨_|k,l,m⟩
  · obtain ⟨u,c⟩ := h.trivial rfl
    exact EqAt.conv s (sameFill h.domain b u t (c t))
  · exact applyEq h.domain b s t t.same

variable {B : Body (X × Term)}

theorem Reduces.arg (h : Reduces E f (.param a B)) (t : TermAt E v a) :
    Reduces E (act f v) (B.place v) := by
  obtain ⟨_,u,d⟩ := h.ready
  obtain ⟨_,w,s⟩ := d.out
  refine ⟨d.pull (t.insert u),?_⟩
  rw [Body.place,Body.term_reindex,Body.type_reindex]
  exact (applyEq u w h.equal t t.same).thenEq (beta u w s t)

theorem Reduces.index (h : Reduces E f (.opt r a e B)) (t : TermAt E v a) :
    Reduces E (ix r f v) (B.place v) := by
  obtain ⟨_,u,d⟩ := h.ready
  obtain ⟨_,w,s⟩ := d.out
  refine ⟨d.pull (t.insert u.domain),?_⟩
  rw [Body.place,Body.term_reindex,Body.type_reindex]
  exact (u.congr w h.equal t).thenEq (u.beta w s t)

theorem Body.Ready.beginAt {c : Body X} (h : c.Ready E) (v : EqAt E f c.term c.type) :
    Reduces E f c := ⟨h,v⟩

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Branches (X : Type) where
  base : X → Term → Term → Term
  arg : X → Term → Term → Term → Term
  step : X → Term → Term → Term → Term → Term

namespace Branches
variable (c : Branches X)

def over (m : Y → X) : Branches Y := ⟨c.base ∘ m,c.arg ∘ m,c.step ∘ m⟩

def terminal (r : Levels) (I O P : Obj X) : Body X :=
  .opt r I (fun _ => star 0)
    (.param (fun q => ix r O (fun _ => q.2) q.1)
      (.ret (fun q => P q.1.1 ⬝ (spec r I O q.1.1).stop q.1.2 q.2)
        (fun q => c.base q.1.1 q.1.2 q.2)))

def ordinaryField (r : Levels) (I O P : Obj X) : Body X :=
  .param (fun _ => U r.i)
    (.param (fun q => q.2 ⟶ sigTy r I O q.1)
      (.param (fun q => pi q.1.2 fun a => P q.1.1 ⬝ (q.2 ⬝ a))
        (.ret (fun q => P q.1.1.1 ⬝ (spec r I O q.1.1.1).arg q.1.1.2 q.1.2)
          (fun q => c.arg q.1.1.1 q.1.1.2 q.1.2 q.2))))

def recursiveField (r : Levels) (I O P : Obj X) : Body X :=
  .param (fun _ => U r.i)
    (.opt r (fun q => q.2 ⟶ I q.1) (fun _ => lam fun _ => star 0)
      (.param (fun q => (spec r I O q.1.1).results q.1.2 q.2 ⟶ sigTy r I O q.1.1)
        (.param (fun q => pi ((spec r I O q.1.1.1).results q.1.1.2 q.1.2) fun x =>
          P q.1.1.1 ⬝ (q.2 ⬝ x))
          (.ret (fun q => P q.1.1.1.1 ⬝ (spec r I O q.1.1.1.1).recField
            q.1.1.1.2 q.1.1.2 q.1.2)
            (fun q => c.step q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)))))

def run (l : Nat) (r : Levels) (I O P : Obj X) : Obj X :=
  runFold r l I O P (c.terminal r I O P).term (c.ordinaryField r I O P).term
    (c.recursiveField r I O P).term

end Branches

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

structure Action (E : Base X) (r : Levels) (I O P : Obj X) (c : Branches X) (l : Nat) : Prop where
  motive : TermAt E P (overSig r I O l)
  base : ∀ {Y : Type} {F : Base Y} {m : Y → X} {z o}, Arrow F E m →
    TermAt F z (I ∘ m) → TermAt F o (ix r (O ∘ m) z) →
    TermAt F (fun t => c.base (m t) (z t) (o t))
      (fun t => P (m t) ⬝ (spec r I O (m t)).stop (z t) (o t))
  arg : ∀ {Y : Type} {F : Base Y} {m : Y → X} {a S h}, Arrow F E m →
    Form F a r.i → TermAt F S (fun t => a t ⟶ sigTy r I O (m t)) →
    TermAt F h (through a (P ∘ m) S) →
    TermAt F (fun t => c.arg (m t) (a t) (S t) (h t))
      (fun t => P (m t) ⬝ (spec r I O (m t)).arg (a t) (S t))
  step : ∀ {Y : Type} {F : Base Y} {m : Y → X} {a u S h}, Arrow F E m →
    Form F a r.i → TermAt F u (fun t => a t ⟶ I (m t)) →
    TermAt F S (fun t => (spec r I O (m t)).results (a t) (u t) ⟶ sigTy r I O (m t)) →
    TermAt F h (through (branchOut r (I ∘ m) (O ∘ m) a u) (P ∘ m) S) →
    TermAt F (fun t => c.step (m t) (a t) (u t) (S t) (h t))
      (fun t => P (m t) ⬝ (spec r I O (m t)).recField (a t) (u t) (S t))

namespace Action
variable {c : Branches X} {l : Nat}

theorem pull {m : Y → X} (w : Action E r I O P c l) (p : Arrow F E m) :
    Action F r (I ∘ m) (O ∘ m) (P ∘ m) (c.over m) l :=
  ⟨w.motive.pull p,fun q => w.base (p.comp q),
    fun q => w.arg (p.comp q),fun q => w.step (p.comp q)⟩

theorem done (w : Action E r I O P c l) (p : Scheme E r I O) :
    (c.terminal r I O P).Ready E := by
  let u := p.ty
  let v := (p.pull u.drop).output u.var
  let k := u.drop.comp v.drop
  let b := u.var.pull v.drop
  let q := p.pull k
  exact Body.atOpt p.flex (Body.atParam v
    (Body.give (q.readSig (w.motive.pull k) (q.stop b v.var)) (w.base k b v.var)))
end Action

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

namespace Action
variable {c : Branches X} {l : Nat}

theorem normal (w : Action E r I O P c l) (p : Scheme E r I O) :
    (c.ordinaryField r I O P).Ready E := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let s := funSpace a (p.sig.wk h.drop)
  let m := h.drop.comp s.drop
  let b := (p.pull m).allSig (w.motive.pull m) (a.wk s.drop) s.var
  let n := m.comp b.drop
  let v := a.wk (s.drop.comp b.drop)
  let t := s.var.pull b.drop
  let q := p.pull n
  exact Body.atParam h (Body.atParam s (Body.atParam b
    (Body.give (q.readSig (w.motive.pull n) (q.arg v t)) (w.arg n v t b.var))))

theorem branching (w : Action E r I O P c l) (p : Scheme E r I O) :
    (c.recursiveField r I O P).Ready E := by
  let h := univ E r.i
  let a : Form h.bind Prod.snd r.i := h.var
  let b := (p.pull h.drop).flexMap a
  let j := b.domain
  let n := h.drop.comp j.drop
  let q := p.pull n
  let u := q.results (a.wk j.drop) j.var
  let s := funSpace u q.sig
  let m := n.comp s.drop
  let t := (p.pull m).allSig (w.motive.pull m) (u.wk s.drop) s.var
  let k := m.comp t.drop
  let l₀ := s.drop.comp t.drop
  let v := a.wk (j.drop.comp l₀)
  let f := j.var.pull l₀
  let g := s.var.pull t.drop
  let z := p.pull k
  exact Body.atParam h (Body.atOpt b (Body.atParam s (Body.atParam t
    (Body.give (z.readSig (w.motive.pull k) (z.recField v f g))
      (w.step k v f g t.var)))))

theorem algebra (w : Action E r I O P c l) (p : Scheme E r I O) :
    Algebra E r I O P (c.terminal r I O P).term (c.ordinaryField r I O P).term
      (c.recursiveField r I O P).term l :=
  ⟨w.motive,(w.done p).has,(w.normal p).has,(w.branching p).has⟩

theorem typed (w : Action E r I O P c l) (p : Scheme E r I O) :
    TermAt E (c.run l r I O P) (sectionFn (sigTy r I O) P) :=
  p.fold (w.algebra p)

theorem run (w : Action E r I O P c l) (p : Scheme E r I O)
    (s : TermAt E S (sigTy r I O)) :
    TermAt E (act (c.run l r I O P) S) (act P S) :=
  atSection p.sig w.motive (w.typed p) s

end Action

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

namespace Action
variable {c : Branches X} {l : Nat}

theorem atStop (w : Action E r I O P c l) (p : Scheme E r I O)
    (s : TermAt E z I) (t : TermAt E v (ix r O z)) :
    EqAt E (act (c.run l r I O P) (fun x => (spec r I O x).stop (z x) (v x)))
      (fun x => c.base x (z x) (v x)) (act P (fun x => (spec r I O x).stop (z x) (v x))) := by
  have u := ((w.done p).identity.index s).arg t
  exact ((w.algebra p).endBeta p s t).thenEq u.equal

theorem atArg (w : Action E r I O P c l) (p : Scheme E r I O)
    (h : Form E a r.i) (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) :
    EqAt E (act (c.run l r I O P) (fun x => (spec r I O x).arg (a x) (S x)))
      (fun x => c.arg x (a x) (S x) (continued (c.run l r I O P) S x))
      (act P (fun x => (spec r I O x).arg (a x) (S x))) := by
  have r₀ := mapped p (w.algebra p) h t
  have v := (((w.normal p).identity.arg h).arg t).arg r₀
  exact ((w.algebra p).argBeta p h t).thenEq v.equal

theorem atRec (w : Action E r I O P c l) (p : Scheme E r I O)
    (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) :
    EqAt E (act (c.run l r I O P) (fun x => (spec r I O x).recField (a x) (u x) (S x)))
      (fun x => c.step x (a x) (u x) (S x) (continued (c.run l r I O P) S x))
      (act P (fun x => (spec r I O x).recField (a x) (u x) (S x))) := by
  have k := mapped p (w.algebra p) (p.results h g) t
  have v := ((((w.branching p).identity.arg h).index g).arg t).arg k
  exact ((w.algebra p).recBeta p h g t).thenEq v.equal

end Action

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem Form.level (h : Form E a i) (e : i = j) : Form E a j := e ▸ h

theorem lamEq {D s t : Family X} (h : Form E a i) (d : Form h.bind D j)
    (p : EqAt h.bind s t D) :
    EqAt E (abs s) (abs t) (prod a D) :=
  fun ⦃_ _⦄ q => .lam (h.has q) (d.has (h.fresh q)) (p (h.fresh q))

theorem arrowEq (h : Form E a i) (w : Form E b j)
    (s : EqAt E f g (fun x => a x ⟶ b x)) (t : TermAt E u a) (e : EqAt E u v a) :
    EqAt E (act f u) (act g v) b :=
  applyEq h (w.wk h.drop) s t e

theorem piEq {D D' : Family X} (h : Form E a i) (z : Same E a b i)
    (w : Same h.bind D D' j) : Same E (prod a D) (prod b D') (max i j) :=
  fun ⦃_ _⦄ q => .pi (z q) (w (h.fresh q))

theorem funEq (h : Form E a i) (z : Same E a b i) (w : Same E f g j) :
    Same E (fun x => a x ⟶ f x) (fun x => b x ⟶ g x) (max i j) :=
  piEq h z (w.pull h.drop)

theorem sumRight (h : Form E a i) (p : TermAt E f (fun x => a x ⟶ U j))
    (e : EqAt E f g (fun x => a x ⟶ U j)) :
    Same E (fun x => (sum i j a f x).ty) (fun x => (sum i j a g x).ty) (max i j) :=
  arrowEq (funSpace h (univ E j)) (univ E (max i j)) ((sumHead E i j).app h).typing.same p e

theorem constBeta (h : Form E a i) (t : TermAt E v a) (b : Form E f j) :
    Same E (fun x => lam (fun _ => f x) ⬝ v x) f j :=
  beta h (univ _ j) (b.wk h.drop) t

theorem letType {D : Family X} (h : Form E a i) (d : Form h.bind D j)
    (t : TermAt E v a) :
    Same E (act (abs D) v) (fill D v) j :=
  beta h (univ _ j) d t

theorem chooseType {D : Family X} (h : Form E a i) (d : Form h.bind D j) :
    TermAt E (abs D) (fun x => a x ⟶ U j) :=
  lambda h (univ _ j) d

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

theorem fieldLevel (r : Levels) : max r.i r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [Levels.data] <;> omega

theorem positionLevel (r : Levels) : max (ixLevel r) r.data = r.data := by
  rcases r with ⟨_|k,i,j⟩ <;> simp [Levels.data,ixLevel] <;> omega

theorem familyLevel (r : Levels) : max (ixLevel r) (r.data+1) = r.data+1 :=
  Nat.max_eq_right (Nat.le.step ((positionLevel r) ▸ Nat.le_max_left ..))

def atRoot (r : Levels) (I O T : Obj X) : Obj X :=
  fun x => (spec r I O x).bindIx fun z => (spec r I O x).atIndex (T x) z ⟶
    (spec r I O x).output z

structure Decoder (E : Base X) (r : Levels) (I O T v : Obj X) : Prop extends Scheme E r I O where
  carrier : TermAt E T (familyAt r I r.data)
  readout : TermAt E v (atRoot r I O T)

theorem Decoder.pull {m : Y → X} (h : Decoder E r I O T v) (p : Arrow F E m) :
    Decoder F r (I ∘ m) (O ∘ m) (T ∘ m) (v ∘ m) :=
  ⟨h.toScheme.pull p,h.carrier.pull p,h.readout.pull p⟩

theorem Decoder.fiber (d : Decoder E r I O T v) (s : TermAt E z I) :
    Form E (ix r T z) r.data := d.read d.carrier s

theorem Scheme.answer (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data))
    (s : TermAt E z I) : Form E (fun x => ix r T z x ⟶ ix r O z x) (max r.data r.j) :=
  funSpace (p.read c s) (p.output s)

theorem cutoff (r : Levels) (j : Nat) :
    capped r (ixLevel r) (max r.data j) = max r.data j := by
  rcases r with ⟨_|k,i,t⟩ <;> simp [capped,Levels.data,ixLevel] <;> omega

theorem Scheme.atRootType (p : Scheme E r I O) (c : TermAt E T (familyAt r I r.data)) :
    Form E (atRoot r I O T) (max r.data r.j) :=
  (p.binder.form ((p.pull p.ty.drop).answer (c.pull p.ty.drop) p.ty.var)).level (cutoff ..)

theorem Decoder.inspect (d : Decoder E r I O T v) (s : TermAt E z I) :
    TermAt E (ix r v z) (fun x => ix r T z x ⟶ ix r O z x) :=
  d.binder.apply ((d.pull d.ty.drop).answer (d.carrier.pull d.ty.drop) d.ty.var) d.readout s

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def branches (r : Levels) (T a u : Obj X) : Obj X :=
  fun x => pi (a x) fun t => ix r T (fun _ => u x ⬝ t) x
def decoded (r : Levels) (v u f : Obj X) : Obj X :=
  fun x => lam fun t => ix r v (fun _ => u x ⬝ t) x ⬝ (f x ⬝ t)

variable (c : Decoder E r I O T v) (h : Form E a r.i) (m : TermAt E u (fun x => a x ⟶ I x))
include c h m

theorem Decoder.fields : Form E (branches r T a u) r.data := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  exact (makePi h (d.fiber i)).level (fieldLevel _)

theorem Decoder.child (p : TermAt E f (branches r T a u)) (t : TermAt E g a) :
    TermAt E (act f g) (ix r T (act u g)) := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  exact applyTerm h (d.fiber i) p t

theorem Decoder.values (p : TermAt E f (branches r T a u)) :
    TermAt E (decoded r v u f) (branchOut r I O a u) := by
  let d := c.pull h.drop
  let i := use (h.wk h.drop) d.ty (m.pull h.drop) h.var
  let z := d.child (h.wk h.drop) (m.pull h.drop) (p.pull h.drop) h.var
  exact lambda h (d.output i) (use (d.fiber i) (d.output i) (d.inspect i) z)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def simple (a : Obj X) : Obj X := fun x => lam fun _ => a x

theorem constant (h : Form E a i) (d : Form E b j) : TermAt E (simple b) (fun x => a x ⟶ U j) :=
  chooseType h (d.wk h.drop)

theorem timesForm (h : Form E a i) (d : Form E b j) :
    Form E (fun x => (times i j (a x) (b x)).ty) (max i j) :=
  sumForm h (constant h d)

theorem pairOf (h : Form E a i) (d : Form E b j) (p : TermAt E f a) (q : TermAt E g b) :
    TermAt E (fun x => (times i j (a x) (b x)).pair (f x) (g x))
      (fun x => (times i j (a x) (b x)).ty) :=
  pack h (constant h d) p (q.conv (constBeta h p d).rev)

theorem project (h : Form E a i) (d : Form E b j)
    (p : TermAt E f (fun x => (times i j (a x) (b x)).ty)) :
    TermAt E (fun x => (times i j (a x) (b x)).fst (f x)) a :=
  proj₁ h (constant h d) p

def moveFam (P : Obj X) : Obj X := fun x => lam fun y => lam fun _ => P x ⬝ y

theorem moveMotive (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (fun x => a x ⟶ U j)) : TermAt E (moveFam P) (atPath i j a f) := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  let w := mapType (h.wk h.drop) (p.pull h.drop) h.var
  exact lambda h (funSpace d (univ _ j)) (constant d w)

theorem moveBeta (h : Form E a i) (s : TermAt E f a)
    (p : TermAt E P (fun x => a x ⟶ U j))
    (t : TermAt E g a) (e : TermAt E b (fun x => ident i (a x) (f x) (g x))) :
    Same E (act (act (moveFam P) g) b) (act P g) j := by
  let d := idForm (h.wk h.drop) (s.pull h.drop) h.var
  let w := mapType (h.wk h.drop) (p.pull h.drop) h.var
  have k := beta h (funSpace d (univ _ j)) (constant d w) t
  exact (arrowEq (idForm h s t) (univ E j) k e e.same).thenEq
    (constBeta (idForm h s t) e (mapType h p t))

theorem move (h : Form E a i) (p : TermAt E P (fun x => a x ⟶ U j))
    (s : TermAt E f a) (t : TermAt E g a)
    (e : TermAt E b (fun x => ident i (a x) (f x) (g x)))
    (k : TermAt E v (act P f)) :
    TermAt E (fun x => transport i j (a x) (P x) (f x) (g x) (b x) (v x)) (act P g) :=
  (path h s (moveMotive h s p) (k.conv (moveBeta h s p s (reflexive h s)).rev)
    t e).conv (moveBeta h s p t e)

end Script

end IIR.Audited

end

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def leaf (r : Levels) (I O y z : Obj X) : Obj X :=
  fun x => (spec r I O x).lastTy (y x) (z x)

theorem Scheme.leafType (p : Scheme E r I O) (s : TermAt E y I) (t : TermAt E z I) :
    Form E (leaf r I O y z) r.data := by
  rcases r with ⟨_|k,i,j⟩
  · exact one E i
  · exact (timesForm (idForm p.ty s t) (one _ i)).level (Nat.max_comm k i)

theorem Scheme.transport (p : Scheme E r I O) (s : TermAt E y I)
    (o : TermAt E f (ix r O y)) (t : TermAt E z I) (e : TermAt E g (leaf r I O y z)) :
    TermAt E (fun x => (spec r I O x).lastValue (y x) (f x) (z x) (g x)) (ix r O z) := by
  rcases r with ⟨_|k,i,j⟩
  · exact o
  · exact move p.ty p.outputs s t (project (idForm p.ty s t) (one E i) e) o

def indices (r : Levels) (D : Family X) : Obj X := optionalLam r (fun _ => star 0) D

theorem Index.abstract {D : Family X} (p : Index E r I) (h : Form p.ty.bind D i) :
    TermAt E (indices r D) (familyAt r I i) :=
  p.binder.intro (univ _ i) h

theorem Index.compute {D : Family X} (p : Index E r I) (h : Form p.ty.bind D i)
    (s : TermAt E z I) :
    Same E (ix r (indices r D) z) (fill D z) i :=
  p.binder.beta (univ _ i) h s

theorem Index.applyEq {l} (p : Index E r I) (e : EqAt E f g (familyAt r I l))
    (s : TermAt E z I) : Same E (ix r f z) (ix r g z) l :=
  p.binder.congr (univ _ l) e s

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def toFamily (r : Levels) (I : Obj X) : Obj X := familyAt r I r.data
def batch (r : Levels) (I : Obj X) := simple (toFamily r I)

theorem Index.range (h : Index E r I) : Form E (toFamily r I) (r.data+1) :=
  (h.family r.data).level (familyLevel r)

theorem Scheme.batch (p : Scheme E r I O) :
    TermAt E (Script.batch r I) (overSig r I O (r.data+1)) :=
  constant p.sig p.range

theorem Scheme.reduceResult (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    Same E (act (Script.batch r I) S) (toFamily r I) (r.data+1) :=
  constBeta p.sig s p.range

theorem Scheme.plainFamily (p : Scheme E r I O) (h : Form E a i)
    (s : TermAt E S (fun x => a x ⟶ sigTy r I O x))
    (m : TermAt E g (through a (Script.batch r I) S)) :
    TermAt E g (fun x => a x ⟶ toFamily r I x) := by
  let q := p.pull h.drop
  let u := use (h.wk h.drop) q.sig (s.pull h.drop) h.var
  exact m.conv (piEq h h.same (q.reduceResult u))

def choosePair (r : Levels) (i : Nat) (a : Obj X) (D : Family X) (z : Obj X) :=
  fun x => SumTy.mk i r.data (a x)
    (lam fun v => ix r D (z ∘ Prod.fst) (x,v))

variable {D : Family X}

theorem Index.residual (p : Index E r I) (h : Form E a i)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I) :
    TermAt E (fun x => (choosePair r i a D z x).B) (fun x => a x ⟶ U r.data) :=
  chooseType h ((p.pull h.drop).read d (s.pull h.drop))

theorem Index.payload (p : Index E r I) (h : Form E a i)
    (k : max i r.data = r.data) (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst)))
    (s : TermAt E z I) : Form E (fun x => (choosePair r i a D z x).ty) r.data :=
  (sumForm h (p.residual h d s)).level k

def selected (r : Levels) (i : Nat) (a : Obj X) (D : Family X) : Obj X :=
  indices r fun q => (choosePair r i (a ∘ Prod.fst)
    (fun v => D (v.1.1,v.2)) Prod.snd q).ty

theorem Index.selected (p : Index E r I) (h : Form E a i)
    (k : max i r.data = r.data) (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst))) :
    TermAt E (Script.selected r i a D) (toFamily r I) :=
  p.abstract ((p.pull p.ty.drop).payload (h.wk p.ty.drop) k
    (d.pull (p.ty.drop.pair h)) p.ty.var)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def extension (r : Levels) (I O T v : Obj X) : Branches X where
  base x y _ :=
    let p := spec r I O x
    p.lamIx fun z => p.lastTy y z
  arg x A _ h :=
    let p := spec r I O x
    p.lamIx fun z => SumTy.ty ⟨r.i,r.data,A,lam fun a => p.atIndex (h ⬝ a) z⟩
  step x A u _ h :=
    let p := spec r I O x
    p.lamIx fun z => SumTy.ty ⟨r.data,r.data,p.field (T x) A u,
      lam fun f => p.atIndex (h ⬝ p.values (v x) u f) z⟩

def forms (r : Levels) (I O T v S : Obj X) : Obj X :=
  fun x => (spec r I O x).E (T x) (v x) (S x)

theorem Decoder.extension (p : Decoder E r I O T v) :
    Action E r I O (Script.batch r I) (Script.extension r I O T v) (r.data+1) := by
  refine ⟨p.batch,?_,?_,?_⟩
  · intro Y F m j o w s t
    let q := p.pull w
    let l := q.ty.drop
    let b := q.abstract ((q.pull l).leafType (s.pull l) q.ty.var)
    exact b.conv (q.reduceResult (q.stop s t)).rev
  · intro Y F m a S h w b s u
    let q := p.pull w
    let d := q.plainFamily b s u
    let t := use (b.wk b.drop) ((q.pull b.drop).range) (d.pull b.drop) b.var
    exact (q.selected b (fieldLevel r) t).conv (q.reduceResult (q.arg b s)).rev
  · intro Y F m a u S h w b z s t
    let q := p.pull w
    let d := q.plainFamily (q.results b z) s t
    let e := q.fields b z
    let k := q.pull e.drop
    let v := k.values (b.wk e.drop) (z.pull e.drop) e.var
    let m := use ((q.results b z).wk e.drop) k.range (d.pull e.drop) v
    exact (q.selected e (Nat.max_self _) m).conv (q.reduceResult (q.recField b z s)).rev

theorem Decoder.forms (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O)) :
    TermAt E (Script.forms r I O T v S) (toFamily r I) :=
  (p.extension.run p.toScheme s).conv (p.reduceResult s)

theorem Decoder.payload (p : Decoder E r I O T v) (s : TermAt E S (sigTy r I O))
    (w : TermAt E z I) :
    Form E (fun x => (spec r I O x).shapeType (T x) (v x) (S x) (z x)) r.data :=
  p.read (p.forms s) w

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

variable {D W : Family X}

theorem Same.level (v : Same E a b i) (e : i = j) : Same E a b j := e ▸ v

theorem Index.openPair (p : Index E r I) (h : Form E a i) (k : max i r.data = r.data)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I) :
    Same E (ix r (Script.selected r i a D) z)
      (fun x => (choosePair r i a D z x).ty) r.data :=
  p.compute ((p.pull p.ty.drop).payload (h.wk p.ty.drop) k
    (d.pull (p.ty.drop.pair h)) p.ty.var) s

theorem Index.samePair (p : Index E r I) (h : Form E a i) (k : max i r.data = r.data)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst)))
    (e : EqAt h.bind D W (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I) :
    Same E (fun x => (choosePair r i a D z x).ty)
      (fun x => (choosePair r i a W z x).ty) r.data := by
  have u := (p.pull h.drop).applyEq e (s.pull h.drop)
  exact Same.level (sumRight h (p.residual h d s) (lamEq h (univ _ r.data) u)) k

theorem Index.selectBeta (p : Index E r I) (h : Form E a i) (k : max i r.data = r.data)
    (d : TermAt h.bind D (toFamily r (I ∘ Prod.fst)))
    (e : EqAt h.bind D W (toFamily r (I ∘ Prod.fst))) (s : TermAt E z I)
    (t : EqAt E f (Script.selected r i a D) (toFamily r I)) :
    Same E (ix r f z) (fun x => (choosePair r i a W z x).ty) r.data :=
  ((p.applyEq t s).thenEq (p.openPair h k d s)).thenEq (p.samePair h k d e s)

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def shapeAt (r : Levels) (I O T v S z : Obj X) : Obj X :=
  fun x => (spec r I O x).shapeType (T x) (v x) (S x) (z x)

def extendBy (r : Levels) (I O T v S : Obj X) :=
  continued ((extension r I O T v).run (r.data+1) r I O (batch r I)) S

variable (p : Decoder E r I O T v)
include p

theorem Decoder.branchEq (h : Form E a i)
    (s : TermAt E S (fun x => a x ⟶ sigTy r I O x)) (t : TermAt E g a) :
    EqAt E (act (extendBy r I O T v S) g) (Script.forms r I O T v (act S g))
      (toFamily r I) := by
  let q := p.pull h.drop
  let w := use (h.wk h.drop) q.sig (s.pull h.drop) h.var
  exact beta h (p.range.wk h.drop) (q.forms w) t

theorem Decoder.endEq (j : TermAt E y I) (o : TermAt E f (ix r O y))
    (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).stop (y x) (f x)) z)
      (leaf r I O y z) r.data := by
  have c := (p.extension.atStop p.toScheme j o).conv (p.reduceResult (p.stop j o))
  have b := (p.pull p.ty.drop).leafType (j.pull p.ty.drop) p.ty.var
  exact (p.applyEq c s).thenEq (p.compute b s)

theorem Decoder.argEq (h : Form E a r.i)
    (t : TermAt E S (fun x => a x ⟶ sigTy r I O x)) (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).arg (a x) (S x)) z)
      (fun x => ((spec r I O x).normalPair (T x) (v x) (a x) (S x) (z x)).ty) r.data := by
  let e := (p.extension.atArg p.toScheme h t).conv (p.reduceResult (p.arg h t))
  let q := p.pull h.drop
  let b := q.branchEq (h.wk h.drop) (t.pull h.drop) h.var
  let c := q.forms (use (h.wk h.drop) q.sig (t.pull h.drop) h.var)
  let d := EqAt.right q.range c b.rev
  exact p.selectBeta h (fieldLevel r) d b s e

theorem Decoder.recEq (h : Form E a r.i) (g : TermAt E u (fun x => a x ⟶ I x))
    (t : TermAt E S (fun x => branchOut r I O a u x ⟶ sigTy r I O x)) (s : TermAt E z I) :
    Same E (shapeAt r I O T v (fun x => (spec r I O x).recField (a x) (u x) (S x)) z)
      (fun x => ((spec r I O x).recPair (T x) (v x) (a x) (u x) (S x) (z x)).ty) r.data := by
  let k := p.results h g
  let a₀ := p.fields h g
  let e := (p.extension.atRec p.toScheme h g t).conv (p.reduceResult (p.recField h g t))
  let q := p.pull a₀.drop
  let v₀ := q.values (h.wk a₀.drop) (g.pull a₀.drop) a₀.var
  let b := q.branchEq (k.wk a₀.drop) (t.pull a₀.drop) v₀
  let c := q.forms (use (k.wk a₀.drop) q.sig (t.pull a₀.drop) v₀)
  let d := EqAt.right q.range c b.rev
  exact p.selectBeta a₀ (Nat.max_self _) d b s e

end Script

end IIR.Audited

namespace IIR.Audited

namespace Script
open Write

variable {X Y Z : Type} {Γ Δ Θ : Ctx} {x y z : X} {σ τ ρ : Sub}
variable {A B C t u : Expr} {i j k : Nat}

variable {E : Base X} {F : Base Y} {G : Base Z} {a b f g T V : Obj X}
variable {r : Levels} {I O P Q S R z y d v u w : Obj X}

def atFamily (r : Levels) (I O S : Obj X) : Obj X := fun x => (spec r I O x).family (S x)
def atOutput (r : Levels) (I O S : Obj X) : Obj X := fun x => (spec r I O x).out (S x)
def familyPlan (p : Params) := slot p.sig fun _ => endAt (p.bindIx fun _ => U p.r.data)

theorem familyHead (E : Base X) (r : Levels) :
    Head E (.fam r) (fun _ => parameters r familyPlan) := by
  apply fromConst
  · apply beginHead
    intro Y F I O p
    exact next p.sig (final (p.range.wk p.sig.drop))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.bindIx,Params.atIndex,Params.sig,
        Params.tag,Write.run,parameters,familyPlan,slot,endAt,top,rest,arity,
        Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.carrier (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    TermAt E (atFamily r I O S) (toFamily r I) :=
  (p.tag (familyHead E r)).finish s

def outPlan (p : Params) := slot p.sig fun S =>
  endAt (p.bindIx fun z => p.atIndex (p.family S) z ⟶ p.output z)

theorem outHead (E : Base X) (r : Levels) :
    Head E (.out r) (fun _ => parameters r outPlan) := by
  apply fromConst
  · apply beginHead
    intro Y F I O p
    let q := p.pull p.sig.drop
    exact next p.sig (final (q.atRootType (q.carrier p.sig.var)))
  · intro x d
    rcases r with ⟨_|k,i,j⟩ <;>
      simp [Symbol.type,Symbol.schema,params,Params.bindIx,Params.atIndex,Params.sig,
        Params.tag,Params.family,Params.output,Write.run,parameters,outPlan,slot,endAt,
        top,rest,arity,Tele.write,pi,arrow,bound,U,Write.app,Write.C,Nat.add_assoc]

theorem Scheme.decoder (p : Scheme E r I O) (s : TermAt E S (sigTy r I O)) :
    Decoder E r I O (atFamily r I O S) (atOutput r I O S) :=
  ⟨p,p.carrier s,(p.tag (outHead E r)).finish s⟩

end Script

end IIR.Audited

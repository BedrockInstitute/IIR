module

public import IIR.Marked.Names

@[expose] public section

set_option autoImplicit false

/-! A distinguished constant in atomic positions. The restrictions on the
two bounded quantifier constructors are the operative side conditions. -/
namespace MahloDomains.MatrixBounds.Atoms
open SetLogic Stratification.MarkedTheory
variable {n m : Nat} {D : Type} {M : Model D} {d : D}

/-- Index i denotes a fixed set d. Both signs of Ad are allowed, even
on i itself. The de Bruijn coordinate of i moves under each binder. -/
inductive Test : {n : Nat} → Fin n → F n → Prop where
  | mem {n : Nat} {i x y : Fin n} : Test i (.mem x y)
  | nmem {n : Nat} {i x y : Fin n} : Test i (.nmem x y)
  | ad {n : Nat} {i x : Fin n} : Test i (.ad x)
  | nad {n : Nat} {i x : Fin n} : Test i (.nad x)
  | and {n : Nat} {i : Fin n} {A B : F n} :
      Test i A → Test i B → Test i (.and A B)
  | or {n : Nat} {i : Fin n} {A B : F n} :
      Test i A → Test i B → Test i (.or A B)
  | every {n : Nat} {i x : Fin n} {A : F (n+1)} :
      x ≠ i → Test i.succ A → Test i (ball x A)
  | some {n : Nat} {i x : Fin n} {A : F (n+1)} :
      x ≠ i → Test i.succ A → Test i (bex x A)

structure Place (M : Model D) (d : D) (i : Fin n) (p : Ren n m)
    (σ : Fin n → D) (ρ : Fin m → D) : Prop where
  mark : M.ad d
  trans : Transitive M d
  outside : ¬ M.mem d d
  inside : Members M d ρ
  name : σ i = d
  elsewhere : ∀ x, x ≠ i → σ x = ρ (p x)

variable {i : Fin n} {p : Ren n m} {σ : Fin n → D} {ρ : Fin m → D}

theorem Place.lower (h : Place M d i p σ ρ) {x} (v : x ≠ i) : M.mem (σ x) d :=
  (h.elsewhere x v).symm ▸ h.inside (p x)

theorem Place.exclude (h : Place M d i p σ ρ) (x : Fin n) : ¬ M.mem d (σ x) := by
  by_cases e : x = i
  · rw [e,h.name]
    exact h.outside
  · exact fun a => h.outside (h.trans (h.lower e) a)

theorem Place.shift (h : Place M d i p σ ρ) {y} (l : M.mem y d) :
    Place M d i.succ (up p) (cons y σ) (cons y ρ) := by
  refine ⟨h.mark,h.trans,h.outside,h.inside.extend l,h.name,?_⟩
  intro j e
  cases j using Fin.cases with
  | zero => rfl
  | succ x => exact h.elsewhere x (fun q => e (congrArg Fin.succ q))

def Output (i : Fin n) (p : Ren n m) (A : F n) :=
  ∃ R : F m, Bounded R ∧ ∀ {D : Type} {M : Model D} {d σ ρ},
    Place M d i p σ ρ → (Sat M σ A ↔ Sat M ρ R)

private theorem eraseMem (i x y : Fin n) (p : Ren n m) :
    Output i p (.mem x y) := by
  by_cases r : x = i
  · refine ⟨.and (.mem (p i) (p i)) (.nmem (p i) (p i)),.both .mem .nmem,?_⟩
    intro D M d σ ρ h
    simp only [Sat,r,h.name]
    exact ⟨fun z => (h.exclude y z).elim,fun z => (z.2 z.1).elim⟩
  by_cases s : y = i
  · refine ⟨.or (.mem (p i) (p i)) (.nmem (p i) (p i)),.either .mem .nmem,?_⟩
    intro D M d σ ρ h
    simp only [Sat,s,h.name]
    exact ⟨fun _ => Classical.em _,fun _ => h.lower r⟩
  exact ⟨.mem (p x) (p y),.mem,fun h => by rw [Sat,Sat,h.elsewhere x r,h.elsewhere y s]⟩

private theorem eraseAd (i x : Fin n) (p : Ren n m) :
    Output i p (.ad x) := by
  by_cases r : x = i
  · refine ⟨.or (.mem (p i) (p i)) (.nmem (p i) (p i)),.either .mem .nmem,?_⟩
    intro D M d σ ρ h
    simp only [Sat,r,h.name]
    exact ⟨fun _ => Classical.em _,fun _ => h.mark⟩
  exact ⟨.ad (p x),.ad,fun h => by rw [Sat,Sat,h.elsewhere x r]⟩

theorem negBounded {R : F m} (h : Bounded R) : Bounded (neg R) := by
  induction h with
  | mem => exact .nmem
  | nmem => exact .mem
  | ad => exact .nad
  | nad => exact .ad
  | both _ _ s t => exact .either s t
  | either _ _ s t => exact .both s t
  | every _ s => exact .some s
  | some _ s => exact .every s

theorem invert {A : F n} (v : Output i p A) : Output i p (neg A) := by
  obtain ⟨R,r,h⟩ := v
  exact ⟨neg R,negBounded r,fun s => by rw [sat_neg,sat_neg,h s]⟩

theorem erase {A : F n} (v : Test i A) (p : Ren n m) : Output i p A := by
  induction v generalizing m with
  | mem => exact eraseMem _ _ _ _
  | @nmem _ i x y => exact invert (eraseMem i x y p)
  | ad => exact eraseAd _ _ _
  | @nad _ i x => exact invert (eraseAd i x p)
  | and _ _ a b =>
    obtain ⟨R,r,h⟩ := a p
    obtain ⟨S,s,k⟩ := b p
    exact ⟨.and R S,.both r s,fun u => and_congr (h u) (k u)⟩
  | or _ _ a b =>
    obtain ⟨R,r,h⟩ := a p
    obtain ⟨S,s,k⟩ := b p
    exact ⟨.or R S,.either r s,fun u => or_congr (h u) (k u)⟩
  | @every _ _ x _ g _ a =>
    obtain ⟨R,r,h⟩ := a (up p)
    refine ⟨ball (p x) R,.every r,?_⟩
    intro D M d σ ρ u
    rw [sat_ball,sat_ball,u.elsewhere _ g]
    exact forall_congr' fun y => forall_congr' fun z =>
      h (u.shift (u.trans (u.inside (p x)) z))
  | @some _ _ x _ g _ a =>
    obtain ⟨R,r,h⟩ := a (up p)
    refine ⟨bex (p x) R,.some r,?_⟩
    intro D M d σ ρ u
    rw [sat_bex,sat_bex,u.elsewhere _ g]
    exact exists_congr fun y => and_congr_right fun z =>
      h (u.shift (u.trans (u.inside (p x)) z))

end MahloDomains.MatrixBounds.Atoms

/-! A single finite table may mix ordinary tests, packed tests and tests
which mention the name atomically. Keep the same marked d and upper chain. -/
namespace MahloDomains.MatrixBounds.Atoms
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name
variable {n : Nat} {D : Type} {M : Model D} {d : D}

def omitName : Ren (n+3) (n+2) := cons 0 (cons 1 (cons 0 (fun j => j.succ.succ)))

theorem atCall (e : Extensional M) (t : Models M Base) (a : M.ad d)
    (ρ : Fin n → InSet M d) (x y : InSet M d) :
    Place M d 2 omitName (cons y.val (cons x.val (cons d (Subtype.val ∘ ρ))))
      (cons y.val (cons x.val (Subtype.val ∘ ρ))) := by
  have i : Members M d (Subtype.val ∘ ρ) := fun j => (ρ j).property
  refine ⟨a,(transitive t a).1,Origin.no_self ((kp_rules _).mp (ambient t)) e d,
    (i.extend x.property).extend y.property,rfl,?_⟩
  intro j h
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (h rfl).elim
      | succ j => rfl

inductive Permitted : {n : Nat} → F (n+3) → Prop where
  | regular {n : Nat} {A : F (n+3)} : Permit false A → Permitted A
  | atomic {n : Nat} {A : F (n+3)} : Test 2 A → Permitted A

theorem flatten {A : F (n+3)} (v : Permitted A) :
    ∃ R : F (n+2), Bounded R ∧ ∀ {D : Type} (M : Model D),
      Extensional M → Models M Base → ∀ {d}, M.ad d → Reads M d A R := by
  cases v with
  | regular u =>
    obtain ⟨R,b,h⟩ := lowerTest u
    exact ⟨R,b,fun {_} M _ t {d} a => h M d (transitive t a).1⟩
  | atomic u =>
    obtain ⟨R,b,h⟩ := erase u omitName
    refine ⟨R,b,?_⟩
    intro D M e t d a ρ x y
    refine (h (atCall e t a ρ x y)).trans ?_
    have q := readsWeaken (transitive t a).1 b ρ x y
    simp only [weaken,sat_ren,cons_up] at q
    exact q

inductive Agenda : F 1 → Prop where
  | start : Agenda (.ad 0)
  | step {n : Nat} {A : F (n+3)} {P : F 1} :
      Permitted A → Agenda P → Agenda (.and (Name.ask A) P)

theorem Agenda.mark {P : F 1} (h : Agenda P) (r : Sat M (one d) P) : M.ad d := by
  induction h with
  | start => exact r
  | step _ _ ih => exact ih r.2

theorem Agenda.lower {P : F 1} (v : Agenda P) :
    ∃ Q, Rich.Inputs Q ∧ ∀ {D : Type} (M : Model D), Extensional M →
      Models M Base → ∀ d, Sat M (one d) Q → Sat M (one d) P := by
  induction v with
  | start => exact ⟨_,.basis,fun _ _ _ _ a => a⟩
  | step f g ih =>
    obtain ⟨Q,u,s⟩ := ih
    obtain ⟨R,c,q⟩ := flatten f
    refine ⟨_,.step R c u,?_⟩
    intro D M e t d h
    have r := s M e t d h.2
    have a := g.mark r
    exact ⟨(readAsk _).mpr (readBack t a (q M e t a)
      ((relClosed (transitive t a).1 _).mp h.1)),r⟩

theorem handles {Q : F 1} (l : Agenda Q) (k : Nat) :
    Provable (Theory false) (.ex (.and Q (chain k 0))) := by
  apply completeTheory
  intro D M e t
  obtain ⟨P,u,s⟩ := l.lower
  obtain ⟨d,r,z⟩ := Name.lower t (.plus k u)
  exact ⟨d,s M e (oldBase t) d r,z⟩

inductive Enriched : AxSet where
  | base {C} : Theory false C → Enriched C
  | modified {Q} (k : Nat) : Agenda Q → Enriched (.ex (.and Q (chain k 0)))

theorem sameSequents {Γ : SetLogic.Seq n} :
    Deriv Enriched Γ ↔ Deriv (Theory false) Γ := by
  constructor
  · intro p
    apply p.replace
    intro C h
    cases h with
    | base v => exact ax_theorem v
    | modified k l => exact handles l k
  · exact fun p => p.replace fun _ s => ax_theorem (.base s)

end MahloDomains.MatrixBounds.Atoms

/-! When one domain is already marked, each other marked domain can
run its own separation and collection tests mentioning that name in
atomic positions. No selection of a new common bound is assumed. -/
namespace MahloDomains.MatrixBounds.Atoms
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name
variable {D : Type} {M : Model D} {d w : D} {n : Nat}

theorem bounded {i : Fin n} {A : F n} (h : Test i A) : Bounded A := by
  induction h with
  | mem => exact .mem
  | nmem => exact .nmem
  | ad => exact .ad
  | nad => exact .nad
  | and _ _ r s => exact .both r s
  | or _ _ r s => exact .either r s
  | every _ _ r => exact .every r
  | some _ _ r => exact .some r

theorem absolute (t : Transitive M w) {A : F n}
    (a : Bounded A) (ρ : Fin n → InSet M w) :
    Sat M (Subtype.val ∘ ρ) A ↔ Sat (onDomain M w) ρ A := by
  have v : WithinOrSelf M w (cons w (Subtype.val ∘ ρ)) := by
    intro j
    cases j using Fin.cases with
    | zero => exact .inr rfl
    | succ j => exact .inl (ρ j).property
  have h := relative 0 (wk A) t rfl v
  rw [(show Bounded (wk A) from a.rename Fin.succ).fixed 0,sat_wk,scoped_wk] at h
  exact h.trans (sat_domain ..).symm

theorem positions (e : Extensional M) (t : Models M Base)
    (b : M.ad w) (a : M.ad d) :
    M.mem d w ∨ ∀ {x}, M.mem x w → M.mem x d := by
  have v := t .line d w
  rw [sat_imp] at v
  have h := v ⟨a,b⟩
  rw [Sat,Sat,Sat,sat_eqv] at h
  rcases h with l|m|r
  · exact .inl l
  · have h : d = w := e _ _ m
    subst w
    exact .inr fun u => u
  · exact .inr fun u => (transitive t a).1 r u

private theorem lowerPlace (e : Extensional M) (t : Models M Base) (a : M.ad d)
    (l : ∀ {x}, M.mem x w → M.mem x d) (ρ : Fin n → InSet M w)
    {m : Nat} {σ : Fin m → D} {i : Fin m} {p : Ren m n}
    (v : σ i = d) (g : ∀ j, j ≠ i → σ j = (ρ (p j)).val) :
    Place M d i p σ (Subtype.val ∘ ρ) :=
  ⟨a,(transitive t a).1,Origin.no_self ((kp_rules _).mp (ambient t)) e _,
    fun j => l (ρ j).property,v,g⟩

theorem separation (e : Extensional M) (t : Models M Base) (b : M.ad w) (a : M.ad d)
    {A : F (n+2)} (g : Test 1 A) (ρ : Fin n → InSet M w) :
    CanSeparate (onDomain M w) (fun x =>
      Sat M (cons x.val (cons d (Subtype.val ∘ ρ))) A) := by
  have h := (transitive t b).1
  rcases positions e t b a with u|l
  · have v := (true_sep ..).mp (below t b (.sep _ (bounded g))) (cons ⟨d,u⟩ ρ)
    have r := fun x => absolute h (bounded g) (cons x (cons ⟨d,u⟩ ρ))
    simp only [Horn.cons_map] at r
    have z : (fun x : InSet M w => Sat M (cons x.val (cons d (Subtype.val ∘ ρ))) A) =
        (fun x => Sat (onDomain M w) (cons x (cons ⟨d,u⟩ ρ)) A) :=
      funext fun x => propext (r x)
    rw [z]
    exact v
  · let p : Ren (n+2) (n+1) := cons 0 (cons 0 Fin.succ)
    obtain ⟨R,k,f⟩ := erase g p
    have v := (true_sep ..).mp (below t b (.sep _ k)) ρ
    have r : (fun x : InSet M w => Sat M (cons x.val (cons d (Subtype.val ∘ ρ))) A) =
        (fun x => Sat (onDomain M w) (cons x ρ) R) := by
      funext x
      apply propext
      refine Iff.trans (f (lowerPlace e t a l (cons x ρ) rfl ?_)) (absolute h k _)
      intro j g
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (g rfl).elim
        | succ j => rfl
    rw [r]
    exact v

theorem collection (e : Extensional M) (t : Models M Base) (b : M.ad w) (a : M.ad d)
    {A : F (n+3)} (g : Test 2 A) (ρ : Fin n → InSet M w) :
    CanCollect (onDomain M w) (fun x y =>
      Sat M (cons y.val (cons x.val (cons d (Subtype.val ∘ ρ)))) A) := by
  have h := (transitive t b).1
  rcases positions e t b a with u|l
  · have v := (true_col ..).mp (below t b (.col _ (bounded g))) (cons ⟨d,u⟩ ρ)
    have r : (fun x y : InSet M w => Sat M (cons y.val (cons x.val
        (cons d (Subtype.val ∘ ρ)))) A) =
        (fun x y => Sat (onDomain M w) (cons y (cons x (cons ⟨d,u⟩ ρ))) A) := by
      funext x y
      apply propext
      simpa only [Horn.cons_map] using
        absolute h (bounded g) (cons y (cons x (cons ⟨d,u⟩ ρ)))
    rw [r]
    exact v
  · obtain ⟨R,k,f⟩ := erase g omitName
    have v := (true_col ..).mp (below t b (.col _ k)) ρ
    have r : (fun x y : InSet M w => Sat M (cons y.val (cons x.val
        (cons d (Subtype.val ∘ ρ)))) A) =
        (fun x y => Sat (onDomain M w) (cons y (cons x ρ)) R) := by
      funext x y
      apply propext
      refine Iff.trans (f (lowerPlace e t a l (cons y (cons x ρ)) rfl ?_)) (absolute h k _)
      intro j g
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => exact (g rfl).elim
          | succ j => rfl
    rw [r]
    exact v

end MahloDomains.MatrixBounds.Atoms

/-! Eliminate a single distinguished constant from a finite proof.
Surface deliberately has no marked-domain existence axiom and no tower.
A free variable naming d is discharged only after all finitely used
demands have been put on this very same d. -/
namespace MahloDomains.MatrixBounds.Atoms
open SetLogic Stratification.MarkedTheory Stratification.MarkedTheory.Name
variable {D : Type} {M : Model D} {n : Nat}

inductive Surface : AxSet where
  | ext : Surface Stratification.MarkedTheory.ext
  | ind {n : Nat} (A : F (n+1)) : Surface (close (found A))
  | global {C : F 0} : Closure C → Surface C
  | first : Surface ad₁
  | line : Surface ad₂
  | local {C : F 0} : Closure C → Surface (ad₃ C)
  | infinite : Surface infAx

theorem admitted {C : F 0} (c : Surface C) : Theory false C := by
  cases c with
  | ext => exact .ext
  | ind A => exact .ind A
  | global r => exact .global r
  | first => exact .first
  | line => exact .line
  | «local» r => exact .local r
  | infinite => exact .infinite

theorem intersection {P Q : F 1} (p : Agenda P) (q : Agenda Q) :
    ∃ R, Agenda R ∧ ∀ {D : Type} (M : Model D) (d : D), Sat M (one d) R →
      Sat M (one d) P ∧ Sat M (one d) Q := by
  induction p with
  | start => exact ⟨Q,q,fun _ _ v => ⟨q.mark v,v⟩⟩
  | step x _ ih =>
    obtain ⟨R,b,s⟩ := ih
    exact ⟨_,.step x b,fun M d v =>
      ⟨⟨v.1,(s M d v.2).1⟩,(s M d v.2).2⟩⟩

theorem shorten {x : Fin n} {ρ : Fin n → D} {i j : Nat}
    (h : i ≤ j) (g : M.ad (ρ x)) (s : Sat M ρ (chain j x)) : Sat M ρ (chain i x) := by
  induction i generalizing n j with
  | zero => exact g
  | succ i ih =>
    cases j with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ j =>
      obtain ⟨a,v,b,k⟩ := s
      exact ⟨a,v,b,ih (Nat.le_of_succ_le_succ h) (x := 0) (ρ := cons a ρ) b k⟩

structure Batch where
  part : F 1
  valid : Agenda part
  count : Nat

def Batch.text (b : Batch) := F.and b.part (chain b.count 0)
def Ready (M : Model D) (d : D) (b : Batch) := Sat M (one d) b.text

theorem combine (b c : Batch) :
    ∃ r, ∀ {D : Type} (M : Model D) (d : D), Ready M d r →
      Ready M d b ∧ Ready M d c := by
  obtain ⟨P,p,v⟩ := intersection b.valid c.valid
  refine ⟨⟨P,p,max b.count c.count⟩,?_⟩
  intro D M d h
  have a : Sat M (one d) P := h.1
  have g : M.ad ((one d : Fin 1 → D) 0) := p.mark a
  exact ⟨⟨(v M d a).1,shorten (Nat.le_max_left ..) g h.2⟩,
         ⟨(v M d a).2,shorten (Nat.le_max_right ..) g h.2⟩⟩

def Needs (Γ : SetLogic.Seq n) :=
  ∃ b, ∀ {D : Type} (M : Model D), Models M Surface → ∀ d, Ready M d b →
    Deriv (TrueIn M) Γ

theorem oneAx {C : F 0} (c : Theory false C) :
    ∃ b, ∀ {D : Type} (M : Model D), Models M Surface → ∀ d, Ready M d b → TrueIn M C := by
  have bare {C : F 0} (v : Surface C) :
      ∃ b, ∀ {D : Type} (M : Model D), Models M Surface → ∀ d, Ready M d b → TrueIn M C :=
    ⟨⟨_,.start,0⟩,fun _ t _ _ => t v⟩
  cases c with
  | ext => exact bare .ext
  | ind A => exact bare (.ind A)
  | global r => exact bare (.global r)
  | first => exact bare .first
  | line => exact bare .line
  | «local» r => exact bare (.local r)
  | infinite => exact bare .infinite
  | @plus P i l =>
    have a : Agenda P := by
      exact (show ∀ {Q}, Table false Q → Agenda Q from by
        intro Q p
        induction p with
        | basis => exact .start
        | step z _ ih => exact .step (.regular z) ih) l
    exact ⟨⟨_,a,i⟩,fun _ _ d h => ⟨d,h⟩⟩

theorem trace {Γ : SetLogic.Seq n} (p : Deriv (Theory false) Γ) : Needs Γ := by
  induction p with
  | init A => exact ⟨⟨_,.start,0⟩,fun _ _ _ _ => .init A⟩
  | ax c =>
    obtain ⟨b,k⟩ := oneAx c
    exact ⟨b,fun M t d h => .ax (k M t d h)⟩
  | sub j _ f =>
    obtain ⟨b,k⟩ := f
    exact ⟨b,fun M t d h => .sub j (k M t d h)⟩
  | cut A _ _ f g =>
    obtain ⟨b,k⟩ := f
    obtain ⟨c,l⟩ := g
    obtain ⟨r,v⟩ := combine b c
    exact ⟨r,fun M t d h => .cut A (k M t d (v M d h).1) (l M t d (v M d h).2)⟩
  | and _ _ f g =>
    obtain ⟨b,k⟩ := f
    obtain ⟨c,l⟩ := g
    obtain ⟨r,v⟩ := combine b c
    exact ⟨r,fun M t d h => .and (k M t d (v M d h).1) (l M t d (v M d h).2)⟩
  | or _ f =>
    obtain ⟨b,k⟩ := f
    exact ⟨b,fun M t d h => .or (k M t d h)⟩
  | all _ f =>
    obtain ⟨b,k⟩ := f
    exact ⟨b,fun M t d h => .all (k M t d h)⟩
  | ex A j _ f =>
    obtain ⟨b,k⟩ := f
    exact ⟨b,fun M t d h => .ex A j (k M t d h)⟩
  | fresh _ f =>
    obtain ⟨b,k⟩ := f
    exact ⟨b,fun M t d h => .fresh (k M t d h)⟩

def Named (C : F 0) := ∃ b : Batch, Provable Surface (.all (imp b.text (wk C)))

theorem named {C : F 0} : Named C ↔ Provable (Theory false) C := by
  constructor
  · rintro ⟨b,p⟩
    apply complete
    intro M t
    obtain ⟨d,h⟩ := sound t (handles b.valid b.count)
    have v : Models M Surface := fun _ a => t (admitted a)
    exact (sat_wk ..).mp ((sat_imp ..).mp (sound v p d) h)
  · intro p
    obtain ⟨b,h⟩ := trace p
    refine ⟨b,?_⟩
    apply complete
    intro M t d
    apply (sat_imp ..).mpr
    intro r
    exact (sat_wk ..).mpr (sound (fun _ a => a) (h M t d r))

end MahloDomains.MatrixBounds.Atoms

/-!
# A named bound can contain all quantifiers of a fixed formula

Only one syntactic operation is used. Formula R with arbitrarily many
quantifiers becomes a pure bounded test by restricting it to coordinate 2.
In the conclusion this coordinate keeps its original value d, even while
the new x and y are required to belong to the smaller set w.
-/
namespace Stratification.MarkedTheory.Name
open SetLogic IIR.RecursiveMahlo
variable {n : Nat} {D : Type} {M : Model D} {d : D}

def insideName (R : F (n+2)) : F (n+3) := restrict 2 (weaken R)

theorem readsInside (R : F (n+2)) : Reads M d (insideName R) R := by
  intro ρ x y
  rw [insideName,sat_restrict,weaken,scoped_ren,sat_domain,Horn.cons_map,Horn.cons_map]
  simp only [cons_up]
  exact Iff.rfl

theorem oneCall {R : F (n+2)} (p : Pure R) :
    Permit true (packet (insideName R)) :=
  .free rfl (packetPure ((p.rename _).within _))

theorem fixedFormula (t : Models M (Theory true)) (a : M.ad d)
    {R : F (n+2)} (c : Call M d (packet (insideName R))) :
    TrueIn (onDomain M d) (close (reflect R)) :=
  obtainParameters t a c (readsInside R)

theorem three (e : Extensional M) (t : Models M (Theory true)) (a : M.ad d)
    (L : Fragment) {A : F (n+3)}
    (c : Call M d (packet (insideName (.all A)))) :
    TrueIn (onDomain M d) (close (SetLogic.reflection L A)) := by
  have s := oldBase t
  have h := (adequate e s a).1
  apply (sat_close ..).mpr
  intro ρ
  rw [SetLogic.reflection,sat_imp]
  intro g
  obtain ⟨w,b,m,q⟩ := (readReflect _).mp (fixedFormula t a c) ρ g
  simp only [Sat,sat_inside,sat_parameters,sat_ball,sat_bex,sat_ren,cons_up]
  refine ⟨w,interiorBelow e s h b L,m,fun x j => ?_⟩
  obtain ⟨y,k,o⟩ := q x j
  exact ⟨y,k,fun z _ => o z⟩

theorem benchmark (e : Extensional M) (t : Models M (Theory true)) (a : M.ad d)
    (c : Call M d (packet (insideName Triple.universal.delta))) : mahlo M d := by
  have s := oldBase t
  exact bottom e s a ((relClosed (adequate e s a).1 _).mpr (fixedFormula t a c))

theorem allThree (e : Extensional M) (t : Models M (Theory true)) (a : M.ad d)
    (c : ∀ {n : Nat} (A : F (n+3)), Matrix A → Call M d A) :
    Models (onDomain M d) T := by
  intro C h
  cases h with
  | base k => exact (adequate e (oldBase t) a).2 k
  | reflect L A f =>
    exact three e t a L (c _ (packetPure (((Pure.each f.pure).rename _).within _)))

end Stratification.MarkedTheory.Name

module

public import IIR.Interpretation.Transfer

@[expose] public section

set_option autoImplicit false

/-! A total height k+2 provides k+1 places below the terminal slice.
At most b are used as full reflection domains. All remaining places
can be supplied at the top, regardless of gaps between marked levels.
The ordinary admissible suffix is always an external scheme. -/
namespace UniverseLevels
open SetLogic SetLogic.PR IIR IIR.Thin IIR.Heights IIR.Numeric IIR.Table IIR.Epoch
variable {D : Type} {M : Model D} {w d : D} {b n k : Nat} {q : PR 2}
namespace Mixed
open MahloDomains Stratification.Finite IIR.RecursiveMahlo
variable {A : Nat → Prop} {L : List Nat}

def base (k b : Nat) : F 1 :=
  if k < b then Tails.tower k 0 else column b (k-b)

theorem matrix (k b : Nat) : Matrix (base k b) := by
  unfold base
  split
  · exact Tails.matrix _ _
  · exact boundedColumn _ _

theorem marked (f : Frame M w) (h : Nested M k d) : Plan M w A k d := by
  induction k generalizing d with
  | zero => exact ⟨(withinDomain f h).1,fun _ => h⟩
  | succ k ih =>
    obtain ⟨p,e,l,t⟩ := (show Heights.Domain M d ∧ ∃ e, M.mem e d ∧ Nested M k e from h)
    exact ⟨(withinDomain f p).1,fun _ => p,e,l,ih t⟩

theorem ordinary (f : Frame M w) (s : Stack M b n d) (e : k = b + n)
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L) :
    ∃ y, (y = d ∨ M.mem y d) ∧ Plan M w A k y := by
  induction n generalizing k d with
  | zero =>
    by_cases h : A k
    · obtain ⟨y,t,v⟩ := activeAllocation f s.supply l covers h
      exact ⟨y,.inr t,v⟩
    refine ⟨d,.inl rfl,?_⟩
    have v := s.ordinary.weak f
    rw [Nat.add_zero] at e
    subst k
    cases b with
    | zero => exact ⟨v,fun a => (h a).elim⟩
    | succ b =>
      obtain ⟨y,t,u⟩ := s.supply
      exact ⟨v,fun a => (h a).elim,y,t,marked f u⟩
  | succ n ih =>
    by_cases h : A k
    · obtain ⟨y,t,v⟩ := activeAllocation f s.supply l covers h
      exact ⟨y,.inr t,v⟩
    obtain ⟨u,a,t,v⟩ := s
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨y,c,r⟩ := ih v (show k = b+n by omega)
        (fun i z => covers i (Nat.le_succ_of_le z))
      exact ⟨d,.inl rfl,u.weak f,fun p => (h p).elim,y,
        c.elim (fun eq => eq.symm ▸ t) (u.1.trans t),r⟩

theorem allocate (f : Frame M w) (s : Sat M (one d) (base k b))
    (l : L.length ≤ b) (covers : ∀ i ≤ k, A i → i ∈ L) :
    ∃ y, (y = d ∨ M.mem y d) ∧ Plan M w A k y := by
  unfold base at s
  split at s
  · have m := (Tails.entry ((kp_rules M).mpr f.kp) k 0 d).mp s
    have v := (nested k).mp (chain.map (fun _ => (domain_iff f.kp f.ext).mpr) m)
    exact ⟨d,.inl rfl,marked f v⟩
  · exact ordinary f ((readColumn ..).mp s) (by omega) l covers

def layers (a : F 1) : Nat → F 1
  | 0 => a
  | n+1 => .and (inside 0 Seven.table) (bex 0 (ren (fun _ => 0) (layers a n)))

def asks (a : F 1) (n : Nat) : F 0 := .ex (layers a n)

inductive Scheme (a : F 1) : AxSet where
  | kp {C : F 0} : KP C → Scheme a C
  | tail (n : Nat) : Scheme a (asks a n)

def theory (k b : Nat) := Scheme (base k b)

variable {a : F 1}

theorem bounded (q : Matrix a) (n : Nat) : Matrix (layers a n) := by
  induction n with
  | zero => exact q
  | succ n ih => exact .both (matrix_inside ..) (.some (ih.rename _))

theorem pure (q : Matrix a) {C} (c : Scheme a C) : SetLogic.Pure C := by
  cases c with
  | kp u => exact u.pure
  | tail n => exact .some (bounded q n).pure

theorem read (k : Models M KP) (a : F 1) (n : Nat) (d : D) :
    Sat M (one d) (layers a n) ↔
    Tower M (fun x => Sat M (one x) a) (admissible M) n d := by
  induction n generalizing d with
  | zero => rfl
  | succ j ih =>
    rw [layers,Sat,sat_inside,sat_bex,Tower]
    refine and_congr (admits k) (exists_congr fun x => and_congr_right' ?_)
    rw [sat_ren]
    have e : cons x (one d) ∘ (fun _ : Fin 1 => 0) = one x :=
      funext fun t => Fin.cases rfl (fun z => Fin.elim0 z) t
    rw [e,ih]

theorem atFull (e : k < b) : theory k b = Tails.Theory k := by
  have r (n : Nat) : layers (base k b) n = Tails.tower k n := by
    induction n with
    | zero => exact ite_eq_left e
    | succ n ih => rw [layers,Tails.tower,ih]
  funext C
  apply propext
  constructor
  · intro c
    cases c with
    | kp u => exact .base u
    | tail n => rw [asks,r];exact .top n
  · intro c
    cases c with
    | base u => exact .kp u
    | top n => rw [Tails.request,← r];exact .tail n

end Mixed
end UniverseLevels

namespace Annotated.Layered.StableTest

section
/-! In any receiving graph, truth for a longest tail covers every shorter tail used in
the proof. Eliminate existence against future denials without choosing a common
witness from double negation. -/
open IIR.Beth IIR.Beth.Frame IIR.Beth.Diagram
open SetLogic (F cons ren bex)
open UniverseLevels.Mixed (Scheme asks layers)
variable {M : Frame} {d : Diagram M} {w : M.World} {A B : F 1}
variable {n k : Nat}

theorem unpack {m : Nat} {C : F (m+1)} {ρ : M.Env m w}
    (p : d.Holds ρ (.ex C))
    (r : ∀ {v} (a : M.Map w v) (x : M.D v), d.Holds (cons x (M.move a ρ)) C → M.stop v) :
    M.stop w := by
  apply p M.stay
  rw [still]
  intro v a x u b h
  rw [insert] at h
  exact r (M.comp a b) (M.send b x) (by
    rw [show M.move (M.comp a b) ρ = M.move b (M.move a ρ) from funext (fun i => M.path a b (ρ i))]
    exact h)

theorem shorter (p : Present d w (.ex (.and B (bex 0 (ren (fun _ => 0) A))))) :
    Present d w (.ex A) := by
  apply (d.val (.ex A)).stable (w:=w) (ρ:=Fin.elim0)
  intro v r h
  apply unpack (d:=d) (C:=.and B (bex 0 (ren (fun _ => 0) A))) (ρ:=Fin.elim0) (w:=v) (p.next r)
  intro u e x t
  apply unpack (d:=d) (ρ:=cons x (M.move e (Fin.elim0 : M.Env 0 v))) (C:=.and (.mem 0 (Fin.succ 0)) (ren (fun _ => 0) A)) (by exact t.2)
  intro z f y b
  have q : d.Holds (cons y (M.move f (cons x (M.move e (Fin.elim0 : M.Env 0 v)))))
      (ren (fun _ => 0) A) := b.2
  unfold Diagram.Holds at q
  rw [renamed] at q
  apply h (M.comp e f)
  apply IIR.Beth.Frame.Truth.pack _ y
  have eq : cons y (M.move (M.comp e f) (M.move r (Fin.elim0 : M.Env 0 w))) =
      (cons y (M.move f (cons x (M.move e (Fin.elim0 : M.Env 0 v))))) ∘ (fun _ : Fin 1 => (0 : Fin 2)) := by
    funext i
    exact Fin.cases rfl (fun i => Fin.elim0 i) i
  rw [eq]
  exact q

theorem covers (r : k ≤ n) (p : Present d w (asks A n)) : Present d w (asks A k) := by
  induction r with
  | refl => exact p
  | @step m _ h =>
    rw [asks,layers] at p
    refine h ?_
    exact @shorter M d w (layers A m) (SetLogic.inside 0 SetLogic.Seven.table) @p

end

section
/-! A finite KP list and a single request for a longest tail suffice to validate the
finite proof at one site. -/
open IIR.Beth
open SetLogic (F AxSet KP)
open UniverseLevels.Mixed (Scheme asks layers)
variable {M : Frame} {d : Diagram M} {w : M.World} {A : F 1}
variable {n k : Nat} {T : AxSet}

def Scoped (L : Sheet T) (d : Diagram M) (w : M.World) :=
  ∀ c ∈ L, Present d w c.val

theorem Scoped.selected {L : Sheet T} (b : Scoped L d w) : Occupied d w (Marks L) := by
  rintro _ ⟨a,t,rfl⟩
  exact b a t

theorem combine (L : Sheet (Scheme A)) :
    ∃ (J : Sheet KP) (n : Nat), ∀ {M : Frame} (d : Diagram M) {w : M.World},
      Scoped J d w → Present d w (asks A n) → Scoped L d w := by
  induction L with
  | nil => exact ⟨[],0,fun _ _ _ _ c g => False.elim (List.not_mem_nil g)⟩
  | cons a L h =>
    obtain ⟨J,n,r⟩ := h
    obtain ⟨C,c⟩ := a
    cases c with
    | kp e =>
      refine ⟨⟨C,e⟩ :: J,n,?_⟩
      intro M d w s t a g
      rcases List.mem_cons.mp g with rfl | p
      · exact s _ (.head _)
      · exact r d (fun a b => s a (.tail _ b)) t a p
    | tail k =>
      refine ⟨J,max n k,?_⟩
      intro M d w s t a g
      rcases List.mem_cons.mp g with rfl | p
      · exact covers (Nat.le_max_right n k) (A:=A) (d:=d) (w:=w) t
      · exact r d s (covers (Nat.le_max_left n k) (A:=A) (d:=d) (w:=w) t) a p

def Closed (B : F k) (J : Sheet KP) (H : F 1) : Prop :=
  ∀ {M : Frame} (d : Diagram M) {w : M.World}, Scoped J d w →
    ∀ x : M.D w, d.Holds (SetLogic.cons x Fin.elim0) H →
      ∀ e : M.Env k w, d.Holds e B → M.stop w

theorem compact {B : F k} (L : Sheet (Scheme A)) (h : ForcesEnd (Marks L) B) :
    ∃ (J : Sheet KP) (n : Nat), Closed B J (layers A n) := by
  obtain ⟨J,n,s⟩ := combine L
  refine ⟨J,n,?_⟩
  intro M d w j x b
  have t : Present d w (asks A n) :=
    IIR.Beth.Frame.Truth.pack (d.val (layers A n)) x b
  exact h d (s d j t).selected

end

section
/-! The top level needs a receiving graph for each finite table and each external
natural number, at the original level-zero arguments of the counterexample. Its
carrier may depend on both inputs. -/
open Annotated.Layered.Mahlo.VTree Annotated.Layered.Mahlo.VTree.Tower
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open Annotated.Layered.NamesModel
open SetLogic (PR F AxSet Matrix cons)
open SetLogic.PR.Arith (TI v₁ count)
open GeneralIIR.Subgraph (Test Goal)
open UniverseLevels.Mixed (Scheme layers)
open IIR.Beth
variable [Book] [Recipes] [WithTrees] {k : Nat} {A : F 1} {B : F k} {q : PR 2}

def Stage (B : F k) (A : F 1) : Prop :=
  ∀ (J : Sheet SetLogic.KP) (n : Nat), Closed B J (layers A n) → Dismiss B

def Deposit (B : F k) (A : F 1) : Prop :=
  ∀ v : Tower.World, v.height = 0 → ∀ e : v.args k, At v e B →
    ∀ (J : Sheet SetLogic.KP) (n : Nat),
    ∃ (M : Frame) (d : Diagram M) (w : M.World) (x : M.D w) (f : M.Env k w),
      (M.stop w → v.endAt) ∧ Scoped J d w ∧
        d.Holds (cons x Fin.elim0) (layers A n) ∧ d.Holds f B

theorem Deposit.stage (h : Deposit B A) : Stage B A := by
  intro J n m v z e p
  obtain ⟨M,d,w,x,f,r,s,t,a⟩ := h v z e p J n
  exact r (m d s x t f a)

theorem Stage.visits (h : Stage B A) : Visits B (Scheme A) := by
  intro L u
  obtain ⟨J,n,s⟩ := compact L u
  exact h J n s

theorem Stage.dismissed (h : Stage (clash q) A)
    (p : SetLogic.Provable (Scheme A) (PR.WF q)) : Dismiss (clash q) :=
  h.visits.dismiss (GeneralIIR.Subgraph.convert (fun _ u => Scheme.kp u) p)

variable [Wide.Syntax] [Wide.Rules] [Vacant.Syntax] [Vacant.Rules] [WithComputation]

theorem Dismiss.trial (h : Dismiss (clash q)) : Trial q := by
  intro ρ r
  apply (localAt q (TI (Fin.succ 0) (Fin.succ v₁) 0) Endpoint.start _).mpr
  exact stableOnce (Test q) (TI (Fin.succ 0) (Fin.succ v₁) 0) h
    (w:=ground q Endpoint.start) rfl ρ (test q Endpoint.start)
    ((localAt q (Test q) Endpoint.start ρ).mp r)

theorem Stage.answer (h : Stage (clash q) A) (p : SetLogic.Provable (Scheme A) (PR.WF q)) :
    Answers q := fromTrial (Dismiss.trial (h.dismissed p))

end

section
/-! At the end use just the given site. Carry the old arguments through the
combination of bounded tests. No fixed domain need answer every external request
simultaneously. -/
open IIR.Beth
open SetLogic (F Matrix ren cons)
open UniverseLevels.Mixed (layers)

structure Scene where
  space : Frame
  graph : Diagram space
  pos : space.World
namespace Scene
variable (p : Scene)
abbrev last := p.space.stop p.pos
abbrev D := p.space.D p.pos
abbrev env (k : Nat) := p.space.Env k p.pos
abbrev sees {k} (ρ : p.env k) (B : F k) := p.graph.Holds ρ B
abbrev read (x : p.D) (A : F 1) := p.sees (cons x Fin.elim0) A
abbrev mem (x y : p.D) := p.sees (cons x (cons y Fin.elim0)) (.mem 0 (Fin.succ 0))
abbrev allIn {k} (ρ : p.env k) (d : p.D) := ∀ j, p.mem (ρ j) d
end Scene

abbrev Class := Scene → Prop
variable {P Q : Class} {A H : F 1} {k n : Nat} {B : F k} {p : Scene}

def EndAt (P : Class) (B : F k) (A : F 1) :=
  ∀ (p : Scene), P p → ∀ (x : p.D), p.read x A → ∀ ρ : p.env k, p.sees ρ B → p.last

def Roll (P Q : Class) (H : F 1) :=
  ∀ (p : Scene), P p → ∀ {k} (B : F k), Matrix B → ∀ e : p.env k, p.sees e B →
    (∀ (t : Scene), Q t → ∀ y : t.D, t.read y H →
      ∀ f : t.env k, t.allIn f y → t.sees f B → t.last) → p.last

def mark (B : F k) (A : F 1) : F (k+1) :=
  .and (ren (fun _ => 0) A) (ren Fin.succ B)

theorem marked (b : Matrix B) (a : Matrix A) : Matrix (mark B A) :=
  .both (a.rename _) (b.rename _)

theorem project {l} (u : Fin l → Fin k) (C : F l) (e : p.env k) :
    p.sees e (ren u C) ↔ p.sees (e ∘ u) C := by
  unfold Scene.sees Diagram.Holds
  rw [Diagram.renamed]
  rfl

theorem first (u : Fin k) (e : p.env k) :
    e ∘ (fun _ : Fin 1 => u) = cons (e u) Fin.elim0 := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem marking (e : p.env (k+1)) :
    p.sees e (mark B A) ↔ p.read (e 0) A ∧ p.sees (e ∘ Fin.succ) B := by
  change p.sees e (ren (fun _ => 0) A) ∧ p.sees e (ren Fin.succ B) ↔ _
  rw [project (p:=p), project (p:=p), first (p:=p)]

def wrap (H A : F 1) :=
  F.and H (SetLogic.bex 0 (ren (fun _ => 0) A))

theorem wrapAt {y x : p.D} (h : p.read y H) (u : p.mem x y) (v : p.read x A) :
    p.read y (wrap H A) := by
  refine ⟨h,?_⟩
  apply IIR.Beth.Frame.Truth.pack _ x
  refine ⟨u,?_⟩
  exact (project (p:=p) (fun _ : Fin 1 => (0 : Fin 2)) A _).mpr (by
    rw [first (p:=p)]
    exact v)

theorem Roll.back (r : Roll P Q H) (b : Matrix B) (a : Matrix A)
    (t : EndAt Q B (wrap H A)) : EndAt P B A := by
  intro p u y f e h
  have w : p.sees (cons y e) (mark B A) := (marking (p:=p) _).mpr ⟨f,h⟩
  refine r p u _ (marked b a) _ w ?_
  intro q g z e j l s
  obtain ⟨v,k⟩ := (marking (p:=q) _).mp s
  exact t q g z (wrapAt (p:=q) e (l 0) v) (j ∘ Fin.succ) k

end

section
/-! Iterate for the externally given length. Start with the original domain and
parameters without requiring that domain to be a member of the initial world. -/
open Annotated.Layered.Mahlo.Canopy (Recipes WithTrees)
open SetLogic (KP F Matrix)
open UniverseLevels.Mixed (layers)
variable {P Q : Class} {A H : F 1} {k n : Nat} {B : F k} {p : Scene}
variable {J : Sheet KP}

abbrev ordinary : F 1 := SetLogic.inside 0 SetLogic.Seven.table

def Clear (P : Class) (B : F k) :=
  ∀ p : Scene, P p → ∀ e : p.env k, p.sees e B → p.last

def Paid (P : Class) (J : Sheet KP) :=
  ∀ p : Scene, P p → Scoped J p.graph p.pos

theorem Paid.endAt (h : Paid P J) (f : Closed B J H) : EndAt P B H := by
  intro p u x a e t
  exact f p.graph (h p u) x a e t

theorem Roll.opening (r : Roll P Q H) (b : Matrix B) (t : EndAt Q B H) :
    Clear P B := by
  intro p u e h
  exact r p u B b e h (fun v s x l ρ _ f => t v s x l ρ f)

def Tail (P : Class) (A : F 1) (J : Sheet KP) (n : Nat) :=
  ∃ Q : Nat → Class, Roll P (Q 0) A ∧
    (∀ j, j < n → Roll (Q j) (Q (j+1)) ordinary) ∧ Paid (Q n) J

theorem foldBack (Q : Nat → Class) (b : Matrix B) (a : Matrix A)
    (r : ∀ j, j < n → Roll (Q j) (Q (j+1)) ordinary)
    (t : EndAt (Q n) B (layers A n)) : EndAt (Q 0) B A := by
  induction n with
  | zero => exact t
  | succ n ih =>
    apply ih (fun j h => r j (Nat.lt_succ_of_lt h))
    rw [layers] at t
    exact (r n (Nat.lt_succ_self n)).back b (UniverseLevels.Mixed.bounded a n) t

theorem Tail.funded (h : Tail P A J n) (b : Matrix B) (a : Matrix A)
    (f : Closed B J (layers A n)) : Clear P B := by
  obtain ⟨Q,c,r,e⟩ := h
  exact c.opening b (foldBack Q b a r (e.endAt f))

variable [Book] [Recipes] [WithTrees]

def Axis (P : Class) (B : F k) := Clear P B → Dismiss B

theorem Axis.run (h : Axis P B) (b : Matrix B) (a : Matrix A)
    (r : ∀ J n, Tail P A J n) : Stage B A := by
  intro J n f
  exact h ((r J n).funded b a f)

theorem assemble (b : Matrix B) (a : Matrix A)
    (r : ∀ J n, ∃ P, Axis P B ∧ Tail P A J n) : Stage B A := by
  intro J n f
  obtain ⟨P,h,t⟩ := r J n
  exact h (t.funded b a f)

end

end Annotated.Layered.StableTest

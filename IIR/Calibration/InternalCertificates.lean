module

public import IIR.Calibration.Foundation

@[expose] public section

set_option autoImplicit false

/-!
# Nested domains and arbitrary internal environments

A subdomain of the domain of interpretation is returned as an actual member
of the original domain. The witness for the environment length need not itself
be in that member. Restriction of a set of stack rows suffices.
-/
namespace MahloDomains.Books
open SetLogic IIR.RecursiveMahlo Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h v d e n : D}

/-- Read the reflection conclusion in the *ambient* structure. -/
theorem member (k : Models M KP) (s : supports M h Fstar)
    (he : M.mem e h) (hd : M.mem d h)
    (f : total (onDomain M h) ⟨e,he⟩ ⟨d,hd⟩) :
    ∃ v, M.mem v h ∧ Interior M v Seven.table ∧
      ∃ ev : M.mem e v, ∃ dv : M.mem d v, total (onDomain M v) ⟨e,ev⟩ ⟨d,dv⟩ := by
  let A := onDomain M h
  let σ : Fin 2 → {x // M.mem x h} := cons ⟨e,he⟩ (one ⟨d,hd⟩)
  obtain ⟨i,l⟩ := (atSet k).mp s
  have u := (sat_close ..).mp ((meaning _).mpr l)
  obtain ⟨w,r⟩ := (sat_imp ..).mp (u σ) ((read _).mpr f)
  let ρ := cons w σ
  have p := ((Sharing.home_bounded Seven.table pure).absolute i.trans
    (ρ := Subtype.val ∘ ρ) (fun j => (ρ j).property)).mp ((sat_domain M h ρ _).mp r)
  have eq : Subtype.val ∘ ρ = cons w.val (Subtype.val ∘ σ) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [eq] at p
  obtain ⟨g,m,t⟩ := (Sharing.read_home _).mp p
  exact ⟨w.val,w.property,g,m 0,m 1,
    (read (Slice.down m)).mp ((sat_domain M w.val _ _).mpr t)⟩

/-- Keep a pair row precisely if its second component belongs to v. -/
def select : Seven.Expr 2 :=
  Seven.unpack 0 fun _ d u => Seven.Expr.mem d (u 1)

theorem selected (em : Extensional M) {r : D} (o : ordered M.mem r n d) :
    Sat M (two r v) select.form ↔ M.mem d v := by
  change Seven.Holds M (two r v) select ↔ _
  simp only [select,Seven.unpack,Seven.Expr.exUnion,Seven.Expr.ex₁,Seven.holds_some,
    Seven.holds_conj,Seven.holds_ordered,Seven.holds_mem]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,b,g⟩
    exact (unpair em b o).2 ▸ g
  · intro g
    obtain ⟨p,hp,q,hq,x,y,t⟩ := o
    exact ⟨p,hp,n,x.1,q,hq,d,y.2.1,⟨p,hp,q,hq,x,y,t⟩,g⟩

theorem shorten (k : KPRules M) (em : Extensional M)
    (t : Transitive M v) (m : M.mem d v) (s : Enough M.mem h n d) :
    Enough M.mem v n d := by
  obtain ⟨I,⟨r,hr,p⟩,b⟩ := s
  obtain ⟨J,f⟩ := k.sep select.form select.cert (one v) I
  refine ⟨J,⟨r,(f _).mpr ⟨hr,(selected em p).mpr m⟩,p⟩,?_⟩
  intro y hy
  obtain ⟨hi,l⟩ := (f y).mp hy
  obtain ⟨a,c,q,w⟩ := b _ hi
  have mc := (selected em q).mp l
  refine ⟨a,c,q,?_⟩
  rcases w with z | ⟨p,x,u,sp,_,_,o,i,j,g⟩
  · exact .inl z
  · have mu := right_part t mc o
    exact .inr ⟨p,x,u,sp,left_part t mc o,mu,o,i,(f _).mpr
      ⟨j,(selected em g).mpr mu⟩,g⟩

end MahloDomains.Books

/-!
# Reflection of the original binary formula and assignment

A bounded-formula record can be on an externally ill-founded verification
graph. The mother model checks that record, and may keep the verification
graph. All parameters of the reflected question remain unchanged.
-/
namespace MahloDomains.Books
open SetLogic IIR.RecursiveMahlo Seven.Graph Seven.Recode Truth Horn
variable {D : Type} {M : Model D} {h e d n a p q : D}

def questions (M : Model D) (h a d : D) : Prop :=
  ∀ x, M.mem x h → ∃ y, M.mem y h ∧
    ∃ u v, ordered M.mem u x d ∧ ordered M.mem v y u ∧ Eval M.mem h a v

variable (w : World M h)
include w

theorem aligned (hm : Matched M.mem h (w.next (w.next n)) a p q)
    (c : Code M.mem p e) (he : M.mem e h) (hd : M.mem d h)
    (en : Enough M.mem h n d) :
    questions M h a d ↔ total (onDomain M h) ⟨e,he⟩ ⟨d,hd⟩ := by
  have turn {x y : D} (hx : M.mem x h) (hy : M.mem y h) :
      (∃ u v, ordered M.mem u x d ∧ ordered M.mem v y u ∧ Eval M.mem h a v) ↔
      reply (onDomain M h).mem ⟨e,he⟩ ⟨y,hy⟩ ⟨x,hx⟩ ⟨d,hd⟩ := by
    rw [← run_double w.base w.ext w.part _ _ _ _ c]
    have hi := w.pair_mem hx hd
    have g := (hm.2.2 _ (w.pair_mem hy hi)
      (w.enough_push (w.enough_push en hx hd) hy hi)).1
    simp only [w.pair_iff, exists_eq_left, exists_and_left, g]
  constructor
  · intro f x
    obtain ⟨y,hy,z⟩ := f x.val x.property
    exact ⟨⟨y,hy⟩,(turn x.property hy).mp z⟩
  · intro f x hx
    obtain ⟨y,z⟩ := f ⟨x,hx⟩
    exact ⟨y.val,y.property,(turn hx y.property).mpr z⟩

/-- The witness domain satisfies the complete external KP schema. Neither
the code a, its dual codes p,q, the assignment d, nor its length n is required
to be externally standard. The smaller domain evaluates the original a. -/
theorem reflectRecord {A R r l : D} {P : Program} (s : supports M h Fstar)
    (side : P = Rules.small Seven.basis ∨ P = Rules.big)
    (cert : Sat M (cons A (cons R Fin.elim0)) (Form.verify 0 1 P).form)
    (hr : M.mem r R)
    (pr : ordered M.mem r (w.tag 4 (w.next (w.next n)) (w.pair a (w.pair p q))) l)
    (hd : M.mem d h) (en : Enough M.mem h n d) (f : questions M h a d) :
    ∃ v, M.mem v h ∧ admissible M v ∧ M.mem d v ∧ Enough M.mem v n d ∧
      questions M v a d := by
  have k := (kp_rules _).mpr w.base
  have hm := w.record_matches side cert hr pr
  obtain ⟨e,c⟩ := hm.1
  have he := (code_local w.base w.ext w.part c).2.1
  have g := (aligned w hm c he hd en).mp f
  obtain ⟨v,hv,i,ev,dv,b⟩ := member k s he hd g
  let z : World M v := ⟨w.base,w.ext,i⟩
  have nv := shorten w.base w.ext i.trans dv en
  have mv := z.record_matches (n := z.next (z.next n)) (a := a) (p := p) (q := q)
    side cert hr pr
  exact ⟨v,hv,(admits k).mp i,dv,nv,(aligned z mv c ev dv nv).mpr b⟩

end MahloDomains.Books

/-!
# A KP theorem quantifying over the verification graph

The sentence `certificate P` is written in the original set language. The
quantifiers binding a verified formula, its label, arity, stack and witness
graphs occur under this one sentence. The parameter P is a fixed finite Horn
program, independent of the objects quantified over.
-/
namespace MahloDomains.Books
open SetLogic IIR.RecursiveMahlo Seven.Graph Seven.Recode Truth Horn Formula Seven.Trace81
variable {D : Type} {M : Model D} {n : Nat}

def verified (P : Program) (m : D → D → Prop) (n a : D) :=
  ∃ A R, Rel.verify m A R P ∧
    ∃ r, m r R ∧ ∃ f l k b n₁ n₂ g t p q, ordered m r f l ∧ ordered m f k b ∧
      numeral m 4 k ∧ ordered m b n₂ g ∧ ordered m g a t ∧ ordered m t p q ∧
      Seven.Recode.succ m n₁ n ∧ Seven.Recode.succ m n₂ n₁

def objective (P : Program) (M : Model D) :=
  ∀ h, supports M h Fstar → ∀ n a, verified P M.mem n a →
    ∀ d, M.mem d h → Enough M.mem h n d → questions M h a d →
      ∃ v, M.mem v h ∧ Interior M v Seven.table ∧ M.mem d v ∧
        Enough M.mem v n d ∧ questions M v a d

theorem valid {P : Program} (k : KPRules M) (em : Extensional M)
    (side : P = Rules.small Seven.basis ∨ P = Rules.big) : objective P M := by
  rintro h s n a ⟨A,R,cert,r,hr,f,l,b,u,n₁,n₂,g,t,p,q,i,j,z,o,m,x,
    ⟨w₁,e₁,g₁⟩,⟨w₂,e₂,g₂⟩⟩ d hd en hit
  let w : World M h := ⟨k,em,(sufficient s).1⟩
  have h₁ : n₁ = w.next n := by rw [w.pair_iff.mp g₁,w.zero_iff.mp e₁]; rfl
  have h₂ : n₂ = w.next (w.next n) := by rw [w.pair_iff.mp g₂,w.zero_iff.mp e₂,h₁]; rfl
  have row : ordered M.mem r (w.tag 4 (w.next (w.next n)) (w.pair a (w.pair p q))) l := by
    rw [w.pair_iff.mp j,w.numeral_iff.mp z,w.pair_iff.mp o,h₂,w.pair_iff.mp m,
      w.pair_iff.mp x] at i
    exact i
  obtain ⟨v,hv,u,p⟩ := reflectRecord w s side
    ((Horn.holds_verify M (cons A (one R)) 0 1 P).mpr cert) hr row hd en hit
  exact ⟨v,hv,u.interior _,p⟩

def dTested (P : Program) : Defines .unbounded (n := 2)
    (fun _ M ρ => verified P M.mem (ρ 0) (ρ 1)) := by
  unfold verified Seven.Recode.succ
  repeat' first | apply Truth.dVerify | (apply Formula.Defines.weaken; apply onNumeral) | apply op | apply nil | formula_step

def dQuestion : Defines .unbounded (n := 3)
    (fun _ M ρ => questions M (ρ 0) (ρ 1) (ρ 2)) := by
  unfold questions
  repeat' first | apply onEval | apply op | formula_step

def onVerified (P : Program) {x y : Val n} (b : Formula.Index x) (c : Formula.Index y) :
    Defines .unbounded (n := n)
      (fun D M ρ => verified P M.mem (x D M ρ) (y D M ρ)) :=
  at2 (P := fun _ M => verified P M.mem) (dTested P) b c

def onQuestion {h x y : Val n} (a : Formula.Index h) (b : Formula.Index x)
    (c : Formula.Index y) :
    Defines .unbounded (n := n)
      (fun D M ρ => questions M (h D M ρ) (x D M ρ) (y D M ρ)) :=
  at3 (P := fun _ M => questions M) dQuestion a b c

def fixedAt {h : Val n} (i : Formula.Index h) : Defines .unbounded (n := n)
    (fun D M ρ => supports M (h D M ρ) Fstar) :=
  ⟨_, (bounded i.pos Fstar).pure, fun M _ ρ => by rw [i.read]; exact read_part i.pos ρ _⟩

def sevenAt {h : Val n} (i : Formula.Index h) : Defines .unbounded (n := n)
    (fun D M ρ => Interior M (h D M ρ) Seven.table) :=
  ⟨_, (matrix_inside i.pos Seven.table).pure, fun M _ ρ => by rw [i.read]; exact sat_inside _ _ _ _⟩

def sentence (P : Program) : Defines .unbounded (n := 0) (fun _ M _ => objective P M) := by
  unfold objective
  repeat' first | apply fixedAt | apply sevenAt | apply onVerified | apply onStack |
    apply onQuestion | formula_step

def certificate (P : Program) : F 0 := (sentence P).form

theorem inKP {P : Program} (side : P = Rules.small Seven.basis ∨ P = Rules.big) :
    Provable KP (certificate P) := by
  apply completeKP (C := certificate P) (sentence P).valid.isPure
  intro E N em k
  exact ((sentence P).spec N em Fin.elim0).mpr (valid k em side)

end MahloDomains.Books

module

public import IIR.Verification.Truth

@[expose] public section

set_option autoImplicit false

/-! Unfold duality, renaming, closure and sequent operations constructor by
constructor. -/
namespace SetLogic.Horn.Rules
open Raw Pat
def dualMem : Clause := mk2 fun i j => 
  (dual (mem i j) (nmem i j), [])
def dualNmem : Clause := mk2 fun i j => 
  (dual (nmem i j) (mem i j), [])
def dualAd : Clause := mk1 fun i => 
  (dual (ad i) (nad i), [])
def dualNad : Clause := mk1 fun i => 
  (dual (nad i) (ad i), [])
def dualBoth : Clause := mk4 fun a b u v => 
  (dual (both a b) (either u v), [dual a u, dual b v])
def dualEither : Clause := mk4 fun a b u v => 
  (dual (either a b) (both u v), [dual a u, dual b v])
def dualEvery : Clause := mk2 fun a u => 
  (dual (every a) (exists₁ u), [dual a u])
def dualExists : Clause := mk2 fun a u => 
  (dual (exists₁ a) (every u), [dual a u])

def dualRules : Program := [dualMem, dualNmem, dualAd, dualNad, dualBoth, dualEither, dualEvery, dualExists]

def moveShift : Clause := mk1 fun i => 
  (move shift i (s i), [])
def moveShift₂ : Clause := mk1 fun i => 
  (move Raw.shift₂ i (s (s i)), [])
def moveHead : Clause := mk1 fun i => 
  (move (assign i) z i, [])
def moveTail : Clause := mk2 fun i j => 
  (move (assign i) (s j) j, [])
def moveBound : Clause := mk1 fun r => 
  (move (under r) z z, [])
def moveStep : Clause := mk3 fun r i j => 
  (move (under r) (s i) (s j), [move r i j])

def moveRules : Program := [moveShift, moveShift₂, moveHead, moveTail, moveBound, moveStep]

def renameMem : Clause := mk5 fun r i j u v => 
  (rename r (mem i j) (mem u v), [move r i u, move r j v])
def renameNmem : Clause := mk5 fun r i j u v => 
  (rename r (nmem i j) (nmem u v), [move r i u, move r j v])
def renameAd : Clause := mk3 fun r i u => 
  (rename r (ad i) (ad u), [move r i u])
def renameNad : Clause := mk3 fun r i u => 
  (rename r (nad i) (nad u), [move r i u])
def renameBoth : Clause := mk5 fun r a b u v => 
  (rename r (both a b) (both u v), [rename r a u, rename r b v])
def renameEither : Clause := mk5 fun r a b u v => 
  (rename r (either a b) (either u v), [rename r a u, rename r b v])
def renameEvery : Clause := mk3 fun r a u => 
  (rename r (every a) (every u), [rename (under r) a u])
def renameExists₁ : Clause := mk3 fun r a u => 
  (rename r (exists₁ a) (exists₁ u), [rename (under r) a u])

def renameRules : Program := [renameMem, renameNmem, renameAd, renameNad, renameBoth, renameEither, renameEvery, renameExists₁]

def closeZero : Clause := mk1 fun a => 
  (closure z a a, [])
def closeSucc : Clause := mk3 fun n a b => 
  (closure (s n) a b, [closure n (every a) b])
def liftEmpty : Clause := mk0 
  (lifted z z, [])
def liftCons : Clause := mk4 fun a u g d => 
  (lifted (join a g) (join u d), [rename shift a u, lifted g d])
def first : Clause := mk2 fun a g => 
  (present a (join a g), [])
def later : Clause := mk3 fun a b g => 
  (present a (join b g), [present a g])
def noItems : Clause := mk1 fun d => 
  (subset z d, [])
def moreItems : Clause := mk3 fun a g d => 
  (subset (join a g) d, [present a d, subset g d])
def manyEmpty : Clause := mk1 fun n => 
  (many n z, [num n])
def manyCons : Clause := mk3 fun n a g => 
  (many n (join a g), [formula n a, many n g])

def lists : Program := [closeZero, closeSucc, liftEmpty, liftCons, first, later, noItems, moreItems, manyEmpty, manyCons]

end SetLogic.Horn.Rules

/-! Seven KP axiom families and nine derivation rules. Check the arity of every
formula in the concluding sequent separately. The additional S₀ axiom is fixed by the
external b. The certificate cannot supply a replacement table. -/
namespace SetLogic.Horn.Rules
open Raw Pat

variable {k : Nat}

def indOut (w na a : Pat k) := either (exists₁ (both (Raw.ball z w) na)) (every a)

def sepOut (w nw : Pat k) :=
  every (exists₁ (both (Raw.ball z (both (mem z (lit 2)) w))
    (Raw.ball (lit 1) (either nw (mem z (lit 1))))))

def colOut (nw u : Pat k) :=
  every (either (Raw.bex z (every nw)) (exists₁ (Raw.ball (lit 1) (Raw.bex (lit 1) u))))

def extAx : Clause := mk0 
  (base (form SetLogic.ext), [])
def pairAx : Clause := mk0 
  (base (form SetLogic.pair), [])
def unionAx : Clause := mk0 
  (base (form SetLogic.unionAx), [])
def infAx : Clause := mk0 
  (base (form SetLogic.infAx), [])
def foundation : Clause := mk5 fun n a w na out => 
  (base out, [pureForm (s n) a, rename (under shift) a w, dual a na, closure n (indOut w na a) out])
def separation : Clause := mk7 fun n a p q w nw out => 
  (base out, [bounded (s n) a p q, rename (under Raw.shift₂) a w, dual w nw, closure n (sepOut w nw) out])
def collection : Clause := mk8 fun n a p q w nw u out => 
  (base out, [bounded (s (s n)) a p q, rename (under (under shift)) a w, dual w nw, rename (under (under Raw.shift₂)) a u, closure n (colOut nw u) out])

def basic : Program := [extAx, pairAx, unionAx, infAx, foundation, separation, collection]

def init : Clause := mk3 fun n a b => 
  (derive n (join a (Raw.one b)), [many n (join a (Raw.one b)), dual a b])
def axiomRule : Clause := mk2 fun n a => 
  (derive n (Raw.one a), [many n (Raw.one a), axiomOf a])
def sub : Clause := mk3 fun n g d => 
  (derive n (d), [many n (d), subset g d, derive n g])
def cut : Clause := mk4 fun n a b g => 
  (derive n (g), [many n (g), dual a b, derive n (join a g), derive n (join b g)])
def bothRule : Clause := mk4 fun n a b g => 
  (derive n (join (both a b) g), [many n (join (both a b) g), derive n (join a g), derive n (join b g)])
def eitherRule : Clause := mk4 fun n a b g => 
  (derive n (join (either a b) g), [many n (join (either a b) g), derive n (join a (join b g))])
def allRule : Clause := mk4 fun n a g d => 
  (derive n (join (every a) g), [many n (join (every a) g), lifted g d, derive (s n) (join a d)])
def existsRule : Clause := mk5 fun n a x u g => 
  (derive n (join (exists₁ a) g), [many n (join (exists₁ a) g), variableAt n x, rename (assign x) a u, derive n (join u g)])
def fresh : Clause := mk3 fun n g d => 
  (derive n (g), [many n (g), lifted g d, derive (s n) d])

def logic : Program := [init, axiomRule, sub, cut, bothRule, eitherRule, allRule, existsRule, fresh]

def fromBase : Clause := mk1 fun a => (axiomOf a, [base a])
def fixed (b : Basis) : Clause := mk0 (axiomOf (form b.extra), [])

def common : Program := numbers ++ formulaRules ++ pureRules ++ boundedRules ++
  dualRules ++ moveRules ++ renameRules ++ lists ++ basic ++ logic ++ [fromBase]

def small (b : Basis) : Program := common ++ [fixed b]

end SetLogic.Horn.Rules

/-! For each given original sentence, internal evaluation agrees with ordinary
satisfaction. The formula parameter here is still external syntax. The proof for
internal codes starts separately from the same equations. -/
namespace SetLogic.World
open Seven Seven.Graph Truth Horn
variable {D : Type} {M : Model D} {h : D}
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
noncomputable section
variable {n k : Nat}

def put (v : Fin k → D) : Pat k → D
  | .nil => w.zero
  | .var i => v i
  | .join a b => w.pair (put v a) (put v b)

theorem fits_eq {A x : D} {v : Fin k → D} {p : Pat k} (e : fits M.mem A v x p) :
    x = w.put v p := by
  induction p generalizing x with
  | nil => exact w.zero_iff.mp e
  | var i => exact w.eq e
  | join a b ih jh =>
    obtain ⟨u,_,t,_,r,s,f⟩ := e
    rw [put, ← ih s, ← jh f]
    exact w.pair_iff.mp r

theorem put_lit (v : Fin k → D) (j : Nat) : w.put v (Raw.lit j) = w.num j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg w.next ih

def code {n : Nat} : F n → D
  | .mem i j => w.tag 0 (w.num i.val) (w.num j.val)
  | .nmem i j => w.tag 1 (w.num i.val) (w.num j.val)
  | .and A B => w.tag 2 (code A) (code B)
  | .or A B => w.tag 3 (code A) (code B)
  | .all A => w.tag 6 (code A) w.zero
  | .ex A => w.tag 7 (code A) w.zero
  | .ad i => w.tag 8 (w.num i.val) w.zero
  | .nad i => w.tag 9 (w.num i.val) w.zero

theorem put_form (v : Fin k → D) (A : F n) : w.put v (Raw.form A) = w.code A := by
  induction A <;> simp only [code, Raw.form, Raw.mem, Raw.nmem, Raw.both, Raw.either,
    Raw.every, Raw.exists₁, Raw.ad, Raw.nad, Raw.tag, tag, Raw.z, put, w.put_lit, *]

abbrev Env (M : Model D) (h : D) (n : Nat) := Fin n → {x // M.mem x h}
def projectEnv (r : D) : Env M h n :=
  fun i => ⟨w.get (w.num i.val) r, w.get_mem _ _⟩

theorem project_push {r : D} (hr : M.mem r h) (x : {x // M.mem x h}) :
    w.projectEnv (n := n+1) (w.pair x.val r) = cons x (w.projectEnv r) := by
  funext i
  apply Subtype.ext
  cases i using Fin.cases with
  | zero => exact w.get_zero x.property hr
  | succ i => exact w.get_next _ x.property hr

def clean (M : Model D) (h : D) : Model {x // M.mem x h} :=
  ⟨(onDomain M h).mem, fun _ => False⟩

theorem agree (A : F n) {r : D} (hr : M.mem r h) :
    Eval M.mem h (w.code A) r ↔ Sat (clean M h) (w.projectEnv r) A := by
  induction A generalizing r with
  | mem i j => exact w.mem_iff hr
  | nmem i j => exact w.nmem_iff hr
  | ad i => exact w.eval_ad hr
  | nad i =>
    rw [code, w.eval_nad hr]
    exact ⟨fun _ x => x, fun _ => trivial⟩
  | and A B ih jh => rw [code, w.eval_and hr, ih hr, jh hr, Sat]
  | or A B ih jh => rw [code, w.eval_or hr, ih hr, jh hr, Sat]
  | @all n A ih =>
    rw [code, w.eval_all hr, Sat]
    have e (x : {x // M.mem x h}) :
        Eval M.mem h (w.code A) (w.pair x.val r) ↔
          Sat (clean M h) (cons x (w.projectEnv r)) A := by
      rw [ih (w.pair_mem x.property hr), w.project_push hr x]
    exact ⟨fun p x => (e x).mp (p _ x.property), fun p x hx => (e ⟨x,hx⟩).mpr (p _)⟩
  | @ex n A ih =>
    rw [code, w.eval_ex hr, Sat]
    have e (x : {x // M.mem x h}) :
        Eval M.mem h (w.code A) (w.pair x.val r) ↔
          Sat (clean M h) (cons x (w.projectEnv r)) A := by
      rw [ih (w.pair_mem x.property hr), w.project_push hr x]
    constructor
    · rintro ⟨x,hx,u⟩
      exact ⟨⟨x,hx⟩,(e ⟨x,hx⟩).mp u⟩
    · rintro ⟨x,u⟩
      exact ⟨x.val,x.property,(e x).mpr u⟩

theorem agree_pure {A : F n} (a : Pure A) {r : D} (hr : M.mem r h) :
    Eval M.mem h (w.code A) r ↔ Sat (onDomain M h) (w.projectEnv r) A := by
  apply (w.agree A hr).trans
  exact pure_image (M := onDomain M h) (N := clean M h) id
    (fun y => ⟨y,rfl⟩) (fun _ _ => Iff.rfl) _ a

theorem sentence {A : F 0} (a : Pure A) {r : D} (hr : M.mem r h) :
    Eval M.mem h (w.code A) r ↔ Within M h A := by
  rw [w.agree_pure a hr, show w.projectEnv r = (Fin.elim0 : Env M h 0) from
    funext fun i => Fin.elim0 i]
  exact true_domain M h A

end
end SetLogic.World

/-! An internal set witnesses that the environment has at least n valid slots. Leave
the rest of the stack unrestricted. Induction uses only the head and tail equations. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace Truth
variable (m : D → D → Prop) (h : D)

def StackLine (R n d : D) : Prop :=
  Seven.Graph.empty m n ∨
  ∃ p x r, succ m n p ∧ m x h ∧ m r h ∧ ordered m d x r ∧ row m R p r

def Enough (n d : D) : Prop :=
  ∃ R, row m R n d ∧ Rows m R (StackLine m h R)

def InnerL (j r x : D) : Prop :=
  ∃ A R, m A h ∧ m R h ∧ book m A R ∧ lookup m A R j r x

def InnerH (e r : D) : Prop :=
  ∃ A R, m A h ∧ m R h ∧ book m A R ∧ truth m A R e r

def VarSem (n i : D) : Prop :=
  ∃ j, m j h ∧ ∀ d, m d h → Enough m h n d →
    ∀ x, m x h → (InnerL m h j d x ↔ read m h i d x)

def BoundSem (n a : D) : Prop :=
  ∃ e f, m e h ∧ m f h ∧ ∀ d, m d h → Enough m h n d →
    (InnerH m h e d ↔ Eval m h a d) ∧ (InnerH m h f d ↔ ¬ Eval m h a d)
end Truth

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem enough_of {n r : D} (g : ∃ R, Rows M.mem R (StackLine M.mem h R) ∧
    StackLine M.mem h R n r) : Enough M.mem h n r := by
  obtain ⟨R,hr,p⟩ := g
  obtain ⟨S,e⟩ := w.add (w.pair n r) R
  have up : sub M.mem R S := fun _ a => (e _).mpr (.inl a)
  have extend {i d} (a : StackLine M.mem h R i d) : StackLine M.mem h S i d := by
    rcases a with v | ⟨p,x,t,s,y,b,g,c⟩
    · exact .inl v
    · exact .inr ⟨p,x,t,s,y,b,g,sub_row up c⟩
  refine ⟨S,w.row_iff.mpr ((e _).mpr (.inr rfl)),?_⟩
  intro a ha
  rcases (e a).mp ha with u | rfl
  · obtain ⟨i,d,o,c⟩ := hr a u
    exact ⟨_,_,o,extend c⟩
  · exact ⟨n,r,w.paired _ _,extend p⟩

theorem enough_zero (d : D) : Enough M.mem h w.zero d :=
  w.enough_of ⟨w.zero, fun x hx => (w.empty_zero x hx).elim, .inl w.empty_zero⟩

theorem enough_push {p r x : D} (a : Enough M.mem h p r) (hx : M.mem x h) (hr : M.mem r h) :
    Enough M.mem h (w.next p) (w.pair x r) := by
  obtain ⟨R,t,u⟩ := a
  exact w.enough_of ⟨R,u,.inr ⟨p,x,r,⟨w.zero,w.empty_zero,w.paired _ _⟩,hx,hr,w.paired _ _,t⟩⟩

theorem enough_pop {p d : D} (a : Enough M.mem h (w.next p) d) :
    ∃ x r, M.mem x h ∧ M.mem r h ∧ d = w.pair x r ∧ Enough M.mem h p r := by
  obtain ⟨R,t,u⟩ := a
  obtain ⟨i,v,pair',f⟩ := u _ (w.row_iff.mp t)
  obtain ⟨rfl,rfl⟩ := w.unpair.mp pair'
  rcases f with e | ⟨j,x,r,⟨z,_,g⟩,hx,hr,o,jr⟩
  · exact (w.pair_not_empty _ _ e).elim
  · have pj : p = j := (w.unpair.mp g).2
    exact ⟨x,r,hx,hr,w.pair_iff.mp o,R, pj.symm ▸ jr,u⟩

omit checking in
theorem innerL_iff {j r x : D} (hj : M.mem j h) (hr : M.mem r h) (hx : M.mem x h) :
    InnerL M.mem h j r x ↔ readAt (onDomain M h).mem ⟨j,hj⟩ ⟨r,hr⟩ ⟨x,hx⟩ := by
  unfold InnerL readAt
  simp only [Seven.book_domain w.part.trans, Seven.lookup_domain w.part.trans]
  constructor
  · rintro ⟨A,R,s,t,p,q⟩
    exact ⟨⟨A,s⟩,⟨R,t⟩,p,q⟩
  · rintro ⟨A,R,p,q⟩
    exact ⟨A.val,R.val,A.property,R.property,p,q⟩

omit checking in
theorem innerH_iff {e r : D} (he : M.mem e h) (hr : M.mem r h) :
    InnerH M.mem h e r ↔ proved (onDomain M h).mem ⟨e,he⟩ ⟨r,hr⟩ := by
  unfold InnerH proved
  simp only [Seven.book_domain w.part.trans, Seven.truth_domain w.part.trans]
  constructor
  · rintro ⟨A,R,s,t,p,q⟩
    exact ⟨⟨A,s⟩,⟨R,t⟩,p,q⟩
  · rintro ⟨A,R,p,q⟩
    exact ⟨A.val,R.val,A.property,R.property,p,q⟩
end World
end SetLogic

/-! Track how the four original renamings move the environment. Substitution for one
variable may read any internal index. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace Truth
variable (m : D → D → Prop) (h : D)

def linked (R r d e : D) : Prop := ∃ q, ordered m q d e ∧ row m R r q

def slide (R r d e : D) : Prop :=
  (Seven.Graph.empty m r ∧ ∃ x, ordered m e x d) ∨
  (numeral m 1 r ∧ ∃ x y b, ordered m e x b ∧ ordered m b y d) ∨
  (∃ k i x, ordered m r k i ∧ numeral m 1 k ∧ ordered m d x e ∧ read m h i e x) ∨
  ∃ k t x a b, ordered m r k t ∧ numeral m 2 k ∧ ordered m d x a ∧ ordered m e x b ∧
    linked m R t a b

def chain (R : D) : Prop :=
  Rows m R (fun r q => ∃ d e, ordered m q d e ∧ slide m h R r d e)

def Motion (r d e : D) : Prop :=
  m d h ∧ m e h ∧ ∃ R, chain m h R ∧ linked m R r d e

def Move (r i j : D) : Prop :=
  ∀ d e, Motion m h r d e → ∀ x, read m h i d x ↔ read m h j e x
def Rename (r a b : D) : Prop :=
  ∀ d e, Motion m h r d e → (Eval m h a d ↔ Eval m h b e)
def Dual (a b : D) : Prop :=
  ∀ d, m d h → (Eval m h b d ↔ ¬ Eval m h a d)
end Truth

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem link_iff {R r d e : D} :
    linked M.mem R r d e ↔ M.mem (w.pair r (w.pair d e)) R := by
  simp [linked, w.pair_iff, w.row_iff]

theorem move_intro {r d e R : D} (hd : M.mem d h) (he : M.mem e h)
    (c : chain M.mem h R) (s : slide M.mem h R r d e) : Motion M.mem h r d e := by
  obtain ⟨S, u⟩ := w.add (w.pair r (w.pair d e)) R
  have incl {t a b : D} (f : slide M.mem h R t a b) : slide M.mem h S t a b := by
    rcases f with f | f | f | ⟨k,x,y,p,q,ok,n,v,w',l⟩
    · exact .inl f
    · exact .inr (.inl f)
    · exact .inr (.inr (.inl f))
    · exact .inr (.inr (.inr ⟨k,x,y,p,q,ok,n,v,w',w.link_iff.mpr
        ((u _).mpr (.inl (w.link_iff.mp l)))⟩))
  refine ⟨hd,he,S,?_,w.link_iff.mpr ((u _).mpr (.inr rfl))⟩
  intro z hz
  rcases (u z).mp hz with y | rfl
  · obtain ⟨t,q,o,a,b,g,f⟩ := c z y
    exact ⟨t,q,o,a,b,g,incl f⟩
  · exact ⟨_,_,w.paired _ _,_,_,w.paired _ _,incl s⟩

theorem move_cases {r d e : D} (s : Motion M.mem h r d e) :
    (r = w.zero ∧ ∃ x, e = w.pair x d) ∨
    (r = w.num 1 ∧ ∃ x y, e = w.pair x (w.pair y d)) ∨
    (∃ i, r = w.pair (w.num 1) i ∧ d = w.pair (w.get i e) e) ∨
    ∃ t x a b, r = w.pair (w.num 2) t ∧ d = w.pair x a ∧ e = w.pair x b ∧
      Motion M.mem h t a b := by
  obtain ⟨hd,he,R,c,g⟩ := s
  obtain ⟨r',q,p,d',e',v,f⟩ := c _ (w.link_iff.mp g)
  obtain ⟨rfl,rfl⟩ := w.unpair.mp p
  obtain ⟨rfl,rfl⟩ := w.unpair.mp v
  simp only [slide, w.zero_iff, w.pair_iff, w.numeral_iff, w.read_iff] at f
  rcases f with f | ⟨rfl,x,y,b,rfl,rfl⟩ | ⟨k,i,x,rfl,rfl,rfl,rfl⟩ | ⟨k,t,x,a,b,rfl,rfl,rfl,rfl,l⟩
  · exact .inl f
  · exact .inr (.inl ⟨rfl,x,y,rfl⟩)
  · exact .inr (.inr (.inl ⟨i,rfl,rfl⟩))
  · exact .inr (.inr (.inr ⟨t,x,a,b,rfl,rfl,rfl,(w.pair_parts hd).2,(w.pair_parts he).2,R,c,l⟩))

theorem move_shift {x d : D} (hx : M.mem x h) (hd : M.mem d h) :
    Motion M.mem h w.zero d (w.pair x d) :=
  w.move_intro hd (w.pair_mem hx hd) (R := w.zero) (fun z hz => (w.empty_zero z hz).elim)
    (.inl ⟨w.empty_zero, x, w.paired _ _⟩)
theorem move_shift₂ {x y d : D} (hx : M.mem x h) (hy : M.mem y h) (hd : M.mem d h) :
    Motion M.mem h (w.num 1) d (w.pair x (w.pair y d)) :=
  w.move_intro hd (w.pair_mem hx (w.pair_mem hy hd)) (R := w.zero)
    (fun z hz => (w.empty_zero z hz).elim)
    (.inr (.inl ⟨w.numeral_iff.mpr rfl, x,y,_,w.paired _ _,w.paired _ _⟩))
theorem move_assign (i : D) {d : D} (hd : M.mem d h) :
    Motion M.mem h (w.pair (w.num 1) i) (w.pair (w.get i d) d) d :=
  w.move_intro (w.pair_mem (w.get_mem _ _) hd) hd (R := w.zero)
    (fun z hz => (w.empty_zero z hz).elim)
    (.inr (.inr (.inl ⟨_,_,_,w.paired _ _,w.numeral_iff.mpr rfl,w.paired _ _,w.reading i d⟩)))
theorem move_under {x d e r : D} (hx : M.mem x h) (s : Motion M.mem h r d e) :
    Motion M.mem h (w.pair (w.num 2) r) (w.pair x d) (w.pair x e) := by
  obtain ⟨hd,he,R,c,p⟩ := s
  exact w.move_intro (w.pair_mem hx hd) (w.pair_mem hx he) c
    (.inr (.inr (.inr ⟨_,_,_,_,_,w.paired _ _,w.numeral_iff.mpr rfl,
      w.paired _ _,w.paired _ _,p⟩)))
end World
end SetLogic

/-! Four environment transformations for renaming and six variable rules, valid also
at arbitrary nonstandard internal indices. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

private theorem one_not_zero : w.num 1 ≠ w.zero := w.nonzero _ _
private theorem two_not_zero : w.num 2 ≠ w.zero := w.nonzero _ _
private theorem no_one {a b : D} (z : a ≠ w.zero) : w.num 1 ≠ w.pair a b :=
  fun e => z (w.pair_inj.mp e).1.symm

theorem shift_case {d e : D} (s : Motion M.mem h w.zero d e) :
    ∃ x, e = w.pair x d := by
  rcases w.move_cases s with ⟨_,p⟩ | ⟨k,_⟩ | ⟨_,k,_⟩ | ⟨_,_,_,_,k,_⟩
  · exact p
  · exact (w.one_not_zero k.symm).elim
  · exact (w.nonzero _ _ k.symm).elim
  · exact (w.nonzero _ _ k.symm).elim

theorem shift₂_case {d e : D} (s : Motion M.mem h (w.num 1) d e) :
    ∃ x y, e = w.pair x (w.pair y d) := by
  rcases w.move_cases s with ⟨k,_⟩ | ⟨_,p⟩ | ⟨_,k,_⟩ | ⟨_,_,_,_,k,_⟩
  · exact (w.one_not_zero k).elim
  · exact p
  · exact (w.no_one w.one_not_zero k).elim
  · exact (w.no_one w.two_not_zero k).elim

theorem assign_case {i d e : D} (s : Motion M.mem h (w.pair (w.num 1) i) d e) :
    d = w.pair (w.get i e) e := by
  rcases w.move_cases s with ⟨k,_⟩ | ⟨k,_⟩ | ⟨_,k,p⟩ | ⟨_,_,_,_,k,_⟩
  · exact (w.nonzero _ _ k).elim
  · exact (w.no_one w.one_not_zero k.symm).elim
  · exact (w.pair_inj.mp k).2.symm ▸ p
  · have z := w.num_inj.mp (w.pair_inj.mp k).1
    cases z

theorem under_case {r d e : D} (s : Motion M.mem h (w.pair (w.num 2) r) d e) :
    ∃ x a b, M.mem x h ∧ d = w.pair x a ∧ e = w.pair x b ∧ Motion M.mem h r a b := by
  rcases w.move_cases s with ⟨k,_⟩ | ⟨k,_⟩ | ⟨_,k,_⟩ | ⟨t,x,a,b,k,rfl,rfl,p⟩
  · exact (w.nonzero _ _ k).elim
  · exact (w.no_one w.two_not_zero k.symm).elim
  · have z := w.num_inj.mp (w.pair_inj.mp k).1
    cases z
  · exact ⟨_,_,_,(w.pair_parts s.1).1,rfl,rfl,(w.pair_inj.mp k).2.symm ▸ p⟩

theorem moving {r i j d e : D} (p : Move M.mem h r i j) (s : Motion M.mem h r d e) :
    w.get i d = w.get j e :=
  w.read_iff.mp ((p d e s _).mpr (w.reading j e))

theorem move_var (i : D) : Move M.mem h w.zero i (w.next i) := by
  intro d e s
  obtain ⟨x,rfl⟩ := w.shift_case s
  simp only [w.read_iff, w.get_next i (w.pair_parts s.2.1).1 s.1, implies_true]

theorem move_var₂ (i : D) : Move M.mem h (w.num 1) i (w.next (w.next i)) := by
  intro d e s x
  obtain ⟨a,b,rfl⟩ := w.shift₂_case s
  obtain ⟨ha,hb⟩ := w.pair_parts s.2.1
  rw [w.read_iff, w.read_iff, w.get_next _ ha hb, w.get_next _ (w.pair_parts hb).1 s.1]

theorem move_head (i : D) : Move M.mem h (w.pair (w.num 1) i) w.zero i := by
  intro d e s x
  rw [w.assign_case s, w.read_iff, w.read_iff, w.get_zero (w.get_mem _ _) s.2.1]

theorem move_tail (i j : D) : Move M.mem h (w.pair (w.num 1) i) (w.next j) j := by
  intro d e s x
  rw [w.assign_case s, w.read_iff, w.read_iff, w.get_next _ (w.get_mem _ _) s.2.1]

theorem move_bound (r : D) : Move M.mem h (w.pair (w.num 2) r) w.zero w.zero := by
  intro d e s x
  obtain ⟨a,b,c,ha,rfl,rfl,p⟩ := w.under_case s
  rw [w.read_iff, w.read_iff, w.get_zero ha p.1, w.get_zero ha p.2.1]

theorem move_step {r i j : D} (v : Move M.mem h r i j) :
    Move M.mem h (w.pair (w.num 2) r) (w.next i) (w.next j) := by
  intro d e s x
  obtain ⟨a,b,c,ha,rfl,rfl,p⟩ := w.under_case s
  rw [w.read_iff, w.read_iff, w.get_next _ ha p.1, w.get_next _ ha p.2.1, w.moving v p]

end World
end SetLogic

/-! Action of duality and renaming on internal truth. Under a quantifier push the same
object onto both environments. -/
namespace SetLogic
open Seven.Graph Seven.Recode Truth
variable {D : Type} {M : Model D} {h : D}

namespace World
variable {assumptions : Prop} [checking : CheckingTheory M assumptions] (w : World M h assumptions)
include w

theorem dual_mem (a b : D) :
    Dual M.mem h (w.tag 0 a b) (w.tag 1 a b) := by
  intro d hd
  rw [w.nmem_iff hd, w.mem_iff hd]

theorem dual_nmem (a b : D) :
    Dual M.mem h (w.tag 1 a b) (w.tag 0 a b) := by
  intro d hd
  rw [w.mem_iff hd, w.nmem_iff hd]
  simp

theorem dual_ad (a : D) :
    Dual M.mem h (w.tag 8 a w.zero) (w.tag 9 a w.zero) := by
  intro d hd
  rw [w.eval_nad hd, w.eval_ad hd]
  simp

theorem dual_nad (a : D) :
    Dual M.mem h (w.tag 9 a w.zero) (w.tag 8 a w.zero) := by
  intro d hd
  rw [w.eval_ad hd, w.eval_nad hd]
  simp

theorem dual_both {a b u v : D} (p : Dual M.mem h a u) (q : Dual M.mem h b v) :
    Dual M.mem h (w.tag 2 a b) (w.tag 3 u v) := by
  intro d hd
  rw [w.eval_or hd, w.eval_and hd, p d hd, q d hd]
  by_cases ha : Eval M.mem h a d <;> simp [ha]

theorem dual_either {a b u v : D} (p : Dual M.mem h a u) (q : Dual M.mem h b v) :
    Dual M.mem h (w.tag 3 a b) (w.tag 2 u v) := by
  intro d hd
  rw [w.eval_and hd, w.eval_or hd, p d hd, q d hd]
  simp

theorem dual_all {a u : D} (p : Dual M.mem h a u) :
    Dual M.mem h (w.tag 6 a w.zero) (w.tag 7 u w.zero) := by
  intro d hd
  rw [w.eval_ex hd, w.eval_all hd]
  constructor
  · rintro ⟨x,hx,f⟩ g
    exact (p _ (w.pair_mem hx hd)).mp f (g x hx)
  · intro f
    apply Classical.byContradiction
    intro l
    apply f
    intro x hx
    apply Classical.byContradiction
    intro m
    exact l ⟨x,hx,(p _ (w.pair_mem hx hd)).mpr m⟩

theorem dual_ex {a u : D} (p : Dual M.mem h a u) :
    Dual M.mem h (w.tag 7 a w.zero) (w.tag 6 u w.zero) := by
  intro d hd
  rw [w.eval_all hd, w.eval_ex hd]
  constructor
  · rintro f ⟨x,hx,g⟩
    exact (p _ (w.pair_mem hx hd)).mp (f x hx) g
  · intro f x hx
    exact (p _ (w.pair_mem hx hd)).mpr fun g => f ⟨x,hx,g⟩

theorem rename_mem {r a b u v : D} (p : Move M.mem h r a u) (q : Move M.mem h r b v) :
    Rename M.mem h r (w.tag 0 a b) (w.tag 0 u v) := by
  intro d e s
  rw [w.mem_iff s.1, w.mem_iff s.2.1, w.moving p s, w.moving q s]

theorem rename_nmem {r a b u v : D} (p : Move M.mem h r a u) (q : Move M.mem h r b v) :
    Rename M.mem h r (w.tag 1 a b) (w.tag 1 u v) := by
  intro d e s
  rw [w.nmem_iff s.1, w.nmem_iff s.2.1, w.moving p s, w.moving q s]

theorem rename_ad {r a u : D} (_p : Move M.mem h r a u) :
    Rename M.mem h r (w.tag 8 a w.zero) (w.tag 8 u w.zero) := by
  intro d e s
  rw [w.eval_ad s.1, w.eval_ad s.2.1]

theorem rename_nad {r a u : D} (_p : Move M.mem h r a u) :
    Rename M.mem h r (w.tag 9 a w.zero) (w.tag 9 u w.zero) := by
  intro d e s
  rw [w.eval_nad s.1, w.eval_nad s.2.1]

theorem rename_both {r a b u v : D} (p : Rename M.mem h r a u) (q : Rename M.mem h r b v) :
    Rename M.mem h r (w.tag 2 a b) (w.tag 2 u v) := by
  intro d e s
  rw [w.eval_and s.1, w.eval_and s.2.1, p d e s, q d e s]

theorem rename_either {r a b u v : D} (p : Rename M.mem h r a u) (q : Rename M.mem h r b v) :
    Rename M.mem h r (w.tag 3 a b) (w.tag 3 u v) := by
  intro d e s
  rw [w.eval_or s.1, w.eval_or s.2.1, p d e s, q d e s]

theorem rename_all {r a u : D} (p : Rename M.mem h (w.pair (w.num 2) r) a u) :
    Rename M.mem h r (w.tag 6 a w.zero) (w.tag 6 u w.zero) := by
  intro d e s
  rw [w.eval_all s.1, w.eval_all s.2.1]
  exact ⟨fun f x hx => (p _ _ (w.move_under hx s)).mp (f x hx),
    fun f x hx => (p _ _ (w.move_under hx s)).mpr (f x hx)⟩

theorem rename_ex {r a u : D} (p : Rename M.mem h (w.pair (w.num 2) r) a u) :
    Rename M.mem h r (w.tag 7 a w.zero) (w.tag 7 u w.zero) := by
  intro d e s
  rw [w.eval_ex s.1, w.eval_ex s.2.1]
  constructor
  · rintro ⟨x,hx,v⟩
    exact ⟨x,hx,(p _ _ (w.move_under hx s)).mp v⟩
  · rintro ⟨x,hx,v⟩
    exact ⟨x,hx,(p _ _ (w.move_under hx s)).mpr v⟩

end World
end SetLogic

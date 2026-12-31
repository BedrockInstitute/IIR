module

public import IIR.Upper.Syntax

@[expose] public section

set_option autoImplicit false

/-! Only the index domain and signature enter the carrier key. The constructor retains
its entire input value. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

theorem fam_end {m : Machine A} (h : m.Exact) (p z : A) :
    m.ap (two₁ m (tag m 7) p) z = some (Table.family m p z) := by
  rw [two_end h]
  exact tag_at ..

def introCore : Shape → A
  | .plain => m.k₁ m.identity
  | .indexed _ => m.k₁ (m.k₁ m.identity)

def intro (s : Shape) := dropIO m s (introCore m s)

theorem intro_signature (k : Nat) (t : A) :
    m.ap (introCore m (.indexed k)) t = some (m.k₁ m.identity) := m.kxy ..
theorem intro_index (z : A) : m.ap (m.k₁ m.identity) z = some m.identity := m.kxy ..
theorem intro_plain (t : A) :
    m.ap (introCore m .plain) t = some m.identity := m.kxy ..
theorem intro_end (v : A) : m.ap m.identity v = some v := m.identical _

end IIR.Realize

/-! Delay the recursive call of a numerical program. Forming the closure leaves the
body unevaluated. Both sides of the recursion law are partial applications, so the
equation alone guarantees no return value. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def after (x y : A) := m.s₂ (m.thenRun (m.thenRun y m.k) m.s) x

theorem after_at {m : Machine A} {x y r a b : A}
    (u : m.ap x r = some a) (v : m.ap y r = some b) :
    m.ap (after m x y) r = some (m.thenRun a b) := by
  have i := m.sxyz (m.kxy m.k r) v (m.kx b)
  have j := m.sxyz (m.kxy m.s r) i (m.sx _)
  exact m.sxyz j u (m.sxy ..)

def makePair := after m (m.k₁ m.identity) m.join
def diagonal := after m (makePair m) m.identity
def prepare := m.push (m.thenRun m.left (diagonal m)) m.right
def driver (g : A) := m.thenRun (prepare m) g
def loop (g : A) := m.curry (driver m g) (driver m g)
def makeLoop := m.thenRun (after m (m.k₁ (prepare m)) m.identity) (diagonal m)

theorem makePair_at (f : A) :
    m.ap (makePair m) f = some (m.abstractPair f) :=
  after_at (m.kxy ..) (m.mkx _)

theorem diagonal_at (f : A) :
    m.ap (diagonal m) f = some (m.curry f f) :=
  after_at (makePair_at ..) (m.identical _)

theorem prepare_at (f x : A) :
    m.ap (prepare m) (m.pair f x) = some (m.pair (m.curry f f) x) := by
  have a := m.sxyz (m.kxy (diagonal m) _) (m.fst f x) (diagonal_at ..)
  have b := m.sxyz (m.kxy m.join _) a (m.mkx _)
  exact m.sxyz b (m.snd ..) (m.mkxy ..)

theorem makeLoop_at (g : A) : m.ap (makeLoop m) g = some (loop m g) := by
  have a := after_at (m.kxy (prepare m) g) (m.identical _)
  exact m.sxyz (m.kxy ..) a (diagonal_at ..)

theorem loop_at {m : Machine A} (h : m.Exact) (g x : A) :
    m.ap (loop m g) x = m.ap g (m.pair (loop m g) x) := by
  rw [loop,h.curried,driver,h.seq,prepare_at]
  rfl

def tie (body : A) := m.thenRun (m.close body) (makeLoop m)
def tied (body r : A) := loop m (m.curry body r)

theorem tie_at (body r : A) : m.ap (tie m body) r = some (tied m body r) :=
  m.sxyz (m.kxy ..) (m.closure ..) (makeLoop_at ..)

theorem tied_at {m : Machine A} (h : m.Exact) (body r x : A) :
    m.ap (tied m body r) x = m.ap body (m.pair r (m.pair (tied m body r) x)) := by
  rw [tied,loop_at h,h.curried]

end IIR.Realize

/-! Dispatch evaluates only the selected signature branch. The payload may carry
further arguments. Use q to read the tag in the current environment. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def choose (q u v : A) := m.s₂ (m.thenRun q (m.test₂ u v)) m.identity
def dispatch (q u v w : A) := choose m q u (choose m (m.thenRun q m.pred) v w)

variable {m} (h : m.Exact) {q r : A}
include h

theorem choose_zero (e : m.ap q r = some m.zero) (u v : A) :
    m.ap (choose m q u v) r = m.ap u r := by
  rw [choose,h.apply,h.seq,e,Option.bind_some,m.zcase,m.identical]
  rfl

theorem choose_succ (n : A) (e : m.ap q r = some (m.succ n)) (u v : A) :
    m.ap (choose m q u v) r = m.ap v r := by
  rw [choose,h.apply,h.seq,e,Option.bind_some,m.scase,m.identical]
  rfl

theorem dispatch_stop (e : m.ap q r = some (Table.label m 0)) (u v w : A) :
    m.ap (dispatch m q u v w) r = m.ap u r := choose_zero h e .. 

theorem dispatch_arg (e : m.ap q r = some (Table.label m 1)) (u v w : A) :
    m.ap (dispatch m q u v w) r = m.ap v r := by
  rw [dispatch,choose_succ h m.zero e]
  apply choose_zero h
  rw [h.seq,e,Option.bind_some]
  exact m.dec _

theorem dispatch_rec (e : m.ap q r = some (Table.label m 2)) (u v w : A) :
    m.ap (dispatch m q u v w) r = m.ap w r := by
  rw [dispatch,choose_succ h (m.succ m.zero) e]
  apply choose_succ h m.zero
  rw [h.seq,e,Option.bind_some]
  exact m.dec _

end IIR.Realize

/-! The fold program reads the three algebras and the unchanged recursive address from
the environment. The delayed h runs the signature continuation before invoking the
same fold. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def delay (f b : A) := m.thenRun b f
theorem delay_at {m : Machine A} (h : m.Exact) (f b x : A) :
    m.ap (delay m f b) x = (m.ap b x).bind (m.ap f) := h.seq ..

def give (t : Option A) (x : A) := t.bind fun g => m.ap g x
theorem call_value (t : Option A) (x : A) :
    m.call t (some x) = give m t x := rfl
theorem call_first (t x : A) :
    m.call (some t) (some x) = m.ap t x := rfl

theorem give_some (g x : A) : give m (some g) x = m.ap g x := rfl

theorem after_run {m : Machine A} (h : m.Exact) (a b r : A) :
    m.ap (after m a b) r =
      (m.ap b r).bind (fun y => (m.ap a r).map (fun x => delay m y x)) := by
  rw [after,h.apply,h.seq,h.seq]
  cases m.ap b r with
  | none => rfl
  | some y =>
    simp only [Option.bind_some,m.kx,m.sx]
    cases m.ap a r with
    | none => rfl
    | some x => exact m.sxy ..

namespace Arms
def algebra (i s d : A) := m.pair i (m.pair s d)
def env (i s d f t : A) := m.pair (algebra m i s d) (m.pair f t)
def kind := m.thenRun (m.thenRun m.right m.right) m.left
def payload := m.thenRun (m.thenRun m.right m.right) m.right
def first := m.thenRun (payload m) m.left
def last := m.thenRun (payload m) m.right
def idx := m.thenRun (last m) m.left
def tail := m.thenRun (last m) m.right
def functor := m.thenRun m.right m.left
def stopAlg := m.thenRun m.left m.left
def argAlg := m.thenRun (m.thenRun m.left m.right) m.left
def recAlg := m.thenRun (m.thenRun m.left m.right) m.right

def onStop : Shape → A
  | .plain => m.s₂ (stopAlg m) (last m)
  | .indexed _ => m.s₂ (m.s₂ (stopAlg m) (first m)) (last m)
def onArg := m.s₂ (m.s₂ (m.s₂ (argAlg m) (first m)) (last m))
  (after m (last m) (functor m))
def onRec : Shape → A
  | .plain => m.s₂ (m.s₂ (m.s₂ (recAlg m) (first m)) (tail m))
      (after m (tail m) (functor m))
  | .indexed _ => m.s₂ (m.s₂ (m.s₂ (m.s₂ (recAlg m) (first m)) (idx m)) (tail m))
      (after m (tail m) (functor m))
def body (p : Shape) := dispatch m (kind m) (onStop m p) (onArg m) (onRec m p)

variable (i s d f : A)
theorem kind_at (n : Nat) (x : A) :
    m.ap (kind m) (env m i s d f (Table.mark m n x)) = some (Table.label m n) :=
  m.sxyz (m.kxy ..) (m.sxyz (m.kxy ..) (m.snd ..) (m.snd ..)) (m.fst ..)

variable {m} (h : m.Exact)
include h
theorem plain_stop (z o : A) :
    m.ap (body m .plain) (env m i s d f (Table.stopAt m z o)) = m.ap i o := by
  rw [body,Table.stopAt,dispatch_stop h (kind_at m i s d f 0 (m.pair z o))]
  simp only [onStop,stopAlg,last,payload,h.apply,h.seq,env,algebra,Table.mark,
    m.fst,m.snd,Option.bind_some,call_first]

theorem indexed_stop (k : Nat) (z o : A) :
    m.ap (body m (.indexed k)) (env m i s d f (Table.stopAt m z o)) =
      give m (m.ap i z) o := by
  rw [body,Table.stopAt,dispatch_stop h (kind_at m i s d f 0 (m.pair z o))]
  simp only [onStop,stopAlg,first,last,payload,h.apply,h.seq,env,algebra,Table.mark,
    m.fst,m.snd,Option.bind_some,call_value,give_some]

theorem on_arg (p : Shape) (a b : A) :
    m.ap (body m p) (env m i s d f (Table.argAt m a b)) =
      give m (give m (m.ap s a) b) (delay m f b) := by
  rw [body,Table.argAt,dispatch_arg h (kind_at m i s d f 1 (m.pair a b))]
  simp only [onArg,argAlg,first,last,payload,functor,h.apply,h.seq,env,algebra,
    Table.mark,m.fst,m.snd,Option.bind_some,call_value,give_some,after_run h,Option.map_some]

theorem plain_rec (a j b : A) :
    m.ap (body m .plain) (env m i s d f (Table.recAt m a j b)) =
      give m (give m (m.ap d a) b) (delay m f b) := by
  rw [body,Table.recAt,dispatch_rec h (kind_at m i s d f 2 (m.pair a (m.pair j b)))]
  simp only [onRec,recAlg,first,tail,last,payload,functor,h.apply,h.seq,env,algebra,
    Table.mark,m.fst,m.snd,Option.bind_some,call_value,give_some,after_run h,Option.map_some]

theorem indexed_rec (k : Nat) (a j b : A) :
    m.ap (body m (.indexed k)) (env m i s d f (Table.recAt m a j b)) =
      give m (give m (give m (m.ap d a) j) b) (delay m f b) := by
  rw [body,Table.recAt,dispatch_rec h (kind_at m i s d f 2 (m.pair a (m.pair j b)))]
  simp only [onRec,recAlg,first,idx,tail,last,payload,functor,h.apply,h.seq,env,algebra,
    Table.mark,m.fst,m.snd,Option.bind_some,call_value,give_some,after_run h,Option.map_some]

end Arms

end IIR.Realize

/-! Signature folds for both argument counts take the signature last. All proper
partial applications are defined. The final result has the same definedness and value
as the algebra call. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def foldCore (p : Shape) := three m (tie m (Arms.body m p))
def fold (p : Shape) := dropIO m p (m.k₁ (foldCore m p))
def fold₁ (p : Shape) (i : A) := three₁ m (tie m (Arms.body m p)) i
def fold₂ (p : Shape) (i s : A) := three₂ m (tie m (Arms.body m p)) i s
def foldAt (p : Shape) (i s d : A) :=
  tied m (Arms.body m p) (Arms.algebra m i s d)

theorem fold_motive (p : Shape) (v : A) :
    m.ap (m.k₁ (foldCore m p)) v = some (foldCore m p) := m.kxy ..

theorem fold_stopAlg (p : Shape) (i : A) :
    m.ap (foldCore m p) i = some (fold₁ m p i) := three_at ..

theorem fold_argAlg (p : Shape) (i s : A) :
    m.ap (fold₁ m p i) s = some (fold₂ m p i s) := three_next ..

variable {m} (h : m.Exact)
include h

theorem fold_recAlg (p : Shape) (i s d : A) :
    m.ap (fold₂ m p i s) d = some (foldAt m p i s d) := by
  rw [fold₂,three_end h]
  exact tie_at ..

theorem fold_unroll (p : Shape) (i s d t : A) :
    m.ap (foldAt m p i s d) t =
      m.ap (Arms.body m p) (Arms.env m i s d (foldAt m p i s d) t) :=
  tied_at h ..

theorem fold_plain_stop (i s d z o : A) :
    m.ap (foldAt m .plain i s d) (Table.stopAt m z o) = m.ap i o := by
  rw [fold_unroll h]
  exact Arms.plain_stop i s d _ h z o

theorem fold_indexed_stop (k : Nat) (i s d z o : A) :
    m.ap (foldAt m (.indexed k) i s d) (Table.stopAt m z o) = give m (m.ap i z) o := by
  rw [fold_unroll h]
  exact Arms.indexed_stop i s d _ h k z o

theorem fold_arg (p : Shape) (i s d a b : A) :
    m.ap (foldAt m p i s d) (Table.argAt m a b) =
      give m (give m (m.ap s a) b) (delay m (foldAt m p i s d) b) := by
  rw [fold_unroll h]
  exact Arms.on_arg i s d _ h p a b

theorem fold_plain_rec (i s d a j b : A) :
    m.ap (foldAt m .plain i s d) (Table.recAt m a j b) =
      give m (give m (m.ap d a) b) (delay m (foldAt m .plain i s d) b) := by
  rw [fold_unroll h]
  exact Arms.plain_rec i s d _ h a j b

theorem fold_indexed_rec (k : Nat) (i s d a j b : A) :
    m.ap (foldAt m (.indexed k) i s d) (Table.recAt m a j b) =
      give m (give m (give m (m.ap d a) j) b) (delay m (foldAt m (.indexed k) i s d) b) := by
  rw [fold_unroll h]
  exact Arms.indexed_rec i s d _ h k a j b

end IIR.Realize

/-! Apply an argument list directly to the closed program. The ordinary list omits the
index, using a default only in the internal encoding. The final call may be undefined. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def send (f : A) (xs : List A) := xs.foldl (give m) (some f)
def atIx (p : Shape) (z : A) (xs : List A) : List A :=
  match p with
  | .plain => xs
  | .indexed _ => z :: xs

def indexOf (p : Shape) (z : A) := match p with
  | .plain => m.zero
  | .indexed _ => z

theorem send_at {m : Machine A} {g x f : A}
    (e : m.ap g x = some f) (xs : List A) :
    send m g (x :: xs) = send m f xs := by
  rw [send,List.foldl_cons,give_some,e]
  rfl

variable {m} (h : m.Exact)
include h

end IIR.Realize

/-! The program markedFam tags the shape. The syntax determines whether z follows the
parameters and S. The unmarked fam illustrates the risk of coincident codes. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def stampKey (n : Nat) := m.thenRun (tag m n) (two m (tag m 7))
def keyAt (n : Nat) (i : A) := two₁ m (stampKey m n) i
def plainAt := m.thenRun (keyAt m 0 (Table.pt m)) (fill m m.zero)
def markedFam : Shape → A
  | .plain => m.k₁ (plainAt m)
  | .indexed _ => m.thenRun (two m (stampKey m 1)) m.k

theorem markedFam_index (k : Nat) (i : A) :
    m.ap (markedFam m (.indexed k)) i = some (m.k₁ (keyAt m 1 i)) :=
  m.sxyz (m.kxy ..) (two_at ..) (m.kx _)

theorem markedFam_output (i o : A) :
    m.ap (m.k₁ (keyAt m 1 i)) o = some (keyAt m 1 i) := m.kxy ..

theorem markedFam_plain (o : A) :
    m.ap (markedFam m .plain) o = some (plainAt m) := m.kxy ..

variable {m} (h : m.Exact)
include h

theorem keyAt_next (n : Nat) (i t : A) :
    m.ap (keyAt m n i) t = some (two₁ m (tag m 7) (Table.mark m n (m.pair i t))) := by
  rw [keyAt,two_end h]
  exact m.sxyz (m.kxy ..) (tag_at ..) (two_at ..)

theorem markedFam_signature (i t : A) :
    m.ap (keyAt m 1 i) t = some (two₁ m (tag m 7) (Table.indexedKey m i t)) :=
  keyAt_next h ..

theorem markedFam_plain_end (t : A) :
    m.ap (plainAt m) t = some (Table.family m (Table.plainKey m t) m.zero) := by
  rw [plainAt,h.seq,keyAt_next h,Option.bind_some,fill_at h]
  exact fam_end h ..

end IIR.Realize

/-! Read the program and environment from a single argument to build an unevaluated
closure. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def leftOf (q : A) := m.thenRun q m.left
def rightOf (q : A) := m.thenRun q m.right
def hold (f r : A) := after m (m.thenRun r (makePair m)) f

variable {m} {q r p x y : A}
theorem read_left (e : m.ap q r = some (m.pair x y)) :
    m.ap (leftOf m q) r = some x :=
  m.sxyz (m.kxy ..) e (m.fst ..)

theorem read_right (e : m.ap q r = some (m.pair x y)) :
    m.ap (rightOf m q) r = some y :=
  m.sxyz (m.kxy ..) e (m.snd ..)

theorem hold_at (e : m.ap q r = some x) (f : m.ap p r = some y) :
    m.ap (hold m q p) r = some (m.curry x y) :=
  after_at (m.sxyz (m.kxy ..) f (makePair_at ..)) e

theorem push_at (e : m.ap q r = some x) (f : m.ap p r = some y) :
    m.ap (m.push q p) r = some (m.pair x y) :=
  m.sxyz (m.sxyz (m.kxy ..) e (m.mkx _)) f (m.mkxy ..)

theorem app_at (h : m.Exact) (e : m.ap q r = some x) (f : m.ap p r = some y) :
    m.ap (m.s₂ q p) r = m.ap x y := by
  rw [h.apply,e,f,call_first]

end IIR.Realize

/-! Decoding and induction hypotheses share the following environment. Traversing the
signature leaves root data r fixed while replacing the continuation signature and
payload together. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

namespace Inspect

def input (r t x : A) := m.pair (m.pair r t) x
def env (f r t x : A) := m.pair f (input m r t x)
def data := leftOf m (leftOf m m.right)
def current := rightOf m (leftOf m m.right)
def arg := rightOf m m.right
def first := leftOf m (arg m)
def last := rightOf m (arg m)
def kind := leftOf m (current m)
def content := rightOf m (current m)
def rest := rightOf m (content m)
def idx := leftOf m (rest m)
def tail := rightOf m (rest m)

def advance (b z : A) := m.s₂ m.left (m.push (m.push (data m) (m.s₂ b z)) (last m))
def next := advance m (rest m) (first m)

variable (f r t x : A)
theorem self_at : m.ap m.left (env m f r t x) = some f := m.fst ..

theorem data_at : m.ap (data m) (env m f r t x) = some r :=
  read_left (read_left (m.snd ..))

theorem current_at : m.ap (current m) (env m f r t x) = some t :=
  read_right (read_left (m.snd ..))

theorem arg_at : m.ap (arg m) (env m f r t x) = some x := read_right (m.snd ..)

theorem kind_at (n : Nat) (a : A) :
    m.ap (kind m) (env m f r (Table.mark m n a) x) = some (Table.label m n) :=
  read_left (current_at m f r (m.pair (Table.label m n) a) x)

theorem stop_at (i o : A) :
    m.ap (rest m) (env m f r (Table.stopAt m i o) x) = some o :=
  read_right (read_right (current_at m f r (m.pair (Table.label m 0) (m.pair i o)) x))

theorem arg_rest (a b : A) :
    m.ap (rest m) (env m f r (Table.argAt m a b) x) = some b :=
  read_right (read_right (current_at m f r (m.pair (Table.label m 1) (m.pair a b)) x))

theorem rec_rest (a j b : A) :
    m.ap (rest m) (env m f r (Table.recAt m a j b) x) = some (m.pair j b) :=
  read_right (read_right
    (current_at m f r (m.pair (Table.label m 2) (m.pair a (m.pair j b))) x))

variable {m f r t x}
theorem last_at (y : A) : m.ap (last m) (env m f r t (m.pair x y)) = some y :=
  read_right (arg_at m f r t (m.pair x y))

theorem first_at (y : A) : m.ap (first m) (env m f r t (m.pair x y)) = some x :=
  read_left (arg_at m f r t (m.pair x y))

theorem advance_at (h : m.Exact) {q p b z u y : A}
    (eq : m.ap q (env m f r t (m.pair x y)) = some b)
    (ep : m.ap p (env m f r t (m.pair x y)) = some z)
    (eb : m.ap b z = some u) :
    m.ap (advance m q p) (env m f r t (m.pair x y)) = m.ap f (input m r u y) :=
  app_at h (self_at ..)
    (push_at (push_at (data_at ..) (m.sxyz eq ep eb)) (last_at ..))

theorem next_at (h : m.Exact) (f r a y : A) {b u : A} (e : m.ap b x = some u) :
    m.ap (next m) (env m f r (Table.argAt m a b) (m.pair x y)) = m.ap f (input m r u y) :=
  advance_at h (arg_rest m f r (m.pair x y) a b) (first_at y) e

end Inspect

end IIR.Realize

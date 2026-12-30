import IIR.Upper.Part06

set_option autoImplicit false

section
/-! 对两种实参数量的签名折叠。签名作为最后一参。
全部部分应用有值，末端保持代数调用的部分值。 -/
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

end

section
/-! 直接从闭程序起算的实参列。普通版在列中不提供指标，
只有内部编码使用默认值。末项仍允许计算无结果。 -/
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

end

section
/-! 带形状标志的实际 fam。I、O、S 后是否继续取 z 由语法规约。
旧版 fam 只留作同码风险的对照。 -/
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

end

section
/-! 在一个实参中同时读取程序和环境，组成尚未执行的闭包。 -/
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

end

section
/-! 解码与归纳假设共享下面的环境。根数据 r 在沿签名取尾项时保持不变，
尾签名和载荷一起替换。 -/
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

end

section
/-! 一次分派的前向方程。分派对任意两个终止、递归处理程序成立。
普通字段分支直接求出下一签名。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

namespace Inspect
def engine (c d : A) := loop m (dispatch m (kind m) c (next m) d)
def read (c d r t : A) := m.curry (engine m c d) (m.pair r t)
def readRoot (c d : A) := m.thenRun (m.push m.identity m.identity) (m.close (engine m c d))

theorem root_at (c d r : A) :
    m.ap (readRoot m c d) r = some (read m c d r r) :=
  m.sxyz (m.kxy ..) (push_at (m.identical r) (m.identical r)) (m.closure ..)

variable {m} (h : m.Exact) (c d r : A)
include h

theorem enter (t x : A) :
    m.ap (read m c d r t) x = m.ap (dispatch m (kind m) c (next m) d)
      (env m (engine m c d) r t x) := by
  rw [read,h.curried,engine,loop_at h]
  rfl

theorem on_stop (i o x : A) :
    m.ap (read m c d r (Table.stopAt m i o)) x =
      m.ap c (env m (engine m c d) r (Table.stopAt m i o) x) := by
  rw [enter h,Table.stopAt,dispatch_stop h (kind_at m _ r x 0 (m.pair i o))]

theorem on_arg (a y : A) {b x u : A} (e : m.ap b x = some u) :
    m.ap (read m c d r (Table.argAt m a b)) (m.pair x y) = m.ap (read m c d r u) y := by
  rw [enter h,Table.argAt,dispatch_arg h (kind_at m _ r (m.pair x y) 1 (m.pair a b))]
  exact (next_at h _ r a y e).trans (h.curried ..).symm

theorem on_rec (a j b x : A) :
    m.ap (read m c d r (Table.recAt m a j b)) x =
      m.ap d (env m (engine m c d) r (Table.recAt m a j b) x) := by
  rw [enter h,Table.recAt,dispatch_rec h
    (kind_at m _ r x 2 (m.pair a (m.pair j b)))]

end Inspect

end IIR.Realize

end

section
/-! S 是固定根，t 是当前尾签名。V 的程序只组装闭包，
形成时不需要 f 在任何点有值。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

namespace Decode
open Inspect

def values := after m (first m) (hold m m.left (m.push (data m) (data m)))
def step := advance m (tail m) (values m)

theorem values_at (g s t f y : A) :
    m.ap (values m) (env m g s t (m.pair f y)) =
      some (delay m (m.curry g (m.pair s s)) f) :=
  after_at (first_at y) (hold_at (self_at ..) (push_at (data_at ..) (data_at ..)))

end Decode

def F (S t : A) := Inspect.read m (Inspect.rest m) (Decode.step m) S t
def D (S : A) := F m S S
def V (S f : A) := delay m (D m S) f

def pF := m.close (Inspect.engine m (Inspect.rest m) (Decode.step m))
def pD := Inspect.readRoot m (Inspect.rest m) (Decode.step m)
def pV := after m m.right (m.thenRun m.left (pD m))

theorem pF_at (S t : A) :
    m.ap (pF m) (m.pair S t) = some (F m S t) := m.closure ..

theorem pD_at (S : A) :
    m.ap (pD m) S = some (D m S) := Inspect.root_at ..

theorem pV_at (S f : A) :
    m.ap (pV m) (m.pair S f) = some (V m S f) :=
  after_at (m.snd ..) (m.sxyz (m.kxy ..) (m.fst ..) (pD_at ..))

variable {m} (h : m.Exact)
include h

theorem V_run (S f e : A) :
    m.ap (V m S f) e = (m.ap f e).bind (m.ap (D m S)) := delay_at h ..

theorem V_at (S : A) {f e x : A} (eq : m.ap f e = some x) :
    m.ap (V m S f) e = m.ap (D m S) x := by
  rw [V_run h,eq,Option.bind_some]

theorem F_stop (S i o x : A) :
    m.ap (F m S (Table.stopAt m i o)) x = some o := by
  rw [F,Inspect.on_stop h]
  exact Inspect.stop_at ..

theorem F_arg (S a y : A) {x b u : A} (eq : m.ap b x = some u) :
    m.ap (F m S (Table.argAt m a b)) (m.pair x y) = m.ap (F m S u) y :=
  Inspect.on_arg h _ _ _ _ _ eq

theorem F_rec (S a j y : A) {f b u : A} (eq : m.ap b (V m S f) = some u) :
    m.ap (F m S (Table.recAt m a j b)) (m.pair f y) = m.ap (F m S u) y := by
  rw [F,Inspect.on_rec h]
  exact (Inspect.advance_at h (read_right (Inspect.rec_rest m _ S (m.pair f y) a j b))
    (Decode.values_at ..) eq).trans (h.curried ..).symm

end IIR.Realize

end

section
/-! 成功方向只使用一次签名续项。反查也成立，
若解码成功，则该次续项必有返回。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def outCore : Shape → A
  | .plain => pD m
  | .indexed _ => m.thenRun (pD m) m.k

def out (p : Shape) := dropIO m p (outCore m p)

theorem out_plain (S : A) : m.ap (outCore m .plain) S = some (D m S) := pD_at ..
theorem out_index (k : Nat) (S : A) :
    m.ap (outCore m (.indexed k)) S = some (m.k₁ (D m S)) :=
  m.sxyz (m.kxy ..) (pD_at ..) (m.kx _)
theorem out_end (S z : A) :
    m.ap (m.k₁ (D m S)) z = some (D m S) := m.kxy ..

variable {m} (h : m.Exact)
include h

namespace Inspect
theorem advance_run {f r t x q p b z y : A}
    (eq : m.ap q (env m f r t (m.pair x y)) = some b)
    (ep : m.ap p (env m f r t (m.pair x y)) = some z) :
    m.ap (advance m q p) (env m f r t (m.pair x y)) =
      (m.ap b z).bind fun u => m.ap (m.curry f (m.pair r u)) y := by
  cases e : m.ap b z with
  | some u => exact (advance_at h eq ep e).trans (h.curried ..).symm
  | none =>
    rw [advance,h.apply,h.push,h.push,app_at h eq ep,e,data_at,self_at]
    rfl
end Inspect

end IIR.Realize

end

section
/-! 递归假设程序 J。给定 g、j、f 三个实际码后即可形成闭包，
只有再给实参 e 时才运行 j e、g (j e) 和 f e。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def J (g j f : A) := m.s₂ (delay m g j) f
def packJ (g j f : A) := m.s₂ (m.thenRun (after m j g) m.s) f

theorem packJ_at {m : Machine A} {g j f q r t x : A}
    (a : m.ap q x = some g) (b : m.ap r x = some j) (c : m.ap t x = some f) :
    m.ap (packJ m q r t) x = some (J m g j f) :=
  m.sxyz (m.sxyz (m.kxy ..) (after_at b a) (m.sx _)) c (m.sxy ..)

variable {m} (h : m.Exact)
include h

theorem J_run (g j f e : A) :
    m.ap (J m g j f) e = m.call ((m.ap j e).bind (m.ap g)) (m.ap f e) := by
  rw [J,h.apply,delay_at h]

theorem J_at {g j f e z k x : A} (i : m.ap j e = some z) (b : m.ap g z = some k)
    (v : m.ap f e = some x) : m.ap (J m g j f) e = m.ap k x := by
  rw [J_run h,i,Option.bind_some,b,v,call_first]

theorem J_more {g j f e z k x y : A} (i : m.ap j e = some z)
    (b : m.ap g z = some k) (v : m.ap f e = some x) (t : m.ap k x = some y) :
    m.ap (J m g j f) e = some y := (J_at h i b v).trans t

end IIR.Realize

end

section
/-! W 从实际载荷收集全部归纳假设。签名递归分支同时保留
延迟的子解码 V 和延迟的消去 J，前者只喂给签名续项。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

namespace Gather
open Inspect

def values := m.thenRun (m.push (leftOf m (data m)) (first m)) (pV m)
def below := packJ m (rightOf m (data m)) (idx m) (first m)
def suffix := advance m (tail m) (values m)
def step := m.push (below m) (suffix m)

theorem values_at (r S g t f x : A) :
    m.ap (values m) (env m r (m.pair S g) t (m.pair f x)) = some (V m S f) :=
  m.sxyz (m.kxy ..)
    (push_at (read_left (data_at m r (m.pair S g) t (m.pair f x))) (first_at x))
    (pV_at ..)

theorem below_at (r S g a j b f x : A) :
    m.ap (below m) (env m r (m.pair S g) (Table.recAt m a j b) (m.pair f x)) =
      some (J m g j f) :=
  packJ_at (read_right (data_at m r (m.pair S g) _ _))
    (read_left (rec_rest m r _ (m.pair f x) a j b)) (first_at x)

end Gather

def W (S g t : A) :=
  Inspect.read m (m.k₁ m.zero) (Gather.step m) (m.pair S g) t
def pW := m.close (Inspect.engine m (m.k₁ m.zero) (Gather.step m))
theorem pW_at (S g t : A) : m.ap (pW m) (m.pair (m.pair S g) t) = some (W m S g t) :=
  m.closure ..

variable {m} (h : m.Exact)
include h

theorem W_stop (S g i o x : A) :
    m.ap (W m S g (Table.stopAt m i o)) x = some m.zero := by
  rw [W,Inspect.on_stop h]
  exact m.kxy ..

theorem W_arg (S g a y : A) {x b u : A} (eq : m.ap b x = some u) :
    m.ap (W m S g (Table.argAt m a b)) (m.pair x y) = m.ap (W m S g u) y :=
  Inspect.on_arg h _ _ _ _ _ eq

theorem W_rec_run (S g a j f b y : A) :
    m.ap (W m S g (Table.recAt m a j b)) (m.pair f y) =
      ((m.ap b (V m S f)).bind (fun u => m.ap (W m S g u) y)).map
        (m.pair (J m g j f)) := by
  rw [W,Inspect.on_rec h,Gather.step,h.push,Gather.below_at,Gather.suffix,Inspect.tail,
    Inspect.advance_run h
      (read_right (Inspect.rec_rest m _ (m.pair S g) (m.pair f y) a j b))
      (Gather.values_at ..)]
  rfl

theorem W_rec (S g a j y : A) {f b u : A} (eq : m.ap b (V m S f) = some u) :
    m.ap (W m S g (Table.recAt m a j b)) (m.pair f y) =
      (m.ap (W m S g u) y).map (m.pair (J m g j f)) := by
  rw [W_rec_run h,eq,Option.bind_some]

theorem W_more (S g a j y : A) {f b u w : A} (eq : m.ap b (V m S f) = some u)
    (t : m.ap (W m S g u) y = some w) :
    m.ap (W m S g (Table.recAt m a j b)) (m.pair f y) =
      some (m.pair (J m g j f) w) := by
  rw [W_rec h S g a j y eq,t,Option.map_some]

end IIR.Realize

end

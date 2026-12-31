module

public import IIR.Upper.IndexedSignatures

@[expose] public section

set_option autoImplicit false

/-! The forward equation for one dispatch step works with arbitrary terminal and
recursive handlers. The ordinary field branch computes the next signature directly. -/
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

/-! S is the fixed root and t the current continuation signature. The program V only
builds a closure, so it needs no value of f at formation time. -/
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

/-! The forward computation uses one signature continuation. Conversely, successful
decoding implies that the continuation returned a value. -/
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

/-! The induction hypothesis program J forms a closure from the three codes g, j and
f. Only a further argument e triggers evaluation of j e, g (j e) and f e. -/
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

/-! W collects all induction hypotheses from the payload. At a recursive field it
retains both the delayed child decoder V and the delayed eliminator J. Only V is
passed to the signature continuation. -/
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

/-! The eliminator body receives the uncalled core, the root, the algebra and the
actual index. It builds a closure for G and passes it to W. Each z first yields the
program G₁. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

namespace Eliminate

def self := hold m m.left (leftOf m m.right)
def table := m.thenRun
  (m.push (m.push (Inspect.data m) (self m)) (Inspect.data m)) (pW m)
def action := m.s₂ (Inspect.current m) (Inspect.arg m)
def body := m.s₂ (m.s₂ (m.thenRun m.left (action m)) m.right)
                  (m.s₂ (m.thenRun m.left (table m)) m.right)

def kernel := loop m (m.close (body m))

end Eliminate

def G (S H : A) := m.curry (Eliminate.kernel m) (m.pair S H)
def G₁ (S H z : A) :=
  m.curry (Eliminate.body m) (Inspect.env m (Eliminate.kernel m) S H z)
def pG := m.close (Eliminate.kernel m)

theorem pG_at (S H : A) : m.ap (pG m) (m.pair S H) = some (G m S H) := m.closure ..

namespace Eliminate

theorem self_at (S H z : A) :
    m.ap (self m) (Inspect.env m (kernel m) S H z) = some (G m S H) :=
  hold_at (Inspect.self_at ..) (read_left (m.snd (kernel m) (m.pair (m.pair S H) z)))

theorem table_at (S H z : A) :
    m.ap (table m) (Inspect.env m (kernel m) S H z) = some (W m S (G m S H) S) :=
  m.sxyz (m.kxy ..)
    (push_at (push_at (Inspect.data_at ..) (self_at ..)) (Inspect.data_at ..)) (pW_at ..)

theorem action_run {m : Machine A} (h : m.Exact) (S H z : A) :
    m.ap (action m) (Inspect.env m (kernel m) S H z) = m.ap H z :=
  app_at h (Inspect.current_at ..) (Inspect.arg_at ..)

end Eliminate

variable {m} (h : m.Exact)
include h

theorem G_at (S H z : A) : m.ap (G m S H) z = some (G₁ m S H z) := by
  rw [G,h.curried,Eliminate.kernel,loop_at h,m.closure]
  rfl

theorem G_run (S H z x : A) : m.ap (G₁ m S H z) x =
    m.call (give m (m.ap H z) x) (m.ap (W m S (G m S H) S) x) := by
  rw [G₁,h.curried,Eliminate.body,h.apply,h.apply,h.seq,m.fst,Option.bind_some,
      Eliminate.action_run h,m.snd,call_value,h.apply,h.seq,m.fst,Option.bind_some,
      Eliminate.table_at,m.snd,call_first]

theorem G_end {S H z x u k w : A} (s : m.ap H z = some u) (t : m.ap u x = some k)
    (e : m.ap (W m S (G m S H) S) x = some w) :
    m.ap (G₁ m S H z) x = m.ap k w := by
  rw [G_run h,s,give_some,t,e,call_first]

end IIR.Realize

/-! After S the eliminator takes the motive and algebra. The ordinary program builds
the constant lift and zero index internally, while the indexed program waits for z as
required by its calling convention. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def handler : Shape → A → A
  | .plain, b => m.k₁ b
  | .indexed _, b => b

def elimAction : Shape → A
  | .plain => m.thenRun (m.push m.left (m.thenRun m.right m.k))
      (m.thenRun (pG m) (fill m m.zero))
  | .indexed _ => pG m

def elimCore (p : Shape) := m.thenRun (two m (elimAction m p)) m.k
def elimAt (p : Shape) (S : A) := two₁ m (elimAction m p) S
def elim (p : Shape) := dropIO m p (elimCore m p)

theorem elim_signature (p : Shape) (S : A) :
    m.ap (elimCore m p) S = some (m.k₁ (elimAt m p S)) :=
  m.sxyz (m.kxy ..) (two_at ..) (m.kx _)

theorem elim_motive (p : Shape) (S P : A) :
    m.ap (m.k₁ (elimAt m p S)) P = some (elimAt m p S) := m.kxy ..

variable {m} (h : m.Exact)
include h

theorem elim_indexed (k : Nat) (S b : A) :
    m.ap (elimAt m (.indexed k) S) b = some (G m S b) := by
  rw [elimAt,two_end h,elimAction,pG_at]

theorem elim_plain (S b : A) :
    m.ap (elimAt m .plain S) b = some (G₁ m S (m.k₁ b) m.zero) := by
  rw [elimAt,two_end h,elimAction,h.seq,h.push,h.seq,m.fst,m.snd,Option.bind_some,m.kx]
  change m.ap (m.thenRun (pG m) (fill m m.zero)) (m.pair S (m.k₁ b)) = _
  rw [h.seq,pG_at,Option.bind_some,fill_at h,G_at h]

end IIR.Realize

/-! Assign a closed program to each object constant. Universes and Π-types use the
tags of the address table. These definitions specify computation, leaving preservation
of relations to separate proofs. -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

def code : Symbol → A
  | .sigma _ _ => sigma m
  | .pair _ _ => pair m
  | .fst _ _ => fst m
  | .snd _ _ => snd m
  | .unit _ => unit m
  | .star _ => star m
  | .bool => bool m
  | .yes => yes m
  | .no => no m
  | .cases _ => cases m
  | .eq _ => eq m
  | .refl _ => refl m
  | .path _ _ => path m
  | .sig r => sig m r.i r.shape
  | .stop r => stop m r.shape
  | .arg r => arg m r.shape
  | .recField r => recField m r.shape
  | .fold r _ => fold m r.shape
  | .fam r => markedFam m r.shape
  | .intro r => intro m r.shape
  | .out r => out m r.shape
  | .elim r _ => elim m r.shape

def language : Language A where
  toMachine := m
  univ := Table.tower m
  piTag := Table.label m 1
  sym := code m

theorem closed (s : Symbol) (r : A) :
    (language m).eval (.const s) r = some (code m s) := (language m).decl ..

variable {m} (h : m.Exact)
include h

theorem eval_app (r : A) (t u : Expr) :
    (language m).eval (.app t u) r =
      m.call ((language m).eval t r) ((language m).eval u r) :=
  Language.app (L := language m) h t u r

end IIR.Realize

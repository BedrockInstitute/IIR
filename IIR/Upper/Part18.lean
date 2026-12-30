import IIR.Upper.Part17

set_option autoImplicit false

section
/-! 读回条件只看实际签名、数字唯一性和每一真实前驱的实参。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table
variable {T S G : Predicate A} {N R : Relation A} {p : Key A}
variable {x y z u i j l r b a o k t : A}

structure Fits (m : Machine A) (T : Predicate A) (N R : Relation A) (p : Key A) : Prop where
  unique : ∀ {i j x}, N i x → N j x → i = j
  index : Q m T p.index = Counting.Same N
  form : ∃ b, p.root = argAt m p.index b ∧
    ∀ x i, N i x → ∃ a j c, m.ap b x = some (recAt m a j c) ∧
      Lists m T N R a j i ∧ ∀ u, m.ap c u = some (stopAt m x m.zero)

theorem lastField (d : Extends m S T) (v : PayStep m S p (stopAt m i o) z x y) :
    Q m T p.index i z := by
  rcases v with ⟨u,w,e,k,_⟩|⟨u,w,s,f,t,_,_,e,_⟩
  · obtain ⟨rfl,rfl⟩ := (show i = u ∧ o = w by simpa [stopAt,markEq,pairEq] using e)
    exact d.grows k
  simp [Field,stopAt,argAt,recAt,markEq] at e

theorem recursiveField (v : PayStep m S p (recAt m a j b) z x y) :
    Has m S a ∧ ∃ f g u w t, Many m S (Node m S p) a j f g ∧
      m.ap b (Realize.V m p.root f) = some t ∧ Pay m S p t z u w := by
  rcases v with ⟨u,w,e,_⟩|⟨f,g,u,w,t,_,_,e,k⟩
  · simp [stopAt,recAt,markEq] at e
  simp [Field,argAt,recAt,markEq,pairEq,and_assoc] at e
  exact ⟨e.1,f,g,u,w,t,e.2.1,e.2.2,k⟩

theorem ordinaryField (v : PayStep m S p (argAt m a b) z x y) :
    ∃ f g u w t, Q m S a f g ∧ m.ap b f = some t ∧ Pay m S p t z u w := by
  rcases v with ⟨u,w,e,_⟩|⟨f,g,u,w,t,_,_,e,k⟩
  · simp [stopAt,argAt,markEq] at e
  simp [Field,argAt,recAt,markEq,pairEq,and_assoc] at e
  exact ⟨f,g,u,w,t,e.2.1,e.2.2,k⟩

end
end Access

end IIR

end

section
/-! 充足性通过真实分枝域从末表退到早表。由此在一个给定的进步集内读回所有被构造的节点。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Table
variable {T S G : Predicate A} {N R : Relation A} {p : Key A}
variable {x y z u i j l r b a o k t : A}

namespace Fits
variable (c : Fits m T N R p) (d : Extends m S T)
variable (ih : Covers m S p (certifies m T N R G p))
include c

theorem change (e : Q m T p.index x z) (u : Good N G x) : Good N G z := by
  rw [c.index] at e
  obtain ⟨i,b,h⟩ := e
  intro j t
  exact c.unique h t ▸ u _ b

include d ih

theorem move (v : NodeStep m S p z x y) : Good N G z := by
  rcases v with e|e|⟨u,e,_⟩|⟨u,w,e⟩
  · exact (ih.2.1 _ _ _ _ e).1 rfl
  · exact ih.2.2 _ _ _ e
  · exact ih.2.2 _ _ _ e
  exact c.change (d.grows w) (ih.2.2 _ _ _ e)

theorem take (v : PayStep m S p p.root z x y) : Good N G z := by
  obtain ⟨b,k,q⟩ := c.form
  rw [k] at v
  obtain ⟨f,g,u,w,t,l,e,r⟩ := ordinaryField v
  have a : Q m T p.index f g := d.grows l
  rw [c.index] at a
  obtain ⟨i,h,_⟩ := a
  obtain ⟨a,j,b',e',s,w'⟩ := q _ _ h
  exact (ih.2.1 _ _ _ _ r).2.2 _ _ _ _ _ (Option.some.inj (e.symm.trans e')) h s w'

theorem lower (s : Settled R G) (v : PayStep m S p (recAt m a j b) z u y)
    (n : N i x) (l : Lists m T N R a j i) (endAt : ∀ w, m.ap b w = some (stopAt m x m.zero)) :
    Good N G z := by
  obtain ⟨h,f,g,u',w,t,q,e,r⟩ := recursiveField v
  have endEq := Option.some.inj (e.symm.trans (endAt _))
  refine c.change (G := G) ((ih.2.1 _ _ _ _ r).2.1 x endEq) ?_
  intro k a'
  obtain rfl := c.unique n a'
  apply s i
  intro p' lt
  obtain ⟨y',o,b',i,j₁⟩ := l _ lt
  rw [← (d.stable h).2] at i
  obtain ⟨z',j₂,v₁,v₂,_,_,k⟩ := q _ _ i
  obtain rfl := Option.some.inj (j₂.symm.trans j₁)
  exact ih.2.2 _ _ _ k _ b'

theorem step (s : Settled R G) :
    Needed m S p (certifies m T N R G p) := by
  refine ⟨fun _ _ => True.intro,?_,fun _ _ _ => c.move d ih⟩
  intro l z x y v
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    exact c.take d ih v
  · rintro u rfl
    exact lastField d v
  rintro a j b u i rfl n g q
  exact c.lower d ih s v n g q
end Fits

end
end Access

end IIR

end

section
/-! 每个 PR 真前驱均能在原来的归纳族中被询问。进步集由此覆盖全部节点的指标。 -/
namespace IIR

namespace Access
open SetLogic SetLogic.PR Numeric Arithmetic Epoch
noncomputable section

variable {A D : Type} {M : Model D} {w d a X : D} {m : Machine A}
variable {v : View m M w} {q : PR 2}

open Counting Write Table
variable {T G : Predicate (Digits M w)} {n d₀ : Nat}
variable {e x y z i j : Digits M w} {f : Frame M w}
variable (s : Series (machine f) (rules (machine f)) n T)

include s
theorem fits (q : PR 2) (d : Nat) (e : Digits M w) :
    Fits (machine f) T (Num f) (f.arithmetic.rel q) (origin (machine f) d e q) := by
  refine ⟨fun {_ _ _} => num_unique f,number_relation s d e,_,rfl,?_⟩
  intro x i h
  have ex : (machine f).Exact := exactMachine f
  refine ⟨_,_,_,eval_node ex d e x q,?_,eval_end ex d e x⟩
  intro j g
  obtain ⟨u,t,l⟩ := issue_prior g
  have a := earlier_read s q (constant_rep (Schema.Present.last (e := e) (d := d) ex) h)
  exact ⟨_,_,t,a.2.symm ▸ l,run_projection ex ..⟩

theorem cover (q : PR 2) (v : Basic (actual f) G)
    (u : Settled (f.arithmetic.rel q) G) (p : Num f i z)
    (a : Node (machine f) T (origin (machine f) d₀ e q) z x y) : G i := by
  have h := visible s.basic (num_basic f) (real f q) v (origin (machine f) d₀ e q)
  have c := fits s q d₀ e
  have t := jointly s h (fun _ g k => c.step g k u)
  exact t.2.2 _ _ _ a i p

end
end Access

end IIR

end

section
/-! 对右式的真实 λ 只断言逐点作用相同。
任意机器中，把闭包交给任意不受类型限制的代数时不能替换编码。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

open Write

variable {m} (h : m.Exact) (e : A)
include h

theorem unclose (u : Expr) (v x : A) :
    m.ap (m.curry ((language m).compile u) v) x = (language m).eval u (m.pair v x) :=
  h.curried ..

end IIR.Realize

end

section
/-! 原语法 values 的 λ。在带指标版，只有当 idx e 有值时，
解码用的 λ 才能按同一实参替换为略去该指标的程序。 -/
namespace IIR.Realize
variable {A : Type} (m : Machine A)

open Write

def actValue (p : Shape) (v j f e : A) :=
  match p with
  | .plain => m.call (some v) (m.ap f e)
  | .indexed _ => m.call ((m.ap j e).bind (m.ap v)) (m.ap f e)

def objectValues (p : Params) (v idx f : Term) (n : Nat) (r : A) :=
  let t := p.atIndex v (idx ⬝ bound n) ⬝ (f ⬝ bound n)
  m.curry ((language m).compile (t (n+1))) r

theorem objectValues_at (p : Params) (v idx f : Term) (n : Nat) (r : A) :
    (language m).eval (p.values v idx f n) r = some (objectValues m p v idx f n r) :=
  Language.abs ..

def NextValue (n : Nat) (r e : A) (v : Term) (x : A) :=
  (language m).eval (v (n+1)) (m.pair r e) = some x

def NextIndex (p : Shape) (n : Nat) (r e : A) (idx : Term) (x : A) :=
  match p with
  | .plain => True
  | .indexed _ => NextValue m n r e idx x

variable {m} (h : m.Exact) {v idx f : Term} {n : Nat} {r e x j y : A}
include h

theorem objectValues_run {p : Params}
    (a : NextValue m n r e v x) (b : NextIndex m p.r.shape n r e idx j)
    (c : NextValue m n r e f y) :
    m.ap (objectValues m p v idx f n r) e = actValue m p.r.shape x j y e := by
  have q : bound n (n+1) = .q := by
    unfold bound
    rw [Nat.add_sub_cancel_left]
    rfl
  unfold NextValue at a c
  rcases p with ⟨⟨_ | k,l,t⟩,i,o⟩
  · simp only [objectValues,unclose h,Params.atIndex,Write.app,q,eval_q,
      eval_app h,a,c,call_first,actValue]
  · change (language m).eval (idx (n+1)) (m.pair r e) = some j at b
    simp only [objectValues,unclose h,Params.atIndex,Write.app,q,eval_q,
      eval_app h,a,b,c,call_first,actValue]
    rfl

def decoder (m : Machine A) (q : Shape) (S : A) := match q with
  | .plain => D m S
  | .indexed _ => m.k₁ (D m S)

def eliminator (m : Machine A) (q : Shape) (S H : A) := match q with
  | .plain => G₁ m S H m.zero
  | .indexed _ => G m S H

def HasIndex (m : Machine A) (p : Shape) (j e : A) : Prop := match p with
  | .plain => True
  | .indexed _ => ∃ z, m.ap j e = some z

theorem decode_value {q : Shape} (S : A) (a : HasIndex m q j e) (x : A) :
    actValue m q (decoder m q S) j x e = m.ap (V m S x) e := by
  rw [V_run h]
  cases q with
  | plain => rfl
  | indexed k =>
    obtain ⟨z,t⟩ := a
    rw [actValue,decoder,t,Option.bind_some,m.kxy]
    rfl

theorem values_decode {p : Params} {S : A}
    (a : NextValue m n r e v (decoder m p.r.shape S))
    (b : NextIndex m p.r.shape n r e idx j)
    (c : NextValue m n r e f y)
    (u : HasIndex m p.r.shape j e) :
    m.ap (objectValues m p v idx f n r) e = m.ap (V m S y) e :=
  (objectValues_run h a b c).trans (decode_value h S u _)

end IIR.Realize

end

section
/-! 按实际调用约定读取折叠值。普通签名省去指标实参。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

def fetch (m : Machine A) (sh : Shape) (F s z : A) :=
  match sh with
  | .plain => m.ap F s
  | .indexed _ => give m (m.ap F s) z

def runAt (m : Machine A) (sh : Shape) (F s z x : A) :=
  give m (fetch m sh F s z) x

def Labelled (m : Machine A) (sh : Shape) (p : Key A) :=
  match sh with
  | .plain => p.flag = m.zero ∧ p.index = pt m
  | .indexed _ => p.flag = m.succ m.zero

def Version (m : Machine A) (r j x g : A) :=
  ∀ u i, m.ap j u = some i → m.ap g u = m.ap (V m r x) u

def ResultMap (m : Machine A) (j x P d : A) :=
  ∀ u i h, m.ap j u = some i → m.ap x u = some h →
    m.ap d u = give m (m.ap P i) h

def DoneType (m : Machine A) (sh : Shape) (p : Key A) (i z : A) (l : Option A) :=
  match sh with
  | .plain => l = some (pt m)
  | .indexed _ => ∃ v, l = some (sum m (path m p.index i z) v) ∧
      ∀ u, m.ap v u = some (pt m)

end Table

end IIR

end

section
/-! 四个对象折叠逐式要满足的计算条件。依赖假设的续签名在取到分枝证明后才计算。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c : Params A}
variable {p q : Key A} {s t : A} {R : Relation A}

variable {o h l : A}

open Realize

variable {B : Relation A}

variable {sh : Shape} {F G E L₁ : A}

structure ExtCode (m : Machine A) (sh : Shape) (p : Key A) (E : A) : Prop where
  stop : ∀ i o z, DoneType m sh p i z (fetch m sh E (stopAt m i o) z)
  arg : ∀ a b z, ∃ u, fetch m sh E (argAt m a b) z = some (sum m a u) ∧
    ∀ x t, m.ap b x = some t → m.ap u x = fetch m sh E t z
  recField : ∀ a j b z, ∃ d u,
    fetch m sh E (recAt m a j b) z = some (sum m (arrow m a d) u) ∧
    (∀ x i, m.ap j x = some i → m.ap d x = some (p.type m (indexOf m sh i))) ∧
    ∀ g, ∃ v, Version m p.root j g v ∧
      ∀ t, m.ap b v = some t → m.ap u g = fetch m sh E t z

structure HypCode (m : Machine A) (sh : Shape) (p : Key A) (P H : A) : Prop where
  stop : ∀ i o z x, runAt m sh H (stopAt m i o) z x = some (pt m)
  arg : ∀ a b z x y t, m.ap b x = some t →
    runAt m sh H (argAt m a b) z (m.pair x y) = runAt m sh H t z y
  recField : ∀ a j b z g y, ∃ d u,
    runAt m sh H (recAt m a j b) z (m.pair g y) = some (sum m (arrow m a d) u) ∧
    ResultMap m j g P d ∧
    ∀ h, ∃ v, Version m p.root j g v ∧
      ∀ t, m.ap b v = some t → m.ap u h = runAt m sh H t z y

structure OutCode (m : Machine A) (sh : Shape) (p : Key A) (F : A) : Prop where
  stop : ∀ i o z x, Last m p x x → runAt m sh F (stopAt m i o) z x = some o
  arg : ∀ a b z x y t, m.ap b x = some t →
    runAt m sh F (argAt m a b) z (m.pair x y) = runAt m sh F t z y
  recField : ∀ a j b z g y, ∃ v, Version m p.root j g v ∧
    ∀ t, m.ap b v = some t → runAt m sh F (recAt m a j b) z (m.pair g y) =
      runAt m sh F t z y

structure MapCode (m : Machine A) (sh : Shape) (p : Key A) (g W : A) : Prop where
  stop : ∀ i o z x, runAt m sh W (stopAt m i o) z x = some m.zero
  arg : ∀ a b z x y t, m.ap b x = some t →
    runAt m sh W (argAt m a b) z (m.pair x y) = runAt m sh W t z y
  recField : ∀ a j b z f y, ∃ u v, ResultMap m j f g u ∧ Version m p.root j f v ∧
    ∀ t, m.ap b v = some t → runAt m sh W (recAt m a j b) z (m.pair f y) =
      (runAt m sh W t z y).map (m.pair u)

end Table

end IIR

end

section
/-! 依赖签名消去的三个分枝。递归参数在一切相关输入上的值必须落入所给动机。 -/
namespace IIR

namespace Table
variable {A : Type} {m : Machine A} {T S H L : A → Prop}
variable {a b c d e i j k r x y z u v w f g : A}

variable {c d : Params A} {R L₀ : Relation A}

open Realize
variable {P h l i' s' d' s b' : A} {shape : Shape}

variable (m T c P) {d : A}

def FoldRel (f g x y : A) :=
  LiftRel (Fiber m T P x) (m.ap f x) (m.ap g y)

def Section (R : Relation A) (b h k : A) :=
  ∀ x y, R x y → ∃ u, m.ap b x = some u ∧ LiftRel (Fiber m T P u) (m.ap h x) (m.ap k y)

structure Branches (shape : Shape) (i s d i' s' d' : A) : Prop where
  stop : ∀ z o z' o', Ended m T c z o z' o' →
    LiftRel (Fiber m T P (stopAt m z o))
      (send m i (atIx shape z [o])) (send m i' (atIx shape z' [o']))
  arg : ∀ a b a' b' h k, Q m T c.small a a' → Calls m (Q m T a) (Sig m T c) b b' →
    Section m T P (Q m T a) b h k →
    LiftRel (Fiber m T P (argAt m a b)) (send m s [a,b,h]) (send m s' [a',b',k])
  recField : ∀ a j b a' j' b' h k, Q m T c.small a a' → Pairs m T c a j j' →
    Calls m (Vals m T c a j) (Sig m T c) b b' →
    Section m T P (Vals m T c a j) b h k →
    LiftRel (Fiber m T P (recAt m a j b))
      (send m d (a :: atIx shape j [b,h])) (send m d' (a' :: atIx shape j' [b',k]))

variable {m T c P}

theorem delayed (e : m.Exact)
    (h : Calls m R (fun x y => Sig m T c x y ∧ FoldRel m T P f g x y) b b') :
    Section m T P R b (delay m f b) (delay m g b') := by
  intro x y r
  obtain ⟨u,v,j,l,z⟩ := h _ _ r
  rw [delay_at e, delay_at e,j,l]
  exact ⟨u,rfl,z.2⟩

theorem foldStep (e : m.Exact) (l : Branches m T c P shape i s d i' s' d')
    (h : Roll m T c (fun x y => Sig m T c x y ∧ FoldRel m T P
       (foldAt m shape i s d) (foldAt m shape i' s' d') x y) x y) :
    FoldRel m T P (foldAt m shape i s d) (foldAt m shape i' s' d') x y := by
  unfold FoldRel
  rcases h with ⟨z,o,w,u,rfl,rfl,t⟩|⟨a,b,v,k,rfl,rfl,t,p⟩|
    ⟨a,j,b,v,l',k,rfl,rfl,t,r,p⟩
  · cases shape with
    | plain =>
      rw [fold_plain_stop e,fold_plain_stop e]
      exact l.stop _ _ _ _ t
    | indexed n =>
      rw [fold_indexed_stop e,fold_indexed_stop e]
      exact l.stop _ _ _ _ t
  · rw [fold_arg e,fold_arg e]
    exact l.arg _ _ _ _ _ _ t (p.map fun _ _ => And.left) (delayed e p)
  have q := l.recField _ _ _ _ _ _ _ _ t r (p.map fun _ _ => And.left) (delayed e p)
  cases shape with
  | plain =>
    rw [fold_plain_rec e,fold_plain_rec e]
    exact q
  | indexed n =>
    rw [fold_indexed_rec e,fold_indexed_rec e]
    exact q

end Table

end IIR

end

section
/-! 消去动机同时读取整张签名表及依赖的返回类型，不需预先知道折叠总停机。 -/
namespace IIR

open SetLogic SetLogic.PR Numeric
namespace Arithmetic
variable {A D X Y Z : Type} {M : Model D} {w : D} {m : Machine A}
variable {s : Scope D X} {t : Scope D Y} {π : Y → X}
noncomputable section

open Table
variable {v : View m M w} {R S : X → Predicate A}
variable {a b c d i j x y z u l h : X → A}

variable {k : X → A} {c : X → Params A} {F G : X → Relation A}

theorem Seen.fold (q : Seen v s R) (h : Seen v s a) (r : Seen v s b)
    (g : Seen v s d) (l : Seen v s x) (t : Seen v s y) :
    Seen v s (fun u => FoldRel m (R u) (a u) (b u) (d u) (x u) (y u)) := by
  unfold FoldRel LiftRel
  repeat' first | apply Seen.fiber | arithmetic_fact

theorem Basic.folding {T : Predicate A} (q : Basic v T)
    (c : Params A) (P f g : A) :
    Basic v (fun x y => Sig m T c x y ∧ FoldRel m T P f g x y) := by
  apply Seen.lam
  intro X s π _ x h
  apply Seen.lam
  intro Y t τ e y r
  exact ((q.any t).sig (.packet ..) (h.map e) r).and
    ((q.any t).fold (.fixed ..) (.fixed ..) (.fixed ..) (h.map e) r)

end
end Arithmetic

end IIR

end

section
/-! 在任一实际层列上，对任意相关的签名与满足依赖分枝律的两组代数，签名折叠给出相关的值。 -/
namespace IIR

open SetLogic SetLogic.PR Epoch
namespace Table
noncomputable section
variable {D : Type} {M : Model D} {w : D} {m : Machine (Digits M w)}
variable {a b c d i j : D} {x y z k : Digits M w}

variable {p : Rules (Digits M w)} {T S : Predicate (Digits M w)}
variable {r : Run M w m} {n : Nat}

open Arithmetic Numeric
variable {f : Frame M w}
variable {P : Predicate (Digits M w)}

variable {u : Params (Digits M w)} {R : Relation (Digits M w)}
variable (series : Series (machine f) p n T) (law : SupportsSig (machine f) p)

open Realize

include series law in
theorem foldSig {shape : Shape} {P i s d i' s' d' : Digits M w}
    (b : Branches (machine f) T u P shape i s d i' s' d') (q : Sig (machine f) T u x y) :
    FoldRel (machine f) T P (foldAt (machine f) shape i s d)
      (foldAt (machine f) shape i' s' d') x y := by
  refine (deriveSig series law (series.basic.folding u P
    (foldAt (machine f) shape i s d) (foldAt (machine f) shape i' s' d')) ?_ q).2
  intro x y h t
  exact ⟨(completeSig series law h).2 _ _ (t.map fun _ _ => And.left),
    foldStep (exactMachine f) b t⟩

end
end Table

end IIR

end

section
/-! 对象语法参数与实际登记键对齐。普通版的输出为常值程序，
指标域是单位，环境中没有伪造的额外指标。 -/
namespace IIR.Schema
open Table Write
open Ordinary (All Maps Univ Family Eval Form Describes constant equation target relate_lam decode decode_lift Through)
variable {A : Type} {m : Machine A} {T : Predicate A} {p : Rules A} {n i j : Nat}

def packet (m : Machine A) (r : Levels) (I O : A) : Table.Params A :=
  ⟨tower m r.i,I,match r.shape with
      | .plain => m.k₁ O
      | .indexed _ => O⟩

abbrev Codes (m : Machine A) (T : Predicate A) (r : Levels) (I O : A) :=
  Sig m T (packet m r I O)

structure Data (m : Machine A) (T : Predicate A) (d : Nat) (e f : A)
    (q : Write.Params) (I I' O O' : A) : Prop where
  args : Inputs m T q.r I I' O O'
  left : Names m d e q I O
  right : Names m d f q I' O'

variable {e f I I' O O' : A} {d : Nat} {q : Write.Params} {r : Levels}

theorem Data.next (z : Data m T d e f q I I' O O') (x y : A) :
    Data m T (d+1) (m.pair e x) (m.pair f y) q I I' O O' :=
  ⟨z.args,z.left.next _,z.right.next _⟩

theorem data (h : m.Exact) (z : Inputs m T r I I' O O') :
    Data m T (width r) (extend m r e I O) (extend m r f I' O') (fields r) I I' O O' :=
  ⟨by rw [fields_levels]; exact z,(names (e := e) (f := f) h z).1,(names (e := e) (f := f) h z).2⟩

theorem Names.tag (z : Names m d e q I O) (h : m.Exact) {b : Symbol} {u : A}
    (k : Realize.code m b = Realize.dropIO m q.r.shape u) : Present m d e (q.tag b) u := by
  have g := Present.symbol (m := m) (d := d) (e := e) b
  rw [k] at g
  rcases q with ⟨⟨_ | l,i,j⟩,p,r⟩
  · exact g.call h z.output (m.kxy ..)
  exact (g.call h z.index (m.kxy ..)).call h z.output (m.kxy ..)

theorem Names.signature (z : Names m d e q I O) (h : m.Exact)
    (o : q.r.shape = .plain → I = pt m) :
    Present m d e q.sig ((packet m q.r I O).code m) := by
  have g := Present.symbol (m := m) (d := d) (e := e) (.sig q.r)
  rcases q with ⟨⟨_ | l,i,j⟩,p,r⟩
  · obtain rfl := o rfl
    exact g.call h z.output (Realize.sig_plain h ..)
  exact (g.call h z.index (Realize.sig_index m i l _)).call h z.output (Realize.sig_end h ..)

theorem Inputs.plain (q : Inputs m T r I I' O O') (g : r.shape = .plain) :
    I = pt m ∧ I' = pt m ∧ Univ m T r.j O O' := by
  unfold Inputs at q
  rw [g] at q
  exact q

theorem Data.signature (z : Data m T d e f q I I' O O') (h : m.Exact) :
    Present m d e q.sig ((packet m q.r I O).code m) ∧
    Present m d f q.sig ((packet m q.r I' O').code m) :=
  ⟨z.left.signature h (fun g => (z.args.plain g).1),
   z.right.signature h (fun g => (z.args.plain g).2.1)⟩

theorem Inputs.indexed (q : Inputs m T r I I' O O') (g : r.shape = .indexed i) :
    Univ m T i I I' ∧ Family m T I r.j O O' := by
  unfold Inputs at q
  rw [g] at q
  exact q

end IIR.Schema

end

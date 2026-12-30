import IIR.SetTheory.Part13

set_option autoImplicit false

section
/-! 在任一外延 KP 模型中，先对打包后的实参应用反射，再在所得内域读回原参数。
    两个有界验算式都可反射任一固定三元纯有界矩阵。 -/
namespace SetLogic.Seven
open Graph
variable {D : Type} {M : Model D} {h : D} {n : Nat} {A : F n} {ρ : Fin n → D}

variable {v : Version} {L : Fragment} {d p : D}

theorem sat_conclusion (b : Basis) :
    Sat M (two d p) b.localTotal ↔
    ∃ hp : M.mem p d, Interior M d b.table ∧
      Sat (onDomain M d) (one ⟨p,hp⟩) b.total := by
  rw [Basis.localTotal, Sat,Sat,Sat,sat_inside,sat_restrict]
  rw [show two d p = cons d (one p) from rfl,scoped_wk]
  have e (hp : M.mem p d) : Subtype.val ∘ one (⟨p,hp⟩ : {t // M.mem t d}) = one p :=
    funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
  simp only [sat_domain,e,exists_prop]
  rfl

theorem sat_action (b : Basis) :
    TrueIn M b.rule ↔ ∀ p, Sat M (one p) b.total → ∃ d, Sat M (two d p) b.localTotal := by
  simp only [TrueIn,Basis.rule,Sat,sat_imp]

theorem Version.asks (give : Supplies L) (k : KPRules M) (em : Extensional M)
    (r : TrueIn M (v.system L).rule) (b : Basis) : TrueIn M b.rule := by
  have s := (Recode.kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  apply (sat_action b).mpr
  intro p t
  obtain ⟨u,w⟩ := v.make s b.bounded p
  obtain ⟨d,g⟩ := (sat_action _).mp r u ((v.param_iff L w em k).mpr t)
  obtain ⟨hu,dd,pay⟩ := (sat_conclusion _).mp g
  have insideL : Interior M d L := by cases v <;> exact dd
  have good := give M k em d insideL
  have ki := internal_KP k em insideL.trans good
  have ei := ext_domain em insideL.trans
  obtain ⟨hp,wn⟩ := v.param_down w em insideL.trans hu
  refine ⟨d,(sat_conclusion _).mpr ⟨hp,?_,(v.param_iff L wn ei ki).mp pay⟩⟩
  exact all_fragments k em (give.get k em insideL) b.table

end SetLogic.Seven

end

section
/-! 原单支验算。p 的两个投影逐次由 p 与其成员限界。y、C、R 属于外包 Y，两段环境及行内分解项从 C 读取。 -/
namespace SetLogic.Origin
open Formula Seven.Graph Seven.Recode
variable {D : Type} {M : Model D} {n : Nat}

open Seven

def δ : F 3 := (Seven.verify 2 1 0).form

theorem projection {p e a : D} (em : Extensional M) (h : Graph.ordered M.mem p e a)
    (x Y : D) : Sat M (three Y x p) δ ↔ ticket M.mem e x a Y :=
  Version.single.ticket_iff [] (fun _ _ _ r => rep em r ▸ id) h rfl x Y

theorem witness {p e a : D} (k : KPRules M) (em : Extensional M) (h : Graph.ordered M.mem p e a)
    (x : D) : (∃ Y, Sat M (three Y x p) δ) ↔ ∃ y, reply M.mem e y x a := by
  constructor
  · rintro ⟨Y,t⟩
    obtain ⟨y,_,f⟩ := ((projection em h x Y).mp t).reply
    exact ⟨y,f⟩
  · rintro ⟨y,q⟩
    obtain ⟨Y,t⟩ := (kp_valid k).present q
    exact ⟨Y,(projection em h x Y).mpr t⟩

end SetLogic.Origin

end

section
/-! 证明码出口仅断言存在标准自然数。不能用其替换对象理论的内部证明谓词。 -/
namespace SetLogic

variable {n : Nat} {Ax Bx : AxSet}

theorem Deriv.replace (f : ∀ ⦃C⦄, Ax C → Provable Bx C)
    {Γ : Seq n} (h : Deriv Ax Γ) : Deriv Bx Γ := by
  induction h with
  | init A => exact .init A
  | @ax n C a =>
    have p : Deriv Bx [C] := f a
    exact p.rename (Fin.elim0 : Ren 0 n)
  | sub e _ ih => exact .sub e ih
  | cut A _ _ ih jh => exact .cut A ih jh
  | and _ _ ih jh => exact .and ih jh
  | or _ ih => exact .or ih
  | all _ ih => exact .all ih
  | ex A x _ ih => exact .ex A x ih
  | fresh _ ih => exact .fresh ih

theorem ax_theorem {C : F 0} (a : Ax C) : Provable Ax C := by
  have t := Deriv.ax (n := 0) a
  have eq : (Fin.elim0 : Ren 0 0) = id := funext (fun i => Fin.elim0 i)
  simpa [Provable, embed, eq] using t

end SetLogic

end

section
/-! 参数保存的是反矩阵的码和原赋值。把它带进任何传递域，就能在该域读回原码与原参数。 -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

open Seven Graph Recode
variable {A : F (n+3)} {ρ : Fin n → D} {p a : D}

theorem unpack_env (b : Listed M.mem ρ a) (th : Transitive M h) (ha : M.mem a h) :
    ∃ v : Members M h ρ, Listed (onDomain M h).mem (down v) ⟨a,ha⟩ := by
  induction b with
  | zero d =>
    let g : Members M h (Fin.elim0 : Fin 0 → D) := fun i => Fin.elim0 i
    refine ⟨g,?_⟩
    rw [show down g = Fin.elim0 from funext fun i => Fin.elim0 i]
    exact .zero _
  | @push n σ c b x _ f ih =>
    have hx := left_part th ha f
    have hc := right_part th ha f
    obtain ⟨v,l⟩ := ih hc
    refine ⟨v.extend hx,?_⟩
    have u : down (v.extend hx) = cons ⟨x,hx⟩ (down v) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [u]
    exact .push l ((ordered_domain th _ _ _).mpr f)

end SetLogic.Slice

end

section
/-! 把任意三段反射换成同一条四元反射。比较全部推导，包括有自由变量的序列。 -/
namespace SetLogic.Slice
variable {D : Type} {M : Model D} {n m : Nat} {h : D}

variable {B : AxSet} {Γ : Seq m} {L : Fragment}

inductive Add (B : AxSet) (C : F 0) : AxSet where
  | base {H : F 0} : B H → Add B C H
  | step : Add B C C

variable {C : F 0}

end SetLogic.Slice

end

section
/-! 统一序允许母 KP 额外使用一条指定纯闭句。只替换固定公理叶，保持其余编码。 -/
namespace SetLogic.Increment
open Slice Horn
open PR
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

def theory (C : F 0) := Add KP C

theorem pure (a : SetLogic.Pure C) : ∀ ⦃A⦄, theory C A → SetLogic.Pure A := by
  intro A r
  cases r with
  | base k => exact k.pure
  | step => exact a

theorem base_kp (g : Models M (theory C)) : KPRules M :=
  (kp_rules _).mp fun _ a => g (.base a)

end SetLogic.Increment

end

section
/-! 指定闭句 C 的模型覆盖足以证明 KP 加 C 的统一序良基。结论是原演算中的原图良基句。 -/
namespace SetLogic.Increment
open Slice Horn
open PR
variable {D : Type} {M : Model D} {n m : Nat} {h w : D} {C : F 0}

theorem in_theory (a : SetLogic.Pure C) (q : PR 2)
    (i : ∀ {D : Type} {M : Model D} {w : D} (f : Frame M w), TrueIn M C →
      SetInduction M w (f.arithmetic.rel q)) : Provable (theory C) (PR.WF q) := by
  apply complete_extensional (.base .extAx) (pure a) (pure_wf q)
  intro D M e t
  exact (wf_arithmetic (base_kp t) e q).mpr fun _ f => i f (t .step)

open Ordinal

end SetLogic.Increment

end

section
/-! 固定一条二段反射规则。其本身是一条三段要求，在任意参数下可请求反射已经成立的二段句。 -/
namespace SetLogic.Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C E : F 0}

open Seven
variable (b : Basis)

def universal : Basis := Version.single.system table

variable {E : F 2}

end SetLogic.Triple

end

section
/-! 每条记录存域与集合高度。较低请求在这个域中检查实际前件，并须由域中一个元素作答。 -/
namespace SetLogic.Rank
open Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C : F 0}

abbrev Total (M : Model D) (p : D) := Sat M (one p) universal.total

end SetLogic.Rank

end

section
/-! 用原单支矩阵反射带任意多个参数的二段全答。进入较小域以后仍核验相同的原问题。 -/
namespace SetLogic.Move
open Rank
open Triple
open Slice Increment
open Seven.Graph Seven.Recode Formula
variable {D : Type} {M : Model D} {n m : Nat} {h : D} {C : F 0} {a d : D}

open Seven (Encoded Listed)
variable {ρ : Fin n → D} {B : F (n+2)} {p : D}
def ForAll (B : F (n+2)) (M : Model D) (ρ : Fin n → D) :=
  ∀ x, ∃ y, Sat M (cons y (cons x ρ)) B

def Program (B : F (n+2)) (M : Model D) (ρ : Fin n → D) (p : D) :=
  ∃ e l, Encoded M.mem B e ∧ Listed M.mem ρ l ∧ ordered M.mem p e l

theorem make (k : KPRules M) (b : Matrix B) (ρ : Fin n → D) :
    ∃ p, Program B M ρ p := by
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  obtain ⟨e,w⟩ := s.encode b
  obtain ⟨l,g⟩ := s.environment ρ
  obtain ⟨p,o⟩ := s.link e l
  exact ⟨p,e,l,w,g,o⟩

theorem Program.eq (u : Program B M ρ p) (k : KPRules M) (em : Extensional M) :
    Total M p ↔ ForAll B M ρ := by
  obtain ⟨e,l,w,g,o⟩ := u
  have s := (kp_valid k).local_rules (model_left ((kp_rules M).mpr k))
    ⟨_,(Horn.modelStock k).void⟩ k.inf
  exact forall_congr' fun x =>
    (Origin.witness k em o x).trans (exists_congr fun y => s.reply_value em w g x y)

theorem Program.lower (u : Program B M ρ p) (em : Extensional M) (t : Transitive M d)
    (i : M.mem p d) :
    ∃ m : Members M d ρ, Program B (onDomain M d) (down m) ⟨p,i⟩ := by
  obtain ⟨e,l,w,g,o⟩ := u
  have he := left_part t i o
  have hl := right_part t i o
  obtain ⟨m,h⟩ := unpack_env g t hl
  exact ⟨m,⟨e,he⟩,⟨l,hl⟩,w.down em t he,h,(Seven.ordered_domain t _ _ _).mpr o⟩

end SetLogic.Move

end

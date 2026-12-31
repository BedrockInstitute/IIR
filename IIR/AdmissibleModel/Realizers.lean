module

public import IIR.AdmissibleModel.Embedding
import all IIR.Upper.Inputs

@[expose] public section

set_option autoImplicit false

/-! The actual displayed signature can be reused at any later cut.
One additional admissible domain supplies the whole indexed family. -/
namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.LevelSemantics
variable {G : Nat → Terms M w} {R : Nat → Relation (Digits M w)}
variable {x y z a b i j : Digits M w}

variable {k l : Nat}
namespace Basement

theorem late (g : Window s H T) (eq : c.small = tower (machine f) 0)
    (b : Ready (machine f) s.result c.index c.output)
    (u : Initial (machine f) T c) (d : Sig (machine f) T c x y) :
    ∃ n, ∀ k, n ≤ k → Sig (machine f) (s.room k) c x y := by
  obtain ⟨a,h⟩ := s.growth.ready s.sat b
  have z := slice g eq h
  obtain ⟨j,e⟩ := z.bounded u d
  have t (i : Nat) : Solid (machine f) (s.room (a+i)) c := by
    apply Core.completeSig (s.top _) (supports ..)
    refine ⟨?_,Stable.ready ((s.across (Nat.le_add_right a i)).chain (s.up _)).stable h⟩
    rw [eq]
    exact (s.top _).usable _ (by decide)
  refine ⟨a+j,fun k l => ?_⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ k by omega)
  exact z.reflect t e r (by omega)

variable (s : Basement f)
theorem payFor {p : Key (Digits M w)} (eq : c.small = tower (machine f) 0)
    (h : Authorized (machine f) (s.room k) c p)
    (a : Has (machine f) (s.table k) p.index) (z : Digits M w) :
    Has (machine f) (s.table (k+1)) (p.type (machine f) z) := by
  apply s.register
  refine Core.fill (s.top k) h (s.up k) ⟨a,?_⟩
  rw [eq,s.internal]
  exact fun _ _ t => t.1

theorem readAt {p : Key (Digits M w)}
    (a : Has (machine f) (s.table k) (p.type (machine f) z)) :
    Node (machine f) s.result p z = Node (machine f) (s.room k) p z := by
  have e : Q (machine f) s.result (p.type (machine f) z) =
      Node (machine f) (s.room k) p z :=
    ((s.child k).stable a).2.symm.trans (((s.up k).stable a).2.trans
      (Core.readCarrier (s.top k) ((s.up k).grows a)))
  rw [← e]
  funext x y
  apply propext
  constructor
  · rintro ⟨l,h⟩
    have b := (s.across (Nat.le_max_left k l)).grows a
    refine ⟨max k l,?_⟩
    change Q (machine f) (s.table (max k l)) (p.type (machine f) z) x y
    rw [Core.readCarrier (s.prime _) b]
    exact (s.across (Nat.le_max_right k l)).grows h
  rw [← ((s.child k).stable a).2, Core.readCarrier (s.prime k) a]
  exact fun h => ⟨k,h⟩

end Basement
end

end UniverseLevels.Bottom

namespace GeneralIIR.Tight
open IIR Stratification.FiniteBounds LevelSemantics

section
/-! Costs forced by the declarations of the data constructors and
eliminators, and by the telescope of their two primitive equations.
In particular this test concerns actual derivations, not the choice
of one spelling of a derived substitution. -/
def extra : Head → Nat
  | .inl (.intro r) | .inr (.out r) => r.data+2
  | .inl (.elim r l) | .inr (.elim r l) => max r.data l+2
  | _ => 0

private theorem atInput (r : Levels) (t : IIR.Expr) (p : List Bool)
    (e : (Symbol.fold r (r.data+1)).cut - 1 = pick p t) : r.data+2 ≤ scan t := by
  have u := along t p e
  simp only [Symbol.cut] at u
  omega

private theorem atAlgebra (r : Levels) (l : Nat) (t : IIR.Expr) (p q : List Bool)
    (e : (Symbol.fold r (r.data+1)).cut - 1 = pick p t)
    (f : (Symbol.fold r (max r.data (r.ih l+1))).cut - 1 = pick q t) :
    max r.data l+2 ≤ scan t := by
  have u := atInput r t p e
  have v := along t q f
  simp only [Symbol.cut, Levels.ih] at v
  omega

theorem declaration (s : Symbol) : extra (.inl s) ≤ scan s.type := by
  cases s <;> first | exact Nat.zero_le _ | skip
  case intro r =>
    rcases r with ⟨_|k,i,j⟩
    · exact atInput ⟨.plain,i,j⟩ _ [true,true,false] rfl
    · exact atInput ⟨.indexed k,i,j⟩ _ [true,true,true,true,false] rfl
  case elim r l =>
    rcases r with ⟨_|k,i,j⟩
    · exact atAlgebra ⟨.plain,i,j⟩ l _
        [true,true,true,false,false] [true,true,true,false,true,false] rfl rfl
    · exact atAlgebra ⟨.indexed k,i,j⟩ l _
        [true,true,true,true,false,true,false] [true,true,true,true,false,true,true,false] rfl rfl

theorem equation (s : Rule) : extra (.inr s) ≤ scan (Write.run s.law.ty) := by
  cases s <;> first | exact Nat.zero_le _ | skip
  case out r =>
    rcases r with ⟨_|k,i,j⟩
    · exact atInput ⟨.plain,i,j⟩ _ [true,true,false] rfl
    · exact atInput ⟨.indexed k,i,j⟩ _ [true,true,true,true,false] rfl
  case elim r l =>
    rcases r with ⟨_|k,i,j⟩
    · exact atAlgebra ⟨.plain,i,j⟩ l _
        [true,true,true,false,false] [true,true,true,false,true,false] rfl rfl
    · exact atAlgebra ⟨.indexed k,i,j⟩ l _
        [true,true,true,true,false,true,false] [true,true,true,true,false,true,true,false] rfl rfl

end

section
/-! No derivation of an open equation can bypass the formation cost
of its own telescope. Simultaneous head bounds on the original tree. -/
variable {h : Nat} {d : Display} {g : Cell}

def bill : List Head → Nat
 | [] => 0
 | a :: as => max (extra a) (bill as)

theorem billAdd (a b : List Head) : bill (a ++ b) = max (bill a) (bill b) := by
  induction a with
  | nil => exact (Nat.zero_max _).symm
  | cons x l e => simp only [List.cons_append,bill,e,Nat.max_assoc]

theorem readConstant (m : Matches d) (s : Symbol)
    (a : GeneralIIR.Tree d (.ty [] (d.type s) (d.level s))) (v : annotation a ≤ h) :
    extra (.inl s) ≤ h := by
  have f := ((telescope m h a) v).2.1
  simp only [exposed,Nat.max_self,m.declaration] at f
  exact Nat.le_trans (declaration s) f

theorem readEquation (m : Matches d) (r : Rule) {k : Nat}
    (a : GeneralIIR.Tree d (.ty [] (d.lawType r) k)) (v : annotation a ≤ h) :
    extra (.inr r) ≤ h := by
  have f := ((telescope m h a) v).2.1
  simp only [exposed,Nat.max_self,m.result] at f
  exact Nat.le_trans (equation r) f

set_option maxHeartbeats 750000 in
theorem allExtras (m : Matches d) (p : GeneralIIR.Tree d g) :
    annotation p ≤ h → bill (heads p) ≤ h := by
  induction p <;> simp_all only [annotation,heads,billAdd,bill,Nat.max_le,
    Nat.zero_le,and_true]
  case constant s a b _ _ =>
    have q := readConstant (h:=h) m s b
    grind only
  case constSub s a b c _ _ _ =>
    have q := readConstant (h:=h) m s c
    grind only
  case compute r a b c _ _ _ =>
    have q := readEquation (h:=h) m r a
    grind only
  all_goals grind only

def TightAt (h : Nat) (a : Head) := needed a ≤ h+1 ∧ extra a ≤ h

theorem boundedAt (m : Matches d) (p : GeneralIIR.Tree d g) (k : annotation p ≤ h)
    {a : Head} (v : a ∈ heads p) : TightAt h a := by
  suffices e : ∀ as, a ∈ as → extra a ≤ bill as from
    ⟨seenHead p m k v,Nat.le_trans (e _ v) (allExtras m p k)⟩
  intro l w
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp w with rfl|w
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih w) (Nat.le_max_right _ _)

theorem strict (p : GeneralIIR.Tree Builder.finished.display g) (k : height p ≤ h) :
    ∀ a ∈ heads p, TightAt h a := fun _ w => boundedAt Builder.faithful p (Nat.max_le.mp k).1 w

theorem strictAt {w : Window} (m : Matches w.display) (p : Tree w g) :
    ∀ a ∈ heads p.lower, TightAt w.cap a :=
  fun _ k => boundedAt m p.lower (Nat.max_le.mp p.valid.1).1 k

end

section
/-! At height two the only data declarations that need not be on
data level zero are family formation and decoding. In the zero-charge
case these surviving upper declarations are indexed, with index level
one and argument level zero. No decoding equation survives there. -/
variable {a : Head} {r : Levels} {h l : Nat} {g : Cell}

theorem constructorBound (x : TightAt h (.inl (.intro r)) ∨ TightAt h (.inr (.out r))) :
    r.data+2 ≤ h := x.elim (fun e => e.2) (fun e => e.2)

theorem eliminationBound (x : TightAt h (.inl (.elim r l)) ∨ TightAt h (.inr (.elim r l))) :
    max r.data l+2 ≤ h := x.elim (fun e => e.2) (fun e => e.2)

theorem foldingBound (x : TightAt h (.inl (.fold r l)) ∨
    TightAt h (.inr (.stop r l)) ∨ TightAt h (.inr (.arg r l)) ∨
    TightAt h (.inr (.recField r l))) : max r.top l + 1 ≤ h := by
  simp only [TightAt,needed,Symbol.cut,Rule.cut] at x
  omega

/-- The fixed builder, any real tree at the indicated height. -/
theorem excludes (p : GeneralIIR.Tree Builder.finished.display g) (v : height p ≤ h) :
    (.inl (.fold r h) ∉ heads p) ∧ (.inl (.cases h) ∉ heads p) ∧
    (h < r.data + 2 → (.inl (.intro r) ∉ heads p) ∧ (.inr (.out r) ∉ heads p)) ∧
    (h < max r.data l + 2 → (.inl (.elim r l) ∉ heads p) ∧ (.inr (.elim r l) ∉ heads p)) := by
  have f := strict p v
  refine ⟨fun u => ?_,fun u => ?_,fun w => ⟨fun u => ?_,fun u => ?_⟩,
    fun w => ⟨fun u => ?_,fun u => ?_⟩⟩
  all_goals
    have y := f _ u
    simp only [TightAt,needed,Symbol.cut,Rule.cut,extra] at y
    omega

def OnlyLow (r : Levels) := r.data = 0 ∧ r.j = 0
def Outer (r : Levels) :=
  r.i = 0 ∧ r.j ≤ 1 ∧ (OnlyLow r ∨ r.shape = .indexed 1)

def ZeroCost : Head → Prop
  | .inl (.intro r) | .inr (.out r) => OnlyLow r
  | .inl (.elim r l) | .inr (.elim r l) => OnlyLow r ∧ l = 0
  | .inl (.fam r) | .inl (.out r) => Outer r
  | _ => True

theorem outer (u : r.top+2 ≤ 2+1) (x : ∀ n ∈ active r, False) : Outer r := by
  have m : r.j ≤ r.data ∨ r.i < r.data := by
    by_cases z : r.j ≤ r.data ∨ r.i < r.data
    · exact z
    · exact (x r.data (by simp [active,z])).elim
  rcases r with ⟨_|k,i,j⟩ <;>
    simp only [Outer,OnlyLow,Levels.top,Levels.sig,Levels.data] at u m ⊢
  all_goals first
    | exact ⟨by omega,by omega,Or.inl ⟨by omega,by omega⟩⟩
    | refine ⟨by omega,by omega,?_⟩
      by_cases z : k = 1
      · exact .inr (congrArg Shape.indexed z)
      · exact .inl ⟨by omega,by omega⟩

theorem low (u : r.data+2 ≤ 2) (x : ∀ n ∈ active r, False) : OnlyLow r := by
  have m : r.j ≤ r.data ∨ r.i < r.data := by
    by_cases z : r.j ≤ r.data ∨ r.i < r.data
    · exact z
    · exact (x r.data (by simp [active,z])).elim
  exact ⟨by omega,by omega⟩

theorem uncharged (u : TightAt 2 a) (x : ∀ n ∈ dataLevels a, False) : ZeroCost a := by
  rcases a with s|s
  · cases s <;> first | exact True.intro | skip
    case fam | out => exact outer u.1 x
    case intro => exact low u.2 x
    case elim =>
      have e := u.2
      simp only [extra] at e
      exact ⟨low (by omega) x,by omega⟩
  · cases s <;> first | exact True.intro | skip
    case out => exact low u.2 x
    case elim =>
      have e := u.2
      simp only [extra] at e
      exact ⟨low (by omega) x,by omega⟩

theorem freeAtTwo (p : GeneralIIR.Tree Builder.finished.display g) (v : height p ≤ 2)
    (c : Covers (fun _ => False) (heads p)) :
    ∀ a ∈ heads p, TightAt 2 a ∧ ZeroCost a := fun _ m =>
  let k := strict p v _ m
  ⟨k,uncharged k (c _ m)⟩

end

end GeneralIIR.Tight

section
/-! Each actual input packet of height two with zero active levels
has a small index and output family. The universe of widths is new. -/
recheck_declarations [
  IIR.Table.Series => UniverseLevels.Bottom.Slot,
  IIR.Table.Series.checks => UniverseLevels.Bottom.Slot.checks,
  IIR.Table.Series.subtype => UniverseLevels.Bottom.Slot.subtype,
  IIR.Ordinary.encode_unit => UniverseLevels.Bottom.Visible.encode_unit,
  IIR.Schema.sig_form => UniverseLevels.Bottom.Read.sig_form,
  IIR.Schema.bind_index => UniverseLevels.Bottom.Read.bind_index
] [
  IIR.Carrier.index_level => UniverseLevels.Bottom.Read.index_level,
  IIR.Carrier.fam_form => UniverseLevels.Bottom.Read.fam_form
]

namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

theorem lowWidth (e : OnlyLow r) :
    (packet (machine f) r I O).small = tower (machine f) 0 := by
  have h : r.i = 0 := by
    rcases r with ⟨_ | k,i,j⟩ <;> simp only [OnlyLow,Levels.data] at e ⊢ <;> omega
  change tower (machine f) r.i = _
  rw [h]

namespace Window
variable (g : Window s H T)
include g
theorem lowIndex (v : OnlyLow r) (h : r.top < 2)
    (p : Inputs (machine f) T r I I' O O') :
    TypeEq (machine f) s.result I I' := by
  have q := Read.index_level g.slot h p
  unfold Ordinary.Univ at q
  rw [v.1,g.small] at q
  exact q

theorem smallFamily (v : OnlyLow r) (h : r.top < 2)
    (p : Inputs (machine f) T r I I' O O') :
    Ready (machine f) s.result I (packet (machine f) r I O).output := by
  have q := (g.lowIndex v h p).1
  refine Over.left (d := (packet (machine f) r I' O').output) ?_ ⟨q,s.complete.sound q⟩
  change Over (machine f) s.result I (packet (machine f) r I O).output
    (packet (machine f) r I' O').output
  intro x y l
  rw [(g.across.stable q).2] at l
  cases t : r.shape with
  | plain =>
    have e := (p.plain t).2.2
    unfold Ordinary.Univ at e
    rw [v.2,g.small] at e
    simp only [packet,t,(machine f).kxy]
    exact ⟨_,_,rfl,rfl,e⟩
  | indexed k =>
    obtain ⟨i,j,b,c,e⟩ := (p.indexed t).2 x y l
    unfold Ordinary.Univ at e
    rw [v.2,g.small] at e
    simp only [packet,t]
    exact ⟨_,_,b,c,e⟩

end Window
end
end UniverseLevels.Bottom

end

namespace UniverseLevels.Bottom
open SetLogic SetLogic.PR IIR IIR.Table IIR.Numeric IIR.Arithmetic GeneralIIR.Joint

/-! From related signatures to simultaneous availability of both
numeric carrier codes at every index, in all sufficiently late cuts. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

structure OpenAt (s : Basement f) (k : Nat) (r : Levels) (I I' O x y : Digits M w) : Prop where
  index : TypeEq (machine f) (s.table k) I I'
  output : Ready (machine f) (s.table k) I (packet (machine f) r I O).output
  sign : Sig (machine f) (s.room k) (packet (machine f) r I O) x y

structure PaidAt (s : Basement f) (k : Nat) (r : Levels) (I I' O x y : Digits M w) : Prop
    extends OpenAt s k r I I' O x y where
  left (z : Digits M w) : Has (machine f) (s.table k) ((key (machine f) r I x).type (machine f) z)
  right (z : Digits M w) : Has (machine f) (s.table k) ((key (machine f) r I' y).type (machine f) z)

theorem OpenAt.related (p : OpenAt s k r I I' O x y) :
    Allied (machine f) (s.room k) (packet (machine f) r I O)
      (key (machine f) r I x) (key (machine f) r I' y) := by
  let law := supports (machine f) (payloads (machine f))
  have q := Core.signaturePer (s.top k) law
    (Core.completeSig (s.top k) law (Core.unroll (s.top k) law p.sign).1)
  exact ⟨Core.authorized (s.top k) (q.left p.sign) rfl,
    (Stable.eq (s.up k).stable p.index).2.2.symm,rfl,p.sign⟩

namespace Window
variable (g : Window s H T)
include g
theorem eventually (m : OnlyLow r) (h : r.top < 2)
    (u : Inputs (machine f) T r I I' O O') (a : Codes (machine f) T r I O x y) :
    ∃ j, ∀ k, j ≤ k → OpenAt s k r I I' O x y := by
  have b := g.smallFamily m h u
  have law := supports (machine f) (payloads (machine f))
  have d := (g.slot.packet h (Read.high g.slot law h u)).2.2
  obtain ⟨i,l⟩ := Basement.late g (lowWidth m) b d a
  obtain ⟨j,c⟩ := s.growth.reflectEq (g.lowIndex m h u)
  obtain ⟨z,e⟩ := s.growth.ready s.sat b
  refine ⟨max i (max j z),fun k v => ⟨?_,?_,l k (by omega)⟩⟩
  · exact Stable.eq (s.across (show j ≤ k by omega)).stable c
  exact Stable.ready (s.across (show z ≤ k by omega)).stable e

theorem payment (m : OnlyLow r) (h : r.top < 2)
    (u : Inputs (machine f) T r I I' O O') (a : Codes (machine f) T r I O x y) :
    ∃ j, ∀ k, j ≤ k → PaidAt s k r I I' O x y := by
  obtain ⟨i,b⟩ := g.eventually m h u a
  refine ⟨i+1,?_⟩
  rintro (_|k) v
  · omega
  have e := b k (by omega)
  refine ⟨b _ (by omega),?_,?_⟩
  · exact s.payFor (lowWidth m) e.related.first e.index.1
  exact s.payFor (lowWidth m) e.related.reverse.first e.index.2.1

end Window

end

/-! Reconcile the small table, its local outer table and the final
interpretation for the two concrete carrier keys. Auxiliary nodes in
the union agree with the internal reading after registration. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

structure Instance (s : Basement f) (H T : Terms M w) (k : Nat) (r : Levels)
    (I I' O x y : Digits M w) : Prop extends PaidAt s k r I I' O x y where
  home : Window s H T
  bound : OnlyLow r
  label : Labelled (machine f) r.shape (key (machine f) r I x)
  other : Labelled (machine f) r.shape (key (machine f) r I' y)

theorem Window.available (g : Window s H T) (m : OnlyLow r) (h : r.top < 2)
    (u : Inputs (machine f) T r I I' O O') (a : Codes (machine f) T r I O x y) :
    ∃ j, ∀ k, j ≤ k → Instance s H T k r I I' O x y := by
  obtain ⟨j,c⟩ := g.payment m h u a
  exact ⟨j,fun k l => ⟨c k l,g,m,mode fun z => (u.plain z).1,mode fun z => (u.plain z).2.1⟩⟩

namespace Instance
variable (t : Instance s H T k r I I' O x y)
include t

theorem resident : Extends (machine f) (s.table k) T :=
  (s.child k).chain t.home.across

theorem indexEq : Q (machine f) (s.room k) I = Q (machine f) T I :=
  ((s.up k).stable t.index.1).2.symm.trans (t.resident.stable t.index.1).2

theorem outEq (e : Q (machine f) T I z z') :
    Out (machine f) T r O z = Out (machine f) (s.room k) r O z := by
  rw [← (t.resident.stable t.index.1).2] at e
  exact (Stable.fiber t.resident.stable t.output e).symm.trans
    (Stable.fiber (s.up k).stable t.output e)

theorem clan (z : Digits M w) :
    Clan (machine f) T r I x z = Clan (machine f) (s.room k) r I x z := by
  unfold Clan
  rw [← s.readAt (t.left z)]
  unfold Node
  rw [t.home.unchanged]

theorem family (e : Q (machine f) (s.room k) I z z') :
    TypeEq (machine f) (s.table k) ((key (machine f) r I x).type (machine f) z)
      ((key (machine f) r I' y).type (machine f) z') := by
  have q := Core.carrierEq (s.top k) t.related e
    ((s.up k).grows (t.left z)) ((s.up k).grows (t.right z'))
  exact ⟨t.left z,t.right z',((s.up k).stable (t.left z)).2.trans
    (q.2.2.trans ((s.up k).stable (t.right z')).2.symm)⟩

theorem basis : Basis (machine f) (s.room k) r I I' O x y := by
  have a := t.related
  refine ⟨a,t.label,t.other,Stable.eq (s.up k).stable t.index,?_,
    Core.closedCarrier (s.top k) _,Core.arrangement (s.top k) _,
    Core.reads (s.top k) a.first,Core.samePay (s.top k) a.first⟩
  intro z z' e
  have v := Stable.eq (s.up k).stable (t.family e)
  exact ⟨_,_,rfl,rfl,v,Core.readCarrier (s.top k) v.1⟩

theorem describes (e : Q (machine f) T I z z') :
    Ordinary.Describes (machine f) T
      (some ((key (machine f) r I x).type (machine f) z))
      (some ((key (machine f) r I' y).type (machine f) z')) (Clan (machine f) T r I x z) := by
  rw [← t.indexEq] at e
  have v := t.family e
  rw [t.clan]
  exact ⟨_,_,rfl,rfl,Stable.eq t.resident.stable v,
    (t.resident.stable v.1).2.symm.trans (((s.up k).stable v.1).2.trans
      (Core.readCarrier (s.top k) ((s.up k).grows v.1)))⟩

end Instance
end

/-! Uniformity over all indices and over all *related pairs* of actual
inputs, including nonstandard nodes. The model sees the two predicates
of the saturation argument even though it need not contain the union. -/
noncomputable section
variable {D : Type} {M : Model D} {w : D}
variable {p : Rules (Digits M w)} {T : Terms M w} {n : Nat} {f : Frame M w}
variable {H : Terms M w} {s : Basement f} {c : Params (Digits M w)}

open GeneralIIR.Tight IIR.Schema IIR.Carrier
variable {r : Levels} {k d l : Nat}
variable {I I' O O' e e' x y z z' a b i j v v' u u' : Digits M w}

open IIR.Realize GeneralIIR.LevelSemantics
variable {S : Terms M w}

def values (m : Machine (Digits M w)) (R : Terms M w) (P P' i j x y : Digits M w) :=
  LiftRel (TypeEq m R) (Table.image m P i x) (Table.image m P' j y)

def allValues (m : Machine (Digits M w)) (V R : Terms M w) (p : Key (Digits M w))
    (P P' i j : Digits M w) :=
  ∀ x y, Node m V p i x y → values m R P P' i j x y

theorem valuesSeen (e : Basic (actual f) S) (P P' i j : Digits M w) :
    Basic (actual f) (values (machine f) S P P' i j) := by
  apply seen2
  intro X c a b h k
  have v := e.any c
  unfold values LiftRel Table.image
  repeat' eval_fact

theorem realValues {X : Type} {c : Scope D X} {i j a b : X → Digits M w}
    (e : Basic (actual f) S) (P P' : Digits M w)
    (v : Seen (actual f) c i) (w : Seen (actual f) c j)
    (h : Seen (actual f) c a) (k : Seen (actual f) c b) :
    Seen (actual f) c (fun x => values (machine f) S P P' (i x) (j x) (a x) (b x)) := by
  have z := e.any c
  unfold values LiftRel Table.image
  repeat' eval_fact

theorem allSeen (e : Basic (actual f) S) (v : Basic (actual f) T)
    (p : Key (Digits M w)) (P P' : Digits M w) :
    Basic (actual f) (allValues (machine f) T S p P P') := by
  apply seen2
  intro X c a b h k
  apply Seen.all
  apply Seen.all
  exact ((v.any _).node (.address _ p) h.down.down (Seen.new c _).down (Seen.new _ _)).imp
    (realValues e P P' h.down.down k.down.down (Seen.new c _).down (Seen.new _ _))

theorem valuesGrow {m : Machine (Digits M w)} (h : Stable m S T)
    {P P' : Digits M w} (e : values m S P P' i j x y) :
    values m T P P' i j x y := by
  obtain ⟨a,b,h₀,h₁,t⟩ := e
  exact ⟨a,b,h₀,h₁,Stable.eq h t⟩
end

end UniverseLevels.Bottom

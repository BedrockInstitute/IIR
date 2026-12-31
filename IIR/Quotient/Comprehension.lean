module

public import IIR.Quotient.Representatives

@[expose] public section

set_option autoImplicit false

/-! Type and term action. When the target representative changes, the displayed source type of the substitution changes with it. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

variable {A : Family Δ i} {f : Hom Γ Δ} {u : Value A}

def typeImage (A : Family Δ i) (f : Hom Γ Δ) :
    {B : Family Γ i // ∀ ⦃h a s⦄, Name₀ Δ h → Name₂ A a → Name₁ f s →
      Name₂ B (pull h i a s)} := by
  let c := (tRel Γ i).build ((S₀ Δ).and ((S₂ A).and (S₁ f)))
    (fun x => pull x.1 i x.2.1 x.2.2) (by
      rintro ⟨h,a,s⟩ ⟨h',a',s'⟩ ⟨p,q,r⟩ ⟨p',q',r'⟩ g e
      obtain ⟨t⟩ := compare p p'
      obtain ⟨v⟩ := compare q q' p
      obtain ⟨w⟩ := compare r r' e p
      exact ⟨(Tree.subst t (.univ i t.firstCtx) v w).convert (.univSub i w.firstMap)⟩)
  exact ⟨c.val,fun h a s p q r => c.property (h,a,s) ⟨p,q,r⟩⟩

def image (A : Family Δ i) (f : Hom Γ Δ) : Family Γ i := (typeImage A f).val

theorem imageName (p : Name₀ Δ h) (q : Name₂ A a) (r : Name₁ f s) :
    Name₂ (image A f) (pull h i a s) := (typeImage A f).property p q r

def act (u : Value A) (f : Hom Γ Δ) :
    {v : Value (image A f) // ∀ ⦃h a x s⦄, Name₀ Δ h → Name₂ A a →
      Name₃ u x → Name₁ f s → Name₃ v (.sub h a x s)} := by
  let c := (vRel (image A f)).build
    ((S₀ Δ).and ((S₂ A).and ((S₃ u).and (S₁ f))))
    (fun x => .sub x.1 x.2.1 x.2.2.1 x.2.2.2) (by
      rintro ⟨h,a,x,s⟩ ⟨h',a',x',s'⟩ ⟨p,q,r,b⟩ ⟨p',q',r',b'⟩
      obtain ⟨g,e⟩ := witness Γ
      obtain ⟨t⟩ := compare p p'
      obtain ⟨v⟩ := compare q q' p
      obtain ⟨w⟩ := compare r r' p q
      obtain ⟨m⟩ := compare b b' e p
      exact valueAt e (imageName p q b) (.subst t v w m))
  exact ⟨c.val,fun h a x s p q r b => c.property (h,a,x,s) ⟨p,q,r,b⟩⟩

def action (u : Value A) (f : Hom Γ Δ) : Value (image A f) := (act u f).val

theorem actName (p : Name₀ Δ h) (q : Name₂ A a) (r : Name₃ u x) (v : Name₁ f s) :
    Name₃ (action u f) (.sub h a x s) := (act u f).property p q r v

theorem imageId (A : Family Γ i) : image A (identity Γ) = A := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,q⟩ := witness A
  obtain ⟨t⟩ := well q p
  exact (typeEq p (imageName p q (idName Γ)) q).mpr ⟨t.actId⟩

theorem imageComp (A : Family Θ i) (f : Hom Δ Θ) (v : Hom Γ Δ) :
    image (image A f) v = image A (comp f v) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨r,u⟩ := witness Θ
  obtain ⟨a,b⟩ := witness A
  obtain ⟨s,c⟩ := witness f
  obtain ⟨t,d₀⟩ := witness v
  obtain ⟨a₀⟩ := well b u
  obtain ⟨v₀⟩ := well c q u
  obtain ⟨w₀⟩ := well d₀ p q
  exact (typeEq p (imageName q (imageName u b c) d₀)
    (imageName u b (compName q c d₀))).mpr ⟨a₀.actComp v₀ w₀⟩

def along {A B : Family Γ i} (e : A = B) (u : Value A) : Value B := e ▸ u

theorem alongName {A B : Family Γ i} (e : A = B) {u : Value A} (h : Name₃ u x) :
    Name₃ (along e u) x := castName e h

theorem actionId {A : Family Γ i} (t : Value A) :
    along (imageId A) (action t (identity Γ)) = t := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,q⟩ := witness A
  obtain ⟨x,r⟩ := witness t
  obtain ⟨b⟩ := well r p q
  exact (valueEq p q (alongName (imageId A) (actName p q r (idName Γ))) r).mpr ⟨.substId b⟩

theorem actionComp {A : Family Θ i} (t : Value A) (f : Hom Δ Θ) (v : Hom Γ Δ) :
    along (imageComp A f v) (action (action t f) v) = action t (comp f v) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨r,u⟩ := witness Θ
  obtain ⟨a,b⟩ := witness A
  obtain ⟨x,e⟩ := witness t
  obtain ⟨s,c⟩ := witness f
  obtain ⟨z,d₀⟩ := witness v
  obtain ⟨a₀⟩ := well b u
  obtain ⟨x₀⟩ := well e u b
  obtain ⟨v₀⟩ := well c q u
  obtain ⟨w₀⟩ := well d₀ p q
  let r₀ := compName q c d₀
  exact (valueEq p (imageName u b r₀)
    (alongName (imageComp A f v) (actName q (imageName u b c) (actName u b e c) d₀))
    (actName u b e r₀)).mpr ⟨.substComp a₀ x₀ v₀ w₀⟩

end GeneralIIR.CwF

/-! Context extension and pairing in arbitrary quotient fibres. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

variable {A : Family Γ i} {B : Family Δ i} {f : Hom Γ Δ}

def extPair (A : Family Γ i) :
    {V : Ctx d // ∀ ⦃g a⦄, Name₀ Γ g → Name₂ A a → Name₀ V (a :: g)} := by
  let e := (cRel d).build ((S₀ Γ).and (S₂ A)) (fun u => u.2 :: u.1) (by
    rintro ⟨g,a⟩ ⟨h,b⟩ ⟨p,q⟩ ⟨r,s⟩
    obtain ⟨x⟩ := compare p r
    obtain ⟨y⟩ := compare q s p
    exact ⟨.extend x y⟩)
  exact ⟨e.val,fun g a p q => e.property (g,a) ⟨p,q⟩⟩

def ext (A : Family Γ i) : Ctx d := (extPair A).val

theorem extName (p : Name₀ Γ g) (q : Name₂ A a) :
    Name₀ (ext A) (a :: g) := (extPair A).property p q

def drop (A : Family Γ i) : Hom (ext A) Γ :=
  (sRel (ext A) Γ).pack .p (by
    obtain ⟨g,p⟩ := witness Γ
    obtain ⟨a,q⟩ := witness A
    obtain ⟨u⟩ := well q p
    exact homAt (extName p q) p (.weaken u))

theorem dropName (A : Family Γ i) : Name₁ (drop A) .p := ⟨_,rfl⟩

def last (A : Family Γ i) : Value (image A (drop A)) :=
  (vRel (image A (drop A))).pack .q (by
    obtain ⟨g,p⟩ := witness Γ
    obtain ⟨a,q⟩ := witness A
    obtain ⟨u⟩ := well q p
    exact valueAt (extName p q) (imageName p q (dropName A)) (.last u))

theorem lastName (A : Family Γ i) : Name₃ (last A) .q := ⟨_,rfl⟩

def appendData (f : Hom Γ Δ) (B : Family Δ i) (v : Value (image B f)) :
    {w : Hom Γ (ext B) // ∀ ⦃b s x⦄, Name₂ B b → Name₁ f s → Name₃ v x →
      Name₁ w (.snoc b s x)} := by
  let e := (sRel Γ (ext B)).build ((S₂ B).and ((S₁ f).and (S₃ v)))
    (fun u => .snoc u.1 u.2.1 u.2.2) (by
      rintro ⟨b,s,x⟩ ⟨b',s',x'⟩ ⟨p,q,r⟩ ⟨p',q',r'⟩
      obtain ⟨g,w⟩ := witness Γ
      obtain ⟨h,k⟩ := witness Δ
      obtain ⟨t₁⟩ := compare p p' k
      obtain ⟨t₂⟩ := compare q q' w k
      obtain ⟨t₃⟩ := compare r r' w (imageName k p q)
      exact homAt w (extName k p) (.snoc t₁ t₂ t₃))
  exact ⟨e.val,fun b s x p q r => e.property (b,s,x) ⟨p,q,r⟩⟩

def append (f : Hom Γ Δ) (B : Family Δ i) (v : Value (image B f)) :
    Hom Γ (ext B) := (appendData f B v).val

theorem appendName {v : Value (image B f)} (p : Name₂ B b) (q : Name₁ f s) (r : Name₃ v x) :
    Name₁ (append f B v) (.snoc b s x) := (appendData f B v).property p q r

theorem dropAppend (f : Hom Γ Δ) (B : Family Δ i) (v : Value (image B f)) :
    comp (drop B) (append f B v) = f := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨b,r⟩ := witness B
  obtain ⟨s,u⟩ := witness f
  obtain ⟨x,w⟩ := witness v
  obtain ⟨a₀⟩ := well r q
  obtain ⟨f₀⟩ := well u p q
  obtain ⟨x₀⟩ := well w p (imageName q r u)
  exact (homEq p q (compName (extName q r) (dropName B) (appendName r u w)) u).mpr
    ⟨.first a₀ f₀ x₀⟩

theorem appendId (A : Family Γ i) :
    append (drop A) A (last A) = identity (ext A) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨a,r⟩ := witness A
  obtain ⟨a₀⟩ := well r p
  exact (homEq (extName p r) (extName p r)
    (appendName r (dropName A) (lastName A)) (idName (ext A))).mpr ⟨.snocId a₀⟩

end GeneralIIR.CwF

/-! The second projection must be transported through the first.
Every map into an extension is the pair of its two projections. -/
namespace GeneralIIR.CwF
open GeneralIIR SortCode

variable {d : Display} {i j k : Nat} {Γ Δ Θ Ξ : Ctx d}
  {g h r m : Context} {a b x y : Term} {s t z : Arr}

theorem lastAtAppend (f : Hom Γ Δ) (B : Family Δ i) (v : Value (image B f)) :
    image (image B (drop B)) (append f B v) = image B f :=
  (imageComp _ _ _).trans (congrArg (image B) (dropAppend f B v))

theorem lastAppend (f : Hom Γ Δ) (B : Family Δ i) (v : Value (image B f)) :
    along (lastAtAppend f B v) (action (last B) (append f B v)) = v := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨b,r⟩ := witness B
  obtain ⟨s,u⟩ := witness f
  obtain ⟨x,w⟩ := witness v
  obtain ⟨a₀⟩ := well r q
  obtain ⟨f₀⟩ := well u p q
  obtain ⟨x₀⟩ := well w p (imageName q r u)
  let t := actName (extName q r) (imageName q r (dropName B)) (lastName B) (appendName r u w)
  exact (valueEq p (imageName q r u) (alongName (lastAtAppend f B v) t) w).mpr
    ⟨.second a₀ f₀ x₀⟩

theorem appendComp (f : Hom Δ Θ) (B : Family Θ i) (v : Value (image B f)) (e : Hom Γ Δ) :
    comp (append f B v) e =
      append (comp f e) B (along (imageComp B f e) (action v e)) := by
  obtain ⟨g,p⟩ := witness Γ
  obtain ⟨h,q⟩ := witness Δ
  obtain ⟨r,k⟩ := witness Θ
  obtain ⟨b,n⟩ := witness B
  obtain ⟨s,u⟩ := witness f
  obtain ⟨x,w⟩ := witness v
  obtain ⟨t,c⟩ := witness e
  obtain ⟨a₀⟩ := well n k
  obtain ⟨f₀⟩ := well u q k
  obtain ⟨x₀⟩ := well w q (imageName k n u)
  obtain ⟨t₀⟩ := well c p q
  let v₀ := alongName (imageComp B f e) (actName q (imageName k n u) w c)
  exact (homEq p (extName k n) (compName q (appendName n u w) c)
    (appendName n (compName q u c) v₀)).mpr ⟨.snocComp a₀ f₀ x₀ t₀⟩

def component (B : Family Δ i) (f : Hom Γ (ext B)) : Value (image B (comp (drop B) f)) :=
  along (imageComp B (drop B) f) (action (last B) f)

theorem reconstruct (B : Family Δ i) (f : Hom Γ (ext B)) :
    append (comp (drop B) f) B (component B f) = f :=
  (appendComp (drop B) B (last B) f).symm.trans
    ((congrArg (fun e => comp e f) (appendId B)).trans (leftUnit f))

def join (B : Family Δ i) (t : Σ f : Hom Γ Δ, Value (image B f)) : Hom Γ (ext B) :=
  append t.1 B t.2
def split (B : Family Δ i) (f : Hom Γ (ext B)) : Σ f : Hom Γ Δ, Value (image B f) :=
  ⟨comp (drop B) f, component B f⟩

theorem alongHEq {A B : Family Γ i} (e : A = B) (u : Value A) :
    HEq (along e u) u := by
  cases e
  exact HEq.rfl

theorem splitJoin (B : Family Δ i) (t : Σ f : Hom Γ Δ, Value (image B f)) :
    split B (join B t) = t := by
  obtain ⟨f,v⟩ := t
  refine Sigma.ext (dropAppend f B v) ?_
  let w := action (last B) (append f B v)
  exact (alongHEq (imageComp B (drop B) (append f B v)) w).trans
    ((alongHEq (lastAtAppend f B v) w).symm.trans (heq_of_eq (lastAppend f B v)))

theorem joinSplit (B : Family Δ i) (f : Hom Γ (ext B)) :
    join B (split B f) = f := reconstruct B f

def lift (A : Family Δ i) (f : Hom Γ Δ) : Hom (ext (image A f)) (ext A) :=
  append (comp f (drop (image A f))) A
    (along (imageComp A f (drop (image A f))) (last (image A f)))

theorem liftName {A : Family Δ i} {f : Hom Γ Δ}
    (p : Name₀ Γ g) (q : Name₂ A a) (u : Name₁ f s) :
    Name₁ (lift A f) (Arr.lift g a s) :=
  appendName q (compName p u (dropName _))
    (alongName (imageComp A f (drop (image A f))) (lastName _))

end GeneralIIR.CwF

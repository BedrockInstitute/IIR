module

public import IIR.LeastHeight.Logic

@[expose] public section

set_option autoImplicit false

set_option maxRecDepth 3000
set_option maxHeartbeats 640000
namespace Annotated.Layered.Ground.Width
open Annotated.Write hiding U
open Annotated.Layered.StableTest.Width (Bin bin join half halfAt joinAt sectionEq constCase constCaseAt constCaseEq)
open Annotated.Layered.Script
open Annotated.Layered.Script.Arithmetic hiding K
open Annotated.Layered.Mahlo (Able)
open Annotated.Layered.Tableau (Coin)
variable [Book] {X Y : Type} {E : Base X} {L : Base Y} {m : Y → X}

section
variable {A B C T s t a b c u v z f g n F I J p q x y : Obj X} {i j k l : Nat}

section
/-! An accepted mask always decodes to the two requested tests. -/
def offered (b f : Obj X) := fair (grant (gate b f)) (ticket b f)
def permit (b : Obj X) : Obj X :=
  fun x => pi (choices b x) (fun u => offered b (K u) x)

def decodeYes {X : Type} : Obj X :=
  abs (choices (K yes)) (offered (K yes) Prod.snd)
    (funOf (grant (gate (K yes) Prod.snd)) (ticket (K yes) Prod.snd)
      (bothKeys (K yes) (Prod.snd ∘ Prod.fst) baseYes Prod.snd))
def decodeNo {X : Type} : Obj X :=
  abs (choices (K no)) (offered (K no) Prod.snd)
    (funOf (grant (gate (K no) Prod.snd)) (ticket (K no) Prod.snd)
      (off (ticket (K no) (Prod.snd ∘ Prod.fst)) Prod.snd))
def decode (b f q : Obj X) :=
  call (grant (gate b f)) (ticket b f)
    (act (choices b) (offered (b ∘ Prod.fst) Prod.snd)
      (splitBit (permit Prod.snd) decodeYes decodeNo b) f) q

theorem offeredAt (b₀ : Bit E b) (f₀ : TermAt E f (choices b)) :
    Form E (offered b f) 0 :=
  funSpace (granted (gateAt b₀ f₀)) (ticketForm b₀ f₀)
theorem permitAt (b₀ : Bit E b) : Form E (permit b) 0 :=
  let t := choicesAt b₀
  makePi t (offeredAt (b₀.pull t.drop) t.var)

theorem decodeYesAt (E : Base X) : TermAt E decodeYes (permit (K yes)) := by
  let a := choicesAt (trueBit E)
  let d := granted (gateAt (trueBit _) a.var)
  let e := grantEq (gateYes a.var)
  let y := d.var.conv (e.pull d.drop)
  let t := assemble (trueBit _) (a.var.pull d.drop) (baseAt _) y
  exact lambda a (offeredAt (trueBit _) a.var)
    (funLam d (ticketForm (trueBit _) a.var) t)

theorem decodeNoAt (E : Base X) : TermAt E decodeNo (permit (K no)) := by
  let a := choicesAt (falseBit E)
  let d := granted (gateAt (falseBit _) a.var)
  let v := ticketForm (falseBit _) a.var
  let e := grantEq (gateNo a.var)
  let y := d.var.conv (e.pull d.drop)
  exact lambda a (offeredAt (falseBit _) a.var) (funLam d v (offAt (v.wk d.drop) y))

theorem decodeAt (b₀ : Bit E b) (f₀ : TermAt E f (choices b))
    (q₀ : TermAt E q (grant (gate b f))) : TermAt E (decode b f q) (ticket b f) := by
  let t := splitAtBit (permitAt (bit E).var) (decodeYesAt E) (decodeNoAt E) b₀
  let u := choicesAt b₀
  let k := applyTerm u (offeredAt (b₀.pull u.drop) u.var) t f₀
  exact use (granted (gateAt b₀ f₀)) (ticketForm b₀ f₀) k q₀

end

section
/-! To write a pair into the single test it suffices to check the
positive Boolean, then transport the statement about all continuations. -/
def accepts (b f : Obj X) := fair (ticket b f) (grant (gate b f))
def issue (b : Obj X) : Obj X :=
  fun x => pi (choices b x) (fun u => accepts b (K u) x)

theorem acceptsAt (b₀ : Bit E b) (f₀ : TermAt E f (choices b)) :
    Form E (accepts b f) 0 :=
  funSpace (ticketForm b₀ f₀) (granted (gateAt b₀ f₀))
theorem issueAt (b₀ : Bit E b) : Form E (issue b) 0 :=
  let t := choicesAt b₀
  makePi t (acceptsAt (b₀.pull t.drop) t.var)

theorem writeYes (f₀ : TermAt E f (choices (K yes))) (z₀ : TermAt E z (ticket (K yes) f)) :
    Able E (grant (gate (K yes) f)) := by
  let h := trueBit E
  let g := granted h
  let p := firstKeyAt h f₀ z₀
  let q := lastKeyAt h f₀ z₀
  let t := granted (showAtBit (h.pull g.drop) (f₀.pull g.drop) g.var)
  let d := unique h p (baseAt E)
  have r : Able E (grant (showAt (K yes) f baseYes)) := d.lift g p (baseAt E) t ⟨_,q⟩
  obtain ⟨_,u⟩ := r
  exact ⟨_,u.conv (grantEq (gateYes f₀)).rev⟩

theorem issueYes (E : Base X) : Able E (issue (K yes)) := by
  let g := choicesAt (trueBit E)
  let a := ticketForm (trueBit _) g.var
  obtain ⟨_,u⟩ := writeYes (g.var.pull a.drop) a.var
  exact ⟨_,lambda g (acceptsAt (trueBit _) g.var)
    (funLam a (granted (gateAt (trueBit _) g.var)) u)⟩

theorem encode (b₀ : Bit E b) (f₀ : TermAt E f (choices b)) (z₀ : TermAt E z (ticket b f)) :
    Able E (grant (gate b f)) := by
  have s : Coin E 0 (K bool) b (K yes) := ⟨_,firstKeyAt b₀ f₀ z₀⟩
  have h : Able E (issue b) := (s.rev (bit E) b₀ (trueBit E)).lift (bit E)
    (trueBit E) b₀ (issueAt (bit E).var) (issueYes E)
  obtain ⟨_,d⟩ := h
  let m := choicesAt b₀
  exact ⟨_,use (ticketForm b₀ f₀) (granted (gateAt b₀ f₀))
    (applyTerm m (acceptsAt (b₀.pull m.drop) m.var) d f₀) z₀⟩

end

section
/-! The packed pair of checks has a unique inhabitant up to an
object-language path. First vary the second check over a fixed first
answer. Then transport the whole family over the first check. -/
def handles (b f z p : Obj X) : Obj X :=
  fun r => pi (grant (showAt b f p) r) (fun q =>
    ident 0 (ticket b f r) (z r) (bothKeys b f p (K q) r))

variable (b₀ : Bit E b) (f₀ : TermAt E f (choices b)) (z₀ : TermAt E z (ticket b f))
include b₀ f₀ z₀

theorem handlesAt (p₀ : TermAt E p (grant b)) : Form E (handles b f z p) 0 := by
  let h := granted (showAtBit b₀ f₀ p₀)
  exact makePi h (idForm ((ticketForm b₀ f₀).wk h.drop) (z₀.pull h.drop)
    (assemble (b₀.pull h.drop) (f₀.pull h.drop) (p₀.pull h.drop) h.var))

theorem lastFree (q₀ : TermAt E q (grant (showAt b f (firstKey b f z)))) :
    Coin E 0 (ticket b f) z (bothKeys b f (firstKey b f z) q) := by
  let p₀ := firstKeyAt b₀ f₀ z₀
  let a₀ := showAtBit b₀ f₀ p₀
  let h := granted a₀
  let r := lastKeyAt b₀ f₀ z₀
  have e := (etaPair (granted b₀) (stampAt b₀ f₀) z₀).rev
  exact (unique a₀ r q₀).lift h r q₀
    (idForm ((ticketForm b₀ f₀).wk h.drop) (z₀.pull h.drop)
      (assemble (b₀.pull h.drop) (f₀.pull h.drop) (p₀.pull h.drop) h.var))
    (Coin.ofEq (ticketForm b₀ f₀) z₀ e)

theorem ownKeys : Able E (handles b f z (firstKey b f z)) := by
  let p₀ := firstKeyAt b₀ f₀ z₀
  let h := granted (showAtBit b₀ f₀ p₀)
  obtain ⟨_,t⟩ := lastFree (b₀.pull h.drop) (f₀.pull h.drop) (z₀.pull h.drop) h.var
  exact ⟨_,lambda h (idForm ((ticketForm b₀ f₀).wk h.drop) (z₀.pull h.drop)
    (assemble (b₀.pull h.drop) (f₀.pull h.drop) (p₀.pull h.drop) h.var)) t⟩

theorem firstFree (p₀ : TermAt E p (grant b)) : Able E (handles b f z p) := by
  let h := granted b₀
  let a := firstKeyAt b₀ f₀ z₀
  exact (unique b₀ a p₀).lift h a p₀
    (handlesAt (b₀.pull h.drop) (f₀.pull h.drop) (z₀.pull h.drop) h.var)
    (ownKeys b₀ f₀ z₀)

theorem ticketUnique (p₀ : TermAt E p (grant b)) (q₀ : TermAt E q (grant (showAt b f p))) :
    Coin E 0 (ticket b f) z (bothKeys b f p q) := by
  let h := granted (showAtBit b₀ f₀ p₀)
  obtain ⟨_,t⟩ := firstFree b₀ f₀ z₀ p₀
  exact ⟨_,applyTerm h (idForm ((ticketForm b₀ f₀).wk h.drop) (z₀.pull h.drop)
    (assemble (b₀.pull h.drop) (f₀.pull h.drop) (p₀.pull h.drop) h.var)) t q₀⟩

end

section
/-! One Boolean tests the two projections of a single centre. The second
test is a continuation that can inspect the first proof. -/
def label (i : Nat) (C I z : Obj X) := mark i C I (half C true z)
def left (i : Nat) (C I z : Obj X) := field i C I (half C true z)
def start (i : Nat) (C I z a : Obj X) := point i C I (half C true z) a
def ask (i : Nat) (C I J z a : Obj X) :=
  mark i C (row i C I J (start i C I z a)) (half C false z)
def right (i : Nat) (C I J z a : Obj X) :=
  field i C (row i C I J (start i C I z a)) (half C false z)
def thread (i : Nat) (C I J z : Obj X) :=
  funOf (grant (label i C I z)) (K bool)
    (ask i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) (z ∘ Prod.fst) Prod.snd)
def route (i : Nat) (C I J z t : Obj X) :=
  grant (showAt (label i C I z) (thread i C I J z) t)
def bits (i : Nat) (C I J z : Obj X) :=
  ticket (label i C I z) (thread i C I J z)
def probe (i : Nat) (C I J z : Obj X) :=
  gate (label i C I z) (thread i C I J z)
def net (i : Nat) (C I J : Obj X) :=
  funOf (Bin C) (K bool)
    (probe i (C ∘ Prod.fst) (I ∘ Prod.fst) (J ∘ Prod.fst) Prod.snd)

variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C))
include c₀ i₀

omit [Low i] in
theorem labelAt (h : TermAt E z (Bin C)) : Bit E (label i C I z) :=
  markAt c₀ i₀ (halfAt c₀ true h)
theorem leftTest (h : TermAt E z (Bin C)) : Same E (left i C I z) (grant (label i C I z)) i :=
  fieldTest c₀ i₀ (halfAt c₀ true h)
theorem startAt (h : TermAt E z (Bin C)) (a₀ : TermAt E a (left i C I z)) :
    TermAt E (start i C I z a) (Slots i C I) :=
  pointAt c₀ i₀ (halfAt c₀ true h) a₀

variable (j₀ : TermAt E J (Rows i C I))
include j₀

theorem askAt (h : TermAt E z (Bin C)) (a₀ : TermAt E a (grant (label i C I z))) :
    Bit E (ask i C I J z a) :=
  markAt c₀ (rowAt c₀ i₀ j₀ (startAt c₀ i₀ h (a₀.conv (leftTest c₀ i₀ h).rev)))
    (halfAt c₀ false h)

theorem threadAt (h : TermAt E z (Bin C)) :
    TermAt E (thread i C I J z) (choices (label i C I z)) := by
  let p := granted (labelAt c₀ i₀ h)
  let f := p.drop
  exact funLam p (bit E) (askAt (c₀.wk f) (i₀.pull f) (j₀.pull f) (h.pull f) p.var)

omit c₀ i₀ j₀ [WithComputation] [Low i] in
theorem levelGrant (d : EqAt E x y (K bool)) [Low j] :
    Same E (grant x) (grant y) j :=
  (congrArg (Same E (grant x) (grant y)) (Low.zero (i:=j))).mpr (grantEq d)

theorem threadEq (h : TermAt E z (Bin C)) (a₀ : TermAt E a (left i C I z)) :
    Same E (route i C I J z a) (right i C I J z a) i := by
  let p := granted (labelAt c₀ i₀ h)
  let f := p.drop
  let d := beta p (bit _) (askAt (c₀.wk f) (i₀.pull f) (j₀.pull f) (h.pull f) p.var)
    (a₀.conv (leftTest c₀ i₀ h))
  let e := fieldTest c₀ (rowAt c₀ i₀ j₀ (startAt c₀ i₀ h a₀)) (halfAt c₀ false h)
  exact (levelGrant (j:=i) d).thenEq e.rev

theorem bitsAt (h : TermAt E z (Bin C)) : Form E (bits i C I J z) 0 :=
  ticketForm (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h)

theorem probeAt (h : TermAt E z (Bin C)) : Bit E (probe i C I J z) :=
  gateAt (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h)

theorem netAt : TermAt E (net i C I J) (Marks i C) := by
  let p := bin c₀
  let f := p.drop
  exact funLam p (bit E) (probeAt (c₀.wk f) (i₀.pull f) (j₀.pull f) p.var)

theorem netEq (h : TermAt E z (Bin C)) :
    Same E (field i C (net i C I J) z) (grant (probe i C I J z)) i := by
  let p := bin c₀
  let f := p.drop
  let d := beta p (bit _) (probeAt (c₀.wk f) (i₀.pull f) (j₀.pull f) p.var) h
  exact (fieldTest c₀ (netAt c₀ i₀ j₀) h).thenEq (levelGrant (j:=i) d)

end

section
def old (i : Nat) (C I J z t : Obj X) : Obj X :=
  firstKey (label i C I z) (thread i C I J z) t
def new (i : Nat) (C I J z t : Obj X) : Obj X :=
  lastKey (label i C I z) (thread i C I J z) t
def outerAt (i : Nat) (C I J z t : Obj X) : Obj X :=
  start i C I z (old i C I J z t)
def innerAt (i : Nat) (C I J z t : Obj X) : Obj X :=
  point i C (row i C I J (outerAt i C I J z t)) (half C false z) (new i C I J z t)
def unpack (i : Nat) (C I J s : Obj X) :=
  let z := root i C (net i C I J) s
  decode (label i C I z) (thread i C I J z) (key i C (net i C I J) s)
def outer (i : Nat) (C I J s : Obj X) :=
  outerAt i C I J (root i C (net i C I J) s) (unpack i C I J s)
def inner (i : Nat) (C I J s : Obj X) :=
  innerAt i C I J (root i C (net i C I J) s) (unpack i C I J s)

variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
include c₀ i₀ j₀

theorem oldAt (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (old i C I J z t) (left i C I z) :=
  (firstKeyAt (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) p).conv (leftTest c₀ i₀ h).rev

theorem newAt (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (new i C I J z t) (right i C I J z (old i C I J z t)) :=
  (lastKeyAt (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) p).conv
    (threadEq c₀ i₀ j₀ h (oldAt c₀ i₀ j₀ h p))

theorem older (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (outerAt i C I J z t) (Slots i C I) :=
  startAt c₀ i₀ h (oldAt c₀ i₀ j₀ h p)

theorem newer (h : TermAt E z (Bin C)) (p : TermAt E t (bits i C I J z)) :
    TermAt E (innerAt i C I J z t) (Slots i C (row i C I J (outerAt i C I J z t))) :=
  pointAt c₀ (rowAt c₀ i₀ j₀ (older c₀ i₀ j₀ h p)) (halfAt c₀ false h) (newAt c₀ i₀ j₀ h p)

theorem unpackAt (p : TermAt E s (Slots i C (net i C I J))) :
    TermAt E (unpack i C I J s) (bits i C I J (root i C (net i C I J) s)) := by
  let g := netAt c₀ i₀ j₀
  let r := rootAt c₀ g p
  exact decodeAt (labelAt c₀ i₀ r) (threadAt c₀ i₀ j₀ r) ((keyAt c₀ g p).conv (netEq c₀ i₀ j₀ r))

theorem recoverOld (p : TermAt E s (Slots i C (net i C I J))) :
    TermAt E (outer i C I J s) (Slots i C I) := by
  let g := netAt c₀ i₀ j₀
  let r := rootAt c₀ g p
  exact older c₀ i₀ j₀ r (unpackAt c₀ i₀ j₀ p)

theorem recoverNew (p : TermAt E s (Slots i C (net i C I J))) :
    TermAt E (inner i C I J s) (Slots i C (row i C I J (outer i C I J s))) := by
  let g := netAt c₀ i₀ j₀
  let r := rootAt c₀ g p
  exact newer c₀ i₀ j₀ r (unpackAt c₀ i₀ j₀ p)

end

end

section
variable {A B C T s t a b c u v z f g n F I J x y : Obj X} {i j k l : Nat}

section
def center (i : Nat) (C I J a b : Obj X) :=
  join i C (root i C I a) (root i C (row i C I J a) b)
def mix (i : Nat) (C I J a b : Obj X) : Obj X :=
  let z := center i C I J a b
  bothKeys (label i C I z) (thread i C I J z)
    (key i C I a) (key i C (row i C I J a) b)

variable [WithComputation] [Low i]

variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
  (p : TermAt E a (Slots i C I)) (q : TermAt E b (Slots i C (row i C I J a)))
include c₀ i₀ j₀ p q

theorem centered : TermAt E (center i C I J a b) (Bin C) :=
  joinAt c₀ (rootAt c₀ i₀ p) (rootAt c₀ (rowAt c₀ i₀ j₀ p) q)

theorem leftEq : EqAt E (half C true (center i C I J a b)) (root i C I a) (Bin C) :=
  sectionEq c₀ (rootAt c₀ i₀ p) (rootAt c₀ (rowAt c₀ i₀ j₀ p) q) true
theorem rightEq : EqAt E (half C false (center i C I J a b))
    (root i C (row i C I J a) b) (Bin C) :=
  sectionEq c₀ (rootAt c₀ i₀ p) (rootAt c₀ (rowAt c₀ i₀ j₀ p) q) false

theorem mixOne : TermAt E (key i C I a) (left i C I (center i C I J a b)) :=
  (keyAt c₀ i₀ p).conv (fieldEq c₀ i₀ (leftEq c₀ i₀ j₀ p q)).rev

theorem startEq : EqAt E (start i C I (center i C I J a b) (key i C I a))
    a (Slots i C I) :=
  (pointEq c₀ i₀ (leftEq c₀ i₀ j₀ p q) (mixOne c₀ i₀ j₀ p q).same).thenEq
    (pointRestore c₀ i₀ p)

theorem mixTwo : TermAt E (key i C (row i C I J a) b)
    (route i C I J (center i C I J a b) (key i C I a)) := by
  let s := threadEq c₀ i₀ j₀ (centered c₀ i₀ j₀ p q) (mixOne c₀ i₀ j₀ p q)
  let t := change c₀ (rowEq c₀ i₀ j₀ (startEq c₀ i₀ j₀ p q)) (rightEq c₀ i₀ j₀ p q)
  exact (keyAt c₀ (rowAt c₀ i₀ j₀ p) q).conv (s.thenEq t).rev

theorem mixYes : TermAt E (key i C I a) (grant (label i C I (center i C I J a b))) :=
  (mixOne c₀ i₀ j₀ p q).conv (leftTest c₀ i₀ (centered c₀ i₀ j₀ p q))

theorem mixAt : TermAt E (mix i C I J a b) (bits i C I J (center i C I J a b)) := by
  let h := centered c₀ i₀ j₀ p q
  exact assemble (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) (mixYes c₀ i₀ j₀ p q) (mixTwo c₀ i₀ j₀ p q)

theorem netPoint : Able E (field i C (net i C I J) (center i C I J a b)) := by
  let h := centered c₀ i₀ j₀ p q
  obtain ⟨_,w⟩ := encode (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) (mixAt c₀ i₀ j₀ p q)
  exact ⟨_,w.conv (netEq c₀ i₀ j₀ h).rev⟩

theorem zipAt :
    ∃ z, TermAt E z (Slots i C (net i C I J)) ∧
      EqAt E (root i C (net i C I J) z) (center i C I J a b) (Bin C) := by
  let h := centered c₀ i₀ j₀ p q
  let r := netAt c₀ i₀ j₀
  obtain ⟨_,w⟩ := netPoint c₀ i₀ j₀ p q
  exact ⟨_,pointAt c₀ r h w,firstBeta (bin c₀) (checksAt c₀ r) h w⟩

end

section
variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C)) (j₀ : TermAt E J (Rows i C I))
  (p : TermAt E a (Slots i C I)) (q : TermAt E b (Slots i C (row i C I J a)))
include c₀ i₀ j₀ p q

theorem mixBranch :
    let z := center i C I J a b
    TermAt E (key i C (row i C I J a) b)
      (call (grant (label i C I z)) (K (U 0))
        (stamp (label i C I z) (thread i C I J z)) (key i C I a)) := by
  let h := centered c₀ i₀ j₀ p q
  exact (mixTwo c₀ i₀ j₀ p q).conv
    (stampBeta (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) (mixYes c₀ i₀ j₀ p q)).rev

theorem visibleOuter :
    EqAt E (outerAt i C I J (center i C I J a b) (mix i C I J a b)) a (Slots i C I) := by
  let h := centered c₀ i₀ j₀ p q
  let e := firstBeta (granted (labelAt c₀ i₀ h)) (stampAt (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h))
    (mixYes c₀ i₀ j₀ p q) (mixBranch c₀ i₀ j₀ p q)
  exact (pointEq c₀ i₀ (leftEq c₀ i₀ j₀ p q) (e.conv (leftTest c₀ i₀ h).rev)).thenEq (pointRestore c₀ i₀ p)

theorem visibleInner :
    EqAt E (innerAt i C I J (center i C I J a b) (mix i C I J a b)) b
      (Slots i C (row i C I J a)) := by
  let h := centered c₀ i₀ j₀ p q
  let e := secondBeta (granted (labelAt c₀ i₀ h)) (stampAt (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h))
    (mixYes c₀ i₀ j₀ p q) (mixBranch c₀ i₀ j₀ p q)
  let path := rowEq c₀ i₀ j₀ (visibleOuter c₀ i₀ j₀ p q)
  let m := rightEq c₀ i₀ j₀ p q
  let r := threadEq c₀ i₀ j₀ h (mixOne c₀ i₀ j₀ p q)
  let s := change c₀ (rowEq c₀ i₀ j₀ (startEq c₀ i₀ j₀ p q)) m
  let d := stampBeta (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) (mixYes c₀ i₀ j₀ p q)
  let t := ((e.conv d).conv (r.thenEq s)).conv (change c₀ path m).rev
  exact ((changePoint c₀ path m t).conv (slotsEq c₀ path)).thenEq
    (pointRestore c₀ (rowAt c₀ i₀ j₀ p) q)

theorem visibleAt (u : TermAt E t (bits i C I J (center i C I J a b))) :
    Coin E 0 (bits i C I J (center i C I J a b)) t (mix i C I J a b) :=
  let h := centered c₀ i₀ j₀ p q
  ticketUnique (labelAt c₀ i₀ h) (threadAt c₀ i₀ j₀ h) u (mixYes c₀ i₀ j₀ p q) (mixTwo c₀ i₀ j₀ p q)

end

section
variable {D : Family X}

def column (i : Nat) (C I : Obj X) (D : Family X) :=
  funOf (Slots i C I) (Marks i C) D
def sizes (i : Nat) (C : Obj X) (D : Family X) :=
  Slots i (C ∘ Prod.fst) D
def batch (i : Nat) (C I : Obj X) (D : Family X) :=
  net i C I (column i C I D)
def id1 (i : Nat) (C I : Obj X) (D : Family X) (a : Obj X) :=
  outer i C I (column i C I D) a
def id2 (i : Nat) (C I : Obj X) (D : Family X) (a : Obj X) :=
  inner i C I (column i C I D) a

variable [WithComputation] [Low i]
variable (c₀ : Form E C i) (i₀ : TermAt E I (Marks i C))
  (d₀ : TermAt (slotsAt c₀ i₀).bind D (Marks i (C ∘ Prod.fst)))
include c₀ i₀ d₀

theorem columnAt : TermAt E (column i C I D) (Rows i C I) :=
  funLam (slotsAt c₀ i₀) (marksAt c₀) d₀

theorem batchAt : TermAt E (batch i C I D) (Marks i C) :=
  netAt c₀ i₀ (columnAt c₀ i₀ d₀)

theorem sizesAt : Form (slotsAt c₀ i₀).bind (sizes i C D) i :=
  slotsAt (c₀.wk (slotsAt c₀ i₀).drop) d₀

theorem indexEq (u : TermAt E a (Slots i C I)) :
    Same E (Slots i C (row i C I (column i C I D) a)) (fill (sizes i C D) a) i :=
  slotsEq c₀ (beta (slotsAt c₀ i₀) ((marksAt c₀).wk (slotsAt c₀ i₀).drop) d₀ u)

theorem id1At (u : TermAt E z (Slots i C (batch i C I D))) :
    TermAt E (id1 i C I D z) (Slots i C I) :=
  recoverOld c₀ i₀ (columnAt c₀ i₀ d₀) u

theorem id2At (u : TermAt E z (Slots i C (batch i C I D))) :
    TermAt E (id2 i C I D z) (fill (sizes i C D) (id1 i C I D z)) :=
  (recoverNew c₀ i₀ (columnAt c₀ i₀ d₀) u).conv (indexEq c₀ i₀ d₀ (id1At c₀ i₀ d₀ u))

def address (i : Nat) (C I : Obj X) (D : Family X) (a b : Obj X) :=
  center i C I (column i C I D) a b

variable (p : TermAt E a (Slots i C I)) (q : TermAt E b (fill (sizes i C D) a))
include p q

theorem indexAt :
    ∃ z, TermAt E z (Slots i C (batch i C I D)) ∧
      EqAt E (root i C (batch i C I D) z) (address i C I D a b) (Bin C) :=
  zipAt c₀ i₀ (columnAt c₀ i₀ d₀) p (q.conv (indexEq c₀ i₀ d₀ p).rev)

end

end

end Annotated.Layered.Ground.Width

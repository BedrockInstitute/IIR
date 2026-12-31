module

public import IIR.Arithmetization.Interpretation

@[expose] public section

set_option autoImplicit false

/-! Invert an internal certificate at its last inference. Read just the required
premises in the same table, retaining their original heights even when these are
nonstandard. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {P : Program} {x : Element u}

theorem last (g : Element.accepted u P x) :
    ∃ c ∈ P, ∃ v, x = applyPat v c.out ∧ ∀ p ∈ c.args, Element.accepted u P (applyPat v p) := by
  obtain ⟨A,R,h,ok,t⟩ := g
  obtain ⟨c,hc,v,hv,f,args⟩ := Rel.replay u.S.ext ok t
  let σ : Fin c.arity → Element u := fun i => ⟨v i,A,ok.1,hv i⟩
  refine ⟨c,hc,σ,Element.ext (exact_value (σ := σ) f),fun p hp => ?_⟩
  obtain ⟨y,_,k,_,fy,q⟩ := args p hp
  have e := exact_value (σ := σ) fy
  rw [e] at q
  exact ⟨A,R,k,ok,q⟩

def bindName {α : Type} [Cells α] (x : α) (t : Name α) :=
  join x (join t.pos t.neg)

theorem bind_inj {a b : Element u} {t w : Name (Element u)}
    (h : bindName a t = bindName b w) : a = b ∧ t = w := by
  obtain ⟨x,y⟩ := Element.pair_inj h
  obtain ⟨p,q⟩ := Element.pair_inj y
  cases t
  cases w
  exact ⟨x,by simp_all⟩

def baseName : Clause := Rules.mk0 (bindName z seed,[])
def stepName : Clause := Rules.mk6 fun a b p q r s =>
  (bindName (join a b) (link ⟨p,q⟩ ⟨r,s⟩),[bindName a ⟨p,q⟩,bindName b ⟨r,s⟩])
def nameProgram : Program := [baseName,stepName]

def Mark (a : Element u) (p : Name (Element u)) :=
  Element.accepted u nameProgram (bindName a p)

theorem pat_bind {α : Type} [Cells α] {k : Nat} (v : Fin k → α) (a : Pat k)
    (q : Name (Pat k)) :
    applyPat v (bindName a q) = bindName (applyPat v a) (applyName v q) := rfl

theorem pat_base (v : Fin 0 → Element u) :
    applyPat v baseName.out = bindName z seed := by
  change applyPat v (bindName z seed) = _
  rw [pat_bind,pat_zero,pat_seed]

theorem pat_step (v : Fin 6 → Element u) :
    applyPat v stepName.out = bindName (join (v 0) (v 1)) (link ⟨v 2,v 3⟩ ⟨v 4,v 5⟩) := by
  change applyPat v (bindName (join (.var 0) (.var 1))
    (link ⟨.var 2,.var 3⟩ ⟨.var 4,.var 5⟩)) = _
  rw [pat_bind,pat_link]
  rfl

end SetLogic.Horn.Runtime

/-! Decompose the graph of names along the internal code. Given the premises, build
the parent name in the same program. Conversely, recover the two subgraphs witnessing
the premises. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {P : Program} {a b x : Element u} {t v w : Name (Element u)}

theorem Mark.zero (u : Site) : Mark (z : Element u) seed := by
  rw [Mark,← pat_base Fin.elim0]
  apply Element.accepts u nameProgram baseName List.mem_cons_self
  exact fun _ h => (List.not_mem_nil h).elim

theorem Mark.pair (l : Mark a v) (r : Mark b w) : Mark (join a b) (link v w) := by
  let σ := cons a (cons b (cons v.pos (cons v.neg (cons w.pos (cons w.neg Fin.elim0)))))
  have g : Element.accepted u nameProgram (applyPat σ stepName.out) := by
    apply Element.accepts u nameProgram stepName
      (List.mem_cons_of_mem _ List.mem_cons_self)
    intro p hp
    rcases List.mem_cons.mp hp with e | h
    · subst p
      exact l
    · have e := List.mem_singleton.mp h
      subst p
      exact r
  rw [pat_step] at g
  exact g

theorem Mark.view (h : Mark x t) :
    (x = z ∧ t = seed) ∨ ∃ a b v w, x = join a b ∧ t = link v w ∧ Mark a v ∧ Mark b w := by
  obtain ⟨c,hc,σ,g,e⟩ := last h
  rcases List.mem_cons.mp hc with rfl | q
  · left
    change bindName x t = applyPat (σ : Fin 0 → Element u) baseName.out at g
    exact bind_inj (g.trans (pat_base σ))
  · have k := List.mem_singleton.mp q
    subst c
    obtain ⟨p,r⟩ := bind_inj (g.trans (pat_step σ))
    exact .inr ⟨_,_,_,_,p,r,e _ List.mem_cons_self,
      e _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem Mark.at_zero (h : Mark (u := u) z t) : t = seed := by
  rcases h.view with g | ⟨a,b,_,_,e,_⟩
  · exact g.2
  · exact (Element.pair_ne a b e.symm).elim

theorem Mark.at_pair (h : Mark (join a b) t) :
    ∃ v w, t = link v w ∧ Mark a v ∧ Mark b w := by
  rcases h.view with g | ⟨_,_,v,w,e,f,l,r⟩
  · exact (Element.pair_ne a b g.1).elim
  · obtain ⟨rfl,rfl⟩ := Element.pair_inj e
    exact ⟨v,w,f,l,r⟩

theorem Defined.mark {n : Nat} {a b c : Tuple u n → Element u}
    (p : Term a) (q : Term b) (r : Term c) :
    Defined (fun σ => Mark (a σ) ⟨b σ,c σ⟩) :=
  Defined.proved nameProgram (p.pair (q.pair r))

end SetLogic.Horn.Runtime

/-! Use induction in the ambient model on a single fixed pure formula. Every internal
code has a unique name with stable positive and negative codes. This naming graph
supplies no general truth predicate. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {P : Program}

def CompleteName (Q : Element u → Prop) (x : Element u) :=
  ∃ p q, Mark x ⟨p,q⟩ ∧ Stable Q ⟨p,q⟩ ∧
    ∀ s r, Mark x ⟨s,r⟩ → s = p ∧ r = q

theorem complete_def (u : Site) (P : Program) :
    Defined.unary (CompleteName (Element.accepted u P)) := by
  unfold Defined.unary CompleteName
  apply Defined.ex
  unfold Defined.enter
  apply Defined.ex
  unfold Defined.enter
  apply Defined.and
  · exact Defined.mark (Term.var 2) (Term.var 1) (Term.var 0)
  apply Defined.and
  · exact Defined.stable P (Term.var 1) (Term.var 0)
  apply Defined.all
  unfold Defined.enter
  apply Defined.all
  unfold Defined.enter
  exact (Defined.mark (Term.var 4) (Term.var 1) (Term.var 0)).imp
    ((Defined.eq (Term.var 1) (Term.var 3)).and (Defined.eq (Term.var 0) (Term.var 2)))

theorem complete_zero (L : Logic (Element.accepted u P)) :
    CompleteName (Element.accepted u P) z := by
  refine ⟨seed.pos,seed.neg,Mark.zero u,seed_stable L,fun _ _ h => ?_⟩
  exact ⟨congrArg Name.pos h.at_zero,congrArg Name.neg h.at_zero⟩

theorem CompleteName.extract {Q : Element u → Prop} {a : Element u}
    (h : CompleteName Q a) :
    ∃ t, Mark a t ∧ Stable Q t ∧ ∀ w, Mark a w → w = t := by
  obtain ⟨p,q,e,g,f⟩ := h
  refine ⟨⟨p,q⟩,e,g,?_⟩
  rintro ⟨v,w⟩ r
  obtain ⟨rfl,rfl⟩ := f _ _ r
  rfl

theorem complete_pair (L : Logic (Element.accepted u P)) (a b : Element u)
    (l : CompleteName (Element.accepted u P) a)
    (r : CompleteName (Element.accepted u P) b) :
    CompleteName (Element.accepted u P) (join a b) := by
  obtain ⟨v,lv,sv,fv⟩ := l.extract
  obtain ⟨w,rw,sw,fw⟩ := r.extract
  refine ⟨(link v w).pos,(link v w).neg,lv.pair rw,link_stable L sv sw,fun _ _ g => ?_⟩
  obtain ⟨s,t,e,fs,ft⟩ := g.at_pair
  rw [fv _ fs,fw _ ft] at e
  exact ⟨congrArg Name.pos e,congrArg Name.neg e⟩

theorem total_names (u : Site) (p : Rules.common ⊆ P) (a : Element u) :
    ∃ t, Mark a t ∧ Stable (Element.accepted u P) t ∧ ∀ w, Mark a w → w = t :=
  (onPairs (complete_def u P) (complete_zero (siteLogic u p))
    (complete_pair (siteLogic u p)) a).extract

end SetLogic.Horn.Runtime

/-! The metalanguage needs a sequence of unary predicates. First prove totality and
uniqueness of naming inside the ambient model by a pure formula. Then use an external
enumeration of the countable model to assign a predicate index to each internal code. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {P : Program}

def Listed (u : Site) := ∃ f : Nat → u.D, ∀ x, ∃ i, f i = x

theorem Listed.entries (h : Listed u) :
    ∃ e : Nat → Element u, ∃ k : Element u → Nat, ∀ x, e (k x) = x := by
  classical
  obtain ⟨f,r⟩ := h
  let e : Nat → Element u := fun i => if a : Located u.M.mem (f i) then ⟨f i,a⟩ else z
  refine ⟨e,fun x => Classical.choose (r x.val),fun x => ?_⟩
  let i := Classical.choose (r x.val)
  have w : f i = x.val := Classical.choose_spec (r x.val)
  have g : Located u.M.mem (f i) := w.symm ▸ x.present
  change e i = x
  unfold e
  rw [dite_eq_left g]
  exact Element.ext w

def Dictionary.Exact (d : Dictionary (Element.accepted u P)) :=
  ∀ x t, Mark x t ↔ t = d.word x

theorem dictionary (p : Rules.common ⊆ P) (h : Listed u) :
    ∃ d : Dictionary (Element.accepted u P), d.Exact := by
  let w := fun x => Classical.choose (total_names u p x)
  have r (x : Element u) : Mark x (w x) ∧ Stable (Element.accepted u P) (w x) ∧
      ∀ t, Mark x t → t = w x := Classical.choose_spec (total_names u p x)
  obtain ⟨e,k,hk⟩ := h.entries
  let ξ : Nat → Spelling (Element u)
    | 0 => originalAd
    | i+1 => marker (w (e i))
  have haveL : Filled (Element.accepted u P) ξ := by
    refine ⟨siteLogic u p,fun i => ?_⟩
    cases i with
    | zero => exact regular_ad (siteLogic u p)
    | succ i => exact marker_regular (siteLogic u p) (r _).2.1
  have l (x y : Element u) : w (join x y) = link (w x) (w y) :=
    ((r _).2.2 _ ((r x).1.pair (r y).1)).symm
  let d : Dictionary (Element.accepted u P) :=
    ⟨w,(r z).1.at_zero,l,k,ξ,rfl,fun x => by
      change marker (w (e (k x))) = _
      rw [hk],haveL⟩
  exact ⟨d,fun x t => ⟨(r x).2.2 t,fun a => a.symm ▸ (r x).1⟩⟩

end SetLogic.Horn.Runtime

/-! Keep external indices out of induction in the ambient model by using the same
internally proved functional graph at each occurrence of a name. Induction on binary
terms gives validity, and induction on the certificate height gives an internal proof
for each row. -/
namespace SetLogic.Horn.Runtime
variable {u : Site} {P : Program}

namespace Dictionary
variable {d : Dictionary (Element.accepted u P)}

theorem via_mark (e : d.Exact) {R : Name (Element u) → Prop}
    (g : Defined (n := 3) (fun σ => R ⟨σ 1,σ 0⟩)) :
    Defined.unary (fun x => R (d.word x)) := by
  have h : Defined (n := 1) (fun σ : Tuple u 1 => ∃ p q, Mark (σ 0) ⟨p,q⟩ ∧ R ⟨p,q⟩) := by
    apply Defined.ex
    unfold Defined.enter
    apply Defined.ex
    unfold Defined.enter
    exact (Defined.mark (Term.var 2) (Term.var 1) (Term.var 0)).and g
  refine h.of_iff fun σ => ?_
  constructor
  · rintro ⟨p,q,f,t⟩
    rwa [← (e _ _).mp f]
  · intro f
    exact ⟨(d.word _).pos,(d.word _).neg,(e _ _).mpr rfl,f⟩

theorem all_good (p : Rules.common ⊆ P) (e : d.Exact) : ∀ x, d.Adequate x := by
  have f : Defined.unary d.Adequate :=
    via_mark e (R := SoundName (Element.accepted u P)) (Defined.sound P (Term.var 1) (Term.var 0))
  exact onPairs f (d.empty_ok p) (fun _ _ => d.join_ok p)

theorem all_written (p : Rules.common ⊆ P) (e : d.Exact) :
    ∀ x, Element.accepted u P x → d.Written x := by
  have f : Defined.unary d.Written :=
    via_mark e (R := fun t => NameProof (Element.accepted u P) t P) (Defined.claim P (Term.var 0))
  exact onRows f (d.pays p (all_good p e))

end Dictionary

theorem box_again (p : Rules.common ⊆ P) (h : Listed u)
    (A : F 0) (t : TrueIn u.M (box P A)) : TrueIn u.M (box P (box P A)) := by
  obtain ⟨d,e⟩ := dictionary p h
  exact d.positive_introspection p (Dictionary.all_good p e)
    (Dictionary.all_written p e) A t

end SetLogic.Horn.Runtime

/-! Prove the third derivability condition D3 in KP for a finite program P containing
the common rules. The countable enumeration belongs only to the external Henkin model,
and passage to the extensional quotient uses only pure formulas. -/
namespace SetLogic.Horn
open SetLogic.Horn.Runtime
variable {P : Program} {D : Type} {M : Model D}

def again (P : Program) (A : F 0) := imp (box P A) (box P (box P A))

theorem pure_again (P : Program) (A : F 0) : Pure (again P A) :=
  .imp (Form.pure_success ..) (Form.pure_success ..)

theorem introspection (p : Rules.common ⊆ P) (A : F 0) : Provable KP (again P A) := by
  apply complete
  intro M k
  have e := (true_ext M).mp (k .extAx)
  have m : Models (Collapse.model M) KP := fun _ a => (Collapse.reads M e a.pure).mpr (k a)
  let u : Site := ⟨_,Collapse.model M,(kp_rules _).mp m,Collapse.ext M e⟩
  have list : Listed u := ⟨Collapse.proj M,Collapse.proj_surj M⟩
  apply (Collapse.reads M e (pure_again P A)).mp
  rw [TrueIn,again,sat_imp]
  exact box_again p list A

theorem internal_again (K : KPRules M) (p : Rules.common ⊆ P) (A : F 0)
    (h : TrueIn M (box P A)) : TrueIn M (box P (box P A)) := by
  haveI := K.nonempty
  have f := sound ((kp_rules M).mpr K) (introspection p A)
  rw [TrueIn,again,sat_imp] at f
  exact f h

end SetLogic.Horn

/-! For a program containing all common rules, KP proves equivalence between the
diagonal sentence and the absence of a certificate for the empty sequent. Certificates
are internal tables and need not be externally finite derivations. -/
namespace SetLogic.Horn.Diag
open Raw Rules
variable {P : Program} {D : Type} {M : Model D}

theorem boxed_kp (K : KPRules M) (p : common ⊆ P) {C : F 0} (d : Provable KP C) :
    TrueIn M (box P C) := by
  have h : Closed (Generated P) common := fun c e => generated_closed P c (p e)
  have L := core_iff.mp h
  exact realize K (L.derive_of (fun a => L.fromBase _ (L.kp a)) d)

theorem first_half (P : Program) :
    Provable KP (imp (sentence P) (neg (box P (sentence P)))) := by
  apply complete
  intro M h
  rw [TrueIn,sat_imp,sat_neg]
  exact (fixed_point ((kp_rules M).mp h) P).mp

theorem internal_contradiction (K : KPRules M) (p : common ⊆ P)
    (h : TrueIn M (box P (sentence P))) : TrueIn M (Form.success P refute) := by
  have L := model_core K p
  have n : TrueIn M (box P (neg (box P (sentence P)))) :=
    L.apply_imp (A := sentence P) (B := neg (box P (sentence P)))
      (boxed_kp K p (first_half P)) h
  have a := internal_again K p (sentence P) h
  exact L.eliminate (box P (sentence P)) (Γ := []) a n

theorem con_iff (K : KPRules M) (p : common ⊆ P) :
    TrueIn M (neg (Form.success P refute)) ↔ TrueIn M (sentence P) := by
  rw [fixed_point K P,TrueIn,sat_neg]
  exact ⟨fun f h => f (internal_contradiction K p h),
    fun f t => f ((model_core K p).str (Γ := []) (Δ := [sentence P]) (by simp) t)⟩

end SetLogic.Horn.Diag

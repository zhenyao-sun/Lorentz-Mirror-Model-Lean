import LorentzMirror.Moments.CompletedWalk
import LorentzMirror.Moments.DurationLimit

namespace LorentzMirror.Moments.DirectedNetwork

open scoped Classical BigOperators

variable {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- The product of the actual interior continuation weights. The
first source arrow and the last terminal arrival contribute no factor. -/
def traceWeight : List E → ℝ
  | [] => 1
  | e :: es => if es = [] then 1 else
    (interiorOption (G.head e)).elim 1 (fun x => (G.outDegree x)⁻¹) * traceWeight es

omit [Fintype E] in
theorem Through.nonempty {x y : I ⊕ T} {es : List E} (h : G.Through x y es) : es ≠ [] := by
  cases h <;> simp

omit [Fintype E] in
theorem Through.snoc {x y : I ⊕ T} {es : List E} (h : G.Through x y es)
    (e : E) {z : I} (hz : y = .inl z) (he : G.tail e = .inl z) :
    G.Through x (G.head e) (es ++ [e]) := by
  induction h with
  | one f x y ht hh =>
    exact Through.cons f [e] x _ _ ht (hh.trans hz) (Through.one e _ _ he rfl)
  | cons f fs x y u ht hh hrest ih =>
    exact Through.cons f _ x _ u ht hh (ih hz)

omit [Fintype E] in
theorem Through.reversed {x y : I ⊕ T} {es : List E} (h : G.Through x y es) :
    G.reverseNetwork.Through y x es.reverse := by
  induction h with
  | one e x y ht hh => exact Through.one e y x hh ht
  | cons e es x y z ht hh _ ih =>
    have hr := ih.snoc G.reverseNetwork e rfl hh
    simpa only [List.reverse_cons, reverseNetwork, ht] using hr

private theorem traceWeight_snoc {x y : I ⊕ T} {es : List E}
    (h : G.Through x y es) {z : I} (hz : y = .inl z) (e : E) :
    G.traceWeight (es ++ [e]) = G.traceWeight es * (G.outDegree z)⁻¹ := by
  induction h with
  | one f x y ht hh => simp [traceWeight,hh.trans hz,interiorOption]
  | cons f fs x y u ht hh hrest ih =>
    have hf := hrest.nonempty G
    simpa only [List.cons_append, traceWeight, List.append_eq_nil_iff, List.cons_ne_nil,
      and_false, ite_false, ite_eq_right, hf, hh, interiorOption, Sum.elim_inl, Option.elim_some, mul_assoc] using
        congrArg (fun q => (G.outDegree u)⁻¹ * q) (ih hz)

/-- Reversing a completed physical trace preserves its exact weight.
Balance equates the incoming and outgoing choice counts at every
interior visit, including repeated visits. -/
theorem traceWeight_reverse (hb : G.Balanced) {x y : I ⊕ T} {es : List E}
    (h : G.Through x y es) :
    G.reverseNetwork.traceWeight es.reverse = G.traceWeight es := by
  induction h with
  | one e x y ht hh => simp [traceWeight]
  | cons e es x y z ht hh hrest ih =>
    have hr := (hrest.reversed G)
    rw [List.reverse_cons, G.reverseNetwork.traceWeight_snoc hr rfl, ih]
    have hbz : G.reverseNetwork.outDegree z = G.outDegree z := (hb z).symm
    rw [hbz]
    simp only [traceWeight, ite_eq_right (hrest.nonempty G), hh, interiorOption, Sum.elim_inl, Option.elim_some]
    ring

/-- Canonical finite tape for a completed labelled continuation.
Choices after the first terminal are all the cemetery choice. -/
def paddedTraceTape : (n : ℕ) → List E → ChoiceTape (Option E) n
  | 0, _ => PUnit.unit
  | n+1, [] => (none, paddedTraceTape n [])
  | n+1, e::es => (some e, paddedTraceTape n es)

private theorem cemetery_weight (n : ℕ) :
    ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n none (paddedTraceTape n []) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [paddedTraceTape,ChoiceTape.weight,outgoingStep,outgoingChoiceWeight,ih]

private theorem paddedTraceTape_completed_general {u v : I ⊕ T} {es : List E}
    (h : G.Through u v es) :
    ∀ (x : I) (t : T), u = .inl x → v = .inr t → ∀ n, es.length ≤ n →
      G.completedTrace n (paddedTraceTape n es) = some (t,es) ∧
        ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x)
          (paddedTraceTape n es) = (G.outDegree x)⁻¹ * G.traceWeight es := by
  induction h with
  | one e u v ht hh =>
    intro x t hx hy n hn
    rw [hx] at ht
    rw [hy] at hh
    cases n with
    | zero => simp at hn
    | succ n =>
      refine ⟨by simp [completedTrace,paddedTraceTape,hh],?_⟩
      simp [ChoiceTape.weight, paddedTraceTape, outgoingChoiceWeight, outgoingStep,
        ht, hh, interiorOption, cemetery_weight, traceWeight]
  | cons e es u v z ht hh hrest ih =>
    intro x t hx hy n hn
    rw [hx] at ht
    cases n with
    | zero => simp at hn
    | succ n =>
      have hn' : es.length ≤ n := by simpa using hn
      obtain ⟨hc, hw⟩ := ih z t rfl hy n hn'
      refine ⟨by simp [completedTrace, paddedTraceTape, hh, hc],?_⟩
      simp [ChoiceTape.weight, paddedTraceTape, outgoingChoiceWeight, outgoingStep,
        ht,hh,interiorOption, hw, traceWeight, hrest.nonempty G, mul_assoc]

/-- The canonical tape of a complete continuation reaches the same
terminal, with exactly the original stopped-walk probability. -/
theorem paddedTraceTape_completed {x : I} {t : T} {es : List E}
    (h : G.Through (.inl x) (.inr t) es) (n : ℕ) (hn : es.length ≤ n) :
    G.completedTrace n (paddedTraceTape n es) = some (t,es) ∧
      ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x)
        (paddedTraceTape n es) = (G.outDegree x)⁻¹ * G.traceWeight es :=
  G.paddedTraceTape_completed_general h x t rfl rfl n hn

private theorem cemetery_tape_eq : ∀ n (z : ChoiceTape (Option E) n),
    0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n none z →
    z = paddedTraceTape n [] := by
  intro n
  induction n with
  | zero => intro z _; cases z; rfl
  | succ n ih =>
    rintro ⟨c,z⟩ hz
    cases c with
    | none =>
      have h : 0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n none z := by
        simpa [ChoiceTape.weight,outgoingStep,outgoingChoiceWeight] using hz
      exact congrArg (fun zs => (none,zs)) (ih z h)
    | some e => simp [ChoiceTape.weight,outgoingChoiceWeight] at hz

/-- A completed positive tape has no extra labels after its terminal.
The actual trace determines every choice, including the cemetery padding. -/
theorem completedTrace_eq_padded : ∀ n (z : ChoiceTape (Option E) n) (x : I) (t : T) (es : List E),
    0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) z →
    G.completedTrace n z = some (t,es) → es.length ≤ n ∧ z = paddedTraceTape n es := by
  intro n
  induction n with
  | zero => simp [completedTrace]
  | succ n ih =>
    rintro ⟨c,z⟩ x t es hw hz
    cases c with
    | none => simp [completedTrace] at hz
    | some e =>
      have ht : G.tail e = .inl x := by
        by_contra h
        simp [ChoiceTape.weight, outgoingChoiceWeight, h] at hw
      have hnon : 0 ≤ (G.outDegree x)⁻¹ := inv_nonneg.mpr (by
        unfold outDegree outFlux
        exact Finset.sum_nonneg fun _ _ => by split <;> norm_num)
      cases hh : G.head e with
      | inr s =>
        have he : some (s,[e]) = some (t,es) := by simpa [completedTrace,hh] using hz
        injection he with he
        cases he
        have hw' : 0 < (G.outDegree x)⁻¹ *
            ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n none z := by
          simpa [ChoiceTape.weight, outgoingChoiceWeight, ht, outgoingStep, hh, interiorOption] using hw
        refine ⟨by simp,?_⟩
        exact congrArg (fun zs => (some e,zs)) (G.cemetery_tape_eq n z (pos_of_mul_pos_right hw' hnon))
      | inl y =>
        have hw' : 0 < (G.outDegree x)⁻¹ *
            ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some y) z := by
          simpa [ChoiceTape.weight, outgoingChoiceWeight, ht, outgoingStep, hh, interiorOption] using hw
        cases he : G.completedTrace n z with
        | none => simp [completedTrace,hh,he] at hz
        | some result =>
          obtain ⟨s,fs⟩ := result
          have he' : some (s,e::fs) = some (t,es) := by simpa [completedTrace,hh,he] using hz
          have hpair := Option.some.inj he'
          have hs : s = t := congrArg Prod.fst hpair
          have hfs : e :: fs = es := congrArg Prod.snd hpair
          subst t
          subst es
          obtain ⟨hlen,hpad⟩ := ih z y s fs (pos_of_mul_pos_right hw' hnon) he
          exact ⟨by simpa, congrArg (fun zs => (some e,zs)) hpad⟩


/-- The actual forced source arrow followed by a finite continuation
tape. The direct source-to-sink case is included at time zero. -/
abbrev SourceTape (n : ℕ) := G.sourceArrows × ChoiceTape (Option E) n

def sourceTapeWeight {n : ℕ} (p : G.SourceTape n) : ℝ :=
  ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n
    (interiorOption (G.head p.1.val)) p.2

def sourceCompletedTrace {n : ℕ} (p : G.SourceTape n) : Option (T × List E) :=
  match G.head p.1.val with
  | .inr t => some (t,[p.1.val])
  | .inl _ => (G.completedTrace n p.2).map fun (t,es) => (t,p.1.val::es)

/-- Through-path representation with exact length cap. -/
structure CappedTerminalTrace (n : ℕ) where
  source : T
  sink : T
  arrows : List E
  length_le : arrows.length ≤ n+1
  through : G.Through (.inr source) (.inr sink) arrows

/-- The actual complete source tape yields its through trace and exact
product of interior continuation weights. -/
theorem sourceCompletedTrace_exact {n : ℕ} (p : G.SourceTape n)
    (hw : 0 < G.sourceTapeWeight p) (t : T) (es : List E)
    (ht : G.sourceCompletedTrace p = some (t,es)) :
    ∃ tr : G.CappedTerminalTrace n,
      tr.sink = t ∧ tr.arrows = es ∧ G.tail p.1.val = .inr tr.source ∧
      G.sourceTapeWeight p = G.traceWeight es ∧ p.2 = paddedTraceTape n es.tail := by
  obtain ⟨s,hs⟩ := (Finset.mem_filter.mp p.1.property).2
  cases he : G.head p.1.val with
  | inr last =>
    have h : some (last,[p.1.val]) = some (t,es) := by simpa [sourceCompletedTrace,he] using ht
    have pp := Option.some.inj h
    have hlast : last = t := congrArg Prod.fst pp
    have hes : [p.1.val] = es := congrArg Prod.snd pp
    subst t
    subst es
    have hw' : 0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n none p.2 := by
      simpa [sourceTapeWeight,he,interiorOption] using hw
    have hp := G.cemetery_tape_eq n p.2 hw'
    refine ⟨⟨s,last,[p.1.val],by simp,Through.one _ _ _ hs he⟩,rfl,rfl,hs,?_,hp⟩
    simp [traceWeight,sourceTapeWeight,he,interiorOption,hp,cemetery_weight]
  | inl x =>
    have hw' : 0 < ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n (.some x) p.2 := by
      simpa [sourceTapeWeight,he,interiorOption] using hw
    cases hrec : G.completedTrace n p.2 with
    | none => simp [sourceCompletedTrace,he,hrec] at ht
    | some result =>
      obtain ⟨last,fs⟩ := result
      have he' : some (last,p.1.val::fs) = some (t,es) := by
        simpa [sourceCompletedTrace,he,hrec] using ht
      have pp := Option.some.inj he'
      have hsink : last = t := congrArg Prod.fst pp
      have hfs : p.1.val :: fs = es := congrArg Prod.snd pp
      subst t
      subst es
      obtain ⟨hlen,hpad⟩ := G.completedTrace_eq_padded n p.2 x last fs hw' hrec
      have hthrough := G.completedTrace_through n p.2 x last fs hw' hrec
      have hh := (G.paddedTraceTape_completed hthrough n hlen).2
      refine ⟨⟨s,last,p.1.val::fs,by simpa,Through.cons _ _ _ _ _ hs he hthrough⟩,
        rfl,rfl,hs,?_,hpad⟩
      simpa [sourceTapeWeight, he, interiorOption, hpad, traceWeight, hthrough.nonempty G] using hh

/-- Reversing the actual finite stopped trace keeps the number of
arrows and swaps its physical source and sink. -/
def CappedTerminalTrace.reversed {n : ℕ} (p : G.CappedTerminalTrace n) :
    G.reverseNetwork.CappedTerminalTrace n :=
  ⟨p.sink,p.source,p.arrows.reverse,by simpa using p.length_le,p.through.reversed G⟩

theorem CappedTerminalTrace.reversed_weight {n : ℕ} (p : G.CappedTerminalTrace n)
    (hb : G.Balanced) :
    G.reverseNetwork.traceWeight (p.reversed G).arrows = G.traceWeight p.arrows :=
  G.traceWeight_reverse hb p.through

/-- Every physical through trace of bounded length has an exact
canonical tape in the original source walk. -/
theorem CappedTerminalTrace.exists_sourceTape {n : ℕ} (tr : G.CappedTerminalTrace n) :
    ∃ p : G.SourceTape n, G.sourceCompletedTrace p = some (tr.sink,tr.arrows) ∧
      G.tail p.1.val = .inr tr.source ∧ G.sourceTapeWeight p = G.traceWeight tr.arrows := by
  have h {x y : I ⊕ T} {es : List E} (hh : G.Through x y es) :
      ∀ s t, x = .inr s → y = .inr t → es.length ≤ n+1 →
        ∃ p : G.SourceTape n, G.sourceCompletedTrace p = some (t,es) ∧
          G.tail p.1.val = .inr s ∧ G.sourceTapeWeight p = G.traceWeight es := by
    cases hh with
    | one e x y ht he =>
      intro s t hs ht' _
      rw [hs] at ht
      rw [ht'] at he
      let a : G.sourceArrows :=
        ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨s,ht⟩⟩⟩
      refine ⟨⟨a,paddedTraceTape n []⟩,?_,ht,?_⟩
      · simp [sourceCompletedTrace, a, he]
      · simp [sourceTapeWeight, a, he, interiorOption, cemetery_weight, traceWeight]
    | cons e es x y z ht he hh =>
      intro s t hs ht' hlen
      rw [hs] at ht
      subst y
      let a : G.sourceArrows :=
        ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨s,ht⟩⟩⟩
      have hl : es.length ≤ n := by simpa using hlen
      obtain ⟨hc,hw⟩ := G.paddedTraceTape_completed hh n hl
      refine ⟨⟨a,paddedTraceTape n es⟩,?_,ht,?_⟩
      · simp [sourceCompletedTrace,a,he,hc]
      · simp [sourceTapeWeight,a,he,interiorOption,hw,traceWeight,hh.nonempty G]
  exact h tr.through tr.source tr.sink rfl rfl tr.length_le

/-- The backward tape paired to a nonzero completed forward tape has
the exact same probability. Its first edge is the forward terminal
arrival, so terminal directions and direct terminal jumps are kept. -/
theorem sourceCompletedTrace_reverse_exists {n : ℕ} (hb : G.Balanced) (p : G.SourceTape n)
    (hw : 0 < G.sourceTapeWeight p) (t : T) (es : List E)
    (ht : G.sourceCompletedTrace p = some (t,es)) :
    ∃ (q : G.reverseNetwork.SourceTape n) (s : T),
      G.tail p.1.val = .inr s ∧ G.reverseNetwork.tail q.1.val = .inr t ∧
      G.reverseNetwork.sourceCompletedTrace q = some (s,es.reverse) ∧
      G.reverseNetwork.sourceTapeWeight q = G.sourceTapeWeight p := by
  obtain ⟨tr,hsink,harrows,hsource,hw',_⟩ := G.sourceCompletedTrace_exact p hw t es ht
  obtain ⟨q,hq,hs,hqwt⟩ := (tr.reversed G).exists_sourceTape G.reverseNetwork
  exact ⟨q,tr.source,hsource,by simpa only [CappedTerminalTrace.reversed, hsink] using hs,
    by simpa only [CappedTerminalTrace.reversed, harrows] using hq,
    hqwt.trans ((tr.reversed_weight G hb).trans (by simpa only [harrows] using hw'.symm))⟩


private theorem sourceCompletedTrace_head {n : ℕ} (p : G.SourceTape n) {t : T} {es : List E}
    (h : G.sourceCompletedTrace p = some (t,es)) : es.head? = some p.1.val := by
  unfold sourceCompletedTrace at h
  split at h
  · have h' : [_] = es := congrArg Prod.snd (Option.some.inj h)
    rw [← h']
    rfl
  · cases hrec : G.completedTrace n p.2 with
    | none => simp [hrec] at h
    | some r =>
      obtain ⟨last,fs⟩ := r
      have he : some (last,p.1.val::fs) = some (t,es) := by
        simpa only [hrec, Option.map_some] using h
      have h' : p.1.val :: fs = es := congrArg Prod.snd (Option.some.inj he)
      rw [← h']
      rfl

/-- Nonzero complete tapes with the same labelled trace coincide. -/
theorem sourceCompletedTrace_inj {n : ℕ} (p q : G.SourceTape n)
    (hp : 0 < G.sourceTapeWeight p) (hq : 0 < G.sourceTapeWeight q)
    {t s : T} {es : List E}
    (ht : G.sourceCompletedTrace p = some (t,es)) (hs : G.sourceCompletedTrace q = some (s,es)) :
    p = q := by
  have hp_eq := G.sourceCompletedTrace_head p ht
  have hq_eq := G.sourceCompletedTrace_head q hs
  have hsource : p.1 = q.1 := Subtype.ext (Option.some.inj (hp_eq.symm.trans hq_eq))
  obtain ⟨_,_,_,_,_,hp_tape⟩ := G.sourceCompletedTrace_exact p hp t es ht
  obtain ⟨_,_,_,_,_,hq_tape⟩ := G.sourceCompletedTrace_exact q hq s es hs
  exact Prod.ext hsource (hp_tape.trans hq_tape.symm)

/-- Only positive-mass tapes that have actually reached a terminal
appear in the completed stopped-walk sum. -/
abbrev CompleteSourceTape (n : ℕ) :=
  {p : G.SourceTape n // 0 < G.sourceTapeWeight p ∧ ∃ t es, G.sourceCompletedTrace p = some (t,es)}

noncomputable instance completeSourceTape_fintype (n : ℕ) : Fintype (G.CompleteSourceTape n) :=
  Fintype.ofFinite _

/-- The law of completed forward tapes equals the law of completed
backward tapes after exact reversal, with no uncompleted tapes added. -/
theorem completeSourceTape_reverse_equiv (hb : G.Balanced) (n : ℕ) :
    ∃ flip : G.CompleteSourceTape n ≃ G.reverseNetwork.CompleteSourceTape n,
      (∀ p, G.reverseNetwork.sourceTapeWeight (flip p).val = G.sourceTapeWeight p.val) ∧
      ∀ p t es, G.sourceCompletedTrace p.val = some (t,es) →
        ∃ s, G.tail p.val.1.val = .inr s ∧
          G.reverseNetwork.sourceCompletedTrace (flip p).val = some (s,es.reverse) := by
  have hex (p : G.CompleteSourceTape n) :
      ∃ q : G.reverseNetwork.CompleteSourceTape n,
        G.reverseNetwork.sourceTapeWeight q.val = G.sourceTapeWeight p.val ∧
          ∀ t es, G.sourceCompletedTrace p.val = some (t,es) →
            ∃ s, G.tail p.val.1.val = .inr s ∧
              G.reverseNetwork.sourceCompletedTrace q.val = some (s,es.reverse) := by
    obtain ⟨t,es,ht⟩ := p.property.2
    obtain ⟨q,s,hs,_,hq,hw⟩ := G.sourceCompletedTrace_reverse_exists hb p.val p.property.1 t es ht
    refine ⟨⟨q,hw.symm ▸ p.property.1,⟨s,_,hq⟩⟩,hw,?_⟩
    intro t' es' he
    have hh := Option.some.inj (ht.symm.trans he)
    cases hh
    exact ⟨s,hs,hq⟩
  choose flip hw htrace using hex
  have hinj : Function.Injective flip := by
    intro p q he
    apply Subtype.ext
    obtain ⟨t,es,ht⟩ := p.property.2
    obtain ⟨u,fs,hu⟩ := q.property.2
    obtain ⟨s,_,hs⟩ := htrace p t es ht
    obtain ⟨s',_,hs'⟩ := htrace q u fs hu
    rw [he] at hs
    have hh : es.reverse = fs.reverse := congrArg Prod.snd (Option.some.inj (hs.symm.trans hs'))
    have hf := List.reverse_injective hh
    subst fs
    exact G.sourceCompletedTrace_inj p.val q.val p.property.1 q.property.1 ht hu
  have hsurj : Function.Surjective flip := by
    intro q
    obtain ⟨s,fs,hs⟩ := q.property.2
    obtain ⟨p,t,_,_,hp,hw'⟩ :=
      G.reverseNetwork.sourceCompletedTrace_reverse_exists (G.reverseNetwork_balanced hb) q.val
        q.property.1 s fs hs
    change G.sourceCompletedTrace p = some (t,fs.reverse) at hp
    change G.sourceTapeWeight p = G.reverseNetwork.sourceTapeWeight q.val at hw'
    let p' : G.CompleteSourceTape n := ⟨p,hw'.symm ▸ q.property.1,⟨t,_,hp⟩⟩
    refine ⟨p',?_⟩
    obtain ⟨u,_,hu⟩ := htrace p' t fs.reverse hp
    rw [List.reverse_reverse] at hu
    exact Subtype.ext (G.reverseNetwork.sourceCompletedTrace_inj _ _
      (flip p').property.1 q.property.1 hu hs)
  exact ⟨Equiv.ofBijective flip ⟨hinj,hsurj⟩,hw,htrace⟩


end
end LorentzMirror.Moments.DirectedNetwork

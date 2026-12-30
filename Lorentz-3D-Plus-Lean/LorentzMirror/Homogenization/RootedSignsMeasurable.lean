import LorentzMirror.Homogenization.RootedGridMeasurable
import LorentzMirror.Homogenization.NamedChartMeasurable

open MeasureTheory Set Filter
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d b B : ℕ} [NeZero b] [NeZero B]

abbrev RootedSignedSample (b d : ℕ) := RootedGridSample b d × (State d → Bool)

local instance : MeasurableSpace (PhysicalDart d) := ⊤
local instance : MeasurableSingletonClass (PhysicalDart d) := ⟨fun _ => trivial⟩

/-- Measurable realization of an outgoing sign, using the existence of a
fully paired physical path with that common terminal bit. -/
def hasOutgoingPathWitness (rank : State d → ℕ) (a : State d)
    (z : RootedSignedSample b d) : Prop :=
  ∃ w : FullNamedPathWitness (sampleMatching z.1) (sampleCut z.1) a,
    sharedPathForward rank z.2 w.first w.last = true

theorem measurableSet_hasOutgoingPathWitness (rank : State d → ℕ) (a : State d) :
    MeasurableSet {z : RootedSignedSample b d | hasOutgoingPathWitness rank a z} := by
  let Ω := RootedSignedSample b d
  let ω (z : Ω) := sampleMatching z.1
  let cut (z : Ω) := sampleCut z.1
  let q (s : State d) (k : ℕ) (z : Ω) := (namedStep (ω z) (cut z) ∅)^[k] (.inr s)
  have hω : Measurable ω := measurable_sampleMatching.comp measurable_fst
  have hc : Measurable cut := measurable_sampleCut.comp measurable_fst
  have hq (s : State d) (k : ℕ) : Measurable (q s k) :=
    measurable_namedIterate hω hc (fun _ => MeasurableSet.empty) measurable_const k
  have hb (s : State d) : Measurable (fun z : Ω => z.2 s) :=
    (measurable_pi_apply s).comp measurable_snd
  have hcut (s : State d) : MeasurableSet {z : Ω | cut z (physicalBond s) = true} :=
    ((measurable_pi_apply (physicalBond s)).comp hc) (measurableSet_singleton true)
  have hs (s t : State d) : MeasurableSet {z : Ω | sharedPathForward rank z.2 s t = true} := by
    by_cases h : rank s < rank t
    · simp only [sharedPathForward, ite_eq_left h]
      exact hb s (measurableSet_singleton true)
    · simp only [sharedPathForward, ite_eq_right h]
      exact ((measurable_of_countable Bool.not).comp (hb t)) (measurableSet_singleton true)
  have hpre (s : State d) (m : ℕ) :
      MeasurableSet {z : Ω | ∀ k, 0 < k → k < m →
        namedTurn (ω z) ∅ (q s k z) ≠ q s k z} := by
    have he : {z : Ω | ∀ k, 0 < k → k < m → namedTurn (ω z) ∅ (q s k z) ≠ q s k z} =
        ⋂ k : ℕ, ⋂ _ : 0 < k, ⋂ _ : k < m,
          {z : Ω | namedTurn (ω z) ∅ (q s k z) = q s k z}ᶜ := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_namedTurn hω (fun _ => MeasurableSet.empty) (hq s k))
          (hq s k)).compl
  have he : {z : Ω | hasOutgoingPathWitness rank a z} =
      ⋃ s : State d, ⋃ t : State d, ⋃ m : ℕ, ⋃ k : ℕ, ⋃ _ : 0 < m, ⋃ _ : k < m,
        {z | cut z (physicalBond s) = true} ∩ {z | cut z (physicalBond t) = true} ∩
        {z | q s k z = .inl a} ∩ {z | q s m z = .inr t} ∩
        {z | ∀ j, 0 < j → j < m → namedTurn (ω z) ∅ (q s j z) ≠ q s j z} ∩
        {z | sharedPathForward rank z.2 s t = true} := by
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iUnion]
    constructor
    · rintro ⟨w,h⟩
      exact ⟨w.first,w.last,w.length,w.index,w.positive,w.onPath,
        ⟨⟨⟨⟨⟨w.firstCut,w.lastCut⟩,w.visit⟩,w.finish⟩,w.noEarlier⟩,h⟩⟩
    · rintro ⟨s,t,m,k,hm,hk,⟨⟨⟨⟨⟨hs,ht⟩,hvisit⟩,hfinish⟩,hprev⟩,hf⟩⟩
      exact ⟨⟨s,t,hs,ht,m,k,hm,hk,hvisit,hfinish,hprev⟩,hf⟩
  rw [he]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => ?_
  exact (((((hcut s).inter (hcut t)).inter (hq s k (measurableSet_singleton (.inl a)))).inter
    (hq s m (measurableSet_singleton (.inr t)))).inter (hpre s m)).inter (hs s t)

/-- On an active dart all full witnesses agree with the chosen physical
orientation. Exhaustion lets both witnesses be compared in one actual
finite box, so the measurable description is independent of a choice. -/
theorem hasOutgoingPathWitness_iff_sharedInfiniteForward
    (rank : State d → ℕ) (hr : Function.Injective rank) (a : State d)
    (z : RootedSignedSample b d) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (ha : Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a) :
    hasOutgoingPathWitness rank a z ↔
      sharedInfiniteForward (sampleMatching z.1) (sampleCut z.1) rank z.2 a = true := by
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  by_cases h : Nonempty (FullNamedPathWitness ω cut a)
  · let w := Classical.choice h
    unfold sharedInfiniteForward
    rw [dite_eq_left h]
    constructor
    · rintro ⟨v,hv⟩
      have hw₀ := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a w
      have hv₀ := witness_eventually_sharedPhysicalForward ω cut rank hr z.2 boxes hex a v
      have hb : ∀ᶠ n : ℕ in atTop, sharedPathForward rank z.2 w.first w.last = true := by
        filter_upwards [hw₀,hv₀,hex a.1] with n hw hv' hn
        let V := CutVolume.mk (boxes n) cut
        have ha' : Active ω (keptBonds V.sites V.cuts) a :=
          active_of_fewer_kept (boxKept_subset_infinite cut (boxes n)) ha
        obtain ⟨e,he⟩ := active_siteJump_name V ω {a.1} a hn (Finset.mem_singleton_self _) ha'
        exact (hw {a.1} e he).symm.trans ((hv' {a.1} e he).trans hv)
      exact hb.exists.choose_spec
    · intro hw
      exact ⟨w,hw⟩
  · unfold sharedInfiniteForward
    rw [dite_eq_right h]
    exact ⟨fun ⟨w,_⟩ => (h ⟨w⟩).elim,fun hf => Bool.noConfusion hf⟩

end LorentzMirror.Homogenization

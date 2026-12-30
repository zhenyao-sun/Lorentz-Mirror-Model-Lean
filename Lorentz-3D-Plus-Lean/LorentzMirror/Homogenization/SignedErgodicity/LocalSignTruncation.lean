import LorentzMirror.Homogenization.SignedErgodicity.UnsignedCorrelation
import LorentzMirror.Homogenization.RootedZeroCurrentLaw

open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Every queried state either returns within the stated horizon or
reaches the actual zero-cut core within that horizon on an infinite
trajectory. The two alternatives keep the original matching field. -/
def localSignWitnessSet (L K M : ℕ) (slope : ℝ) (S : Finset (State d)) (R : ℕ) :
    Set (RootedZeroCutSample b d) :=
  {z | ∀ a ∈ S, let ω := fun x => (z.2 x).2
    (∃ m, 0 < m ∧ m ≤ R ∧ stateAt ω a m = a) ∨
    (Nonreturning ω a ∧ ∃ m, m ≤ R ∧
      (stateAt ω a m).1 ∈ zeroSampleCore (B := B) L M K slope z)}

theorem measurableSet_localSignWitnessSet (L K M : ℕ) (slope : ℝ) (S : Finset (State d)) (R : ℕ) :
    MeasurableSet (localSignWitnessSet (B := B) (b := b) L K M slope S R) := by
  let e (z : RootedZeroCutSample b d) : Environment d := fun x => (z.2 x).2
  have he : Measurable e := measurable_pi_iff.mpr fun x =>
    measurable_snd.comp ((measurable_pi_apply x).comp measurable_snd)
  have hhit (a : State d) (m : ℕ) : MeasurableSet {z : RootedZeroCutSample b d |
      (stateAt (e z) a m).1 ∈ zeroSampleCore (B := B) L M K slope z} := by
    have hs : Measurable (fun z => (stateAt (e z) a m).1) :=
      measurable_fst.comp ((measurable_stateAt a m).comp he)
    have hf : {z : RootedZeroCutSample b d |
        (stateAt (e z) a m).1 ∈ zeroSampleCore (B := B) L M K slope z} =
          ⋃ x : Site d, {z | (stateAt (e z) a m).1 = x} ∩
            {z | x ∈ zeroSampleCore (B := B) L M K slope z} := by
      ext z
      simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
      exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,he,h⟩ => he ▸ h⟩
    rw [hf]
    exact MeasurableSet.iUnion fun x =>
      (hs (measurableSet_singleton x)).inter (measurableSet_zeroSampleCore L M K slope x)
  have hstate (a : State d) (m : ℕ) :
      MeasurableSet {z : RootedZeroCutSample b d | stateAt (e z) a m = a} :=
    ((measurable_stateAt a m).comp he) (measurableSet_singleton a)
  change MeasurableSet {z : RootedZeroCutSample b d | ∀ a ∈ S, _}
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro _
  change MeasurableSet ({z : RootedZeroCutSample b d | ∃ m, 0 < m ∧ m ≤ R ∧ stateAt (e z) a m = a}
    ∪ ({z | Nonreturning (e z) a} ∩ {z | ∃ m, m ≤ R ∧
      (stateAt (e z) a m).1 ∈ zeroSampleCore (B := B) L M K slope z}))
  apply MeasurableSet.union
  · simp only [Set.setOf_exists]
    refine MeasurableSet.iUnion fun m => ?_
    by_cases hm : 0 < m ∧ m ≤ R
    · simpa only [hm.1,hm.2,true_and] using hstate a m
    · have hz : {z : RootedZeroCutSample b d | 0 < m ∧ m ≤ R ∧ stateAt (e z) a m = a} = ∅ := by grind
      rw [hz]
      exact MeasurableSet.empty
  · apply (he (measurableSet_nonreturning a)).inter
    simp only [Set.setOf_exists]
    refine MeasurableSet.iUnion fun m => ?_
    by_cases hm : m ≤ R
    · simpa only [hm,true_and] using hhit a m
    · simp [hm]

/-- The original-law probability of a failed local sign witness tends
to zero. Both finite-circuit exhaustion and infinite-core reach are
accounted for before increasing the observation horizon. -/
theorem tendsto_localSignWitnessSet_compl (hb : 1 < b) (p : ℝ)
    (L K M : ℕ) (slope : ℝ) (S : Finset (State d))
    (hmiss : ∀ a : State d, unsignedZeroLaw b d p
      (rootedZeroCutMiss (B := B) (b := b) L M K slope a) = 0) :
    Tendsto (fun R => unsignedZeroLaw b d p
      (localSignWitnessSet (B := B) L K M slope S R)ᶜ) atTop (𝓝 0) := by
  let μ := unsignedZeroLaw b d p
  let V := localSignWitnessSet (B := B) (b := b) L K M slope S
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ unsignedZeroLaw; infer_instance
  have hm : MeasurePreserving (Prod.fst : RootedZeroCutSample b d → _) μ (gridDigitLaw b d) :=
    measurePreserving_fst (μ := gridDigitLaw b d) (ν := markedEnvironmentLaw d p)
  have hx := hm.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae (b := b) (d := d) (B := B) hb (NeZero.pos B))
  have hhit := ae_zeroCore_firstHit_of_miss_null (B := B) (b := b) L M K slope p hmiss
  have hV : ∀ᵐ z ∂μ, ∀ a : S, ∃ R, ∀ r ≥ R,
      let ω := fun x => (z.2 x).2
      (∃ m, 0 < m ∧ m ≤ r ∧ stateAt ω a.val m = a.val) ∨
      (Nonreturning ω a.val ∧ ∃ m, m ≤ r ∧ (stateAt ω a.val m).1 ∈ zeroSampleCore (B := B) L M K slope z) := by
    filter_upwards [hx,hhit] with z hz hh a
    let ω := fun x => (z.2 x).2
    by_cases h : Nonreturning ω a.val
    · obtain ⟨m,ha,_⟩ := hh a.val h
      have hc := zeroSampleCore_eq_of_exhaustion (B := B) L M K slope z hz
      exact ⟨m+1,fun r hr => Or.inr ⟨h,m+1,hr,by rwa [hc]⟩⟩
    · unfold Nonreturning at h
      push_neg at h
      obtain ⟨m,hm,hret⟩ := h
      exact ⟨m,fun r hr => Or.inl ⟨m,hm,hr,hret⟩⟩
  have hcover : (⋂ R : ℕ, (V R)ᶜ) =ᵐ[μ] ∅ := by
    filter_upwards [hV] with z hz
    have he (a : S) : ∀ᶠ r in atTop,
        let ω := fun x => (z.2 x).2
        (∃ m, 0 < m ∧ m ≤ r ∧ stateAt ω a.val m = a.val) ∨
        (Nonreturning ω a.val ∧ ∃ m, m ≤ r ∧ (stateAt ω a.val m).1 ∈ zeroSampleCore (B := B) L M K slope z) :=
      eventually_atTop.mpr (hz a)
    obtain ⟨r,hr⟩ := (eventually_all.mpr he).exists
    have hm : z ∈ V r := fun a ha => hr ⟨a,ha⟩
    simp only [Set.mem_iInter,Set.mem_compl_iff,Set.mem_empty_iff_false]
    exact propext ⟨fun h => h r hm,False.elim⟩
  have hmono : Antitone (fun R => (V R)ᶜ) := by
    intro r s hrs z hz h
    apply hz
    intro a ha
    rcases h a ha with ⟨m,hm,hR,he⟩ | ⟨hn,m,hm,he⟩
    · exact Or.inl ⟨m,hm,hR.trans hrs,he⟩
    · exact Or.inr ⟨hn,m,hm.trans hrs,he⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun R => (measurableSet_localSignWitnessSet (B := B) (b := b) L K M slope S R).compl.nullMeasurableSet)
    hmono ⟨0,measure_ne_top μ _⟩
  rw [measure_congr hcover,measure_empty] at ht
  exact ht

end LorentzMirror.Homogenization

import LorentzMirror.Homogenization.PositiveAnchorRouteReplay
import LorentzMirror.Homogenization.WithinCellAnchorExpense
import LorentzMirror.Homogenization.SpatialScaledSlotEnergy

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- The interruption event of the physical window tests the original
positive bond at every site and axis in that window. -/
def anchorWindowInterruption (B : ℕ) (q : Site d) (R : ℕ) : Set (RootedSignedSample b d) :=
  ⋃ a : {x // x ∈ anchorWindowSites B q R} × Fin d,
    {z | sampleCut z.1 (physicalBond (a.1.val,a.2,true)) = true}

omit [NeZero B] in
theorem measurableSet_anchorWindowInterruption (q : Site d) (R : ℕ) :
    MeasurableSet (anchorWindowInterruption (b := b) B q R) := by
  apply MeasurableSet.iUnion
  intro a
  let t := physicalBond (a.1.val,a.2,true)
  have hm : Measurable (fun z : RootedSignedSample b d => sampleCut z.1 t) :=
    (measurable_pi_apply t).comp ((measurable_sampleCut (b := b) (d := d)).comp measurable_fst)
  exact hm (measurableSet_singleton true)

/-- The cut-budget uses actual bond marginals. This union bound does
not condition on a word chosen on the same marked field. -/
theorem rootedSignedLaw_anchorWindowInterruption_le (q : Site d) (R : ℕ) (p : ℝ) (rate : I) :
    rootedSignedLaw b d p rate (anchorWindowInterruption B q R) ≤
      ((anchorWindowSites B q R).card : ℝ≥0∞) * d * ENNReal.ofReal (rate : ℝ) := by
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let U := latticeCutLaw d rate
  let T := commonSignLaw d
  let : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  have hproj : MeasurePreserving (fun z : RootedSignedSample b d => sampleCut z.1)
      (rootedSignedLaw b d p rate) U :=
    (measurePreserving_snd (μ := E) (ν := U)).comp
      ((measurePreserving_snd (μ := D) (ν := E.prod U)).comp
        (measurePreserving_fst (μ := D.prod (E.prod U)) (ν := T)))
  refine (measure_iUnion_le _).trans_eq ?_
  rw [tsum_fintype]
  have hm (a : {x // x ∈ anchorWindowSites B q R} × Fin d) :
      rootedSignedLaw b d p rate {z | sampleCut z.1 (physicalBond (a.1.val,a.2,true)) = true} =
        ENNReal.ofReal (rate : ℝ) := by
    let t : State d := (a.1.val,a.2,true)
    let Q := {c : PhysicalBond d → Bool | c (physicalBond t) = true}
    have heval : Measurable (fun c : PhysicalBond d → Bool => c (physicalBond t)) :=
      measurable_pi_apply (physicalBond t)
    have hQ : MeasurableSet Q := heval (measurableSet_singleton true)
    change rootedSignedLaw b d p rate ((fun z => sampleCut z.1) ⁻¹' Q) = _
    rw [hproj.measure_preimage hQ.nullMeasurableSet]
    exact latticeCutLaw_root t rate
  simp [hm,Finset.sum_const,Fintype.card_prod,Fintype.card_coe, nsmul_eq_mul]

set_option maxHeartbeats 600000 in
/-- On the unbroken part of a deterministic physical window, the
actual positive-cut grounded oscillation is bounded by its named
port energy. On its interrupted part the error is at most two. -/
theorem ae_originalRoute_grounded_window_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) (ref : Port d) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let z₀ : AnchorGeometrySample b d := (z.1.1,z.1.2.1)
      let A := rootedInfiniteChart (B := B) L M K h rank z
      let u (x : Site d) := chartGroundedWalkMean A f (.inl (x,ref))
      let G (a : State d) := ‖rootedGroundedWalkGradient (B := B) L M K h rank f (.inl a) z‖
      ∀ (q x y : Site d) (R : ℕ) (w : OriginalRouteWord d),
        originalRouteEligible (B := B) L M K h z₀ q R x y w →
        ‖u x - u y‖ ≤ 2 * (anchorWindowSites B q R).card *
          (∑ site ∈ anchorWindowSites B q R, ∑ j : Port d, G (site,j)) +
          (anchorWindowInterruption B q R).indicator (fun _ => (2 : ℝ)) z := by
  filter_upwards [ae_originalRoute_grounded_namedGradient_le (B := B) L M K h rank hr hb p rate
    hpos f hf ref] with z hword
  intro z₀ A u G q x y R w hw
  let S := anchorWindowSites B q R
  let C : ℝ := ∑ site ∈ S, ∑ j : Port d, G (site,j)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hk : z ∈ anchorWindowInterruption B q R
  · rw [Set.indicator_of_mem hk]
    have hu (t : Site d) : ‖u t‖ ≤ 1 := norm_chartWalkMean_le A _ f zero_le_one hf
    exact (norm_sub_le _ _).trans (by
      change ‖u x‖ + ‖u y‖ ≤ 2 * (S.card : ℝ) * C + 2
      have hc : 0 ≤ 2 * (S.card : ℝ) * C := by positivity
      linarith [hu x,hu y])
  · rw [Set.indicator_of_notMem hk,add_zero]
    let home := gridCellCorner B q
    have hsite (a : OriginalRouteLetter d) (ha : a ∈ w) (m : ℕ) (hm : m ≤ a.2.2.1) :
        a.site home m ∈ S :=
      mem_anchorWindowSites_of_within q _ R ((hw.2.2 a ha).2.2.2.1 m hm)
    have hc (a : OriginalRouteLetter d) (ha : a ∈ w) (m : ℕ) (hm : m < a.2.2.1) :
        sampleCut z.1 (a.bondAt home m) = false := by
      cases hc : sampleCut z.1 (a.bondAt home m)
      · rfl
      · exact (hk (mem_iUnion.mpr ⟨(⟨_,hsite a ha m hm.le⟩,a.2.1),hc⟩)).elim
    refine (hword q x y R w hw hc).trans ?_
    have hG (a : State d) : 0 ≤ G a := norm_nonneg _
    have hport (a : State d) (ha : a.1 ∈ S) : G a ≤ C := by
      calc
        G a ≤ (∑ j : Port d, G (a.1,j)) :=
          Finset.single_le_sum (fun j _ => hG (a.1,j)) (Finset.mem_univ a.2)
        _ ≤ C := Finset.single_le_sum
          (fun site _ => Finset.sum_nonneg fun j _ => hG (site,j)) ha
    let charge (a : OriginalRouteLetter d) := G (a.firstPort home) + G (a.lastPort home)
    have hcharge (a : OriginalRouteLetter d) (ha : a ∈ w) : charge a ≤ 2*C := by
      have hl := hport (a.firstPort home) (hsite a ha 0 (Nat.zero_le _))
      have hr := hport (a.lastPort home) (hsite a ha _ le_rfl)
      dsimp only [charge]
      linarith
    have hn : w.length ≤ S.card := originalRouteEligible_length_le_window L M K h z₀ q x y R w hw
    change (w.map charge).sum ≤ 2 * (S.card : ℝ) * C
    rw [mul_comm (2 : ℝ) _,mul_assoc]
    calc
      _ ≤ (w.map (fun _ => 2*C)).sum := List.sum_le_sum hcharge
      _ = (w.length : ℝ) * (2*C) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end LorentzMirror.Homogenization

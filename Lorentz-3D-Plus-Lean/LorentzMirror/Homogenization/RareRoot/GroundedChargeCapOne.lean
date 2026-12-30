import LorentzMirror.Homogenization.RareRoot.GroundedChargeCoarseWindow

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal unitInterval Topology

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- The finite deterministic cut window off the planted physical bond. -/
noncomputable def groundedOffRootWindow (B scale : ℕ) (r : PositiveRootSlot d) :
    Finset (PhysicalBond d) :=
  ((physicalRootWindow 0 (groundedComparisonRadius B (3*scale))).image
    PositiveRootSlot.bond).erase r.bond

/-- Absolute observation of all the cut bits off the planted bond. -/
def rootedNoOtherCut (W : Finset (PhysicalBond d)) : Set (RootedSignedSample b d) :=
  {z | ∀ c ∈ W, sampleCut z.1 c = false}

theorem measurableSet_rootedNoOtherCut (W : Finset (PhysicalBond d)) :
    MeasurableSet (rootedNoOtherCut (b := b) W) := by
  rw [show rootedNoOtherCut (b := b) W =
      ⋂ c ∈ W, {z : RootedSignedSample b d | sampleCut z.1 c = false} by
      ext z; simp [rootedNoOtherCut]]
  exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun ((measurable_pi_apply c).comp (measurable_sampleCut.comp measurable_fst))
      measurable_const

theorem escapingSignedPalm_no_other_cut (p : ℝ) (rate : I)
    (hpos : 0 < (rate : ℝ)) (a : State d) (rank : State d → ℕ)
    (hθ : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (W : Finset (PhysicalBond d)) (ha : physicalBond a ∉ W) :
    escapingSignedPalm (b := b) p rate a rank (rootedNoOtherCut W) =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ W.card := by
  let P := rootedDoubleSourceProjection (b := b) (d := d)
  let D := escapingDoubleSource a rank
  let F : Set (DoubleSourceSample d) := {z | ∀ c ∈ W, z.1.2 c = false}
  have hP := rootedDoubleSourceProjection_preserves (b := b) (d := d) p rate
  have hD := measurableSet_escapingDoubleSource a rank
  have hF : MeasurableSet F := by
    have he : F = ⋂ c ∈ W, {z : DoubleSourceSample d | z.1.2 c = false} := by ext z; simp [F]
    rw [he]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => ?_
    have hc : Measurable (fun z : DoubleSourceSample d => z.1.2 c) :=
      (measurable_pi_apply c).comp (measurable_snd.comp measurable_fst)
    exact measurableSet_eq_fun hc measurable_const
  change cond (rootedSignedLaw b d p rate) (P ⁻¹' D) (P ⁻¹' F) = _
  rw [cond_apply (hP.measurable hD), ← Set.preimage_inter,
    hP.measure_preimage hD.nullMeasurableSet,
    hP.measure_preimage (hD.inter hF).nullMeasurableSet,
    ← cond_apply hD]
  exact escapingDoubleSource_no_other_cut p a rate hpos rank hθ W ha

/-- The probability of retaining the cap-one observation tends to one
at each fixed radius under the actual sequence of conditional laws. -/
theorem escapingSignedPalm_no_other_cut_mass_tendsto (p : ℝ) (a : State d)
    (rank : State d → ℕ)
    (hθ : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (W : Finset (PhysicalBond d)) (ha : physicalBond a ∉ W)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hrates : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => escapingSignedPalm (b := b) p (rates n) a rank (rootedNoOtherCut W))
      atTop (𝓝 1) := by
  have hs : Tendsto (fun n => 1 - (rates n : ℝ)) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using hconst.sub hrates
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hs.pow W.card)
  have heq (n : ℕ) :
      ENNReal.ofReal ((1 - (rates n : ℝ)) ^ W.card) =
        escapingSignedPalm (b := b) p (rates n) a rank (rootedNoOtherCut W) := by
    rw [escapingSignedPalm_no_other_cut p (rates n) (hpos n) a rank hθ W ha,
      ENNReal.ofReal_pow (sub_nonneg.mpr (rates n).property.2)]
  simpa only [Function.comp_apply, ENNReal.ofReal_one,one_pow] using he.congr heq

theorem groundedCoarseCutSlots_card_le_one {scale : ℕ} {r : PositiveRootSlot d}
    {z : RootedSignedSample b d} (hz : z ∈ rootedNoOtherCut (groundedOffRootWindow B scale r)) :
    (groundedCoarseCutSlots B scale (sampleCut z.1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha c hc
  have unique (x : PositiveRootSlot d)
      (hx : x ∈ groundedCoarseCutSlots B scale (sampleCut z.1)) : x = r := by
    apply positiveRootSlot_bond_injective
    by_contra hn
    have he := Finset.mem_filter.mp hx
    have hw : x.bond ∈ groundedOffRootWindow B scale r :=
      Finset.mem_erase.mpr ⟨hn,Finset.mem_image_of_mem _ he.1⟩
    exact Bool.noConfusion (he.2.1.symm.trans (hz x.bond hw))
  exact (unique a ha).trans (unique c hc).symm

/-- On the actual finite observation event with no cut except the planted
root, the charge bound is uniform both in the window and in the cut rate. -/
theorem escapingSignedPalm_cap_one_coarseEnergy_le (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (k : Fin d → ℝ) (ε : ℝ) (r : PositiveRootSlot d)
    (hrCell : r.1 ∈ CutVolume.cellSites 0 B) (scale : ℕ) (hscale : 0 < scale) :
    (∫⁻ z, if z ∈ rootedNoOtherCut (groundedOffRootWindow B scale r) then
      rootedInfiniteCoarseEnergy (B := B) L M K h rank
        (groundedFourierPayoff k ε) scale z else 0
      ∂escapingSignedPalm (b := b) p rate r.state rank) ≤
      ENNReal.ofReal ((24*d : ℝ) * (B : ℝ)^d) /
        (environmentLaw d p {ω | Nonreturning ω r.state}) := by
  simpa using escapingSignedPalm_coarseEnergy_le L M K h rank hr hb p rate hpos k ε r hrCell
    scale 1 hscale (rootedNoOtherCut (groundedOffRootWindow B scale r))
    (fun _ hz => groundedCoarseCutSlots_card_le_one hz)

end LorentzMirror.Homogenization

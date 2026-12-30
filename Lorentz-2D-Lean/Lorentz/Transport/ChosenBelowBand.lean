module

public import Lorentz.Transport.ChosenTrial

@[expose] public section

namespace Lorentz.Transport

open ScaleParameterBudget Exposure Geometry Network Network.PhysicalEnergy MeasureTheory Filter
open scoped Classical ENNReal Topology

/-- Actual circuit stars assigned to the physical region containing
each active visit. -/
noncomputable def regionalTransportCost {inside : Finset Vertex} (a : SquareSample inside)
    (code : Dart ↪ ℕ) (geo : Network.PhysicalEnergy.Geometry) (exterior : Config)
    (cap : ℕ) (bins : Set ℕ) (region : Finset Vertex) : ℝ :=
  let ω := a.field exterior
  ∑ tag ∈ (transportCircuits code inside a.active ω cap).filter
      (fun tag ↦ ∃ v ∈ bins, circuitInBin (circuitTrace ω tag) v),
    ∑ x ∈ (Finset.univ : Finset (Active inside a.active)).filter
        (fun x ↦ x.val ∈ region ∧ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)),
      H geo ω x

/-- Per head there are at most two actual contributing circuits,
independently of the number of scales in the regional sum. -/
theorem regionalTransportCost_le_two_stars {inside : Finset Vertex} (a : SquareSample inside)
    (code : Dart ↪ ℕ) (geo : Network.PhysicalEnergy.Geometry) (exterior : Config)
    (cap : ℕ) (bins : Set ℕ) (region : Finset Vertex) :
    regionalTransportCost a code geo exterior cap bins region ≤
      2 * physicalRegionalStar geo exterior region a := by
  classical
  let ω := a.field exterior
  let C := transportCircuits code inside a.active ω cap
  let B := C.filter fun tag ↦ ∃ v ∈ bins, circuitInBin (circuitTrace ω tag) v
  let X := (Finset.univ : Finset (Active inside a.active)).filter (fun x ↦ x.val ∈ region)
  have hH (x : Active inside a.active) : 0 ≤ H geo ω x := by
    unfold H activeStar stepSq
    apply Finset.sum_nonneg
    intro axis _
    apply Finset.sum_nonneg
    intro e _
    exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  change (∑ tag ∈ B, ∑ x ∈ (Finset.univ : Finset (Active inside a.active)).filter
        (fun x ↦ x.val ∈ region ∧ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)), H geo ω x) ≤
      2 * ∑ x ∈ X, H geo ω x
  simp only [← Finset.filter_filter]
  change (∑ tag ∈ B, ∑ x ∈ X.filter (fun x ↦ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)),
      H geo ω x) ≤ _
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hsub : B.filter (fun tag ↦ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)) ⊆
      C.filter (fun tag ↦ x.val ∈ circuitActiveHeads a.active (circuitTrace ω tag)) :=
    Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  have htwo := (Finset.card_le_card hsub).trans
    (transportCircuits_at_head_card_le code inside a.active ω cap x.val)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast htwo) (hH x)

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- Given the checked chosen local wire and count budgets, the whole
below-band cost in the score box is controlled by the actual large-mark
test on the independently resampled seed block. -/
theorem chosenBelowBand_localCost_eventually_le (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j ↦ packing q hq n j / heightBudget (n j)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ (input : EnergyInput q hq n j) (center : Vertex) (m : ℕ) (s : ℝ)
      (_hs : 0 ≤ s) (_hstart : startTime q hq n j ≤ s) (_hM : 2 ≤ moderate q hq n j)
      (_hbudget : 4 * (2 * (2 + 2) + 5)^2 ≤ (moderate q hq n j)^2)
      (_htile : ∀ (i : Center q hq n j) x, x ∈ (input.tile i).sites →
        dist (ArmCollisionSums.tileCenter input.anchor (selectedMeshIndex q hq n j) i.val).toPoint
          x.toPoint ≤ mesh q hq n j)
      (hcap : ∀ ω i, (∑ x ∈ (input.tile i).sites, (input.tile i).siteMass q input.mass ω x) ≤ 1)
      (_hmesh : (energyGeometry q hq n input.anchor j).mesh ≤ (energyGeometry q hq n input.anchor j).side)
      (_hreach : 3 * blockSide q hq n j s + blockSide q hq n j s / moderate q hq n j ≤
        mesh q hq n j * (m : ℝ)) (η : ℝ≥0∞)
      (_hwire : input.law s (chosenWireFailure input.exterior (blockSide q hq n j s / moderate q hq n j)) ≤ η)
      (code : Dart ↪ ℕ) (cap : ℕ),
      let M := moderate q hq n j
      let L := blockSide q hq n j s
      let span := L / M
      let radius := 3 * L
      let score := chosenTrialRegion input center L
      let region := chosenTrialRegion input center (radius + span)
      let inside := square input.anchor (energyRadius n j)
      let sample := SquareSample.fromExposure input.sites inside input.exterior Finset.univ
        (centerDistance q hq n input.anchor j) (proximity q hq n j) (startTime q hq n j) s (alpha q hq n j)
      let law := finiteExposureLaw input.sites input.exterior input.tile q hq input.mass
        (fun x ↦ hcap (fill input.sites input.exterior x))
      let geo := energyGeometry q hq n input.anchor j
      let coarse := PhysicalGrid.cellOf geo.origin geo.mesh center
      let T := 3 * (2 * (geo.weak⁻¹ + 1) + (6 * Real.log (((2 * (m + 2) : ℕ) : ℝ) + 1) + 24))
      let K := max 1 (12 * (⌈M^14⌉₊ : ℝ) * T)
      let bins : Set ℕ := {v | (2 : ℝ)^v < proximity q hq n j s * M ^ (-(1 / 10 : ℝ))}
      (∫⁻ o, ENNReal.ofReal (regionalTransportCost (sample o) code geo input.exterior cap bins score) ∂law) ≤
        2 * ((ENNReal.ofReal (4 + 20 * K) * ENNReal.ofReal (81 * M ^ (-88 : ℝ))) *
          (∫⁻ o, ENNReal.ofReal (physicalRegionalTrialBudget geo input.exterior region coarse (m + 2) (sample o)) ∂law)
        + ENNReal.ofReal (128 * (Fintype.card (Center q hq n j) : ℝ)) *
          (2 * (ENNReal.ofReal (Real.exp (-(M^2))) + η))) := by
  classical
  filter_upwards [chosenLowCircuit_has_large_mark_eventually q hq n h] with j hlo
  intro input center m s hs hstart hM hbudget htile hcap hmesh hreach η hwire code cap
    M L span radius score region inside sample law geo coarse T K bins
  let Z := chosenCentersInBox q hq n j input.anchor center (2 * L)
  let event : Set (ExposureOutcome (Center q hq n j) input.sites) := {o |
    ∃ i ∈ Z, s < o.2.2 (.inl i) ∧ Real.log M / 40 < o.2.2 (.inr i)}
  let star (o : ExposureOutcome (Center q hq n j) input.sites) :=
    ENNReal.ofReal (physicalRegionalStar geo input.exterior score (sample o))
  have hsupport := finiteExposureLaw_ae_mem_tile input.sites input.exterior input.tile q hq input.mass
    (fun a ↦ hcap (fill input.sites input.exterior a))
  have hle : ∀ᵐ o ∂law, ENNReal.ofReal (regionalTransportCost (sample o) code geo input.exterior cap bins score) ≤
      2 * event.indicator star o := by
    filter_upwards [hsupport] with o hn
    by_cases he : o ∈ event
    · rw [Set.indicator_of_mem he, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      exact ENNReal.ofReal_le_ofReal (regionalTransportCost_le_two_stars _ _ _ _ _ _ _)
    · rw [Set.indicator_of_notMem he,mul_zero]
      have hz : regionalTransportCost (sample o) code geo input.exterior cap bins score = 0 := by
        unfold regionalTransportCost
        apply Finset.sum_eq_zero
        intro tag ht
        obtain ⟨ht, v, hv, hb⟩ := Finset.mem_filter.mp ht
        apply Finset.sum_eq_zero
        intro x hx
        obtain ⟨_,hr,hhead⟩ := Finset.mem_filter.mp hx
        have hf := hlo input center 1 s (by norm_num) hs o htile hn code cap tag v x.val
          ht hb (by simpa only [one_mul, score, chosenTrialRegion, L] using hr) hhead hv
        exact (he (by simpa only [event, Set.mem_ofPred_eq, Z, L, M, one_add_one_eq_two] using hf)).elim
      simp [hz]
  obtain ⟨hevent,bad,hbad,hξ,hlocal⟩ :=
    chosenLargeMark_localSeed input center (W := 2) (by norm_num) hs (by linarith only [hM]) hcap
  have hlocalCost := chosenTrial_local_le input center m (W := 2) (by norm_num) hs hstart hM hbudget
    htile hcap hmesh (by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hreach)
    η hwire bad hbad _ hξ event hevent hlocal
  apply (lintegral_mono_ae hle).trans
  rw [lintegral_const_mul' _ _ (by norm_num)]
  apply mul_le_mul' le_rfl
  simpa only [show (2 : ℝ) + 1 = 3 by norm_num, show (2 * 2 + 5 : ℝ)^2 = 81 by norm_num] using hlocalCost

end Lorentz.Transport

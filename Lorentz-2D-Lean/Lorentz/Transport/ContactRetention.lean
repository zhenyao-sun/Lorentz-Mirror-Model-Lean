module

public import Lorentz.Transport.ContactCount
public import Lorentz.Transport.ContactClock
public import Lorentz.Transport.ContactWindow
public import Lorentz.Transport.DepthEntry

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Filter ScaleParameterBudget
open scoped Classical Topology

/-- On the actual chosen transport band the number of protected active
vertices is eventually negligible relative to the available return count. -/
theorem depthCap_le_packing_on_chosenBand_eventually
    (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ → ℕ)
    (h : Tendsto (fun j => packing q hq n j / heightBudget (n j)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ v ∈ Finset.Icc (selectedMeshIndex q hq n j) (n j + 2),
      (depthScoreCap (moderate q hq n j) : ℝ) ≤ ε * κ q hq v := by
  let M := moderate q hq n
  obtain ⟨C,hC,hpacking⟩ := chosenBand_packing_lower_eventually q hq n h
  have hM := moderate_tendsto q hq n (packing_tendsto q hq n h)
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).tendsto_div_nhds_zero.comp hM).const_mul
    (4 / Real.log 3)
  have hp := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hM).inv_tendsto_atTop.const_mul 5
  have ht := hl.add hp
  rw [mul_zero, mul_zero, zero_add] at ht
  have hsmall := ht.eventually_le_const (div_pos hε hC)
  filter_upwards [hM.eventually_ge_atTop 1, hpacking, hsmall] with j hm hk hsmall
  intro v hv
  have hpos : 0 < M j := zero_lt_one.trans_le hm
  have he := depthScoreCap_log_le hm
  have hg : ((4 / Real.log 3) * Real.log (M j) + 5) / M j ^ (1/4 : ℝ) ≤ ε / C := by
    rw [add_div, mul_div_assoc]
    exact hsmall
  have hs := (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).mp hg
  calc
    _ ≤ _ := he
    _ ≤ _ := hs
    _ = ε * (M j ^ (1/4 : ℝ) / C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hk v hv) hε.le

/-- On a successful startup-clock unit, the deterministic transport loss
count leaves a linear fraction of the original packing. This uses the
exact physical return family and the actual shared lifetime of each tile. -/
theorem retainedContact_count_of_mask_success {I : Type*} [DecidableEq I] {cut : Finset Vertex}
    (indices : Finset I) (stub : I → CutStub cut) (ω : Config)
    (b : Dart) (middle : List Dart) (active : Finset Vertex)
    (sampled : I → Prop)
    {mass : ℝ} (hmass : mass ≤ (indices.card : ℝ))
    (hclock : 2 * (indices.filter sampled).card < indices.card)
    (hactive : ((active ∩ (((successor ω b :: middle) ++ [b]).map Dart.head).toFinset).card : ℝ)
      ≤ mass / 4)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hcycleDisjoint : ∀ i ∈ indices, Disjoint
      (TraceSegment.support ((successor ω b :: middle) ++ [b])) (TraceSegment.support ((stub i).trace ω)))
    (hpair : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      Disjoint (TraceSegment.support ((stub i).trace ω)) (TraceSegment.support ((stub j).trace ω))) :
    let C := (successor ω b :: middle) ++ [b]
    let used := active ∩ (C.map Dart.head).toFinset
    mass / 4 ≤ ((indices.filter fun i ↦ ¬ sampled i).filter fun i ↦
      ¬ ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset).card := by
  classical
  intro C used
  let keep := indices.filter fun i ↦ ¬ sampled i
  have hmissing : indices \ keep = indices.filter fun i ↦ sampled i := by
    ext i
    simp [keep]
    tauto
  have hcount : (indices \ keep).card ≤ (indices.filter sampled).card := by
    rw [hmissing]
  have hret := retainedTransportContacts_card indices keep stub ω b middle active _
    hcount hfollow hinside hcycleDisjoint hpair
  have hd : indices ∩ keep = keep :=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  dsimp only at hret
  rw [hd] at hret
  let count := (keep.filter fun i ↦ ¬ ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset).card
  have hcst : (indices.card : ℝ) ≤ count + (indices.filter sampled).card + used.card := by
    exact_mod_cast hret
  have hc : 2 * ((indices.filter sampled).card : ℝ) < indices.card := by
    exact_mod_cast hclock
  change mass / 4 ≤ (count : ℝ)
  linarith only [hmass, hactive, hcst, hc]

/-- On a successful startup-clock unit, the deterministic transport loss
count leaves a linear fraction of the original packing. This uses the
exact physical return family and the actual shared lifetime of each tile. -/
theorem retainedContact_count_of_success {I ι : Type*} [DecidableEq I] {cut : Finset Vertex}
    (indices : Finset I) (stub : I → CutStub cut) (ω : Config)
    (b : Dart) (middle : List Dart) (active : Finset Vertex)
    (owner : I → ι) (S : ℝ) (clocks : ι ⊕ ι → ℝ)
    {mass : ℝ} (hmass : mass ≤ (indices.card : ℝ))
    (hclock : 2 * potentialContacts indices owner S clocks < indices.card)
    (hactive : ((active ∩ (((successor ω b :: middle) ++ [b]).map Dart.head).toFinset).card : ℝ)
      ≤ mass / 4)
    (hfollow : TraceSegment.follows ω ((successor ω b :: middle) ++ [b]))
    (hinside : ∀ d ∈ ((successor ω b :: middle) ++ [b]), d.head ∈ cut)
    (hcycleDisjoint : ∀ i ∈ indices, Disjoint
      (TraceSegment.support ((successor ω b :: middle) ++ [b])) (TraceSegment.support ((stub i).trace ω)))
    (hpair : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j →
      Disjoint (TraceSegment.support ((stub i).trace ω)) (TraceSegment.support ((stub j).trace ω))) :
    let C := (successor ω b :: middle) ++ [b]
    let used := active ∩ (C.map Dart.head).toFinset
    mass / 4 ≤ ((indices.filter fun i ↦ ¬ (S < clocks (.inl (owner i)))).filter fun i ↦
      ¬ ∃ x ∈ used, x ∈ (((stub i).trace ω).map Dart.head).toFinset).card := by
  exact retainedContact_count_of_mask_success indices stub ω b middle active
    (fun i ↦ S < clocks (.inl (owner i))) hmass hclock hactive hfollow hinside hcycleDisjoint hpair

end Lorentz.Transport

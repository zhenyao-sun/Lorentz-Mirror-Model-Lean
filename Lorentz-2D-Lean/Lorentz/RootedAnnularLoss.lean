module

public import Lorentz.RootedAnnularCount

@[expose] public section

namespace Lorentz

open Geometry Surgery Function MeasureTheory
open scoped ENNReal Classical

/-- Failure of the required captured-route count on the actual finite
field, with the gap selected from the two real tagged arms. -/
def rootedAnnularRouteFailure (i choices : ℕ) : Set Config :=
  {ω | ω ∈ rootedExitEvent (i+1) ∧
    let sites := square 0 (2^(i+1)-1)
    ¬ Nonempty (RootedAnnularRouteSupply i (Adaptive.extendFilling sites (fun x => ω x)) choices)}

private theorem longCount_eq_extend_same_cut (sites : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω : Config) :
    LocalCounts.longCount sites region span (Adaptive.extendFilling sites (fun x => ω x)) =
      LocalCounts.longCount sites region span ω := by
  have h := LocalCounts.windowCount_extend (sites := sites) (fun _ : CutStub sites => ())
    (fun _ => sites) id (fun _ => LocalCounts.spanTest region span) (fun _ _ hx => hx) ω
  change LocalCounts.orientedWindowCount sites (LocalCounts.spanTest region span)
      (Adaptive.extendFilling sites (fun x => ω x)) =
    LocalCounts.orientedWindowCount sites (LocalCounts.spanTest region span) ω at h
  rw [LocalCounts.orientedLongCount_eq,LocalCounts.orientedLongCount_eq] at h
  omega

private theorem rooted_annular_span_lower {v : ℕ} (hv : 9 ≤ v) :
    4 * ((2^(v-9) : ℕ) : ℝ) ≤ (2 : ℝ)^v / 100 := by
  have hv' : v = (v-9)+9 := by omega
  conv_rhs => rw [hv',pow_add]
  push_cast
  norm_num
  nlinarith only [show (0 : ℝ) ≤ (2 : ℝ)^(v-9) by positivity]

set_option maxHeartbeats 800000 in
/-- The fixed-bond loss follows from a linear count of actual routes and
its failure probability, with a separate exponentially small long-path
exception proved from the fixed-lag packing comparison. -/
theorem rootedLoss_of_actual_annular_routes (q : ℝ) (hq : 0 < q ∧ q < 1)
    (i : ℕ) (hi : 9 ≤ i+1) (choices : ℕ) {c A err : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hChoices : c * κ q hq (i+1) ≤ choices)
    (hback : κ q hq (i+1-9) ≤ A * κ q hq (i+1))
    (hroute : (iidLaw q hq).real (rootedAnnularRouteFailure i choices) ≤ err) :
    let K := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * (A * κ q hq (i+1))
    let B := 2 * (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * A
    let C := 32 * 9 * (B+4)^2 * (finiteEnergy q).toReal^2
    (c/C) / κ q hq (i+1) * (rootedExitProb q hq (i+1) - (err + Real.exp (-K/192))) ≤
      rootedExitProb q hq i - rootedExitProb q hq (i+1) := by
  let v := i+1
  let sites := square 0 (2^v-1)
  let region := squarePoints 0 (2^v)
  let span := (2 : ℝ)^v / 100
  let K := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * (A * κ q hq v)
  let B := 2 * (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * A
  let C := 32 * 9 * (B+4)^2 * (finiteEnergy q).toReal^2
  let L := ⌊2*K⌋₊
  let bad := rootedAnnularRouteFailure i choices
  let count := LocalCounts.longCount sites region span
  let good := rootedExitEvent v \ (bad ∪ {ω | 2*K ≤ (count ω : ℝ)})
  let extend := Adaptive.extendFilling sites
  let inputs := Finset.univ.filter fun f : sites → Pairing => extend f ∈ rootedExitEvent v ∧
    count (extend f) ≤ L ∧ Nonempty (RootedAnnularRouteSupply i (extend f) choices)
  have hcap := rootedGood_mass_and_count_of_fixedLag q hq v hi region span
    (rooted_annular_span_lower hi) hA hback bad err hroute
  change rootedExitProb q hq v - (err + Real.exp (-K/192)) ≤ (iidLaw q hq).real good ∧
    ∀ ω ∈ good, count ω ≤ L at hcap
  have hsub : good ⊆ rootedFillingEvent sites inputs := by
    intro ω hw
    have he : ∀ x ∈ sites, ω x = extend (fun x => ω x) x := fun x hx =>
      (Adaptive.extendFilling_apply (fun x => ω x) ⟨x,hx⟩).symm
    have hE : extend (fun x => ω x) ∈ rootedExitEvent v :=
      (rootedExitEvent_congr_of_agree_inside v he).mp hw.1
    have hCk : count (extend (fun x => ω x)) ≤ L := by
      change LocalCounts.longCount sites region span (Adaptive.extendFilling sites (fun x => ω x)) ≤ L
      rw [longCount_eq_extend_same_cut]
      exact hcap.2 ω hw
    have hSup : Nonempty (RootedAnnularRouteSupply i (extend (fun x => ω x)) choices) :=
      not_not.mp (fun h => hw.2 (Or.inl ⟨hw.1,h⟩))
    change (fun x : sites => ω x) ∈ inputs
    change (fun x : sites => ω x) ∈ Finset.univ.filter (fun f : sites → Pairing =>
      extend f ∈ rootedExitEvent v ∧ count (extend f) ≤ L ∧
        Nonempty (RootedAnnularRouteSupply i (extend f) choices))
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,hE,hCk,hSup⟩
  have hMass := rootedLoss_mass_of_actual_routes q hq i (by omega) choices L inputs
    (fun f hf => (Finset.mem_filter.mp hf).2.1)
    (fun f hf => (Finset.mem_filter.mp hf).2.2.1)
    (fun f hf => (Finset.mem_filter.mp hf).2.2.2)
  have hL : (L : ℝ) ≤ B * κ q hq v := by
    have hK : 0 ≤ 2*K := by
      have hκ := one_le_κ q hq v
      dsimp [K]
      positivity
    calc
      (L : ℝ) ≤ 2*K := Nat.floor_le hK
      _ = B * κ q hq v := by dsimp [K,B]; ring
  have hWeight := rootedTagged_inverseCap_le q hq v L 9 hL
  have hEnergy : 0 < (finiteEnergy q).toReal := by
    have hpos := lt_min (sub_pos.mpr hq.2) (half_pos hq.1)
    rw [finiteEnergy,ENNReal.toReal_inv,ENNReal.toReal_ofReal hpos.le]
    exact inv_pos.mpr hpos
  have hC : 0 < C := by
    have hB : 0 ≤ B := by dsimp [B]; positivity
    dsimp [C]
    positivity
  have hGood : rootedExitProb q hq v - (err + Real.exp (-K/192)) ≤
      (iidLaw q hq).real (rootedFillingEvent sites inputs) :=
    hcap.1.trans (measureReal_mono hsub (measure_ne_top _ _))
  exact rootedLoss_of_counted_mass q hq i _ choices _ hc hC hChoices hWeight hMass hGood

end Lorentz

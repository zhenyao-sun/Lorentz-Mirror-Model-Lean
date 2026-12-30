module

public import Lorentz.ExposureDepthRecurrence
public import Lorentz.ExposureGoodCellTail

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory LocalCounts
open scoped ENNReal BigOperators

private theorem finiteExposureLaw_physical_event_real {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (P : Config → Prop) (hlocal : ∀ ω, P (fill sites exterior (sites.restrict ω)) ↔ P ω) :
    (finiteExposureLaw sites exterior tile q hq c hcap).real {a | P (fill sites exterior a.1)} =
      (iidLaw q hq).real {ω | P ω} := by
  let E := {x : sites → Pairing | P (fill sites exterior x)}
  have hE : MeasurableSet E := E.toFinite.measurableSet
  have hf : Measurable (sites.restrict : Config → sites → Pairing) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  have hpre : sites.restrict ⁻¹' E = {ω | P ω} := Set.ext hlocal
  rw [measureReal_def, measureReal_def]
  change ((finiteExposureLaw sites exterior tile q hq c hcap) (Prod.fst ⁻¹' E)).toReal = _
  rw [← Measure.map_apply measurable_fst hE, finiteExposureLaw_physical_marginal,
    Measure.map_apply hf hE, hpre]

private theorem entranceRoutePaths_congr_on_square (center : Vertex) (r : ℕ) (g : Fin 9)
    (ω ω' : Config) (h : ∀ x ∈ square center r, ω x = ω' x) :
    entranceRoutePaths center r g ω = entranceRoutePaths center r g ω' := by
  have htrace (a : CutStub (square center r)) : a.trace ω = a.trace ω' := a.trace_eq_of_agree h
  have hEnd (a : CutStub (square center r)) : otherEnd a ω = otherEnd a ω' :=
    otherEnd_congr_trace a (htrace a)
  unfold entranceRoutePaths
  have he : ArmCollisionSums.terminals (square center r) ω = ArmCollisionSums.terminals (square center r) ω' := by
    unfold ArmCollisionSums.terminals
    apply Finset.filter_congr
    intro a _
    rw [hEnd]
  rw [he]
  apply Finset.filter_congr
  intro a _
  simp only [crossesEntranceRoute, hEnd, htrace]

private theorem entranceLongCount_congr_on_square (center : Vertex) (step : ℕ)
    (ω ω' : Config) (h : ∀ x ∈ entranceTestSquare center step, ω x = ω' x) :
    longCount (entranceTestSquare center step) (PackingExits.cutSquare center (8 * step))
      ((8 * (step : ℝ) + 1/2) / 100) ω =
    longCount (entranceTestSquare center step) (PackingExits.cutSquare center (8 * step))
      ((8 * (step : ℝ) + 1/2) / 100) ω' := by
  have htrace (a : CutStub (entranceTestSquare center step)) : a.trace ω = a.trace ω' := a.trace_eq_of_agree h
  have hEnd (a : CutStub (entranceTestSquare center step)) : otherEnd a ω = otherEnd a ω' :=
    otherEnd_congr_trace a (htrace a)
  unfold longCount unorientedCount
  congr 1
  apply Finset.filter_congr
  intro a _
  rw [htrace, hEnd]

/-- The actual one-cell failure probability under the evolving exposure
law. The long cap and all nine complete route lower tails have explicit
iid exponential bounds. The remaining two terms are the physical
qualified-anchor deficiency and the collision-moment tail. -/
theorem finiteExposureLaw_goodCell_failure_le {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (tile : ι → NominationTile)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (center : Vertex) (u cap anchors routes : ℕ)
    (hsite : entranceTestSquare center (2 ^ (u + 6)) ⊆ sites)
    (hbudget : 2 * ((1029 : ℝ)^2 * κ q hq u) ≤ cap)
    (K : ℝ) (hroutes : (routes : ℝ) ≤ K / 2)
    (hmean : ∀ g : Fin 9, K ≤ ∫ ω,
      ((entranceRoutePaths center (8 * 2 ^ (u + 6)) g ω).card : ℝ) ∂iidLaw q hq)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hsize : (anchors : ℝ) * B ≤ A^2) :
    let μ := finiteExposureLaw sites exterior tile q hq c hcap
    let Kcap := (1029 : ℝ)^2 * κ q hq u
    let step := (2 ^ (u + 6) : ℕ)
    let raw := entranceSampleTest (sites := sites) D exterior
    μ.real {z | ¬ goodEntranceCell center step cap anchors routes (raw z) z.2.2} ≤
      Real.exp (-Kcap / 192) +
      μ.real {z | ((armQualifiedAnchors center step (raw z) z.2.2).card : ℝ) < A} +
      μ.real {z | B < ∑ a ∈ ArmCollisionSums.terminals (entranceTestSquare center step) (raw z).field,
        (ArmCollisionSums.retainedCount (entranceAnchorCore center step) (raw z).field (raw z).nomination
          (potentialAnchorMask D.time z.2.2) a : ℝ)^2} +
      9 * Real.exp (-K / 1536) := by
  classical
  let μ := finiteExposureLaw sites exterior tile q hq c hcap
  let Kcap := (1029 : ℝ)^2 * κ q hq u
  let step := (2 ^ (u + 6) : ℕ)
  let raw := entranceSampleTest (sites := sites) D exterior
  let long := longCount (entranceTestSquare center step) (PackingExits.cutSquare center (8 * step))
    ((8 * (step : ℝ) + 1/2) / 100)
  let route (g : Fin 9) (ω : Config) := (entranceRoutePaths center (8 * step) g ω).card
  have hagree (ω : Config) : ∀ y ∈ entranceTestSquare center step, fill sites exterior (sites.restrict ω) y = ω y := by
    intro y hy
    simp only [fill, dite_eq_left (hsite hy), Finset.restrict]
  have hcapBound : μ.real {z | cap < long (raw z).field} ≤ Real.exp (-Kcap / 192) := by
    change μ.real {z | cap < long (fill sites exterior z.1)} ≤ _
    rw [finiteExposureLaw_physical_event_real sites exterior tile q hq c hcap
      (fun ω ↦ cap < long ω) (fun ω ↦ by
        have he : long (fill sites exterior (sites.restrict ω)) = long ω :=
          entranceLongCount_congr_on_square center step _ _ (hagree ω)
        rw [he])]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (goodCell_longCount_upper_tail q hq center u)
    intro ω h
    exact hbudget.trans (Nat.cast_le.mpr (le_of_lt h))
  have hrouteBound (g : Fin 9) : μ.real {z | route g (raw z).field < routes} ≤ Real.exp (-K / 1536) := by
    change μ.real {z | route g (fill sites exterior z.1) < routes} ≤ _
    rw [finiteExposureLaw_physical_event_real sites exterior tile q hq c hcap (fun ω ↦ route g ω < routes)
      (fun ω ↦ by simp only [route, entranceRoutePaths_congr_on_square center (8 * step) g _ _ (hagree ω)])]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (entranceRoutePaths_lower_tail_half_scale q hq center (8 * step) g K (hmean g))
    intro ω h
    exact (Nat.cast_le.mpr (le_of_lt h)).trans hroutes
  refine (goodEntranceCell_failure_le μ raw (fun z ↦ z.2.2) center step cap anchors routes hA hB hsize).trans ?_
  apply add_le_add
  · exact add_le_add (add_le_add hcapBound le_rfl) le_rfl
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 9))) (fun g _ ↦ hrouteBound g))

end Lorentz.Exposure

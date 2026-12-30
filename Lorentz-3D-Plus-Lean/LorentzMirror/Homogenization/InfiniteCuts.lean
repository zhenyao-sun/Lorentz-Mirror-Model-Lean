import LorentzMirror.Moments.CutClock
import LorentzMirror.Foundation.Orbit
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments (latticeCutLaw)

/-- Any prescribed finite list of distinct uncut bonds has its exact
Bernoulli survival probability. -/
theorem latticeCutLaw_survival {d : ℕ} (rate : I) (S : Finset (PhysicalBond d)) :
    latticeCutLaw d rate {c | ∀ e ∈ S, c e = false} =
      (ENNReal.ofReal (1 - (rate : ℝ))) ^ S.card := by
  change latticeCutLaw d rate (Set.pi (S : Set (PhysicalBond d)) (fun _ => {false})) = _
  rw [latticeCutLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [Finset.prod_const]
  have hflag : bernoulliMeasure true false rate {false} = ENNReal.ofReal (1 - (rate : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem rate (measurableSet_singleton false)
      (by decide) (by simp)]
    change ((unitInterval.toNNReal (unitInterval.symm rate) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((unitInterval.toNNReal (unitInterval.symm rate) : ℝ≥0) : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [hflag]

private theorem exists_cut_ae {d : ℕ} (rate : I) (hpos : 0 < (rate : ℝ))
    (ray : ℕ → PhysicalBond d) (hinj : Function.Injective ray) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∃ n, c (ray n) = true := by
  classical
  let S (N : ℕ) := (Finset.range N).image ray
  let bad : Set (PhysicalBond d → Bool) := {c | ∀ n, c (ray n) = false}
  have hc (N : ℕ) : (S N).card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hμ (N : ℕ) :
      latticeCutLaw d rate bad ≤ (ENNReal.ofReal (1 - (rate : ℝ))) ^ N := by
    rw [← hc N, ← latticeCutLaw_survival]
    apply measure_mono
    intro c h e he
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp he
    exact h n
  have hr : ENNReal.ofReal (1 - (rate : ℝ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one : (0 : ℝ) < 1)).mpr
      (sub_lt_self 1 hpos)
  have hb : latticeCutLaw d rate bad = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) hμ
  rw [ae_iff]
  have he : {c : PhysicalBond d → Bool | ¬ ∃ n, c (ray n) = true} = bad := by
    ext c
    change (¬ ∃ n, c (ray n) = true) ↔ ∀ n, c (ray n) = false
    constructor
    · intro h n
      cases he : c (ray n)
      · rfl
      · exact (h ⟨n, he⟩).elim
    · rintro h ⟨n, hn⟩
      rw [h n] at hn
      cases hn
  rw [he, hb]

/-- Each infinite bond-simple ray sees cuts arbitrarily far from its
start at every fixed positive cut rate. -/
theorem infinite_ray_cut_ae {d : ℕ} (rate : I) (hpos : 0 < (rate : ℝ))
    (ray : ℕ → PhysicalBond d) (hinj : Function.Injective ray) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ m, ∃ n ≥ m, c (ray n) = true := by
  have h := ae_all_iff.mpr fun m : ℕ => exists_cut_ae rate hpos (fun n => ray (m + n))
    (fun n k hnk => Nat.add_left_cancel (hinj hnk))
  filter_upwards [h] with c hc m
  obtain ⟨n, hn⟩ := hc m
  exact ⟨m + n, Nat.le_add_right m n, hn⟩

/-- For a fixed frozen field, the simultaneous conclusion holds at every
nonreturning state on both sides of its true two-sided physical trajectory. -/
theorem every_nonreturning_orbit_cut_ae {d : ℕ} (ω : Environment d)
    (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ c ∂latticeCutLaw d rate, ∀ s : State d, Nonreturning ω s →
      (∀ m : ℕ, ∃ n : ℕ, n ≥ m ∧ c (physicalBond (stateAtInt ω s (n : ℤ))) = true) ∧
      (∀ m : ℕ, ∃ n : ℕ, n ≥ m ∧ c (physicalBond (stateAtInt ω s (-(n : ℤ)))) = true) := by
  apply ae_all_iff.mpr
  intro s
  by_cases hs : Nonreturning ω s
  · have hi := physicalBond_stateAtInt_injective ω s hs
    have hf := infinite_ray_cut_ae rate hpos (fun n => physicalBond (stateAtInt ω s (n : ℤ)))
      (hi.comp Int.ofNat_injective)
    have hb := infinite_ray_cut_ae rate hpos (fun n => physicalBond (stateAtInt ω s (-(n : ℤ))))
      (hi.comp (neg_injective.comp Int.ofNat_injective))
    filter_upwards [hf, hb] with c hcf hcb _
    exact ⟨hcf, hcb⟩
  · exact ae_of_all _ fun _ h => (hs h).elim

end LorentzMirror.Homogenization

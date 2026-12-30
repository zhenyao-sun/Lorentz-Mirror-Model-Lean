import LorentzMirror.Affine.SourceRootPower
import LorentzMirror.Escape.Final

open Filter Set MeasureTheory
open scoped Topology

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale Homogenization

/-- The exact escape mass differs from one by at most a dimensional
constant times the density. -/
theorem eventually_source_escape_mass (d : ℕ) (hd : 3 ≤ d) :
    ∃ C ≥ 0, ∀ᶠ p : ℝ in 𝓝[>] 0,
    |1 - (environmentLaw d p).real (escapeEvent (by omega : 0 < d))| ≤ C*p := by
  let C := max (closureConstant d) 0+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlt : closureConstant d < C := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  refine ⟨C,hC,?_⟩
  have hh := (tendsto_order.mp (LorentzMirror.escape d hd).2).2 C hlt
  filter_upwards [hh,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p hp hpos
  have hpos' : 0 < p := hpos
  have he := measureReal_add_measureReal_compl (μ := environmentLaw d p)
    (measurableSet_escapeEvent (by omega : 0 < d))
  change (environmentLaw d p).real (escapeEvent (by omega : 0 < d)) +
    closureProbability (by omega : 0 < d) p = _ at he
  simp only [probReal_univ] at he
  rw [show 1-(environmentLaw d p).real (escapeEvent (by omega : 0 < d)) =
    closureProbability (by omega : 0 < d) p by linarith]
  rw [abs_of_nonneg (show 0 ≤ closureProbability (by omega : 0 < d) p from ENNReal.toReal_nonneg)]
  exact ((div_lt_iff₀ hpos').mp hp).le

set_option maxHeartbeats 900000 in
/-- The affine argument yields positivity and the power bound for the
very variance in the original ordered energy limit. The common
variance identification is the only homogenization input here. -/
theorem eventually_source_dilute_same_variance (n : ℕ) :
    ∃ b : ℕ, Odd b ∧ 1 < b ∧
    ∀ v : ℝ → ℝ,
      (∀ᶠ p : ℝ in 𝓝[>] 0, 0 ≤ v p ∧ HasOrderedEnergyLimit p (box p) b (0 : Fin (n+3))
        (((n+3 : ℕ) : ℝ) * (environmentLaw (n+3) p).real (escapeEvent (by omega : 0 < n+3)) * v p)) →
      ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
        ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < v p ∧ |v p-diluteVariance (n+3)| ≤ C*p^α := by
  let D : ℝ := (n+3 : ℕ)
  let L₂ := Real.log ((2*D+1)^2)
  let L₃ := Real.log ((2*D+1)^3)
  let Z := 1000*(1+L₂+L₃)
  let c := 1/Z
  let γ : ℝ := 1/160
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL₂ : 0 ≤ L₂ := Real.log_nonneg (one_le_pow₀ (by linarith))
  have hL₃ : 0 ≤ L₃ := Real.log_nonneg (one_le_pow₀ (by linarith))
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hc : 0 < c := one_div_pos.mpr hZ
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply (div_le_iff₀ hZ).mpr
    dsimp [Z]
    linarith
  have h₂ : c*L₂ < 1/1000 := by
    dsimp [c]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (div_lt_iff₀ hZ).mpr
    dsimp [Z]
    linarith
  have h₃ : c*L₃ < 1/1000 := by
    dsimp [c]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    apply (div_lt_iff₀ hZ).mpr
    dsimp [Z]
    linarith
  have hdepth : (1/20 : ℝ) < 1-c*Real.log ((2*D+1)^2) := by linarith only [h₂]
  have hγ : γ < 1/80-c*Real.log ((2*D+1)^3) := by dsimp [γ]; linarith only [h₃]
  obtain ⟨b,hodd,hb,s,T,U,hs,hT,hU,hbound⟩ := eventually_sourceEnergy_identification n c hc hc1 hdepth γ hγ
  obtain ⟨C,α,hC,hα,hα1,hpower⟩ := eventually_source_rootBudget_power (n+3) b (by omega)
    s c γ T U hs hc hc1 (by dsimp [γ]; norm_num) hγ hT hU
  obtain ⟨A,hA,hesc⟩ := eventually_source_escape_mass (n+3) (by omega)
  refine ⟨b,hodd,hb,?_⟩
  intro v hv
  let θ (p : ℝ) := (environmentLaw (n+3) p).real (escapeEvent (by omega : 0 < n+3))
  have hroot : ∀ᶠ p : ℝ in 𝓝[>] 0,
      |√(((n+3 : ℕ) : ℝ)*θ p*v p)-√(((n+3 : ℕ) : ℝ)*diluteVariance (n+3))| ≤ C*p^α := by
    filter_upwards [hbound,hpower,hv] with p hbound hpower hv
    exact (hbound (0 : Fin (n+3)) (θ p) (v p) hv.2).trans hpower
  obtain ⟨M,hM,hfin⟩ := eventually_dilute_same_coefficient (d := n+3) (by omega)
    hC hA hα hα1 (hv.mono fun _ h => h.1) hesc hroot
  exact ⟨M,α,hM,hα,hfin⟩

end LorentzMirror.Affine.Raw

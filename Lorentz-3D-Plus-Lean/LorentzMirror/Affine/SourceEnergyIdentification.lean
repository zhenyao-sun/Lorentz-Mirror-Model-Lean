import LorentzMirror.Affine.OrderedSourceEnergy
import LorentzMirror.Affine.FiniteEnergyStationarity

open Filter Set
open scoped Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Retention.ClippedProbeScale Homogenization

/-- The checked source comparison applies to the centered observable
in the homogenization theorem. For every variance identified by that
actual ordered limit, this is the same-variance error bound. -/
theorem eventually_sourceEnergy_identification (n : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hdepth : (1/20 : ℝ) < 1-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (γ : ℝ)
    (hγ : γ < 1/80-c*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^3)) :
    ∃ (b : ℕ), Odd b ∧ 1 < b ∧ ∃ s T U : ℝ, 0 < s ∧ 0 ≤ T ∧ 0 ≤ U ∧
      ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (axis : Fin (n+3)) (θ v : ℝ),
      let B := box p
      let K := Affine.depth c p
      let k := ((n+3 : ℕ) : ℝ)*diluteVariance (n+3)
      let A := (projectedCellCosts (n+3) (lineMarkQuota p) (s*p*(B:ℝ))).1
      let E := sourceTrialError (n+3) B b K p + sourceIdealBias (n+3) K p
      let D := 4*(A*sourceResidualError (n+3) B b K p+T*p+U*p^γ)
      HasOrderedEnergyLimit p B b axis (((n+3 : ℕ) : ℝ)*θ*v) →
      |√(((n+3 : ℕ) : ℝ)*θ*v) - √k| ≤ E/√k+2*√D := by
  obtain ⟨b,ho,hb,s,T,U,hs,hT,hU,h⟩ := eventually_ordered_sourceEnergy n c hc hc1 hdepth γ hγ
  refine ⟨b,ho,hb,s,T,U,hs,hT,hU,?_⟩
  filter_upwards [h,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p h hp
  intro axis θ v B K k A E D hlim
  have hp0 : 0 < p := hp
  haveI : NeZero (box p) := ⟨fun h => by simpa [h] using odd_box p⟩
  let rate : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hrate : Tendsto (fun i => (rate i : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun i => (rate i : ℝ)) := continuous_subtype_val.comp continuous_projIcc
    have ht := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [rate] using ht
  have hsource := h (0 : Site (n+3)) axis (𝓝[>] 0) rate hrate
  apply sqrt_coefficient_of_ordered_bound hp0 hlim
  simpa only [terminalAffineEnergy_cellSites_eq_coordinateEnergy hp0,terminalAffineEnergy_cube] using hsource

end LorentzMirror.Affine.Raw

import LorentzMirror.Affine.FullBoxDualAverage
import LorentzMirror.Affine.OriginalLawAveraging

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention DirectedNetwork Homogenization
open _root_.LorentzMirror.Affine.CutVolume

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)}

/-- The dual cost averaged over the actual signed fair profile at
each independently sampled physical cut table. -/
def actualSignedDualCost (sites : Finset (Site d))
    (select : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d))
    (p : ℝ) (rate : I) (axis : Fin d) (depth : ℕ) : ℝ :=
  (∫ cut : CutSample sites, ∫ a,
    let V := sampleVolume sites cut
    signedDualPayoff V (selectedTraceCore V (select cut) a) a p axis depth
    ∂fairProfileLaw (sampleVolume sites cut).sites (sampleVolume sites cut).cuts p
    ∂cutLaw sites rate) / (p * sites.card)

def actualSignedTrialCost (sites : Finset (Site d))
    (select : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d))
    (p : ℝ) (rate : I) (axis : Fin d) (depth : ℕ) : ℝ :=
  (∫ cut : CutSample sites, ∫ a,
    let V := sampleVolume sites cut
    let ω := profileEnvironment V.sites a.1
    let core := selectedTraceCore V (select cut) a
    let s := V.pathSignsOfHalfSigns ω a.2
    let G := V.directed ω core (V.orientationFromSigns ω core s)
    let k := increment V ω core s axis p
    affineEnergy G k (trial G k depth)
    ∂fairProfileLaw (sampleVolume sites cut).sites (sampleVolume sites cut).cuts p
    ∂cutLaw sites rate) / (p * sites.card)

/-- Compare the original terminal-path energy with the actual trial
and dual averages. On each non-null signed atom the exact correction
equals the conditional endpoint energy, even for direct terminal paths.
The finite tower removes the signs and exposure conditioning. -/
theorem actualSigned_energy_comparison (sites : Finset (Site d))
    (select : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d))
    (p : ℝ) (hp : 0 < p) (rate : I) (axis : Fin d) (depth : ℕ)
    (hmark : ∀ cut f b (x : (sampleVolume sites cut).sites), x.val ∈ select cut f b → f x = true) :
    |√(terminalAffineEnergy axis sites p rate) - √(actualSignedTrialCost sites select p rate axis depth)| ≤
      2*√(actualSignedDualCost sites select p rate axis depth) := by
  let Ω := Σ cut : CutSample sites, VolumeFairProfile (sampleVolume sites cut)
  let V (a : Ω) := sampleVolume sites a.1
  let ω (a : Ω) := profileEnvironment (V a).sites a.2.1
  let core (a : Ω) := selectedTraceCore (V a) (select a.1) a.2
  let s (a : Ω) := (V a).pathSignsOfHalfSigns (ω a) a.2.2
  let O (a : Ω) := (V a).orientationFromSigns (ω a) (core a) (s a)
  let G (a : Ω) := (V a).directed (ω a) (core a) (O a)
  let k (a : Ω) := increment (V a) (ω a) (core a) (s a) axis p
  let w (a : Ω) := (cutLaw sites rate).real {a.1} * (fairProfileLaw (V a).sites (V a).cuts p).real {a.2}
  have hex (a : Ω) := existsUnique_correction (V a) (ω a) (core a) (s a) axis p
  let chi (a : Ω) := (hex a).exists.choose
  have hc (a : Ω) : (G a).dirichlet (chi a) = (G a).outFlux (k a) := (hex a).exists.choose_spec
  have hfinite := normalized_trial_comparison G w (fun a => by dsimp [w]; positivity) p sites.card hp
    k chi depth (fun a => (V a).orientationFromSigns_balanced (ω a) (core a) (s a))
    (fun a => (V a).reachesGround (ω a) (core a) (O a)) hc
  have he (f : Ω → ℝ) :
      (∑ a : Ω, w a * f a) =
        ∫ c : CutSample sites, ∫ a, f ⟨c,a⟩
          ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p
          ∂cutLaw sites rate := by
    rw [integral_fintype Integrable.of_finite,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro c _
    rw [integral_fintype Integrable.of_finite,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_eq_mul]
    exact mul_assoc _ _ _
  simp_rw [he] at hfinite
  have hterminal :
      (∫ c : CutSample sites, ∫ a, affineEnergy (G ⟨c,a⟩) (k ⟨c,a⟩) (chi ⟨c,a⟩)
        ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate) /
        (p * sites.card) = terminalAffineEnergy axis sites p rate := by
    rw [terminalAffineEnergy_eq_fairProfile]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro c
    let V₀ := sampleVolume sites c
    let μ := fairProfileLaw V₀.sites V₀.cuts p
    let read := finiteObservedGrid V₀ (select c)
    let endPay (a : VolumeFairProfile V₀) := terminalCoordinatePayoff V₀ p axis (profileEnvironment V₀.sites a.1)
    change (∫ a, affineEnergy (G ⟨c,a⟩) (k ⟨c,a⟩) (chi ⟨c,a⟩) ∂μ) = ∫ a, endPay a ∂μ
    rw [← integral_cond_read μ read endPay]
    apply integral_congr_ae
    have hsingle : ∀ᵐ a ∂μ, μ {a} ≠ 0 := ae_iff_of_countable.mpr (fun _ h => h)
    filter_upwards [V₀.validMarkedProfile_ae p,hsingle] with a ha hpA
    let b : Ω := ⟨c,a⟩
    have hblank (i : V₀.sites) (hi : fairProfileFlags V₀ a i = false) :
        (ω b) i.val = Matching.straight d := physicalProfile_blank_straight V₀ a ha _ (by simpa [fairProfileFlags,sampleMark] using hi)
    have hf := V₀.retainedFairReport_fibre (select c) a ha
    change read ⁻¹' {read a} =
      (V₀.exposureBoxOrientation (ω b) (s b)).endpointFibre
        (fairProfileFlags V₀ a) (V₀.exposureKnown (ω b) (core b))
        (V₀.exposure_feasible (ω b) (s b) (core b) (fairProfileFlags V₀ a) hblank) at hf
    have hpos : μ (read ⁻¹' {read a}) ≠ 0 := fun hn =>
      hpA (measure_mono_null (show ({a} : Set (VolumeFairProfile V₀)) ⊆ read ⁻¹' {read a} from
        singleton_subset_iff.mpr (show read a = read a from rfl)) hn)
    have hmark' (x : V₀.sites) (hx : x.val ∈ core b) : fairProfileFlags V₀ a x = true :=
      hmark c _ _ x hx
    obtain ⟨u,hu,heq⟩ := affineEnergy_eq_fairFibre_terminal V₀ (ω b) (core b) (s b) axis p
      (fairProfileFlags V₀ a) hblank hmark' (hf ▸ hpos)
    have hχ : chi b = u := (G b).dirichlet_injective
      ((V b).reachesGround (ω b) (core b) (O b))
      ((V b).orientationFromSigns_balanced (ω b) (core b) (s b)) ((hc b).trans hu.symm)
    change affineEnergy (G b) (k b) (chi b) = ∫ u, endPay u ∂cond μ (read ⁻¹' {read a})
    rw [hχ,hf]
    exact heq
  rw [hterminal] at hfinite
  exact hfinite

end
end LorentzMirror.Affine.Raw

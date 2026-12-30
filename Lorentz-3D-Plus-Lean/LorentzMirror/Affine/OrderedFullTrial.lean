import LorentzMirror.Affine.ActualMarkedTerminalCorrection
import LorentzMirror.Affine.MarkedSourceBulkEnvelope

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale DirectedNetwork

noncomputable section

variable {d B : ℕ} [NeZero B] {sites : Finset (Site d)}

def actualMarkedFullTrial
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ) : ℝ :=
  (∫ c : CutSample sites, ∫ a,
    let V := sampleVolume sites c
    let ω := profileEnvironment sites a.1
    let core := markedBulkCore corners inside (a.1,c)
    let S := V.pathSignsOfHalfSigns ω a.2
    let G := V.directed ω core (V.orientationFromSigns ω core S)
    let inc := CutVolume.increment V ω core S axis p
    affineEnergy G inc (trial G inc K)
    ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate) /
    (p * sites.card)

def actualMarkedBulkTrial
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) : ℝ :=
  (∫ w, ∑ x : sites, ∫ u, actualMarkedBulk corners inside embed axis p K (w,x) u
    ∂(Measure.infinitePi fun _ : ℕ => fairCoin) ∂markedFiniteLaw sites p rate) / (p * sites.card)

/-- Removing the finite terminal correction after the volume limit
preserves the error bound around the same ideal trial energy. -/
theorem ordered_fullTrial_error
    {Λ : Type} (cuts : Filter Λ) (rate : Λ → I) (siteSet : ℕ → Finset (Site d))
    (corners : ∀ top, MarkedSample (siteSet top) × CutSample (siteSet top) → Finset (Site d))
    (inside : ∀ top w c, c ∈ corners top w → CutVolume.cellSites c B ⊆ (sampleVolume (siteSet top) w.2).sites)
    (embed : ∀ top c, (sampleVolume (siteSet top) c).Dart ↪ ℕ)
    (p : ℝ) (hp : 0 ≤ p) (axis : Fin d) (K : ℕ) (ideal err : ℝ)
    (hbulk : OrderedUpper cuts (fun top i =>
      |actualMarkedBulkTrial (corners top) (inside top) p (rate i) axis K (embed top) - ideal|) err)
    (hterm : OrderedUpper cuts (fun top i =>
      actualMarkedTerminalCorrection (corners top) (inside top) p (rate i) axis K /
        (p * (siteSet top).card)) 0) :
    OrderedUpper cuts (fun top i =>
      |actualMarkedFullTrial (corners top) (inside top) p (rate i) axis K - ideal|) err := by
  intro eps heps
  filter_upwards [hbulk (eps/2) (by positivity),hterm (eps/2) (by positivity)] with i hb ht
  filter_upwards [hb,ht] with top hbulk' hterm'
  have he :
      actualMarkedFullTrial (corners top) (inside top) p (rate i) axis K -
        actualMarkedBulkTrial (corners top) (inside top) p (rate i) axis K (embed top) =
      actualMarkedTerminalCorrection (corners top) (inside top) p (rate i) axis K /
        (p * (siteSet top).card) :=
    actualMarkedTrial_sub_bulk (corners top) (inside top) p (rate i) axis K (embed top)
  have hnon : 0 ≤ actualMarkedTerminalCorrection (corners top) (inside top) p (rate i) axis K /
      (p * (siteSet top).card) := div_nonneg
    (actualMarkedTerminalCorrection_nonneg (corners top) (inside top) p (rate i) axis K)
    (mul_nonneg hp (Nat.cast_nonneg (siteSet top).card))
  have h := abs_sub_le (actualMarkedFullTrial (corners top) (inside top) p (rate i) axis K)
    (actualMarkedBulkTrial (corners top) (inside top) p (rate i) axis K (embed top)) ideal
  rw [he,abs_of_nonneg hnon] at h
  linarith

end
end LorentzMirror.Affine.Raw

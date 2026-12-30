import LorentzMirror.Affine.SourceDiluteVariance
import LorentzMirror.Foundation.BrownianVector
import LorentzMirror.Homogenization.SpatialPalmLimit
import LorentzMirror.Moments.StoppedFourierPathLimit

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace LorentzMirror.Affine

open Retention.ClippedProbeScale Homogenization Moments

/-- For fixed positive cut rate every cofinal geometric exhaustion has
the same physical spatial Palm limit. Hence the outer cut limit is
independent of the starting box and branching factor. -/
theorem orderedEnergyLimit_change_exhaustion {d : ℕ} {p l : ℝ} (hp : 0 < p)
    {B b B' b' : ℕ} (hB : 0 < B) (hb : 2 ≤ b) (hB' : 0 < B') (hb' : 2 ≤ b')
    (i : Fin d) (h : HasOrderedEnergyLimit p B b i l) :
    HasOrderedEnergyLimit p B' b' i l := by
  obtain ⟨A,hvol,hcut⟩ := h
  refine ⟨A,?_ ,hcut⟩
  intro rate hr hle
  let r : I := Set.projIcc 0 1 zero_le_one rate
  have hr' : 0 < (r : ℝ) := by
    change 0 < max 0 (min 1 rate)
    exact (lt_min (by norm_num) hr).trans_le (le_max_right _ _)
  have hsame : spatialPalmCoordinateEnergy p r i = A rate := tendsto_nhds_unique
    (coordinateEnergy_tendsto_spatialPalm_geometric hp hB hb r hr' i) (hvol rate hr hle)
  rw [← hsame]
  exact coordinateEnergy_tendsto_spatialPalm_geometric hp hB' hb' r hr' i

/-- Assemble the exact target once the physical stopped Fourier limit
and the original ordered cut-energy limit identify the same variance. -/
theorem diffusion_of_common_physical_limits
    (h : ∀ n : ℕ, ∃ v : ℝ → ℝ, ∀ᶠ p : ℝ in 𝓝[>] 0,
      0 ≤ v p ∧ PhysicalStoppedFourier p (by omega : 0 < n+3) (v p) ∧
      ∃ B b : ℕ, 0 < B ∧ 2 ≤ b ∧ HasOrderedEnergyLimit p B b (0 : Fin (n+3))
        (((n+3 : ℕ) : ℝ)*(environmentLaw (n+3) p).real (escapeEvent (by omega : 0 < n+3))*v p)) :
    DiffusionStatement := by
  intro d hd
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d = n+3 := ⟨d-3,by omega⟩
  let hd₀ : 0 < n+3 := by omega
  obtain ⟨v,hv⟩ := h n
  obtain ⟨b,_,hb,hpow⟩ := Raw.eventually_source_dilute_same_variance n
  have hb₂ : 2 ≤ b := by omega
  have hav : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 ≤ v p ∧ HasOrderedEnergyLimit p (box p) b (0 : Fin (n+3))
      (((n+3 : ℕ) : ℝ)*(environmentLaw (n+3) p).real (escapeEvent hd₀)*v p) := by
    filter_upwards [hv,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with p ⟨hv0,_,B,b',hB,hb',hlim⟩ hp
    have hbox : 0 < box p := by obtain ⟨k,hk⟩ := odd_box p; omega
    exact ⟨hv0,orderedEnergyLimit_change_exhaustion hp hB hb' hbox hb₂ 0 hlim⟩
  obtain ⟨C,α,hC,hα,hdilute⟩ := hpow v hav
  let W := BrownianVector.law (n+3)
  have hW := BrownianVector.isStandardBrownianLaw (n+3)
  have hjoint := hv.and (hdilute.and (fixedEscapePath_and_secondMoment_eventually_of_stoppedFourier n))
  obtain ⟨p₁,hp₁,hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hjoint
  refine ⟨min p₁ 1,α,C,v,W,lt_min hp₁ (by norm_num),min_le_right _ _,hα,hC,hW,?_⟩
  intro p hp
  obtain ⟨⟨hv0,hstop,_⟩,⟨hvpos,herr⟩,⟨hA,hpath⟩⟩ := hmem ⟨hp.1,hp.2.trans_le (min_le_left _ _)⟩
  letI := escapeLaw_isProbability p hd₀ hA.ne'
  obtain ⟨hfclt,hsecond⟩ := hpath W (v p) hW hv0 hstop
  exact ⟨hA,hvpos,hfclt,hsecond,herr⟩

end LorentzMirror.Affine

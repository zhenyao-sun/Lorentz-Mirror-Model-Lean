import LorentzMirror.Homogenization.RareRoot.OriginalRouteExistence
import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoad
import LorentzMirror.Homogenization.ActualAnchoredCocycle
import LorentzMirror.Homogenization.ZeroWalkMassTransport

open Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- The shared anchor is an actual core site almost surely on the
original ordinary signed law. The proof uses the original ancestor
height bound directly, with no escaping-root conditioning factor. -/
theorem ae_zeroObservedAnchorSite_core {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank) (q : Site (n+3))
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site (n+3)) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank,
      zeroObservedAnchorSite (B := B) L M K h q z ∈
        zeroCutMarkedGridCore (B := B) L M K h (fun y => (z.1.2 y).1)
          (fun y => (z.1.2 y).2) (anchorGeometryDigits z.1) := by
  let Ω := AnchorGeometrySample b (n+3)
  let ν : Measure Ω := (gridDigitLaw b (n+3)).prod (markedEnvironmentLaw (n+3) p)
  let E (j : ℕ) := originalAnchorHeightBad (B := B) (b := b) L M K h q j
  let N := ⋂ j, E j
  letI : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  letI : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hN j : ν N ≤ 4*r^(2^j) := (measure_mono (Set.iInter_subset E j)).trans
    (originalAnchorHeightBad_le (B := B) (b := b) (by omega) L K M h p q j r hr w)
  have hrfin : r ≠ ⊤ := ne_of_lt (hr.trans_lt (by norm_num))
  have hrsmall : r.toReal < 1 := by
    have he := ENNReal.toReal_mono (show (1/2 : ℝ≥0∞) ≠ ⊤ by norm_num) hr
    norm_num at he ⊢
    linarith
  have hlim : Tendsto (fun j : ℕ => 4*(r.toReal)^(2^j)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ => 2^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hrsmall).comp hpow).const_mul (4 : ℝ)
  have hzero : ν N = 0 := by
    have ht j : (ν N).toReal ≤ 4*(r.toReal)^(2^j) := by
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hrfin)) (hN j)
    have he : (ν N).toReal ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim ht
    exact ((ENNReal.toReal_eq_zero_iff (ν N)).mp (le_antisymm he ENNReal.toReal_nonneg)).resolve_right (measure_ne_top ν N)
  have hne : ∀ᵐ z ∂ν, z ∉ N := ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using hzero)
  have hproj := zeroObservedLaw_geometry_preserves (b := b) p rank hrank
  filter_upwards [hproj.quasiMeasurePreserving.ae hne] with z hz
  obtain ⟨j,hj⟩ : ∃ j, z.1 ∉ E j := by simpa [N,Set.mem_iInter,not_forall] using hz
  have hchain := not_not.mp hj
  have hsize' : 2 ≤ b^(n+3) := by
    have h := Nat.pow_le_pow_left hb 3
    have hm := Nat.one_le_pow n b (by omega)
    rw [pow_add]
    norm_num at h
    exact (show 2 ≤ b^3 by omega).trans (by simpa using Nat.mul_le_mul_right (b^3) hm)
  obtain ⟨m,a,ha,_,hcore⟩ := zeroCutAnchor_exists (B := B) (L : ℝ) M K h
    (fun y => (z.1.2 y).1) (fun y => (z.1.2 y).2) (anchorGeometryDigits z.1)
    (by omega) hsize' (0 : Fin (n+3)) 1 (by simp) hsize hpos q ⟨j,hchain⟩
  simpa only [zeroObservedAnchorSite,ha,Option.map_some,Option.getD_some] using hcore


/-- A named first port in the shared selected route has the same
original-law tail as its two anchor heights. This is the ordinary
signed measure, with no Palm density factor. -/
theorem zeroObserved_selectedOriginalPortUse_le {d : ℕ}
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ) (rank : State d → ℕ) (hrank : Function.Injective rank)
    (s : State d) (link : Site d × Fin d) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (hfar : ¬cellWithin (2*b^j) (gridCellIndex B s.1) link.1) :
    zeroObservedLaw b d p rank
      (Prod.fst ⁻¹' selectedOriginalPortUse (B := B) L M K h s link) ≤ 8*r^(2^j) := by
  rw [(zeroObservedLaw_geometry_preserves (b := b) p rank hrank).measure_preimage
    (measurableSet_selectedOriginalPortUse (B := B) (b := b) (by omega) L M K h s link).nullMeasurableSet]
  refine (measure_mono (selectedOriginalPortUse_subset_anchorHeightBad (B := B) (b := b) L M K h
    s link j (by omega) hfar)).trans ?_
  exact (measure_union_le _ _).trans ((add_le_add
    (originalAnchorHeightBad_le (B := B) hb L K M h p link.1 j r hr w)
    (originalAnchorHeightBad_le (B := B) hb L K M h p _ j r hr w)).trans_eq (by
      rw [← add_mul]
      norm_num))

end LorentzMirror.Homogenization

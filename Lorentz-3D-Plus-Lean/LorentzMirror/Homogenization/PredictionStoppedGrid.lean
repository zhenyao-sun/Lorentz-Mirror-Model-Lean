import LorentzMirror.Homogenization.PredictionGridMixed

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology NNReal BigOperators

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d m : ℕ}

/-- The continuous-path test and the exact microscopic grid test
differ by order sqrt(p/N), uniformly in the stopped integer clock. -/
theorem norm_discreteGridMixed_sub_clockHistory_le (p : ℝ) (N : ℕ) (hN : N ≠ 0)
    (t : Fin (m+1) → ℝ≥0) (ξ : Fin m → Space d) (ζ : Space d) (c : ℂ) (z : CenteredState d) (k : ℕ) :
    let w := centeredInterpolatedPath p N z
    ‖discreteGridMixed p N t ξ ζ c z k -
      (clockHistoryPhase t ξ ζ w ((k:ℝ)/N)-c*historyPhase t ξ w)‖ ≤
      (3*‖ζ‖ + (∑ i : Fin m, 2*‖ξ i‖)*(1+‖c‖)) * Real.sqrt (p/(N:ℝ)) := by
  intro w
  let j := gridClock N t (Fin.last m)
  let D := discreteGridHistoryPhase p N t ξ z
  let W := historyPhase t ξ w
  let G := predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) (stateAt z.1 (0,z.2) j)
    (stateAt z.1 (0,z.2) (j+k))
  let H := spatialPhase ζ (w (t (Fin.last m)+(k:ℝ≥0)/N)-w (t (Fin.last m)))
  have hdiv : (((k:ℝ)/N)).toNNReal = (k:ℝ≥0)/N := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by positivity)]
    rfl
  change ‖D*(G-c) - (W*spatialPhase ζ (w (t (Fin.last m)+((k:ℝ)/N).toNNReal) -
      w (t (Fin.last m))) - c*W)‖ ≤ _
  rw [hdiv]
  change ‖D*(G-c) - (W*H-c*W)‖ ≤ _
  have he : D*(G-c) - (W*H-c*W) = (D-W)*(G-c) + W*(G-H) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hG : ‖G-c‖ ≤ 1+‖c‖ := by
    simpa only [G,norm_predictionMidpointPhase] using norm_sub_le G c
  have h := mul_le_mul (norm_discreteGridHistoryPhase_sub_continuous_le p N t ξ z) hG
    (norm_nonneg _) (by positivity)
  rw [norm_mul,norm_mul,show ‖W‖ = 1 from norm_historyPhase _ _ _,one_mul]
  exact (add_le_add h (norm_discreteFuturePhase_sub_continuous_le p N hN (t (Fin.last m)) ζ z k)).trans_eq
    (by ring)

private theorem gridMeshError_tendsto (p C : ℝ) :
    Tendsto (fun N : ℕ => C * Real.sqrt (p/(N:ℝ))) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => Real.sqrt (p/(N:ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_div_atTop_nhds_zero_nat p)
  rw [Real.sqrt_zero] at h
  simpa only [mul_zero] using h.const_mul C

set_option maxHeartbeats 450000 in
/-- An exact mixed discrete-grid limit transfers to the continuous
fixed-direction stopped Fourier test with the same coefficient. -/
theorem fixedEscape_stoppedGrid_tendsto (p : ℝ) (hd : 0 < d)
    (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (t : Fin (m+1) → ℝ≥0) (ξ : Fin m → Space d) (ζ : Space d) (c : ℂ)
    (s : ℝ) (hs : 0 < s)
    (hgrid : Tendsto (fun N : ℕ => ∫ z : Environment d × (ℕ × ℕ),
      discreteGridMixed p N t ξ ζ c (fixedRootEmbedding hd z.1) z.2.2
      ∂(escapeLaw p hd).prod ((geometricStepLaw s N).prod (geometricStepLaw s N)))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ z,
      let w := interpolatedPath p hd N z.1
      clockHistoryPhase t ξ ζ w ((scaledPhysicalClockReadout hd N z).2.2) -
        c*historyPhase t ξ w ∂fixedEscapeCutLaw p hd s N) atTop (𝓝 0) := by
  letI := escapeLaw_isProbability p hd hesc
  let A (N : ℕ) (z : Environment d × (ℕ × ℕ)) :=
    discreteGridMixed p N t ξ ζ c (fixedRootEmbedding hd z.1) z.2.2
  let D (N : ℕ) (z : Environment d × (ℕ × ℕ)) :=
    let w := interpolatedPath p hd N z.1
    clockHistoryPhase t ξ ζ w ((z.2.2:ℝ)/N) - c*historyPhase t ξ w
  let μ (N : ℕ) := (escapeLaw p hd).prod ((geometricStepLaw s N).prod (geometricStepLaw s N))
  have hD (N : ℕ) : Measurable (D N) := by
    apply measurable_from_prod_countable_left
    intro k
    have hm : Measurable (fun ω : Environment d => (interpolatedPath p hd N ω,(k.2:ℝ)/N)) :=
      (measurable_interpolatedPath p hd N).prodMk measurable_const
    have hf : Measurable (fun x : Path d × ℝ => clockHistoryPhase t ξ ζ x.1 x.2) :=
      (continuous_clockHistoryPhase t ξ ζ).measurable
    have hh : Measurable (fun ω : Environment d => c*historyPhase t ξ (interpolatedPath p hd N ω)) :=
      measurable_const.mul ((continuous_historyPhase t ξ).measurable.comp (measurable_interpolatedPath p hd N))
    exact (hf.comp hm).sub hh
  have hA (N : ℕ) : Measurable (A N) := measurable_from_prod_countable_left fun k =>
    (measurable_discreteGridMixed p N t ξ ζ c k.2).comp
      (measurable_id.prodMk measurable_const)
  have hmap (N : ℕ) : (fixedEscapeCutLaw p hd s N).map (physicalClockReadout hd) = μ N :=
    physicalClockReadout_map hd p (physicalWindowRate s N) (physicalWindowRate_pos s N)
      (physicalWindowRate_lt_one s N) hesc s hs
  have hexact (N : ℕ) : (∫ z, D N z ∂μ N) =
      ∫ z, let w := interpolatedPath p hd N z.1
        clockHistoryPhase t ξ ζ w ((scaledPhysicalClockReadout hd N z).2.2) -
          c*historyPhase t ξ w ∂fixedEscapeCutLaw p hd s N := by
    rw [← hmap,integral_map (measurable_physicalClockReadout hd).aemeasurable (hD N).aestronglyMeasurable]
    rfl
  refine (hgrid.congr_dist ?_).congr hexact
  let C := 3*‖ζ‖+(∑ i : Fin m, 2*‖ξ i‖)*(1+‖c‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (gridMeshError_tendsto p C)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  haveI := geometricStepLaw_isProbability s hs N
  haveI : IsProbabilityMeasure (μ N) := inferInstanceAs
    (IsProbabilityMeasure ((escapeLaw p hd).prod ((geometricStepLaw s N).prod (geometricStepLaw s N))))
  have hbD (z : Environment d × (ℕ × ℕ)) : ‖D N z‖ ≤ 1+‖c‖ := by
    unfold D
    simpa only [norm_clockHistoryPhase,norm_mul,norm_historyPhase,mul_one] using
      (norm_sub_le (clockHistoryPhase t ξ ζ (interpolatedPath p hd N z.1) ((z.2.2:ℝ)/N))
        (c*historyPhase t ξ (interpolatedPath p hd N z.1)))
  have hiA : Integrable (A N) (μ N) :=
    Integrable.of_bound (hA N).aestronglyMeasurable _ (ae_of_all _ fun z =>
      norm_discreteGridMixed_le p N t ξ ζ c _ _)
  have hiD : Integrable (D N) (μ N) :=
    Integrable.of_bound (hD N).aestronglyMeasurable _ (ae_of_all _ hbD)
  change dist (∫ z, A N z ∂μ N) (∫ z, D N z ∂μ N) ≤ _
  rw [dist_eq_norm,← integral_sub hiA hiD]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← show (∫ _ : Environment d × (ℕ × ℕ), C*Real.sqrt (p/(N:ℝ)) ∂μ N) =
    C*Real.sqrt (p/(N:ℝ)) by simp]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
    (ae_of_all _ fun z =>
      norm_discreteGridMixed_sub_clockHistory_le p N hN.ne' t ξ ζ c (fixedRootEmbedding hd z.1) z.2.2)

/-- The actual original-law amplitudes imply the exact fixed-direction
stopped Fourier hypothesis used by the checked path and trace bridge.
The variance is the one in those same amplitudes. -/
theorem physicalStoppedFourier_of_allPortAmplitudes {b B : ℕ} [NeZero b] [NeZero B]
    (L M K slope : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hd : 0 < d) (hesc : environmentLaw d p (escapeEvent hd) ≠ 0)
    (htight : IsTightMeasureSet {ρ : Measure (Path d) | ∃ N : ℕ, 0 < N ∧
      ρ = (stationaryEscapeLaw d p).map (centeredInterpolatedPath p N)})
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (v : ℝ) (hv : 0 ≤ v)
    (h28 : ∀ (ζ : Space d) s, 0 < s → ∀ (w : Port d) (past : Bool),
      let q : State d := (0,w)
      let c := ((s/(s+v*‖ζ‖^2/2) : ℝ) : ℂ)
      Tendsto (fun N : ℕ => ∫ z, ‖reportedWalkMean (if past then q else reverseState q)
        (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) q)
        (rootedGraphReport (B := B) L M K slope rank z) - c‖
        ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) q rank) atTop (𝓝 0)) :
    PhysicalStoppedFourier p hd v := by
  intro m t ht hzero ξ ζ s hs
  let a := v*‖ζ‖^2/2
  let c := ((s/(s+a) : ℝ) : ℂ)
  let v₀ := (root hd).2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm := stationaryPortHistory_tendsto_of_allPortAmplitudes (B := B) (b := b)
    L M K slope rank hr hb p hd hesc htight boxes hex ζ a ha (h28 ζ) s hs
    (t (Fin.last m) : ℝ) (t (Fin.last m)).property
    (fun N => gridHistoryTest p N t ξ v₀) (fun N x => norm_gridHistoryTest_le p N t ξ v₀ x)
  have hreroot (N : ℕ) := @originalGrid_integral_eq_stationaryPast d m p hd N t ht hzero
    ξ ζ c v₀ ((geometricStepLaw s N).prod (geometricStepLaw s N))
    (by letI := geometricStepLaw_isProbability s hs N; infer_instance)
  have ht := hm.congr (fun N => hreroot N)
  have hcard : (Fintype.card (Port d) : ℂ) ≠ 0 := by
    haveI : Nonempty (Port d) := ⟨v₀⟩
    exact_mod_cast Fintype.card_ne_zero (α := Port d)
  have hgrid := ht.mul_const (Fintype.card (Port d) : ℂ)
  simp only [div_mul_cancel₀ _ hcard,zero_mul] at hgrid
  exact fixedEscape_stoppedGrid_tendsto p hd hesc t ξ ζ c s hs hgrid

end
end LorentzMirror.Homogenization

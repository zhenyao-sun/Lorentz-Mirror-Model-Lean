import LorentzMirror.Moments.ActualProjectionWeightLaw
import LorentzMirror.Moments.ProjectionMultiplicityMoment

namespace LorentzMirror.Moments
open Retention MeasureTheory
open scoped Classical BigOperators

/-- The complete physical descendants before any good-child test. -/
noncomputable def fullBottomSites {d : ℕ} (b top : ℕ) (roots : Finset (Site d)) : Finset (Site d) :=
  physicalTileFrontier b 0 (fun _ => True) roots top

theorem mem_fullBottomSites {d b top : ℕ} (hb : 0 < b) (roots : Finset (Site d)) (x : Site d) :
    x ∈ fullBottomSites b top roots ↔ (tileParent b)^[top] x ∈ roots := by
  induction top generalizing x with
  | zero => rfl
  | succ top ih =>
    change x ∈ retainedTileChildren b (fullBottomSites b top roots) (physicalChildTest b 0 _ top) ↔ _
    rw [mem_retainedTileChildren hb, Function.iterate_succ_apply]
    simpa [physicalChildTest] using ih (tileParent b x)

/-- The depth sum has the physical number of bottom cells as its volume factor. -/
theorem fullBottomSites_card_le {d : ℕ} (b top : ℕ) (roots : Finset (Site d)) :
    (fullBottomSites b top roots).card ≤ roots.card * (b^d)^top := by
  classical
  induction top with
  | zero => simp [fullBottomSites, physicalTileFrontier]
  | succ top ih =>
    change (retainedTileChildren b (fullBottomSites b top roots) _).card ≤ _
    unfold retainedTileChildren
    rw [pow_succ, ← Nat.mul_assoc]
    exact Finset.card_filter_le _ _ |>.trans
      ((Finset.card_biUnion_le_card_mul _ _ _ (fun q _ => (physicalChildren_card q).le)).trans
        (Nat.mul_le_mul_right _ ih))

@[instance_reducible] noncomputable def fullBottomFintype {d b top : ℕ} (hb : 0 < b) (roots : Finset (Site d)) :
    Fintype (FullBottom b top roots) :=
  Fintype.ofEquiv (fullBottomSites b top roots)
    (Equiv.subtypeEquivRight (mem_fullBottomSites hb roots))

/-- Total weight of the actual retained projection, summed over all
bottom cells, including the cells that are subsequently deleted. -/
noncomputable def projectionDepthTotal {d b top : ℕ} {roots : Finset (Site d)}
    (hb : 0 < b) (hs : 3 ≤ b^d) (base : Site d → Prop) (r : ℝ) : ℝ :=
  letI := fullBottomFintype (top := top) hb roots
  ∑ x : FullBottom b top roots, r^(sampledProjectionDepth hb hs base x)

/-- The normalized old projection mass and the routed energy use the
same depth budget. A uniform specified-ancestor tail bounds the total
depth weight by the exact number of bottom cells. -/
theorem projectionDepthTotal_integral_le (r κ A : ℝ) (hr : 1 ≤ r) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ M : ℝ, ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {d b top : ℕ} {roots : Finset (Site d)}
      (hb : 0 < b) (hs : 3 ≤ b^d) (base : Ω → Site d → Prop),
      (∀ (x : FullBottom b top roots) j, j < top → μ.real
        {z | (tileParent b)^[j] x.val ∉ physicalTileFrontier b top (base z) roots (top-j)} ≤
          A * Real.exp (-κ * (2^j : ℕ))) →
      (∫ z, projectionDepthTotal (top := top) (roots := roots) hb hs (base z) r ∂μ) ≤
        M * (fullBottomSites b top roots).card := by
  obtain ⟨M,hM⟩ := sampledProjectionDepth_weight_integral_le r κ A hr hκ hA
  refine ⟨M,?_⟩
  intro Ω _ _ _ μ _ d b top roots hb hs base htail
  letI := fullBottomFintype (top := top) hb roots
  have hcard : Fintype.card (FullBottom b top roots) = (fullBottomSites b top roots).card :=
    (Fintype.card_congr (Equiv.subtypeEquivRight (mem_fullBottomSites hb roots))).symm.trans
      (Fintype.card_coe _)
  change (∫ z, ∑ x : FullBottom b top roots,
    r^(sampledProjectionDepth hb hs (base z) x) ∂μ) ≤ _
  rw [integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite), mul_comm, ← hcard]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hM μ hb hs base x (htail x) :
      (∑ x : FullBottom b top roots, ∫ z, r^(sampledProjectionDepth hb hs (base z) x) ∂μ) ≤
        ∑ _ : FullBottom b top roots, M)

/-- Integrate a transfer cost with the deterministic affine dependence on
the total depth weight. The coefficient is uniform in the hierarchy height. -/
theorem transferCost_integral_le_of_depth (r κ A : ℝ) (hr : 1 ≤ r) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ M : ℝ, ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {d b top : ℕ} {roots : Finset (Site d)}
      (hb : 0 < b) (hs : 3 ≤ b^d) (base : Ω → Site d → Prop)
      (cost : Ω → ℝ) (D L : ℝ) (hL : 0 ≤ L),
      (∀ (x : FullBottom b top roots) j, j < top → μ.real
        {z | (tileParent b)^[j] x.val ∉ physicalTileFrontier b top (base z) roots (top-j)} ≤
          A * Real.exp (-κ * (2^j : ℕ))) →
      (∀ z, cost z ≤ D + L * projectionDepthTotal (top := top) (roots := roots) hb hs (base z) r) →
      (∫ z, cost z ∂μ) ≤ D + L * (M * (fullBottomSites b top roots).card) := by
  obtain ⟨M,hM⟩ := projectionDepthTotal_integral_le r κ A hr hκ hA
  refine ⟨M, ?_⟩
  intro Ω _ _ _ μ _ d b top roots hb hs base cost D L hL tail point
  calc
    _ ≤ ∫ z, D + L * projectionDepthTotal (top := top) (roots := roots) hb hs (base z) r ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite point
    _ = D + L * ∫ z, projectionDepthTotal (top := top) (roots := roots) hb hs (base z) r ∂μ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, integral_const_mul]
      simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM μ hb hs base tail) hL)

/-- A projected physical link has a uniform weight moment from the
specified-ancestor bounds at its two actual endpoints. -/
theorem projectedLink_weight_integral_le (r κ A : ℝ) (hr : 1 ≤ r)
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ M : ℝ, ∀ {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] {d b top : ℕ} {roots : Finset (Site d)}
      (hb : 0 < b) (hs : 3 ≤ b^d) (base : Ω → Site d → Prop)
      (x y : FullBottom b top roots),
      (∀ z : FullBottom b top roots, ∀ j < top, μ.real {ω | (tileParent b)^[j] z.val ∉
        physicalTileFrontier b top (base ω) roots (top-j)} ≤ A * Real.exp (-κ * (2^j : ℕ))) →
      (∫ ω, r^(max (sampledProjectionDepth hb hs (base ω) x)
        (sampledProjectionDepth hb hs (base ω) y)) ∂μ) ≤ 2 * M := by
  obtain ⟨M, hM⟩ := sampledProjectionDepth_weight_integral_le r κ A hr hκ hA
  refine ⟨M, ?_⟩
  intro Ω _ _ _ μ _ d b top roots hb hs base x y htail
  let wx ω := r^(sampledProjectionDepth hb hs (base ω) x)
  let wy ω := r^(sampledProjectionDepth hb hs (base ω) y)
  calc
    _ ≤ ∫ ω, wx ω + wy ω ∂μ := integral_mono Integrable.of_finite Integrable.of_finite
      (fun ω => projectedLink_weight_le r (zero_le_one.trans hr) _ _)
    _ = (∫ ω, wx ω ∂μ) + ∫ ω, wy ω ∂μ :=
      integral_add Integrable.of_finite Integrable.of_finite
    _ ≤ M + M := add_le_add (hM μ hb hs base x (htail x)) (hM μ hb hs base y (htail y))
    _ = 2 * M := (two_mul M).symm

end LorentzMirror.Moments

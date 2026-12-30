import LorentzMirror.Homogenization.RareRoot.SelectedRouteCutReplay
import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoadMoment

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open MeasureTheory
open scoped Classical ENNReal unitInterval

namespace LorentzMirror.Homogenization

set_option maxHeartbeats 400000

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Restrict the original routes to intervals replayable in the
indicated cut volume. The selected-word load on a remaining interval
is charged only to its own real post-cut endpoint jumps. -/
noncomputable def selectedCutJumpLoad (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (starts : Finset (Site d × Fin d)) {V : CutVolume d} {C : Finset (Site d)}
    (intervals : Finset (OriginalAxialInterval (fun y => (z.2 y).1)))
    (cert : ∀ J : intervals, AxialIntervalInVolume V (fun y => (z.2 y).2) C J.val)
    (e : Sym2 (V.Jump (fun y => (z.2 y).2) C)) : ℝ :=
  ∑ J : intervals, if e ∈ (cert J).labels then
    routeUseCount starts (selectedOriginalPortUse (B := B) L M K h J.val.left) z else 0

/-- For the same selected routes and the actual surviving jump labels,
the squared post-cut mass is bounded by four times the squared
original port mass in the cube. -/
theorem selectedCutJumpLoad_sq_le_window (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (starts : Finset (Site d × Fin d)) {V : CutVolume d} {C : Finset (Site d)}
    (intervals : Finset (OriginalAxialInterval (fun y => (z.2 y).1)))
    (cert : ∀ J : intervals, AxialIntervalInVolume V (fun y => (z.2 y).2) C J.val)
    (corner : Site d) (W : ℕ) (hwin : ∀ J ∈ intervals, J.start ∈ cellSites corner W) :
    (∑ e : Sym2 (V.Jump (fun y => (z.2 y).2) C),
      selectedCutJumpLoad (B := B) L M K h z starts intervals cert e ^ 2) ≤
    4 * ∑ v ∈ originalPortWindow corner W,
      (routeUseCount starts (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2 := by
  classical
  let port (J : OriginalAxialInterval (fun y => (z.2 y).1)) := (J.start,J.axis)
  let f (v : Site d × Fin d) :=
    (routeUseCount starts (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2
  have hsub : intervals.image port ⊆ originalPortWindow corner W := by
    intro v hv
    obtain ⟨J,hi,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨hwin J hi,Finset.mem_univ _⟩
  have hinj : Function.Injective port := by
    intro J J he
    exact OriginalAxialInterval.left_injective
      (congrArg (fun v : Site d × Fin d => (v.1,v.2,true)) he)
  refine (postCut_squared_load_le intervals cert
    (fun J => routeUseCount starts (selectedOriginalPortUse (B := B) L M K h J.val.left) z)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change (∑ J : intervals, f (port J.val)) ≤ ∑ v ∈ originalPortWindow corner W, f v
  calc
    _ = ∑ J ∈ intervals, f (port J) := Finset.sum_coe_sort intervals (fun J => f (port J))
    _ = ∑ v ∈ intervals.image port, f v := (Finset.sum_image (fun a _ c _ he => hinj he)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => sq_nonneg _)

/-- Signed rooted law conditioned on the original escaping bond and
both outward pieces at the forced cut. -/
noncomputable def escapingSignedPalm (p : ℝ) (rate : I) (root : State d)
    (rank : State d → ℕ) : Measure (RootedSignedSample b d) :=
  ProbabilityTheory.cond (rootedSignedLaw b d p rate)
    (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank)

/-- The normalized law of the geometry used for selecting routes is
the actual escaping two-source law with the cuts and signs projected out. -/
theorem rootedEscapingDoubleSource_originalRoutePalm_preserving
    (p : ℝ) (rate : I) (hrate : 0 < (rate : ℝ)) (root : State d) (rank : State d → ℕ)
    (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0) :
    MeasurePreserving (fun s : RootedSignedSample b d => (s.1.1,s.1.2.1))
      (escapingSignedPalm (b := b) p rate root rank)
      (originalRoutePalm (b := b) p root) := by
  have hm : Measurable (fun s : RootedSignedSample b d => (s.1.1,s.1.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  refine ⟨hm,Measure.ext fun F hF => ?_⟩
  rw [Measure.map_apply hm hF]
  exact rootedEscapingDoubleSource_marked_cond p rate hrate root rank hθ F hF

/-- On any good event, the true signed Palm expectation of the
physically replayed squared loads is bounded by a constant times the
window volume. The bound also holds for outer integrals, so discarding
intervals or cutting down the good event is allowed pointwise. -/
theorem selectedCutJumpLoad_lintegral_le_window
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (root : State d) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (rate : I) (_ : 0 < (rate : ℝ)) (rank : State d → ℕ)
      (corner : Site d) (W : ℕ) (S : Finset (Site d × Fin d)) (G : Set (RootedSignedSample b d))
      (V : RootedSignedSample b d → CutVolume d) (C : RootedSignedSample b d → Finset (Site d))
      (intervals : ∀ s : RootedSignedSample b d,
        Finset (OriginalAxialInterval (fun y => (s.1.2.1 y).1)))
      (cert : ∀ (s : RootedSignedSample b d) (J : intervals s),
        AxialIntervalInVolume (V s) (fun y => (s.1.2.1 y).2) (C s) J.val),
      (∀ s ∈ G, ∀ J ∈ intervals s, J.start ∈ cellSites corner W) →
      (∫⁻ s : RootedSignedSample b d, if s ∈ G then ENNReal.ofReal
        (∑ e : Sym2 ((V s).Jump (fun y => (s.1.2.1 y).2) (C s)),
          selectedCutJumpLoad (B := B) L M K h (s.1.1,s.1.2.1) S (intervals s) (cert s) e ^2)
        else 0 ∂(escapingSignedPalm (b := b) p rate root rank)) ≤
        ENNReal.ofReal (c * (W : ℝ)^d) := by
  classical
  let μ := originalRoutePalm (b := b) p root
  let _ : IsProbabilityMeasure μ := originalRoutePalm_probability p root hθ
  obtain ⟨c,hc,hwin⟩ := selectedOriginalPortUse_secondMoment_window hb L K M h p root hθ r hr w
  refine ⟨4*c,by positivity,fun rate hrate rank corner W S G V C intervals cert hG => ?_⟩
  let f (z : AnchorGeometrySample b d) := ∑ v ∈ originalPortWindow corner W,
    (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2
  have hm : Measurable f := Finset.measurable_sum _ (fun v _ =>
    measurable_selectedOriginalPortUse_sq (Nat.zero_lt_of_lt hb) L M K h S (v.1,v.2,true))
  have hi : Integrable f μ := integrable_finsetSum _ (fun v _ =>
    integrable_selectedOriginalPortUse_sq μ (Nat.zero_lt_of_lt hb) L M K h S (v.1,v.2,true))
  have hp := rootedEscapingDoubleSource_originalRoutePalm_preserving
    (b := b) p rate hrate root rank hθ
  calc
    _ ≤ ∫⁻ s : RootedSignedSample b d, ENNReal.ofReal (4 * f (s.1.1,s.1.2.1))
        ∂(escapingSignedPalm (b := b) p rate root rank) := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ G
      · simp only [hs,ite_true]
        exact ENNReal.ofReal_le_ofReal (selectedCutJumpLoad_sq_le_window L M K h
          (s.1.1,s.1.2.1) S (intervals s) (cert s) corner W (hG s hs))
      · simp [hs]
    _ = ENNReal.ofReal (∫ z, 4 * f z ∂μ) := by
      let g (z : AnchorGeometrySample b d) := ENNReal.ofReal (4 * f z)
      have hg : Measurable g := ENNReal.measurable_ofReal.comp (measurable_const.mul hm)
      calc
        _ = ∫⁻ z, g z ∂μ := hp.lintegral_comp hg
        _ = _ := (ofReal_integral_eq_lintegral_ofReal (hi.const_mul 4)
          (ae_of_all _ (fun z =>
            mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))).symm
    _ ≤ _ := by
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hwin corner W S) (by norm_num))

end LorentzMirror.Homogenization

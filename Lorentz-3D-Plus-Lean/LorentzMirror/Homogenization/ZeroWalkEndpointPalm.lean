import LorentzMirror.Homogenization.ZeroWalkEndpointOscillation

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 800000 in
/-- The actual Palm charge of an absolute-cell test equals the
degree-weighted expectation in the original signed sample, divided
by the deterministic expected root-cell degree. -/
theorem zeroWalkPalm_absoluteCellTest (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (q : Site d)
    (g : RootedZeroSignedSample b d → AmbientCell d B → ℝ≥0∞)
    (hg : ∀ t, Measurable (fun z => g z t)) :
    (∫⁻ v, g (shiftZeroObserved (B := B) (-q) v.1) v.2
      ∂zeroWalkPalmLaw L M K slope p rank) =
      (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹ *
        ∫⁻ z, ∑ t, (zeroWalkDegree L M K slope t (shiftZeroObserved (B := B) q z) : ℝ≥0∞) * g z t
          ∂zeroObservedLaw b d p rank := by
  let re := shiftZeroObserved (B := B) (b := b) (-q)
  have hm := shiftZeroObserved_preserves (B := B) (b := b) p q rank hr
  have hre := (shiftZeroObserved_preserves (B := B) (b := b) p (-q) rank hr).measurable
  let f (v : ZeroWalkView b d B) := g (re v.1) v.2
  have hf : Measurable f := measurable_from_prod_countable_left fun t => (hg t).comp hre
  let S (z : RootedZeroSignedSample b d) :=
    ∑ t, (zeroWalkDegree L M K slope t z : ℝ≥0∞) * g (re z) t
  have hS : Measurable S := by
    apply Finset.measurable_sum
    intro t _
    have hpair : Measurable (fun z : RootedZeroSignedSample b d => (z,t)) :=
      measurable_id.prodMk measurable_const
    have hd : Measurable (fun z : RootedZeroSignedSample b d =>
        (zeroWalkPorts L M K slope true (z,t)).card) :=
      (measurable_zeroWalkPorts_card (B := B) (b := b) (d := d) L M K slope true).comp hpair
    exact (measurable_from_nat.comp hd).mul ((hg t).comp hre)
  let A := (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹
  calc
    _ = A * (∫⁻ z, S z ∂zeroObservedLaw b d p rank) :=
      lintegral_zeroWalkPalmLaw L M K slope p rank f hf
    _ = _ := by
      apply congrArg (fun v : ℝ≥0∞ => A*v)
      rw [← hm.lintegral_comp hS]
      apply lintegral_congr
      intro z
      have he : re (shiftZeroObserved (B := B) q z) = z := by
        simp [re,shiftZeroObserved_add]
      simpa only [S,he]

set_option maxHeartbeats 1000000 in
/-- Weighted endpoint oscillation in a finite cube from the original
within-cell anchor error and the unweighted anchor oscillation. The
route construction only needs to estimate the first term. -/
theorem zeroWalkPalm_anchor_weighted_le (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (center : RootedZeroSignedSample b d → ℝ) (hc : Measurable center)
    (q : Site d) :
    let J (z : RootedZeroSignedSample b d) :=
      F z (zeroObservedAnchorSite (B := B) L M K slope q z)
    let deg (t : AmbientCell d B) (z : RootedZeroSignedSample b d) :=
      (zeroWalkDegree L M K slope t (shiftZeroObserved (B := B) q z) : ℝ≥0∞)
    let A := (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹
    (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F center q v)
      ∂zeroWalkPalmLaw L M K slope p rank) ≤
      A * (∫⁻ z, ∑ t, deg t z * ENNReal.ofReal |F z (walkCellSite B q t) - J z|
        ∂zeroObservedLaw b d p rank) +
      A * ((B^d : ℕ) : ℝ≥0∞) * (Fintype.card (Port d) : ℝ≥0∞) *
        ∫⁻ z, ENNReal.ofReal |J z - center z| ∂zeroObservedLaw b d p rank := by
  dsimp only
  let A := (zeroWalkRootMass (B := B) (b := b) L M K slope p rank)⁻¹
  let J (z : RootedZeroSignedSample b d) := F z (zeroObservedAnchorSite (B := B) L M K slope q z)
  let deg (t : AmbientCell d B) (z : RootedZeroSignedSample b d) :=
    (zeroWalkDegree L M K slope t (shiftZeroObserved (B := B) q z) : ℝ≥0∞)
  let u (z : RootedZeroSignedSample b d) (t : AmbientCell d B) :=
    ENNReal.ofReal |F z (walkCellSite B q t)-center z|
  let v (z : RootedZeroSignedSample b d) (t : AmbientCell d B) :=
    deg t z * ENNReal.ofReal |F z (walkCellSite B q t)-J z|
  let w (z : RootedZeroSignedSample b d) := ENNReal.ofReal |J z-center z|
  let C : ℝ≥0∞ := ((B^d : ℕ) : ℝ≥0∞) * (Fintype.card (Port d) : ℝ≥0∞)
  have hu : ∀ t, Measurable (fun z => u z t) := fun t => by
    simpa only [Real.norm_eq_abs,u,Pi.sub_apply] using ((hf (walkCellSite B q t)).sub hc).norm.ennreal_ofReal
  have hJ : Measurable J := (measurable_from_prod_countable_left (f := Function.uncurry F) hf).comp
    (measurable_id.prodMk (measurable_zeroObservedAnchorSite L M K slope q))
  have hw : Measurable w := by simpa only [Real.norm_eq_abs,w,Pi.sub_apply] using (hJ.sub hc).norm.ennreal_ofReal
  have hv : Measurable (fun z => ∑ t, v z t) := by
    apply Finset.measurable_sum
    intro t _
    have hd₀ : Measurable (fun z : RootedZeroSignedSample b d =>
        (zeroWalkPorts L M K slope true (shiftZeroObserved (B := B) q z,t)).card) :=
      (measurable_zeroWalkPorts_card L M K slope true).comp
        (((shiftZeroObserved_preserves (B := B) (b := b) p q rank hr).measurable).prodMk
          (measurable_const (a := t)))
    have hd : Measurable (deg t) := measurable_from_nat.comp hd₀
    have he := ((hf (walkCellSite B q t)).sub hJ).norm.ennreal_ofReal
    exact hd.mul (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using he)
  change (∫⁻ x, u (shiftZeroObserved (B := B) (-q) x.1) x.2 ∂zeroWalkPalmLaw L M K slope p rank) ≤
    A*(∫⁻ z, ∑ t, v z t ∂zeroObservedLaw b d p rank) +
      A*((B^d : ℕ) : ℝ≥0∞)*(Fintype.card (Port d) : ℝ≥0∞)*(∫⁻ z, w z ∂zeroObservedLaw b d p rank)
  rw [zeroWalkPalm_absoluteCellTest L M K slope p rank hr q u hu]
  have hpoint z : (∑ t, deg t z * u z t) ≤ (∑ t, v z t) + C*w z := by
    have hone (t : AmbientCell d B) : deg t z * u z t ≤ v z t + (Fintype.card (Port d) : ℝ≥0∞)*w z := by
      have hu' : u z t ≤ ENNReal.ofReal |F z (walkCellSite B q t)-J z| + w z := by
        rw [show w z = _ from rfl,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have ht := abs_sub (F z (walkCellSite B q t)-J z) (center z-J z)
        rw [sub_sub_sub_cancel_right,abs_sub_comm (center z) (J z)] at ht
        exact ht
      have hd : deg t z ≤ (Fintype.card (Port d) : ℝ≥0∞) := by
        change ((zeroWalkPorts L M K slope true (shiftZeroObserved (B := B) q z,t)).card : ℝ≥0∞) ≤ _
        exact_mod_cast (Finset.card_le_univ (zeroWalkPorts L M K slope true (shiftZeroObserved (B := B) q z,t)))
      calc
        _ ≤ deg t z * (ENNReal.ofReal |F z (walkCellSite B q t)-J z| + w z) :=
          mul_le_mul_right hu' _
        _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl (mul_le_mul_left hd _)
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (AmbientCell d B))) fun t _ => hone t
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ,C,mul_assoc] using h
  calc
    _ ≤ A * (∫⁻ z, ((∑ t, v z t)+C*w z) ∂zeroObservedLaw b d p rank) :=
      mul_le_mul_right (lintegral_mono hpoint) _
    _ = _ := by rw [lintegral_add_left hv,lintegral_const_mul _ hw,mul_add]; simp only [C,mul_assoc]

/-- The within-cell anchor expense is stationary on the actual Palm
law. A bound for one original elementary cell suffices, with the same
value at every absolute cell of a large comparison cube. -/
theorem zeroWalkPalm_withinAnchor_eq_root (L M K slope p : ℝ) (rank : State d → ℕ)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (q : Site d) :
    let c z := F z (zeroObservedAnchorSite (B := B) L M K slope q z)
    let c₀ z := F z (zeroObservedAnchorSite (B := B) L M K slope 0 z)
    (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F c q v)
      ∂zeroWalkPalmLaw L M K slope p rank) =
    ∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F c₀ 0 v)
      ∂zeroWalkPalmLaw L M K slope p rank := by
  intro c c₀
  apply lintegral_congr
  intro v
  let z := shiftZeroObserved (B := B) (-q) v.1
  have hz : shiftZeroObserved (B := B) q z = v.1 := by simp [z,shiftZeroObserved_add]
  have ha := zeroObservedAnchorSite_translate (B := B) L M K slope q 0 z
  rw [add_zero,hz] at ha
  have hv := walkCellSite_translate (B := B) q 0 v.2
  rw [add_zero] at hv
  dsimp only [zeroWalkAbsoluteOscillation,c,c₀]
  rw [show -(0 : Site d) = 0 from neg_zero,shiftZeroObserved_zero]
  change ENNReal.ofReal |F z (walkCellSite B q v.2)-F z (zeroObservedAnchorSite (B := B) L M K slope q z)| = _
  rw [ha,← hv,hF,hz]

end LorentzMirror.Homogenization

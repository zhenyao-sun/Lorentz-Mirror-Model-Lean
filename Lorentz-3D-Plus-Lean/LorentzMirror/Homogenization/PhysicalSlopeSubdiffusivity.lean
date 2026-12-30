import LorentzMirror.Homogenization.CubeOscillationLimit

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem measurable_walkPotentialDifference (L M K slope p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a)) (n : ℕ) :
    Measurable (fun h : ZeroWalkHistory b d B n =>
      F (zeroWalkHistoryStart n h).1 (zeroWalkHistoryPosition L M K slope n h) -
        F (zeroWalkHistoryStart n h).1 (walkCellSite B 0 (zeroWalkHistoryStart n h).2)) := by
  have hoff : Measurable (fun h : ZeroWalkHistory b d B n =>
      ∑ j : Fin n, zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true n h j)) :=
    (measurable_of_countable (fun a : Fin n → Site d => ∑ j, a j)).comp
      (measurable_pi_iff.mpr fun j =>
        (measurable_const.sumElim (by fun_prop : Measurable
          (fun e : ZeroWalkLabelledEdge b d B => e.2.2.2.2))).comp
          ((measurable_pi_apply j).comp (measurable_zeroWalkHistoryRecords L M K slope p rank hr true _)))
  have hstart := (zeroWalkFinitePathLaw_start (B := B) L M K slope p rank hr true hpos n).measurable
  have hlast := measurable_zeroWalkHistoryView (B := B) (b := b) L M K slope p rank hr n
  have hposn : Measurable (zeroWalkHistoryPosition (B := B) (b := b) (d := d) L M K slope n) :=
    (measurable_of_countable (Function.uncurry (walkCellSite B))).comp
      (hoff.prodMk (measurable_snd.comp hlast))
  have hF : Measurable (Function.uncurry F) := measurable_from_prod_countable_left hf
  exact (hF.comp ((measurable_fst.comp hstart).prodMk hposn)).sub
    (hF.comp ((measurable_fst.comp hstart).prodMk
      ((measurable_of_countable (walkCellSite B 0)).comp (measurable_snd.comp hstart))))

set_option maxHeartbeats 800000 in
/-- The precise implication of the stationary degree-weighted
oscillation estimate for the physical endpoint difference. The
weighted input is the missing anchor plus within-cell comparison. -/
theorem zeroWalkPotentialDifference_subdiffusive (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (center : ℕ → RootedZeroSignedSample b d → ℝ) (hc : ∀ R, Measurable (center R))
    (C J : ℝ) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (r : ℕ → ℝ) (hr₀ : ∀ n, 0 ≤ r n) (hrlim : Tendsto r atTop (𝓝 0))
    (hweighted : ∀ R > 0,
      (∫⁻ v, ∑ q ∈ zeroWalkCellWindow d (3*R),
        ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (center R) q v)
          ∂zeroWalkPalmLaw (B := B) (b := b) L M K slope p rank) ≤
        ENNReal.ofReal (((zeroWalkCellWindow d (3*R)).card : ℝ)*(J+R*r R)))
    (hdisp : ∀ n : ℕ, let μ := zeroWalkFinitePathLaw L M K slope p rank hr true n
      let D (h : ZeroWalkHistory b d B n) := realSite (zeroWalkHistoryPosition L M K slope n h) -
        realSite (walkCellSite B 0 (zeroWalkHistoryStart n h).2)
      Integrable (fun h => ‖D h‖^2) μ ∧ (∫ h, ‖D h‖^2 ∂μ) ≤ C*n) :
    ∀ a > 0, Tendsto (fun n =>
      (zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true n).real
        {h | a < |(F (zeroWalkHistoryStart n h).1 (zeroWalkHistoryPosition L M K slope n h) -
          F (zeroWalkHistoryStart n h).1 (walkCellSite B 0 (zeroWalkHistoryStart n h).2)) / Real.sqrt n|})
      atTop (𝓝 0) := by
  intro a ha
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true
  let X n (h : ZeroWalkHistory b d B n) :=
    F (zeroWalkHistoryStart n h).1 (zeroWalkHistoryPosition L M K slope n h) -
      F (zeroWalkHistoryStart n h).1 (walkCellSite B 0 (zeroWalkHistoryStart n h).2)
  let P n := (μ n).real {h | a < |X n h / Real.sqrt n|}
  change Tendsto P atTop (𝓝 0)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine cubeOscillationTail_tendsto_zero (fun n => P (n+1)) r C J ((2*(3:ℝ)^d)/a) hC
    (by positivity) (fun _ => ENNReal.toReal_nonneg) hr₀ hrlim ?_
  intro n R hn
  let U := zeroWalkCellWindow d R
  let V := zeroWalkCellWindow d (3*R)
  let s := a*Real.sqrt ((n:ℝ)+1)
  have ht : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < s := mul_pos ha ht
  have hUn : 0 < (U.card : ℝ) := by dsimp only [U]; rw [zeroWalkCellWindow_card]; positivity
  have hcu : (V.card : ℝ) ≤ 3^d * U.card := by
    simp only [U,V,zeroWalkCellWindow_card,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_one,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  let A := {h : ZeroWalkHistory b d B (n+1) | s < |X (n+1) h|}
  have hA : MeasurableSet A := by
    simpa only [A,Real.norm_eq_abs] using measurableSet_lt (measurable_const (a := s))
      (measurable_walkPotentialDifference L M K slope p rank hr hpos F hf (n+1)).norm
  have hAP : P (n+1) = (μ (n+1)).real A := by
    unfold P Measure.real
    apply congrArg (fun S => ((μ (n+1)) S).toReal)
    ext h
    simp only [A,Set.mem_setOf_eq,abs_div,abs_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))),Nat.cast_succ]
  have hAi : (∫⁻ h, if s < |X (n+1) h| then 1 else 0 ∂μ (n+1)) = μ (n+1) A := by
    have he : (fun h => if s < |X (n+1) h| then (1 : ℝ≥0∞) else 0) = A.indicator 1 := by
      ext h
      simp [A,Set.indicator]
    rw [he,lintegral_indicator_one hA]
  have h := zeroWalkCubeOscillation_tail_le L M K slope p rank hr hb hmiss hpos F hf hF
    (center R) (hc R) n R hn C s hs (hdisp (n+1)).1 (by simpa only [Nat.cast_add,Nat.cast_one] using (hdisp (n+1)).2)
  dsimp only at h
  change (∫⁻ h, if s < |X (n+1) h| then 1 else 0 ∂μ (n+1)) ≤ _ at h
  rw [hAi] at h
  have hJ' : 0 ≤ J+R*r R := add_nonneg hJ (mul_nonneg (Nat.cast_nonneg _) (hr₀ _))
  have hc' := h.trans (add_le_add le_rfl (mul_le_mul_right (hweighted R hn) _))
  have hfin : (ENNReal.ofReal (C*(n+1)/(R:ℝ)^2) + 2*(U.card:ℝ≥0∞)⁻¹ * ENNReal.ofReal s⁻¹ *
      ENNReal.ofReal ((V.card:ℝ)*(J+R*r R))) ≠ ⊤ := by
    have hu : (U.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hUn.ne'
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.inv_ne_top.mpr hu)) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
  rw [hAP]
  refine (ENNReal.toReal_mono hfin hc').trans ?_
  simp only [ENNReal.toReal_add ENNReal.ofReal_ne_top (show _ ≠ ⊤ from by
    exact ENNReal.add_ne_top.mp hfin |>.2),ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(n+1)/(R:ℝ)^2),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hJ'),ENNReal.toReal_ofNat]
  apply add_le_add le_rfl
  calc
    _ ≤ 2 * (U.card : ℝ)⁻¹ * s⁻¹ * ((3^d * U.card)*(J+R*r R)) := by
      gcongr
    _ = (2*3^d/a)*(J+R*r R)/Real.sqrt ((n:ℝ)+1) := by
      dsimp only [s]
      field_simp [hUn.ne',ha.ne',ht.ne']
      <;> ring

end LorentzMirror.Homogenization

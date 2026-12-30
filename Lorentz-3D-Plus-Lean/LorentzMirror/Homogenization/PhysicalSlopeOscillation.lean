import LorentzMirror.Homogenization.WithinCellAnchorPalmExpense
import LorentzMirror.Homogenization.ZeroWalkAnchorOscillationTransfer
import LorentzMirror.Homogenization.SignedErgodicity.SourceBlockAverage
import LorentzMirror.Homogenization.PhysicalSlopeSubdiffusivity

open Filter MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

variable {b d B : ℕ} [NeZero b] [NeZero B]

private theorem zeroWalkCellWindow_eq_cellSites (d R : ℕ) :
    zeroWalkCellWindow d R = cellSites (fun _ => -(R : ℤ)) (2*R+1) := by
  ext x
  rw [mem_zeroWalkCellWindow,mem_cellSites_iff_coordinates]
  push_cast
  exact forall_congr' fun i => and_congr_right fun _ => by omega

/-- Integrability of the actual positive coordinate increments extends
to every fixed cell offset by the physical cocycle and stationarity. -/
theorem zeroObservedAnchorIncrement_integrable_of_units (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hunit : ∀ i, Integrable (zeroObservedAnchorIncrement (B := B) L M K h F (anchorCellUnit i))
      (zeroObservedLaw b d p rank)) :
    ∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K h F q) 1
      (zeroObservedLaw b d p rank) := by
  let μ := zeroObservedLaw b d p rank
  let G := zeroObservedAnchorIncrement (B := B) L M K h F
  have hzero : G 0 = 0 := by funext z; simp [G,zeroObservedAnchorIncrement]
  have hadd (q r : Site d) :
      G (q+r) = G q + (G r ∘ shiftZeroObserved (B := B) q) :=
    funext (zeroObservedAnchorIncrement_cocycle L M K h F hF q r)
  let H : AddSubgroup (Site d) := {
    carrier := {q | Integrable (G q) μ}
    zero_mem' := by
      change Integrable (G 0) μ
      rw [hzero]
      exact integrable_zero _ _ μ
    add_mem' := by
      intro u v hu hv
      change Integrable (G u) μ at hu
      change Integrable (G v) μ at hv
      change Integrable (G (u+v)) μ
      rw [hadd]
      exact hu.add ((shiftZeroObserved_preserves (B := B) p u rank hr).integrable_comp_of_integrable hv)
    neg_mem' := by
      intro q hq
      change Integrable (G q) μ at hq
      change Integrable (G (-q)) μ
      have he := hadd (-q) q
      simp only [neg_add_cancel,hzero] at he
      rw [eq_neg_of_add_eq_zero_left he.symm]
      exact ((shiftZeroObserved_preserves (B := B) p (-q) rank hr).integrable_comp_of_integrable hq).neg
  }
  intro q
  have hsum : (∑ i, q i • anchorCellUnit i) = q := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,anchorCellUnit]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hq : q ∈ H := by
    rw [← hsum]
    exact H.sum_mem (fun i _ => H.zsmul_mem (hunit i) (q i))
  exact memLp_one_iff_integrable.mpr hq

/-- Instantiate the ordinary signed block law at the very same
source geometry used for physical walk estimates, by supplying the
checked witness parameters directly. -/
theorem physicalObserved_blockMeans_of_sourceGeometry {n : ℕ}
    (L K M : ℕ) (h p : ℝ) (hb : 3 ≤ b) (hK : K < B)
    (hh : 2*((n+3 : ℕ) : ℝ) < h)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hmiss : ∀ a : State (n+3), unsignedZeroLaw b (n+3) p
      (rootedZeroCutMiss (B := B) (b := b) L M K h a) = 0)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) :
    LatticeBlockMeanConclusions (zeroObservedLaw b (n+3) p rank)
      (shiftZeroObserved (B := B)) :=
  observedZero_blockMeans p rank hr (observedZero_invariant_aeconst p h 0 hb L K M
    hK hh hP hη transverse hne hmiss rank hr)

/-- The ordinary signed block theorem applies to the actual L¹
translates of a centered physical increment. -/
theorem zeroObservedL1Shift_centeredBlock_tendsto (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b d p rank)
      (shiftZeroObserved (B := B)))
    (f : RootedZeroSignedSample b d → ℝ)
    (hf : MemLp f 1 (zeroObservedLaw b d p rank))
    (hzero : ∫ z, f z ∂zeroObservedLaw b d p rank = 0) :
    Tendsto (fun R : ℕ => anchorVectorAverage (zeroWalkCellWindow d R)
      (fun q => zeroObservedL1Shift (B := B) p rank hr q (hf.toLp f))) atTop (𝓝 0) := by
  let μ := zeroObservedLaw b d p rank
  let G q := zeroObservedL1Shift (B := B) p rank hr q (hf.toLp f)
  let T := shiftZeroObserved (B := B) (b := b) (d := d)
  have hG (q : Site d) : (G q : RootedZeroSignedSample b d → ℝ) =ᵐ[μ] fun z => f (T q z) := by
    let hT := shiftZeroObserved_preserves (B := B) (b := b) p q rank hr
    exact (Lp.coeFn_compMeasurePreserving (hf.toLp f) hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have hnorm (R : ℕ) : ‖anchorVectorAverage (zeroWalkCellWindow d R) G‖ =
      ∫ z, |latticeMeasureAverage T (zeroWalkCellWindow d R) f z| ∂μ := by
    let D := zeroWalkCellWindow d R
    have hs : ((∑ q ∈ D, G q : Lp ℝ 1 μ) : RootedZeroSignedSample b d → ℝ) =ᵐ[μ]
        fun z => ∑ q ∈ D, f (T q z) :=
      (Lp.coeFn_finsetSum D G).trans
        ((eventuallyEq_sum (fun q _ => hG q)).mono (by intro z hz; simpa only [Finset.sum_apply] using hz))
    let A := anchorVectorAverage D G
    have hA : (A : RootedZeroSignedSample b d → ℝ) =ᵐ[μ] latticeMeasureAverage T D f :=
      (Lp.coeFn_smul _ _).trans (hs.mono (by
        intro z hz
        exact congrArg (fun r : ℝ => ((D.card : ℝ)⁻¹) * r) hz))
    change ‖A‖ = _
    rw [Lp.norm_def,eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]
    exact integral_congr_ae (hA.mono (by intro z hz; simp [hz,Real.norm_eq_abs,D]))
  have hlim : Tendsto (fun R => ∫ z, |latticeMeasureAverage T
      (zeroWalkCellWindow d R) f z| ∂μ) atTop (𝓝 0) := by
    simpa only [zeroWalkCellWindow_eq_cellSites,hzero,sub_zero] using
      hblock.centered_integrable f (memLp_one_iff_integrable.mp hf)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr (fun R => (hnorm R).symm))

theorem zeroObservedAnchorOscillation_of_blockMeans (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hI : ∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K h F q) 1
      (zeroObservedLaw b d p rank))
    (hslope : ∀ i, zeroObservedAnchorSlope (B := B) L M K h p rank F i = 0)
    (hblock : LatticeBlockMeanConclusions (zeroObservedLaw b d p rank)
      (shiftZeroObserved (B := B))) :
    Tendsto (anchorCocycleOscillation (fun q => (hI q).toLp _)) atTop (𝓝 0) := by
  refine zeroObservedAnchorOscillation_tendsto_zero L M K h p rank hr F hF hI
    (zeroWalkCellWindow d) (fun R => ⟨0,(mem_zeroWalkCellWindow R 0).mpr
      (fun i => by simp only [Pi.zero_apply]; omega)⟩) ?_
  intro i
  have hz := hslope i
  unfold zeroObservedAnchorSlope at hz
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne B
  refine zeroObservedL1Shift_centeredBlock_tendsto p rank hr hblock _ (hI _) ?_
  exact (div_eq_zero_iff.mp hz).resolve_right hb

/-- The actual normalized ordinary anchor oscillation controls the
degree-weighted cube oscillation on the original walk Palm law. -/
theorem zeroWalkPalm_anchorWeightedOscillation (L M K h p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank)
    (hMass : 0 < zeroWalkRootMass (B := B) (b := b) L M K h p rank)
    (F : RootedZeroSignedSample b d → Site d → ℝ)
    (hf : ∀ a, Measurable (fun z => F z a))
    (hF : ∀ q z a a', F z (cellOffset B q+a') - F z (cellOffset B q+a) =
      F (shiftZeroObserved (B := B) q z) a' - F (shiftZeroObserved (B := B) q z) a)
    (hI : ∀ q, MemLp (zeroObservedAnchorIncrement (B := B) L M K h F q) 1
      (zeroObservedLaw b d p rank))
    (hJ : (∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F
      (fun z => F z (zeroObservedAnchorSite (B := B) L M K h 0 z)) 0 v)
      ∂zeroWalkPalmLaw (B := B) (b := b) L M K h p rank) < ⊤) :
    ∃ center : ℕ → RootedZeroSignedSample b d → ℝ, (∀ R, Measurable (center R)) ∧
    ∃ J a : ℝ, 0 ≤ J ∧ 0 ≤ a ∧ ∀ R > 0,
      (∫⁻ v, ∑ q ∈ zeroWalkCellWindow d (3*R),
        ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (center R) q v)
        ∂zeroWalkPalmLaw (B := B) (b := b) L M K h p rank) ≤
          ENNReal.ofReal (((zeroWalkCellWindow d (3*R)).card : ℝ)*
            (J+R*(a*anchorCocycleOscillation (fun q => (hI q).toLp _) (3*R)))) := by
  let μ := zeroObservedLaw b d p rank
  let τ := zeroWalkPalmLaw (B := B) (b := b) L M K h p rank
  let c (q : Site d) (z : RootedZeroSignedSample b d) := F z (zeroObservedAnchorSite (B := B) L M K h q z)
  let A := zeroObservedAnchorIncrement (B := B) L M K h F
  let O := anchorCocycleOscillation (fun q => (hI q).toLp _)
  let D (R : ℕ) := (Finset.univ : Finset (AmbientCell d (2*(3*R)+1)))
  let M₀ (R : ℕ) (z : RootedZeroSignedSample b d) :=
    anchorVectorAverage (D R) (fun q => A (anchorCubeCell (3*R) q) z)
  let center (R : ℕ) (z : RootedZeroSignedSample b d) := M₀ R z + c 0 z
  let J := ∫⁻ v, ENNReal.ofReal (zeroWalkAbsoluteOscillation (B := B) F (c 0) 0 v) ∂τ
  let N := (zeroWalkRootMass (B := B) (b := b) L M K h p rank)⁻¹ *
    ((B^d : ℕ) : ℝ≥0∞) * (Fintype.card (Port d) : ℝ≥0∞)
  have hN : N < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hMass) (ENNReal.natCast_lt_top _)) (ENNReal.natCast_lt_top _)
  have hc (q : Site d) : Measurable (c q) :=
    (measurable_from_prod_countable_left (f := Function.uncurry F) hf).comp
      (measurable_id.prodMk (measurable_zeroObservedAnchorSite (B := B) L M K h q))
  have hA (q : Site d) : Measurable (A q) := (hc q).sub (hc 0)
  have hm (R : ℕ) : Measurable (M₀ R) := by
    change Measurable (fun z => ((D R).card : ℝ)⁻¹ *
      ∑ j ∈ D R, A (anchorCubeCell (3*R) j) z)
    exact measurable_const.mul (Finset.measurable_sum _ (fun j _ => hA _))
  refine ⟨center,fun R => (hm R).add (hc 0),J.toReal,3*N.toReal,
    ENNReal.toReal_nonneg,by positivity,?_⟩
  intro R hR
  let V := zeroWalkCellWindow d (3*R)
  have he (q : Site d) (z : RootedZeroSignedSample b d) :
      c q z - center R z = A q z - M₀ R z := by
    change c q z - (M₀ R z + c 0 z) = (c q z-c 0 z)-M₀ R z
    ring
  have hM : Integrable (M₀ R) μ := by
    simpa only [M₀,anchorVectorAverage,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      (integrable_finsetSum (D R) (fun j _ => memLp_one_iff_integrable.mp
        (hI (anchorCubeCell (3*R) j)))).const_mul ((D R).card : ℝ)⁻¹
  have hq (q : Site d) : Integrable (fun z => |A q z-M₀ R z|) μ :=
    ((memLp_one_iff_integrable.mp (hI q)).sub hM).abs
  have hsum : Integrable (fun z => ∑ q ∈ V, |A q z-M₀ R z|) μ :=
    integrable_finsetSum _ (fun q _ => hq q)
  have hreal : (∫ z, ∑ q ∈ V, |A q z-M₀ R z| ∂μ) = (V.card : ℝ)*(3*R)*O (3*R) := by
    have hcard : (D R).card = V.card := by
      simp [D,V,zeroWalkCellWindow_card,Fintype.card_pi,Finset.prod_const]
    have hDen : ((D R).card : ℝ)*(↑(3*R) : ℝ) ≠ 0 := by
      rw [hcard,show V.card = (2*(3*R)+1)^d from zeroWalkCellWindow_card _]
      positivity
    have hOsc := zeroObservedAnchorOscillation_eq_integral L M K h p rank F hI (3*R)
    change O (3*R) = (∑ q ∈ D R, ∫ z, |A (anchorCubeCell (3*R) q) z-M₀ R z| ∂μ) /
      (((D R).card : ℝ)*(↑(3*R) : ℝ)) at hOsc
    rw [integral_finsetSum _ (fun q _ => hq q)]
    rw [show V = (D R).image (anchorCubeCell (3*R)) from rfl,Finset.sum_image]
    · have hEq := (eq_div_iff hDen).mp hOsc
      rw [hcard,Nat.cast_mul,Nat.cast_ofNat] at hEq
      rw [← hEq]
      change O (3*R)*((V.card : ℝ)*(3*(R:ℝ))) = (V.card : ℝ)*(3*(R:ℝ))*O (3*R)
      exact mul_comm _ _
    · intro x _ y _ heq
      funext i
      apply Fin.ext
      have hi := congrFun heq i
      dsimp [anchorCubeCell] at hi
      omega
  have hlin : (∫⁻ z, ∑ q ∈ V, ENNReal.ofReal |c q z-center R z| ∂μ) =
      ENNReal.ofReal ((V.card : ℝ)*(3*R)*O (3*R)) := by
    simp_rw [he,← ENNReal.ofReal_sum_of_nonneg (fun q _ => abs_nonneg (A q _-M₀ R _)),
      ← hreal]
    exact (ofReal_integral_eq_lintegral_ofReal hsum (Eventually.of_forall fun z =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm
  have hbound := zeroWalkPalm_anchorOscillationWindow_le L M K h p rank hr F hf hF (center R) ((hm R).add (hc 0)) V
  change _ ≤ (V.card : ℝ≥0∞)*J + N * (∫⁻ z, ∑ q ∈ V, ENNReal.ofReal |c q z-center R z| ∂μ) at hbound
  refine hbound.trans_eq ?_
  have hjtop : J ≠ ⊤ := hJ.ne
  rw [hlin,← ENNReal.ofReal_toReal hjtop,← ENNReal.ofReal_toReal hN.ne,
    ← ENNReal.ofReal_natCast V.card]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by
      have := anchorCocycleOscillation_nonneg (fun q => (hI q).toLp _) (3*R)
      positivity)]
  congr 1
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

end LorentzMirror.Homogenization

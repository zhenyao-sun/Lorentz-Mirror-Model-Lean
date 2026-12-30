import LorentzMirror.Homogenization.PositiveNeighborAnchorExpense
import LorentzMirror.Homogenization.AnchoredCocycleOscillation

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero b] [NeZero B]

private theorem cellPath_triangle_bound (D : Site d → Site d → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hD₀ : ∀ x, D x x = 0) (hDsym : ∀ x y, D x y = D y x)
    (hDtri : ∀ x y z, D x z ≤ D x y + D y z)
    (hDstep : ∀ x i, D x (x + anchorCellUnit i) ≤ C) (q : Site d) :
    D 0 q ≤ (∑ i, |(q i : ℝ)|) * C := by
  have hnat (i : Fin d) (m : ℕ) (x : Site d) :
      D x (x + m • anchorCellUnit i) ≤ (m : ℝ) * C := by
    induction m with
    | zero => simp [hD₀]
    | succ m ih =>
      rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul]
      exact (hDtri _ (x + m • anchorCellUnit i) _).trans (add_le_add ih (hDstep _ i))
  have hint (i : Fin d) (m : ℤ) (x : Site d) :
      D x (x + m • anchorCellUnit i) ≤ |(m : ℝ)| * C := by
    cases m with
    | ofNat m => simpa using hnat i m x
    | negSucc m =>
      rw [negSucc_zsmul,hDsym]
      have hs : x + -((m+1) • anchorCellUnit i) + (m+1) • anchorCellUnit i = x := by abel
      rw [Int.cast_negSucc,abs_neg,abs_of_nonneg (by positivity)]
      simpa only [hs] using hnat i (m+1) (x + -((m+1) • anchorCellUnit i))
  have hsum : q = ∑ i, q i • anchorCellUnit i := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [anchorCellUnit]
    · intro i _ hij
      simp [anchorCellUnit,Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  have hwalk (J : Finset (Fin d)) (x : Site d) :
      D x (x + ∑ i ∈ J, q i • anchorCellUnit i) ≤ (∑ i ∈ J, |(q i : ℝ)|) * C := by
    induction J using Finset.induction_on generalizing x with
    | empty => simp [hD₀]
    | insert i J hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,← add_assoc,add_mul]
      exact (hDtri _ (x + q i • anchorCellUnit i) _).trans (add_le_add (hint i (q i) x) (ih _))
  simpa only [zero_add,← hsum] using hwalk Finset.univ (0 : Site d)

/-- The actual coarse cube average of the named grounded Fourier
values, with the equal weight carried by each complete cell. -/
noncomputable def physicalAnchorCubeMean (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (R : ℕ) (z : RootedSignedSample b d) : ℂ :=
  anchorVectorAverage (zeroWalkCellWindow d R)
    (fun q => spatialAnchorValue (B := B) L M K h rank f ref q z)

/-- Uniform bounds on actual neighboring increments pay for the root
difference to every physical coarse cell by its coordinate distance. -/
theorem integral_physicalAnchor_sub_root_le_coordinate (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (C : ℝ) (hC : 0 ≤ C)
    (hstep : ∀ q i, (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref q z -
      spatialAnchorValue (B := B) L M K h rank f ref (q + Port.displacement (i,true)) z‖ ∂μ) ≤ C)
    (q : Site d) :
    (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref 0 z -
      spatialAnchorValue (B := B) L M K h rank f ref q z‖ ∂μ) ≤
      (∑ i, |(q i : ℝ)|)*C := by
  let U := spatialAnchorValue (b := b) (B := B) L M K h rank f ref
  let D (x y : Site d) := ∫ z, ‖U x z - U y z‖ ∂μ
  have hU (q : Site d) : Measurable (U q) := measurable_spatialAnchorValue (B := B) L M K h rank f ref q
  have hB (q : Site d) (z : RootedSignedSample b d) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le L M K h rank f ref q hf z
  have hI (x y : Site d) : Integrable (fun z => ‖U x z - U y z‖) μ :=
    Integrable.of_bound (((hU x).sub (hU y)).norm.aestronglyMeasurable) 2
      (Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hB x z,hB y z])))
  have hD₀ (x : Site d) : D x x = 0 := by simp [D]
  have hDsym (x y : Site d) : D x y = D y x := by simp only [D,norm_sub_rev]
  have hDtri (x y z : Site d) : D x z ≤ D x y + D y z := by
    simp only [D]
    rw [← integral_add (hI x y) (hI y z)]
    apply integral_mono (hI x z) ((hI x y).add (hI y z))
    intro a
    change ‖U x a - U z a‖ ≤ ‖U x a - U y a‖ + ‖U y a - U z a‖
    rw [show U x a - U z a = (U x a - U y a) + (U y a - U z a) by abel]
    exact norm_add_le _ _
  have hu : ∀ q i, D q (q + anchorCellUnit i) ≤ C := by
    intro q i
    have h : anchorCellUnit i = Port.displacement (i,true) := by
      ext j
      by_cases hj : j = i <;> simp [anchorCellUnit,Port.displacement,Pi.single_apply,hj]
    rw [h]
    exact hstep q i
  exact cellPath_triangle_bound D C hC hD₀ hDsym hDtri hu q

/-- Uniform neighboring-cell mean bounds imply the physical root to
cube cost by coordinate paths. No independence of the physical
anchor values is needed. -/
theorem integral_physicalAnchorCubeMean_sub_root_le (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (ref : Port d)
    (μ : Measure (RootedSignedSample b d)) [IsProbabilityMeasure μ]
    (C : ℝ) (hC : 0 ≤ C) (R : ℕ)
    (hstep : ∀ q i, (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref q z -
      spatialAnchorValue (B := B) L M K h rank f ref (q + Port.displacement (i,true)) z‖ ∂μ) ≤ C) :
    (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref 0 z -
      physicalAnchorCubeMean (B := B) L M K h rank f ref R z‖ ∂μ) ≤ d * R * C := by
  let U := spatialAnchorValue (b := b) (B := B) L M K h rank f ref
  let D (x y : Site d) := ∫ z, ‖U x z - U y z‖ ∂μ
  let W := zeroWalkCellWindow d R
  have hU (q : Site d) : Measurable (U q) := measurable_spatialAnchorValue (B := B) L M K h rank f ref q
  have hB (q : Site d) (z : RootedSignedSample b d) : ‖U q z‖ ≤ 1 :=
    norm_spatialAnchorValue_le L M K h rank f ref q hf z
  have hI (x y : Site d) : Integrable (fun z => ‖U x z - U y z‖) μ :=
    Integrable.of_bound (((hU x).sub (hU y)).norm.aestronglyMeasurable) 2
      (Eventually.of_forall (fun z => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hB x z,hB y z])))
  have hnear (q : Site d) (hq : q ∈ W) : D 0 q ≤ d*R*C := by
    have hd := integral_physicalAnchor_sub_root_le_coordinate (B := B) L M K h rank f hf ref μ C hC hstep q
    have hq' := (mem_zeroWalkCellWindow R q).mp hq
    have hb (i : Fin d) : |(q i : ℝ)| ≤ R := by
      rw [abs_le]
      exact ⟨by exact_mod_cast (hq' i).1,by exact_mod_cast (hq' i).2⟩
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ hC)
    calc
      _ ≤ ∑ _ : Fin d, (R : ℝ) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp [nsmul_eq_mul]
  have hW : W.Nonempty := ⟨0,(mem_zeroWalkCellWindow R 0).mpr (by intro i; simp)⟩
  have hposW : 0 < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  let A (z : RootedSignedSample b d) := physicalAnchorCubeMean (B := B) L M K h rank f ref R z
  let V z := (W.card : ℝ)⁻¹ * ∑ q ∈ W, ‖U 0 z - U q z‖
  have hv : Integrable V μ := (integrable_finset_sum W fun q _ => hI 0 q).const_mul _
  have hpoint (z : RootedSignedSample b d) : ‖U 0 z - A z‖ ≤ V z := by
    have he : U 0 z - A z = (W.card : ℝ)⁻¹ • ∑ q ∈ W, (U 0 z - U q z) := by
      dsimp only [A,physicalAnchorCubeMean,anchorVectorAverage,U,W]
      rw [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub]
      rw [smul_smul]
      have hn : (↑(zeroWalkCellWindow d R).card : ℝ) ≠ 0 := hposW.ne'
      rw [inv_mul_cancel₀ hn,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hposW)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hAm : Measurable A := by
    exact (Finset.measurable_sum W (fun q _ => hU q)).const_smul _
  have herr : Integrable (fun z => ‖U 0 z - A z‖) μ :=
    hv.mono' ((hU 0).sub hAm).norm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpoint z)
  change (∫ z, ‖U 0 z - A z‖ ∂μ) ≤ _
  refine (integral_mono herr hv hpoint).trans ?_
  dsimp only [V]
  rw [integral_const_mul,integral_finset_sum _ (fun q _ => hI 0 q)]
  calc
    _ ≤ (W.card : ℝ)⁻¹ * ∑ _q ∈ W, (d : ℝ) * R * C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnear) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hposW.ne',one_mul]

/-- The source ancestor witness pays the physical root-to-cube mean
cost at radius δ, including the rounding of its cell radius. -/
theorem exists_physicalAnchorCubeMean_sub_root_le {n : ℕ} (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (hw : ∀ (a : Site (n+3)) (m : ℕ), FullBoxWitnessBound a B b m p L K M h r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (rate : I) (ε : ℝ), 0 < ε → (rate : ℝ) = ε^2 →
      ∀ (k : Space (n+3)) (rank : State (n+3) → ℕ), Function.Injective rank →
      ∀ (ref : Port (n+3)) (R : ℕ) (δ : ℝ), 0 ≤ δ → (R : ℝ) ≤ δ/(ε*B)+1 →
      let f := midpointFourierPayoff k ε
      (∫ z, ‖spatialAnchorValue (B := B) L M K h rank f ref 0 z -
        physicalAnchorCubeMean (B := B) L M K h rank f ref R z‖
        ∂rootedSignedLaw b (n+3) p rate) ≤ C * (δ+ε) := by
  obtain ⟨C,hC,hNeighbor⟩ := exists_positiveNeighborAnchor_mean_le
    (B := B) hb L K M h p hcap hsize hpos r hr hw
  refine ⟨(n+3 : ℝ)*C.toReal,by positivity,?_⟩
  intro rate ε hε hrate k rank hrank ref R δ hδ hR f
  let d := n+3
  let μ := rootedSignedLaw b d p rate
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw markedCutSampleLaw; infer_instance
  let U := spatialAnchorValue (B := B) (b := b) L M K h rank f ref
  have hf (t : State d) : ‖f t‖ ≤ 1 := (norm_midpointFourierPayoff k ε t).le
  have hNear (q : Site d) (i : Fin d) :
      (∫ z, ‖U q z - U (q+Port.displacement (i,true)) z‖ ∂μ) ≤ ε * C.toReal := by
    let V z := ‖U q z - U (q+Port.displacement (i,true)) z‖
    have hm (q : Site d) : Measurable (U q) := measurable_spatialAnchorValue L M K h rank f ref q
    have hi : Integrable V μ :=
      Integrable.of_bound (((hm q).sub (hm (q+Port.displacement (i,true)))).norm.aestronglyMeasurable) 2
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by
            linarith [norm_spatialAnchorValue_le (B := B) L M K h rank f ref q hf z,
              norm_spatialAnchorValue_le (B := B) L M K h rank f ref (q+Port.displacement (i,true)) hf z]))
    have hv := hNeighbor rate ε hε hrate k rank hrank ref q i
    change (∫⁻ z, ENNReal.ofReal (V z) ∂μ) ≤ _ at hv
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => norm_nonneg _)] at hv
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.ne) hv
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hε.le,V] using ht
  have hCube := integral_physicalAnchorCubeMean_sub_root_le (B := B)
    L M K h rank f hf ref μ (ε * C.toReal) (by positivity) R hNear
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast (NeZero.pos B)
  have hR' : ε * (R : ℝ) ≤ δ + ε := by
    have hmesh : 0 < ε * (B : ℝ) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hR hε.le
    have hmul : ε * (δ/(ε*(B:ℝ))+1) = δ/B + ε := by
      field_simp
    rw [hmul] at hstep
    exact hstep.trans (add_le_add_left (div_le_self hδ hB) ε)
  refine hCube.trans ?_
  have hd := mul_le_mul_of_nonneg_left hR' (show 0 ≤ (n+3 : ℝ)*C.toReal by positivity)
  linarith only [show (d : ℝ) * R * (ε * C.toReal) =
    ((n+3 : ℝ)*C.toReal) * (ε * R) by simp only [d,Nat.cast_add,Nat.cast_ofNat]; ring,hd]

end LorentzMirror.Homogenization

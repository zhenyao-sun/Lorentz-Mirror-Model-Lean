import LorentzMirror.Homogenization.SpatialOutgoingExhaustion
import LorentzMirror.Homogenization.RootedCurrentL2Limit
import LorentzMirror.Homogenization.RootedCurrentConvergence

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Joint convergence of the true clipped current and its squared
error against a finite signed observation. The positive and zero
tests share the frozen geometry and the identical observed slots. -/
theorem rootedClippedCurrent_cylinderSqError_tendsto {P : Type*} [Fintype P]
    (L M K h : ℝ) (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i : Fin d) (N : ℕ) (c : ℕ → ℝ) (M₀ : ℝ) (hM : 0 ≤ M₀)
    (probe : P → State d) (F : RootedZeroCutSample b d → (P → Bool) → ℝ)
    (hF : Measurable (Function.uncurry F)) (C : ℝ) (hC : ∀ y s, |F y s| ≤ C)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (clipIncidenceCurrent M₀ (rootedInfinitePolynomialAt (B := B)
      L M K h rank a i N c z) - F (forgetRootedCuts z)
        (fun j => rootedInfiniteOutgoing (B := B) L M K h rank (probe j) z))^2
      ∂rootedSignedLaw b d p (rates n)) atTop
    (𝓝 (∫ z, (clipIncidenceCurrent M₀ (rootedZeroPolynomialAt (B := B)
      L M K h rank a i N c z) - F z.1
        (fun j => rootedZeroOutgoing (B := B) L M K h rank (probe j) z))^2
      ∂rootedZeroSignedLaw b d p)) := by
  let test (y : RootedZeroCutSample b d) (u : (Unit → ℝ) × (P → Bool)) :=
    (clipIncidenceCurrent M₀ (u.1 ()) - F y u.2)^2
  have hm : Measurable (Function.uncurry test) :=
    (((lipschitz_clipIncidenceCurrent M₀).continuous.measurable.comp
      ((measurable_pi_apply ()).comp (measurable_fst.comp measurable_snd))).sub
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const 2
  have hB y u : ‖test y u‖ ≤ (M₀+C)^2 := by
    change ‖(clipIncidenceCurrent M₀ (u.1 ()) - F y u.2)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (abs_clipIncidenceCurrent_le hM _) (hC y u.2))) 2
  exact rootedInfiniteSignedWindows_integral_tendsto_zero (B := B) L M K h rank hr hb p hmiss
    (fun _ : Unit => a) (fun _ => i) (fun _ => N) (fun _ => c) probe rates hpos hlim
    test hm ((M₀+C)^2) hB

/-- Read a clipped current polynomial using only finitely many
physical departure flags. The original uncut geometry is kept whole. -/
noncomputable def zeroClippedCurrentCylinder (L M K h : ℝ) (a : State d) (i : Fin d)
    (N : ℕ) (c : ℕ → ℝ) (M₀ : ℝ) (S : Finset (State d))
    (y : RootedZeroCutSample b d) (s : S → Bool) : ℝ :=
  clipIncidenceCurrent M₀ (rootedZeroReadWindow (B := B) L M K h
    Prod.snd false a i N c
    (y,fun q => if hq : q ∈ S then s ⟨q,hq⟩ else false))

theorem measurable_zeroClippedCurrentCylinder (L M K h : ℝ) (a : State d) (i : Fin d)
    (N : ℕ) (c : ℕ → ℝ) (M₀ : ℝ) (S : Finset (State d)) :
    Measurable (Function.uncurry (zeroClippedCurrentCylinder (B := B) (b := b) L M K h a i N c M₀ S)) := by
  have hsign (q : State d) : Measurable (fun z : RootedZeroSignedSample b d => z.2 q) :=
    (measurable_pi_apply q).comp measurable_snd
  have hread (q : State d) : Measurable (fun z : RootedZeroCutSample b d × (S → Bool) =>
      if hq : q ∈ S then z.2 ⟨q,hq⟩ else false) := by
    by_cases hx : q ∈ S
    · simp only [dite_eq_left hx]
      exact (measurable_pi_apply (⟨q,hx⟩ : S)).comp measurable_snd
    · simp [hx]
  exact (lipschitz_clipIncidenceCurrent M₀).continuous.measurable.comp
    ((measurable_rootedZeroReadWindow (B := B) L M K h _ hsign false a i N c).comp
      (measurable_fst.prodMk (measurable_pi_iff.mpr hread)))

/-- Once the finite physical polynomial stencil lies inside the
probe set, the cylinder is exactly the original zero-cut current
window, for the true outgoing flags. -/
theorem zeroClippedCurrentCylinder_eventually_eq (L M K h : ℝ) (rank : State d → ℕ)
    (a : State d) (i : Fin d) (N : ℕ) (c : ℕ → ℝ) (M₀ : ℝ)
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (z : RootedZeroSignedSample b d) :
    ∀ᶠ n in atTop,
      zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ (S n) z.1
        (fun q => rootedZeroOutgoing (B := B) L M K h rank q.val z) =
      clipIncidenceCurrent M₀ (rootedZeroPolynomialAt (B := B) L M K h rank a i N c z) := by
  let ω : Environment d := fun x => (z.1.2 x).2
  let C := zeroSampleCore (B := B) L M K h z.1
  let P := zeroStencilPorts ω C (N+1) a.1
  have hP : ∀ᶠ n in atTop, ∀ q ∈ P, q ∈ S n := (eventually_all_finset P).mpr
    (fun q _ => hS q)
  filter_upwards [hP] with n hn
  unfold zeroClippedCurrentCylinder rootedZeroReadWindow rootedZeroPolynomialAt zeroNamedWindow
  simp only [Bool.false_eq_true,if_false]
  apply congrArg (clipIncidenceCurrent M₀)
  apply zeroPolynomialCurrent_congr_sign
  intro q hq
  have hact : q.2 ∈ zeroCurrentPorts ω C q.1 := by
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact hj
  have hi : q ∈ S n := hn q hq
  simp [hi,rootedZeroOutgoing,ω,C,hact]

/-- A single finite physical cylinder approximates the clipped
original current in mean square in the zero law and in every
sufficiently small positive-rate law along the same sequence. -/
theorem exists_clippedCurrent_cylinderSqError_lt
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i : Fin d) (N : ℕ) (c : ℕ → ℝ) (M₀ : ℝ) (hM : 0 ≤ M₀)
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ,
      (∫ z, (clipIncidenceCurrent M₀ (rootedZeroPolynomialAt (B := B) L M K h rank a i N c z) -
        zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ (S m) z.1
          (fun j => rootedZeroOutgoing (B := B) L M K h rank j.val z))^2
        ∂rootedZeroSignedLaw b d p) < δ ∧
      ∀ᶠ n in atTop,
        (∫ z, (clipIncidenceCurrent M₀ (rootedInfinitePolynomialAt (B := B) L M K h rank a i N c z) -
          zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ (S m) (forgetRootedCuts z)
            (fun j => rootedInfiniteOutgoing (B := B) L M K h rank j.val z))^2
          ∂rootedSignedLaw b d p (rates n)) < δ := by
  let ν := rootedZeroSignedLaw b d p
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let C m := zeroClippedCurrentCylinder (B := B) (b := b) L M K h a i N c M₀ (S m)
  let F m (z : RootedZeroSignedSample b d) :=
    (clipIncidenceCurrent M₀ (rootedZeroPolynomialAt (B := B) L M K h rank a i N c z) -
      C m z.1 (fun j => rootedZeroOutgoing (B := B) L M K h rank j.val z))^2
  have hC m y u : |C m y u| ≤ M₀ := abs_clipIncidenceCurrent_le hM _
  have hF (m : ℕ) : Measurable (F m) :=
    (((lipschitz_clipIncidenceCurrent M₀).continuous.measurable.comp
      (measurable_rootedZeroPolynomialAt (B := B) L M K h rank hr a i N c)).sub
      ((measurable_zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ (S m)).comp
        (measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
          measurable_rootedZeroOutgoing (B := B) L M K h rank hr j.val)))).pow_const 2
  have hF0 : Tendsto (fun m => ∫ z, F m z ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero (μ := ν) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (M₀+M₀)^2)
    · exact fun m => (hF m).aestronglyMeasurable
    · exact integrable_const _
    · exact fun m => Eventually.of_forall fun z => by
        rw [show ‖F m z‖ = F m z from Real.norm_of_nonneg (sq_nonneg _)]
        unfold F
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (abs_clipIncidenceCurrent_le hM _) (hC m _ _))) 2
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [zeroClippedCurrentCylinder_eventually_eq (B := B)
        L M K h rank a i N c M₀ S hS z] with m hm
      simp [F,C,hm]
  obtain ⟨m,hm⟩ := (hF0.eventually (gt_mem_nhds hδ)).exists
  refine ⟨m,hm,?_⟩
  have hposLim := rootedClippedCurrent_cylinderSqError_tendsto (B := B) L M K h p rank hr hb hmiss a i
    N c M₀ hM (fun j : S m => j.val) (C m)
    (measurable_zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ (S m)) M₀ (hC m) rates hpos hlim
  exact hposLim.eventually (gt_mem_nhds hm)

private theorem boundedError_eLpNorm_lt_of_integral_sq_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, |F z| ≤ C) {δ : ℝ} (hδ : 0 < δ)
    (h : (∫ z, (F z)^2 ∂μ) < δ^2) : eLpNorm F 2 μ < ENNReal.ofReal δ := by
  have hi : Integrable (fun z => (F z)^2) μ := Integrable.of_bound
    (hF.pow_const 2).aestronglyMeasurable (C^2) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC z) 2)
  rw [rootedError_norm_eq_root_meanSquare μ F hF hi]
  have he := ENNReal.rpow_lt_rpow (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < δ^2) |>.mpr h)
    (by norm_num : (0:ℝ) < 1/2)
  rwa [ENNReal.ofReal_pow hδ.le,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1/2) = 1 by norm_num,ENNReal.rpow_one] at he

private theorem cylinderL2_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F P J : Ω → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hFP : eLpNorm (P-F) 2 μ ≤ ENNReal.ofReal ρ)
    (hPJ : eLpNorm (P-J) 2 μ ≤ ENNReal.ofReal ρ) :
    eLpNorm (F-J) 2 μ ≤ ENNReal.ofReal (2*ρ) := by
  rw [show F-J = -(P-F)+(P-J) by abel]
  refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [eLpNorm_neg,two_mul,ENNReal.ofReal_add hρ hρ]
  exact add_le_add hFP hPJ

set_option maxHeartbeats 1000000 in
/-- The same finite original observation approximates both
resolvent currents in L² along the given rate sequence. The uniform
positive-rate polynomial error and the zero-rate polynomial limit
are the actual source resolvent constructions. -/
theorem exists_rootedCurrent_cylinderL2_near
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i : Fin d)
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (M₀ : ℕ → ℝ) (hM : ∀ j, 0 ≤ M₀ j)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (J : (n : ℕ) → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h₀ : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (M₀ j) ∘ rootedZeroPolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) - (J₀ : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j, eLpNorm ((J n : _ → ℝ) - clipIncidenceCurrent (M₀ j) ∘ rootedInfinitePolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) 2 (rootedSignedLaw b d p (rates n)) ≤ δ j)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ j m : ℕ,
      eLpNorm (fun z => zeroClippedCurrentCylinder (B := B) L M K h a i (N j) (c j) (M₀ j) (S m) z.1
        (fun v => rootedZeroOutgoing (B := B) L M K h rank v.val z) - J₀ z)
        2 (rootedZeroSignedLaw b d p) ≤ ENNReal.ofReal (2*ρ) ∧
      ∀ᶠ n in atTop,
        eLpNorm (fun z => zeroClippedCurrentCylinder (B := B) L M K h a i (N j) (c j) (M₀ j) (S m)
          (forgetRootedCuts z) (fun v => rootedInfiniteOutgoing (B := B) L M K h rank v.val z) - J n z)
          2 (rootedSignedLaw b d p (rates n)) ≤ ENNReal.ofReal (2*ρ) := by
  let ν := rootedZeroSignedLaw b d p
  let μ n := rootedSignedLaw b d p (rates n)
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν rootedZeroSignedLaw; infer_instance
  let _ (n : ℕ) : IsProbabilityMeasure (μ n) := by unfold μ rootedSignedLaw; infer_instance
  have hp : 0 < ENNReal.ofReal ρ := ENNReal.ofReal_pos.mpr hρ
  obtain ⟨j,hj₀,hjR⟩ := ((h₀.eventually (gt_mem_nhds hp)).and (hδ.eventually (gt_mem_nhds hp))).exists
  obtain ⟨m,hm₀,hmR⟩ := exists_clippedCurrent_cylinderSqError_lt (B := B)
    L M K h p rank hr hb hmiss a i (N j) (c j) (M₀ j) (hM j) S hS rates hpos hlim
    (ρ^2) (by positivity)
  let C := zeroClippedCurrentCylinder (B := B) (b := b) L M K h a i (N j) (c j) (M₀ j) (S m)
  let G₀ (z : RootedZeroSignedSample b d) := C z.1 (fun v => rootedZeroOutgoing (B := B) L M K h rank v.val z)
  let G (z : RootedSignedSample b d) := C (forgetRootedCuts z)
    (fun v => rootedInfiniteOutgoing (B := B) L M K h rank v.val z)
  let P₀ := clipIncidenceCurrent (M₀ j) ∘ rootedZeroPolynomialAt (B := B) (b := b) L M K h rank a i (N j) (c j)
  let P := clipIncidenceCurrent (M₀ j) ∘ rootedInfinitePolynomialAt (B := B) (b := b) L M K h rank a i (N j) (c j)
  have hclip := (lipschitz_clipIncidenceCurrent (M₀ j)).continuous.measurable
  have hP₀ : Measurable P₀ := hclip.comp (measurable_rootedZeroPolynomialAt (B := B) L M K h rank hr a i (N j) (c j))
  have hP : Measurable P := hclip.comp (measurable_rootedInfinitePolynomialAt (B := B) L M K h rank a i (N j) (c j))
  have hC : Measurable (Function.uncurry C) := by
    unfold C
    exact measurable_zeroClippedCurrentCylinder (B := B) (b := b) L M K h a i (N j) (c j) (M₀ j) (S m)
  let read₀ (z : RootedZeroSignedSample b d) (v : S m) :=
    rootedZeroOutgoing (B := B) L M K h rank v.val z
  have hr₀ : Measurable read₀ := measurable_pi_iff.mpr fun v : S m =>
    measurable_rootedZeroOutgoing (B := B) (b := b) L M K h rank hr v.val
  have hG₀ : Measurable G₀ := by
    change Measurable (Function.uncurry C ∘ fun z : RootedZeroSignedSample b d => (z.1,read₀ z))
    exact hC.comp (measurable_fst.prodMk hr₀)
  let read (z : RootedSignedSample b d) (v : S m) :=
    rootedInfiniteOutgoing (B := B) L M K h rank v.val z
  have hr' : Measurable read := measurable_pi_iff.mpr fun v : S m =>
    measurable_rootedInfiniteOutgoing (B := B) (b := b) L M K h rank v.val
  have hG : Measurable G := by
    change Measurable (Function.uncurry C ∘ fun z : RootedSignedSample b d => (forgetRootedCuts z,read z))
    exact hC.comp (measurable_forgetRootedCuts.prodMk hr')
  have hbnd₀ z : |(P₀-G₀) z| ≤ M₀ j + M₀ j :=
    (abs_sub _ _).trans (add_le_add (abs_clipIncidenceCurrent_le (hM j) _) (abs_clipIncidenceCurrent_le (hM j) _))
  have hbnd z : |(P-G) z| ≤ M₀ j + M₀ j :=
    (abs_sub _ _).trans (add_le_add (abs_clipIncidenceCurrent_le (hM j) _) (abs_clipIncidenceCurrent_le (hM j) _))
  refine ⟨j,m,?_,?_⟩
  · change eLpNorm (G₀-(J₀ : _ → ℝ)) 2 ν ≤ _
    have h₁ := boundedError_eLpNorm_lt_of_integral_sq_lt ν (P₀-G₀) (hP₀.sub hG₀) _ hbnd₀ hρ hm₀
    exact cylinderL2_triangle ν G₀ P₀ J₀ ρ hρ.le h₁.le hj₀.le
  · filter_upwards [hmR] with n hn
    change eLpNorm (G-(J n : _ → ℝ)) 2 (μ n) ≤ _
    have h₁ := boundedError_eLpNorm_lt_of_integral_sq_lt (μ n) (P-G) (hP.sub hG) _ hbnd hρ hn
    have h₂ : eLpNorm (P-(J n : _ → ℝ)) 2 (μ n) ≤ ENNReal.ofReal ρ := by
      rw [eLpNorm_sub_comm]
      exact (hR n j).trans hjR.le
    exact cylinderL2_triangle (μ n) G P (J n) ρ hρ.le h₁.le h₂

end LorentzMirror.Homogenization

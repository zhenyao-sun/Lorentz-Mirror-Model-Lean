import LorentzMirror.Homogenization.PhysicalFluxCompactMoments
import LorentzMirror.Homogenization.SignedErgodicity.BlockBoundary

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention LorentzMirror.Moments.CutVolume

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- All named core and terminal vertices whose anchoring site lies in
the fixed lattice window. Terminal tests are still evaluated at the
true half-bond position. -/
noncomputable def fluxVertexWindow (W : Finset (Site d)) : Finset (NamedCurrentVertex d) :=
  W.disjSum (W ×ˢ (Finset.univ : Finset (Port d)))

/-- The complete physical dart fibres over the deterministic window. -/
noncomputable def fluxDartWindow (W : Finset (Site d)) : Finset (PhysicalDart d) :=
  (W ×ˢ (Finset.univ : Finset (Port d))).disjSum (W ×ˢ (Finset.univ : Finset (Port d)))

theorem mem_fluxDartWindow_of_vertex (W : Finset (Site d)) (a : PhysicalDart d)
    (ha : namedCurrentVertex a ∈ fluxVertexWindow W) : a ∈ fluxDartWindow W := by
  cases a <;> simpa [namedCurrentVertex,fluxVertexWindow,fluxDartWindow] using ha

theorem card_fluxDartWindow (W : Finset (Site d)) :
    (fluxDartWindow W).card = 2 * Fintype.card (Port d) * W.card := by
  simp [fluxDartWindow,Finset.card_product]
  ring

/-- Choose a single box containing all positions where a rescaled
compact test can be nonzero, including genuine terminal midpoints. -/
theorem exists_fluxCompactWindow {ε R : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hR : 0 ≤ R) :
    ∃ W : Finset (Site d),
      (∀ v : NamedCurrentVertex d, ‖ε • RootedFluxPairing.vertexPosition v‖ ≤ R →
        v ∈ fluxVertexWindow W) ∧
      ((fluxDartWindow W).card : ℝ) * ε^d ≤ 2 * Fintype.card (Port d) * (2*R+5)^d := by
  let N := ⌈R/ε+1⌉₊
  let W := cellSites (fun _ : Fin d => -(N : ℤ)) (2*N+1)
  have hceil₁ : R/ε+1 ≤ (N : ℝ) := Nat.le_ceil _
  have hceil₂ : (N : ℝ) < R/ε+1+1 := Nat.ceil_lt_add_one (by positivity)
  have hsite (x : Site d) (hx : ‖realSite x‖ ≤ R/ε+1) : x ∈ W := by
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hcoord : |(x i : ℝ)| ≤ (N : ℝ) :=
      (PiLp.norm_apply_le (realSite x) i).trans (hx.trans hceil₁)
    have hl : -(N : ℤ) ≤ x i := by exact_mod_cast (abs_le.mp hcoord).1
    have hu : x i ≤ (N : ℤ) := by exact_mod_cast (abs_le.mp hcoord).2
    push_cast
    omega
  refine ⟨W,?_,?_⟩
  · intro v hv
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε] at hv
    have hv' := (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hv)
    cases v with
    | inl x =>
      have hx : ‖realSite x‖ ≤ R/ε+1 := le_trans hv' (by linarith)
      simpa [fluxVertexWindow] using hsite x hx
    | inr a =>
      have hpart := norm_add_le (realSite a.1 - bondMidpoint a) (bondMidpoint a)
      rw [sub_add_cancel,norm_sub_rev,norm_bondMidpoint_sub_site] at hpart
      have hx : ‖realSite a.1‖ ≤ R/ε+1 := hpart.trans (by
        change ‖bondMidpoint a‖ ≤ R/ε at hv'
        linarith)
      simpa [fluxVertexWindow] using hsite a.1 hx
  · rw [card_fluxDartWindow,latticeBlock_card]
    push_cast
    rw [mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have hNε := (lt_div_iff₀ hε).mp (show (N:ℝ) < (R+2*ε)/ε by
      rw [add_div,mul_div_cancel_right₀ _ hε.ne']
      linarith)
    nlinarith

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

/-- Cubic displacement is controlled by one plus the actual fourth
coordinate moments with the dimensional Cauchy--Schwarz factor. -/
theorem testedFluxDisplacement_cube_le (e : RootedFluxArrow (B := B) L M K h rank z) :
    ‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^3 ≤
      1 + d * ∑ i, |P.displacement i e|^4 := by
  let a := vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)
  change ‖a‖^3 ≤ _
  have hbd : ‖a‖^3 ≤ 1 + ‖a‖^4 := by
    by_cases h : ‖a‖ ≤ 1
    · exact (pow_le_one₀ (norm_nonneg a) h).trans (le_add_of_nonneg_right (by positivity))
    · have hn : 1 ≤ ‖a‖ := le_of_not_ge h
      have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ ‖a‖^3 by positivity)
      calc
        _ ≤ ‖a‖^4 := by simpa only [mul_one,pow_succ _ 3] using hm
        _ ≤ _ := le_add_of_nonneg_left zero_le_one
  refine hbd.trans (add_le_add_right ?_ 1)
  rw [show ‖a‖^4 = (‖a‖^2)^2 by ring,EuclideanSpace.real_norm_sq_eq]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin d => (1 : ℝ)) (fun i => (a i)^2)
  have habs (x : ℝ) : |x|^4 = x^4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide,pow_mul,pow_mul,sq_abs]
  simpa [a,displacement,habs, ← pow_mul] using hCS

/-- The scaled cubic Taylor cost on the actual compact tested
arrows has a measurable original-law envelope, including arrows
that leave the compact support. -/
theorem testedFluxCubic_sum_le (W : Finset (Site d)) :
    (∑ e ∈ P.network.testedArrows (fluxVertexWindow W),
      ENNReal.ofReal (‖vertexPosition (P.network.head e) - vertexPosition (P.network.tail e)‖^3)) ≤
    2 * (fluxDartWindow W).card + d * ∑ i,
      testedFluxCoordinateBudget (B := B) L M K h rank (fluxDartWindow W) i 4 z := by
  classical
  let S := fluxVertexWindow W
  let D := fluxDartWindow W
  let A := P.network.testedArrows S
  have hB (i : Fin d) (r : ℕ) :=
    P.testedArrows_coordinateMoment_le S D (mem_fluxDartWindow_of_vertex W) i r
  have hcard : (A.card : ℝ≥0∞) ≤ 2 * D.card := by
    by_cases hd : 0 < d
    · have hzero (a : PhysicalDart d) :
          ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a ⟨0,hd⟩ 0 z) ≤ 1 := by
        unfold rootedInfiniteFluxSlotMoment
        split <;> simp
      have hzero' (a : PhysicalDart d) :
          ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a ⟨0,hd⟩ 0 z) ≤ 1 := by
        unfold rootedArrivalFluxSlotMoment
        split <;> simp
      have h0 := hB ⟨0,hd⟩ 0
      simp only [pow_zero,ENNReal.ofReal_one,Finset.sum_const,nsmul_eq_mul,mul_one] at h0
      exact h0.trans ((add_le_add (Finset.sum_le_sum (fun a _ => hzero a))
        (Finset.sum_le_sum (fun a _ => hzero' a))).trans (by simp [two_mul,nsmul_eq_mul]))
    · have hd' : d = 0 := Nat.eq_zero_of_not_pos hd
      have hport : IsEmpty (Port d) := by subst d; infer_instance
      have hA : A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e _
        cases e.val.val with
        | inl a => exact isEmptyElim a.2
        | inr a => exact isEmptyElim a.2
      simp [hA]
  calc
    _ ≤ ∑ e ∈ A, (1 + (d : ℝ≥0∞) * ∑ i, ENNReal.ofReal (|P.displacement i e|^4)) := by
      apply Finset.sum_le_sum
      intro e _
      have hb := ENNReal.ofReal_le_ofReal (P.testedFluxDisplacement_cube_le e)
      rwa [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at hb
    _ = (A.card : ℝ≥0∞) + (d : ℝ≥0∞) *
        ∑ i, ∑ e ∈ A, ENNReal.ofReal (|P.displacement i e|^4) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := by
      refine add_le_add hcard ?_
      gcongr with i _
      exact hB i 4

end RootedFluxPairing

/-- Expected cubic cost per unit lattice volume, on the actual
original-law envelope. Together with `exists_fluxCompactWindow`,
this gives an order-ε bound after the Taylor and volume scaling. -/
theorem testedFluxCubicBudget_lintegral_le (L M K h : ℝ) (rank : State d → ℕ)
    (W : Finset (Site d)) (p : ℝ) (rate : I) (A : ℝ≥0∞)
    (hA : ∀ a i,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
    (∫⁻ z, 2 * (fluxDartWindow W).card + d * ∑ i,
      testedFluxCoordinateBudget (B := B) L M K h rank (fluxDartWindow W) i 4 z
        ∂rootedSignedLaw b d p rate) ≤
      2 * (fluxDartWindow W).card + d * (d * (2 * (fluxDartWindow W).card * A)) := by
  classical
  let μ := rootedSignedLaw b d p rate
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure μ := by unfold μ rootedSignedLaw; infer_instance
  let D := fluxDartWindow W
  let F i := testedFluxCoordinateBudget (B := B) (b := b) L M K h rank D i 4
  have hF (i : Fin d) : Measurable (F i) :=
    (Finset.measurable_sum D fun a _ =>
      (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal).add
      (Finset.measurable_sum D fun a _ =>
        (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal)
  change (∫⁻ z, 2 * D.card + d * ∑ i, F i z ∂μ) ≤ _
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul _ (Finset.measurable_sum _ (fun i _ => hF i)),lintegral_finsetSum _ (fun i _ => hF i)]
  gcongr
  calc
    _ ≤ ∑ _i : Fin d, (2 * D.card * A : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ =>
        testedFluxCoordinateBudget_lintegral_le L M K h rank D i p rate A (fun a _ => hA a i)
    _ = _ := by simp [nsmul_eq_mul,D]

/-- Normalize the compact cubic budget on a fixed window of
bounded scaled lattice volume. -/
theorem scaledFluxCompactCubicBudget (L M K h : ℝ) (rank : State d → ℕ)
    (p : ℝ) (rate : I) {ε : ℝ} (hε : 0 < ε)
    (hd : 2 ≤ d) (W : Finset (Site d)) (V : ℝ≥0∞)
    (hc : ((fluxDartWindow W).card : ℝ≥0∞) * (ENNReal.ofReal ε)^d ≤ V) (A : ℝ≥0∞)
    (hA : ∀ a i,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
      ENNReal.ofReal (ε^(d-2) * ε^3) *
        (∫⁻ z, 2 * (fluxDartWindow W).card + d * ∑ i,
          testedFluxCoordinateBudget (B := B) L M K h rank (fluxDartWindow W) i 4 z
            ∂rootedSignedLaw b d p rate) ≤
        ENNReal.ofReal ε * V *
          (2 + d * (d * (2 * A))) := by
  have he : ε^(d-2) * ε^3 = ε * ε^d := by
    rw [← pow_add,← pow_succ',show d-2+3 = d+1 by omega]
  calc
    _ ≤ ENNReal.ofReal (ε^(d-2) * ε^3) *
        (2 * (fluxDartWindow W).card + d * (d * (2 * (fluxDartWindow W).card * A))) := by
      gcongr
      exact testedFluxCubicBudget_lintegral_le L M K h rank W p rate A hA
    _ = ENNReal.ofReal ε * ((fluxDartWindow W).card * (ENNReal.ofReal ε)^d) *
          (2 + d * (d * (2 * A))) := by
      rw [he,ENNReal.ofReal_mul hε.le,ENNReal.ofReal_pow hε.le]
      simp only [mul_add]
      ac_rfl
    _ ≤ _ := by gcongr

/-- The original-law compact cubic budget vanishes at order ε after
the physical normalization and the third-order Taylor factor. -/
theorem exists_scaledFluxCompactCubicBudget (L M K h : ℝ) (rank : State d → ℕ)
    (p : ℝ) (rate : I) {ε R : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hR : 0 ≤ R)
    (hd : 2 ≤ d) (A : ℝ≥0∞)
    (hA : ∀ a i,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
    ∃ W : Finset (Site d),
      (∀ v : NamedCurrentVertex d, ‖ε • RootedFluxPairing.vertexPosition v‖ ≤ R →
        v ∈ fluxVertexWindow W) ∧
      ENNReal.ofReal (ε^(d-2) * ε^3) *
        (∫⁻ z, 2 * (fluxDartWindow W).card + d * ∑ i,
          testedFluxCoordinateBudget (B := B) L M K h rank (fluxDartWindow W) i 4 z
            ∂rootedSignedLaw b d p rate) ≤
        ENNReal.ofReal ε * ENNReal.ofReal (2 * Fintype.card (Port d) * (2*R+5)^d) *
          (2 + d * (d * (2 * A))) := by
  obtain ⟨W,hW,hcard⟩ := exists_fluxCompactWindow (d := d) hε hε' hR
  refine ⟨W,hW,?_⟩
  have hc := ENNReal.ofReal_le_ofReal hcard
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_pow hε.le] at hc
  exact scaledFluxCompactCubicBudget L M K h rank p rate hε hd W _ hc A hA

end LorentzMirror.Homogenization

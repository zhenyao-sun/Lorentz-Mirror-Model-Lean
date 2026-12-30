import LorentzMirror.Homogenization.WithinCellAnchorExpense

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

variable {d B b n : ℕ} [NeZero B]

theorem anchorWindowSites_card_le (q : Site d) (R : ℕ) :
    (anchorWindowSites B q R).card ≤ (2*R+1)^d * B^d := by
  have hsize (a : Site d) : (cellSites (gridCellCorner B (q+a)) B).card ≤ B^d := by
    unfold cellSites
    refine Finset.card_image_le.trans_eq ?_
    simp [Fintype.card_pi,Finset.prod_const]
  refine (Finset.card_biUnion_le).trans ((Finset.sum_le_sum (fun a _ => hsize a)).trans_eq ?_)
  simp [Finset.sum_const,nsmul_eq_mul,zeroWalkCellWindow_card]

private theorem lintegral_routeIncrement_restrict_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Set Ω) (G : Ω → ℝ) (hg : AEStronglyMeasurable G μ) :
    (∫⁻ z in A, ENNReal.ofReal |G z| ∂μ) ≤ eLpNorm G 2 μ * (μ A)^(1/2 : ℝ) := by
  have hl := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (μ := μ.restrict A) hg.restrict
  rw [eLpNorm_one_eq_lintegral_enorm hg.restrict,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at hl
  simp only [Real.enorm_eq_ofReal_abs] at hl
  have hE : 1/(1 : ℝ≥0∞).toReal - 1/(2 : ℝ≥0∞).toReal = (1/2 : ℝ) := by norm_num
  rw [hE] at hl
  refine hl.trans ?_
  gcongr
  exact Measure.restrict_le_self

/-- A route confined to a deterministic finite window admits a bound
on any measurable subevent, even when that event selects the route
from the same physical field. -/
theorem lintegral_anchorWindow_restrict_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Set Ω) (q : Site d) (R : ℕ) (w : Ω → State d → ℝ)
    (hw : ∀ s, AEStronglyMeasurable (fun z => w z s) μ)
    (C : ℝ≥0∞) (hC : ∀ s, eLpNorm (fun z => w z s) 2 μ ≤ C) :
    (∫⁻ z in A, ((anchorWindowSites B q R).card : ℝ≥0∞) *
      ∑ x ∈ anchorWindowSites B q R, ∑ p : Port d, ENNReal.ofReal |w z (x,p)| ∂μ) ≤
      (((2*R+1)^d * B^d : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) * C *
        (μ A)^(1/2 : ℝ) := by
  let S := anchorWindowSites B q R
  have hm (x : Site d) (p : Port d) :
      AEMeasurable (fun z => ENNReal.ofReal |w z (x,p)|) (μ.restrict A) := by
    simpa only [Real.enorm_eq_ofReal_abs] using (hw (x,p)).restrict.aemeasurable.enorm
  have hmeas (x : Site d) : AEMeasurable (fun z => ∑ p : Port d, ENNReal.ofReal |w z (x,p)|)
      (μ.restrict A) := by
    convert (Finset.aemeasurable_sum Finset.univ (fun p _ => hm x p)) using 1
    funext z
    simp [Finset.sum_apply]
  have hS : AEMeasurable (fun z => ∑ x ∈ S, ∑ p : Port d, ENNReal.ofReal |w z (x,p)|)
      (μ.restrict A) := by
    convert (Finset.aemeasurable_sum S (fun x _ => hmeas x)) using 1
    funext z
    simp [Finset.sum_apply]
  change (∫⁻ z in A, (S.card : ℝ≥0∞) * ∑ x ∈ S, ∑ p : Port d,
    ENNReal.ofReal |w z (x,p)| ∂μ) ≤ _
  rw [lintegral_const_mul'' _ hS,lintegral_finsetSum' _ (fun x _ => hmeas x)]
  simp_rw [lintegral_finsetSum' _ (fun p _ => hm _ p)]
  have hn : (S.card : ℝ≥0∞) ≤ (((2*R+1)^d * B^d : ℕ) : ℝ≥0∞) := by
    exact_mod_cast anchorWindowSites_card_le (B := B) q R
  calc
    _ ≤ (S.card : ℝ≥0∞) * (∑ _ ∈ S, ∑ _ : Port d, C * (μ A)^(1/2 : ℝ)) := by
      gcongr with x hx p hp
      refine (lintegral_routeIncrement_restrict_le μ A (fun z => w z (x,p)) (hw (x,p))).trans ?_
      gcongr
      exact hC (x,p)
    _ = (S.card : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) * C * (μ A)^(1/2 : ℝ) := by
      simp only [Finset.sum_const,nsmul_eq_mul,pow_two,Finset.card_univ]
      ac_rfl
    _ ≤ _ := by gcongr

/-- Sum the genuine finite-window charges over hierarchy levels. The
size and event at a given level may be defined on the same field as
the gradient. -/
theorem lintegral_ancestorRoute_expense_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : Site d) (radius : ℕ → ℕ) (event : ℕ → Set Ω)
    (hE : ∀ j, MeasurableSet (event j)) (w : Ω → State d → ℝ)
    (hw : ∀ s, AEStronglyMeasurable (fun z => w z s) μ)
    (C : ℝ≥0∞) (hC : ∀ s, eLpNorm (fun z => w z s) 2 μ ≤ C)
    (err : Ω → ℝ)
    (hroute : ∀ᵐ z ∂μ, ∃ j, z ∈ event j ∧
      |err z| ≤ (anchorWindowSites B q (radius j)).card *
        ∑ x ∈ anchorWindowSites B q (radius j), ∑ p : Port d, |w z (x,p)|) :
    (∫⁻ z, ENNReal.ofReal |err z| ∂μ) ≤
      ∑' j, (((2*radius j+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
        (Fintype.card (Port d) : ℝ≥0∞) * C * (μ (event j))^(1/2 : ℝ) := by
  let S j := anchorWindowSites B q (radius j)
  let c j (z : Ω) : ℝ≥0∞ := ((S j).card : ℝ≥0∞) * ∑ x ∈ S j, ∑ p : Port d, ENNReal.ofReal |w z (x,p)|
  let f j := (event j).indicator (c j)
  have hm (j : ℕ) : AEMeasurable (f j) μ := by
    apply AEMeasurable.indicator _ (hE j)
    apply AEMeasurable.const_mul
    have hg (x : Site d) (p : Port d) : AEMeasurable (fun z => ENNReal.ofReal |w z (x,p)|) μ := by
      simpa only [Real.enorm_eq_ofReal_abs] using (hw (x,p)).aemeasurable.enorm
    convert (Finset.aemeasurable_sum (S j) (fun x _ =>
      Finset.aemeasurable_sum Finset.univ (fun p _ => hg x p))) using 1
    funext z
    simp [Finset.sum_apply]
  calc
    _ ≤ ∫⁻ z, ∑' j, f j z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hroute] with z hz
      obtain ⟨j,hj,hz⟩ := hz
      have h := ENNReal.ofReal_le_ofReal hz
      have hh : ENNReal.ofReal ((S j).card * ∑ x ∈ S j, ∑ p : Port d, |w z (x,p)|) = c j z := by
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
        simp only [c,ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      rw [hh] at h
      exact (h.trans_eq (Set.indicator_of_mem hj _).symm).trans (ENNReal.le_tsum (f := fun j => f j z) j)
    _ = ∑' j, ∫⁻ z in event j, c j z ∂μ := by
      rw [lintegral_tsum hm]
      congr with j
      exact lintegral_indicator (hE j) (c j)
    _ ≤ _ := ENNReal.tsum_le_tsum (fun j =>
      lintegral_anchorWindow_restrict_le (B := B) μ (event j) q (radius j) w hw C hC)

theorem summable_geometric_doublePower (D s : ℝ)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hsmall : s < 1) :
    Summable (fun j : ℕ => D^j*s^(2^j : ℕ)) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2 : ℝ) < 1)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hs hsmall).const_mul D
  filter_upwards [(by simpa only [mul_zero] using hlim :
    Tendsto (fun j : ℕ => D*s^j) atTop (𝓝 0)).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)]
    with j hj
  have hl : D*s^(2^j : ℕ) ≤ 1/2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hs hsmall.le Nat.lt_two_pow_self.le) hD).trans hj.le
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    pow_succ D,pow_succ 2,Nat.mul_two,pow_add]
  calc
    _ = (D^j*s^(2^j : ℕ))*(D*s^(2^j : ℕ)) := by ring
    _ ≤ _ := by
      rw [mul_comm (1/2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- A double-exponential ancestor-height tail pays for the physical
window cardinality at every level, including its squared use in the
simple path bound. -/
theorem originalAncestor_scaledEnvelope_lt_top
    (hb : 1 ≤ b) (m : ℕ) (c C r : ℝ≥0∞) (hc : c < ⊤) (hC : C < ⊤) (hr : r ≤ 1/2)
    (tail : ℕ → ℝ≥0∞) (hzero : tail 0 ≤ 1)
    (htail : ∀ j, tail (j+1) ≤ c*r^(2^j : ℕ)) :
    (∑' j, (((2*(m*b^j)+1)^d * B^d : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) *
      C * (tail j)^(1/2 : ℝ)) < ⊤ := by
  let a : ℝ := ((((2*(m:ℝ)+1))^d * (B:ℝ)^d)^2) * Fintype.card (Port d) * C.toReal
  let D : ℝ := (b:ℝ)^(2*d)
  let s : ℝ := Real.sqrt r.toReal
  let budget (j : ℕ) : ℝ := match j with
    | 0 => a
    | k+1 => a*D*Real.sqrt c.toReal * (D^k*s^(2^k : ℕ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr' : r < ⊤ := hr.trans_lt (by norm_num)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : s < 1 := by
    have hz : r.toReal ≤ 1/2 := by
      simpa using ENNReal.toReal_mono (by norm_num : (1/2 : ℝ≥0∞) ≠ ⊤) hr
    exact (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg (by linarith : r.toReal < 1)).trans_eq Real.sqrt_one
  have hbudget : Summable budget := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_doublePower D s (by dsimp [D]; positivity) hs hs').mul_left _
  have hnonneg (j : ℕ) : 0 ≤ budget j := by cases j <;> dsimp [budget,D] <;> positivity
  have hcard (j : ℕ) :
      (((2*(m*b^j)+1)^d * B^d : ℕ) : ℝ)^2 * Fintype.card (Port d) * C.toReal ≤ a*D^j := by
    have hp : 1 ≤ (b:ℝ)^j := one_le_pow₀ (by exact_mod_cast hb)
    have hh : (2*((m:ℝ)*(b:ℝ)^j)+1)^d ≤ ((2*(m:ℝ)+1)*(b:ℝ)^j)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    push_cast
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh (by positivity)) 2)
      (by positivity)) (by positivity)).trans_eq ?_
    dsimp [a,D]
    have he : (((b:ℝ)^j)^d)^2 = ((b:ℝ)^(2*d))^j := by
      simp only [← pow_mul]
      congr 1
      ring
    simp only [mul_pow,he]
    ring
  let term (j : ℕ) : ℝ≥0∞ := (((2*(m*b^j)+1)^d * B^d : ℕ) : ℝ≥0∞)^2 *
    (Fintype.card (Port d) : ℝ≥0∞) * C * (tail j)^(1/2 : ℝ)
  have hfin (j : ℕ) : term j < ⊤ := by
    dsimp [term]
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)) (ENNReal.natCast_lt_top _)) hC) ?_
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    cases j with
    | zero => exact (hzero.trans_lt (by norm_num : (1 : ℝ≥0∞) < ⊤)).ne
    | succ j => exact ((htail j).trans_lt (ENNReal.mul_lt_top hc
        (ENNReal.pow_lt_top hr'))).ne
  have hcmp (j : ℕ) : term j ≤ ENNReal.ofReal (budget j) := by
    rw [← ENNReal.ofReal_toReal (hfin j).ne]
    apply ENNReal.ofReal_le_ofReal
    have hreal : (term j).toReal =
        (((2*(m*b^j)+1)^d * B^d : ℕ) : ℝ)^2 * Fintype.card (Port d) * C.toReal *
          Real.sqrt ((tail j).toReal) := by
      simp only [term,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_pow,← ENNReal.toReal_rpow,
        ENNReal.toReal_natCast,Real.sqrt_eq_rpow]
    rw [hreal]
    refine (mul_le_mul_of_nonneg_right (hcard j) (Real.sqrt_nonneg _)).trans ?_
    cases j with
    | zero =>
      have hμ : (tail 0).toReal ≤ 1 := by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hzero
      have hμ' : Real.sqrt ((tail 0).toReal) ≤ 1 :=
        (Real.sqrt_le_sqrt hμ).trans_eq Real.sqrt_one
      simpa only [budget,pow_zero,mul_one] using mul_le_mul_of_nonneg_left hμ' ha
    | succ j =>
      have hμ := ENNReal.toReal_mono (ENNReal.mul_ne_top hc.ne
        (ENNReal.pow_ne_top hr'.ne)) (htail j)
      have hμ' : Real.sqrt ((tail (j+1)).toReal) ≤ Real.sqrt c.toReal * s^(2^j : ℕ) := by
        refine (Real.sqrt_le_sqrt hμ).trans_eq ?_
        simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,Real.sqrt_mul ENNReal.toReal_nonneg]
        congr 1
        change Real.sqrt (r.toReal^(2^j : ℕ)) = (Real.sqrt r.toReal)^(2^j : ℕ)
        rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul ENNReal.toReal_nonneg]
        rw [mul_comm (↑(2^j : ℕ) : ℝ),Real.rpow_mul ENNReal.toReal_nonneg,Real.rpow_natCast]
      refine (mul_le_mul_of_nonneg_left hμ' (by dsimp [D]; positivity)).trans_eq ?_
      simp only [budget,pow_succ D]
      ring
  exact (ENNReal.tsum_le_tsum hcmp).trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hbudget]
    exact ENNReal.ofReal_lt_top)

theorem originalAncestor_scaledExpenseBudget_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (event : ℕ → Set Ω)
    (hb : 1 ≤ b) (m : ℕ) (c C r : ℝ≥0∞) (hc : c < ⊤) (hC : C < ⊤) (hr : r ≤ 1/2)
    (htail : ∀ j, μ (event (j+1)) ≤ c*r^(2^j : ℕ)) :
    (∑' j, (((2*(m*b^j)+1)^d * B^d : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) *
      C * (μ (event j))^(1/2 : ℝ)) < ⊤ :=
  originalAncestor_scaledEnvelope_lt_top (B := B) (d := d) hb m c C r hc hC hr
    (fun j => μ (event j)) prob_le_one htail

/-- A double-exponential ancestor-height tail pays for the physical
window cardinality at every level, including its squared use in the
simple path bound. -/
theorem originalAncestor_expenseBudget_lt_top {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (event : ℕ → Set Ω)
    (hb : 1 ≤ b) (c C r : ℝ≥0∞) (hc : c < ⊤) (hC : C < ⊤) (hr : r ≤ 1/2)
    (htail : ∀ j, μ (event (j+1)) ≤ c*r^(2^j : ℕ)) :
    (∑' j, (((2*b^j+1)^d * B^d : ℕ) : ℝ≥0∞)^2 * (Fintype.card (Port d) : ℝ≥0∞) *
      C * (μ (event j))^(1/2 : ℝ)) < ⊤ := by
  simpa only [one_mul] using originalAncestor_scaledExpenseBudget_lt_top (B := B) (d := d)
    μ event hb 1 c C r hc hC hr htail

/-- The original uncut first-retained height identifies the shell for
comparing the chosen anchor to any other admissible mark of that
same ancestor. This is the comparison needed when changing the
lexicographic order by a signed permutation. -/
theorem alternateOriginalAnchor_expense_pointwise [NeZero b] (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : RootedZeroSignedSample b (n+3)) (q a a' : Site (n+3)) (j : ℕ)
    (hex : ∀ u, ∀ᶠ k in atTop, u ∈ digitRootBox B (anchorGeometryDigits z.1) k)
    (hstraight : ∀ u, (z.1.2 u).1 = false → (z.1.2 u).2 = Matching.straight (n+3))
    (F : Site (n+3) → ℝ) (w : State (n+3) → ℝ)
    (hw : ∀ s t : State (n+3), observedZeroEndpoint (B := B) L M K h s z = some (.inl t) →
      w s = F t.1-F s.1)
    (ha : zeroCutAnchor (B := B) L M K h (fun u => (z.1.2 u).1) (fun u => (z.1.2 u).2)
      (anchorGeometryDigits z.1) q = some (j,a))
    (ha' : a' ∈ zeroCutAnchorCandidates (B := B) L M K h (fun u => (z.1.2 u).1)
      (fun u => (z.1.2 u).2) (anchorGeometryDigits z.1) j
      (alignedAncestor (anchorGeometryDigits z.1) q j)) :
    (∀ k < j, z.1 ∈ originalAnchorHeightBad (B := B) L M K h q k) ∧
      |F a'-F a| ≤ (anchorWindowSites B q (b^j)).card *
        ∑ x ∈ anchorWindowSites B q (b^j), ∑ p : Port (n+3), |w (x,p)| := by
  have ⟨hg,hmin,hcand,_⟩ := (zeroCutAnchor_some_iff_minimal (B := B) L M K h
    (fun u => (z.1.2 u).1) (fun u => (z.1.2 u).2) (anchorGeometryDigits z.1) q j a).mp ha
  obtain ⟨word,hword⟩ := originalSameAncestorRoute_exists hb L M K h hcap hsize hpos
    z.1 q a a' j hex hstraight hg hcand ha'
  exact ⟨fun k hk => hmin k hk,
    originalRouteWord_potentialDifference_le L M K h z q (b^j) hex hstraight F w (fun s t _ => hw s t) a a' word hword⟩

/-- The genuine neighbouring anchor increment is integrable on the
ordinary signed law. The actual original witness bound supplies
every radius shell without any Palm density factor. -/
theorem zeroObservedAnchorIncrement_unit_integrable [NeZero b] (hb : 3 ≤ b)
    (L K M : ℕ) (h p : ℝ) (hcap : 2*(K : ℝ) < B) (hsize : (K : ℝ)+1 < B) (hpos : 0 < h)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) (i : Fin (n+3))
    (r : ℝ≥0∞) (hrsmall : r ≤ 1/2)
    (witness : ∀ q : Site (n+3), ∀ j, FullBoxWitnessBound q B b j p L K M h r)
    (F : RootedZeroSignedSample b (n+3) → Site (n+3) → ℝ)
    (hf : ∀ x, Measurable (fun z => F z x))
    (w : RootedZeroSignedSample b (n+3) → State (n+3) → ℝ)
    (hw₂ : ∀ s, MemLp (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank))
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hbound : ∀ s, eLpNorm (fun z => w z s) 2 (zeroObservedLaw b (n+3) p rank) ≤ C)
    (hw : ∀ᵐ z ∂zeroObservedLaw b (n+3) p rank, ∀ s t : State (n+3),
      observedZeroEndpoint (B := B) L M K h s z = some (.inl t) → w z s = F z t.1 - F z s.1) :
    Integrable (zeroObservedAnchorIncrement (B := B) L M K h F (anchorCellUnit i))
      (zeroObservedLaw b (n+3) p rank) := by
  let μ := zeroObservedLaw b (n+3) p rank
  let q : Site (n+3) := 0
  let q' := q + Port.displacement (i,true)
  let A (u : Site (n+3)) (j : ℕ) := originalAnchorHeightBad (B := B) (b := b) L M K h u j
  let bad (j : ℕ) : Set (RootedZeroSignedSample b (n+3)) := Prod.fst ⁻¹' (A q j ∪ A q' j)
  let event : ℕ → Set (RootedZeroSignedSample b (n+3)) :=
    fun j => match j with | 0 => Set.univ | k+1 => bad k
  let a (u : Site (n+3)) (z : RootedZeroSignedSample b (n+3)) := zeroObservedAnchorSite (B := B) L M K h u z
  let err (z : RootedZeroSignedSample b (n+3)) := F z (a q' z) - F z (a q z)
  let : IsProbabilityMeasure (gridDigitLaw b (n+3)) := by unfold gridDigitLaw; infer_instance
  let : IsProbabilityMeasure (markedEnvironmentLaw (n+3) p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (commonSignLaw (n+3)) := by unfold commonSignLaw; infer_instance
  let : IsProbabilityMeasure μ := by
    dsimp [μ,zeroObservedLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_observeZeroSigns rank hr).aemeasurable).mpr (by unfold rootedZeroSignedLaw; infer_instance)
  have hgeom := zeroObservedLaw_geometry_preserves (b := b) p rank hr
  have hA u j : MeasurableSet (A u j) := measurableSet_originalAnchorHeightBad L M K h u j
  have hE j : MeasurableSet (event j) := by
    cases j with
    | zero => exact MeasurableSet.univ
    | succ j => exact ((hA _ _).union (hA _ _)).preimage measurable_fst
  have htail (j : ℕ) : μ (bad j) ≤ 8*r^(2^j : ℕ) := by
    rw [hgeom.measure_preimage ((hA _ _).union (hA _ _)).nullMeasurableSet]
    refine (measure_union_le _ _).trans ((add_le_add
      (originalAnchorHeightBad_le (B := B) (b := b) (by omega) L K M h p q j r hrsmall witness)
      (originalAnchorHeightBad_le (B := B) (b := b) (by omega) L K M h p q' j r hrsmall witness)).trans_eq ?_)
    rw [← add_mul]
    norm_num
  have hlevels : ∀ᵐ z ∂μ, ∃ j, z ∉ bad j := by
    have hr' : r ≠ ⊤ := (hrsmall.trans_lt (by norm_num)).ne
    have ht : r.toReal < 1 := by
      have hh : r.toReal ≤ 1/2 := by simpa using ENNReal.toReal_mono (by norm_num) hrsmall
      linarith
    have hlim : Tendsto (fun j : ℕ => 8*(r.toReal)^(2^j : ℕ)) atTop (𝓝 0) := by
      have hp : Tendsto (fun j : ℕ => 2^j) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))
      simpa only [mul_zero,Function.comp_apply] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg ht).comp hp).const_mul (8 : ℝ)
    have hnull : μ (⋂ j, bad j) = 0 := by
      have hb₀ (j : ℕ) : (μ (⋂ j, bad j)).toReal ≤ 8*(r.toReal)^(2^j : ℕ) := by
        simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat] using
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hr'))
            ((measure_mono (Set.iInter_subset bad j)).trans (htail j))
      have hzero : (μ (⋂ j, bad j)).toReal = 0 := le_antisymm
        (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hb₀) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ _)
    rw [ae_iff]
    rw [show {z | ¬∃ j, z ∉ bad j} = ⋂ j, bad j by ext z; simp]
    exact hnull
  have hex := hgeom.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_fst
    (μ := gridDigitLaw b (n+3)) (ν := markedEnvironmentLaw (n+3) p)).ae
    (digitRootBox_exhausts_ae (B := B) (d := n+3) (by omega : 1 < b) (NeZero.pos B)))
  have hblank := hgeom.quasiMeasurePreserving.ae ((Measure.quasiMeasurePreserving_snd
    (μ := gridDigitLaw b (n+3)) (ν := markedEnvironmentLaw (n+3) p)).ae (markedEnvironment_blank_ae (n+3) p))
  have hroute : ∀ᵐ z ∂μ, ∃ j, z ∈ event j ∧ |err z| ≤ (anchorWindowSites B q (2*b^j)).card *
      ∑ x ∈ anchorWindowSites B q (2*b^j), ∑ p' : Port (n+3), |w z (x,p')| := by
    filter_upwards [hlevels,hex,hblank,hw] with z hz hx hs hW
    obtain ⟨j,hj⟩ := hz
    obtain ⟨word,hword⟩ := selectOriginalAnchorRoute_exists_at_height hb L M K h hcap hsize hpos
      z.1 q i j hx hs hj
    obtain ⟨m₁,m₂,a₁,a₂,ha₁,ha₂,hroute⟩ :=
      ((selectOriginalAnchorRoute_some_iff L M K h z.1 q i word).mp hword).1
    let m := max m₁ m₂
    refine ⟨m,?_,?_⟩
    · cases hm : m with
      | zero => simp [event,hm]
      | succ k =>
        change z ∈ bad k
        have hm' : k < m₁ ∨ k < m₂ := by dsimp [m] at hm; omega
        rcases hm' with h₁ | h₂
        · exact Or.inl (((zeroCutAnchor_some_iff_minimal L M K h _ _ _ q m₁ a₁).mp ha₁).2.1 k h₁)
        · exact Or.inr (((zeroCutAnchor_some_iff_minimal L M K h _ _ _ q' m₂ a₂).mp ha₂).2.1 k h₂)
    · have h₁ : a q z = a₁ := by simp only [a,zeroObservedAnchorSite,ha₁,Option.map_some,Option.getD_some]
      have h₂ : a q' z = a₂ := by simp only [a,zeroObservedAnchorSite,q',ha₂,Option.map_some,Option.getD_some]
      simp only [err,h₁,h₂]
      exact originalRouteWord_potentialDifference_le L M K h z q (2*b^m) hx hs
        (F z) (w z) (fun s t _ => hW s t) a₁ a₂ word hroute
  have hD (j : ℕ) :
      (((2*(2*b^j)+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2 ≤
        (2 : ℝ≥0∞)^(2*(n+3)) * ((((2*b^j+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)^2) := by
    have hn : 2*(2*b^j)+1 ≤ 2*(2*b^j+1) := by omega
    have hs : (2*(2*b^j)+1)^(n+3) * B^(n+3) ≤
        2^(n+3)*((2*b^j+1)^(n+3)*B^(n+3)) := by
      have hh := pow_le_pow_left' hn (n+3)
      rw [mul_pow] at hh
      exact (Nat.mul_le_mul_right _ hh).trans_eq (Nat.mul_assoc _ _ _)
    have hc : (((2*(2*b^j)+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞) ≤
        (2 : ℝ≥0∞)^(n+3) * ((((2*b^j+1)^(n+3) * B^(n+3) : ℕ) : ℝ≥0∞)) := by
      exact_mod_cast hs
    exact (pow_le_pow_left' hc 2).trans_eq (by rw [mul_pow,← pow_mul,mul_comm (n+3) 2])
  have hfinite : (∫⁻ z, ENNReal.ofReal |err z| ∂μ) < ⊤ := by
    refine (lintegral_ancestorRoute_expense_le (B := B) μ q (fun j => 2*b^j) event hE w
      (fun s => (hw₂ s).aestronglyMeasurable) C hbound err hroute).trans_lt ?_
    let X := (2 : ℝ≥0∞)^(2*(n+3))
    let T (j : ℕ) : ℝ≥0∞ := ((((2*b^j+1)^(n+3)*B^(n+3) : ℕ) : ℝ≥0∞)^2) *
      (Fintype.card (Port (n+3)) : ℝ≥0∞) * C * (μ (event j))^(1/2 : ℝ)
    refine (ENNReal.tsum_le_tsum (g := fun j => X*T j) (fun j => ?_)).trans_lt ?_
    · have hj := mul_le_mul' (mul_le_mul' (mul_le_mul' (hD j)
        (le_refl (Fintype.card (Port (n+3)) : ℝ≥0∞))) (le_refl C)) (le_refl ((μ (event j))^(1/2 : ℝ)))
      simpa only [X,T,mul_assoc] using hj
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
        (originalAncestor_expenseBudget_lt_top (B := B) (d := n+3) (b := b) μ event (by omega)
          8 C r (by norm_num) hC hrsmall htail)
  have hq' : q' = anchorCellUnit i := by
    ext k
    by_cases hk : k = i <;> simp [anchorCellUnit,q',q,Port.displacement,hk,Pi.single_apply,eq_comm]
  have ha (u : Site (n+3)) : Measurable (fun z => F z (a u z)) :=
    (measurable_from_prod_countable_left (f := Function.uncurry F) hf).comp
      (measurable_id.prodMk (measurable_zeroObservedAnchorSite (B := B) L M K h u))
  have hI : Integrable err μ := ⟨((ha q').sub (ha q)).aestronglyMeasurable,by
    simpa only [HasFiniteIntegral,Real.enorm_eq_ofReal_abs] using hfinite⟩
  unfold zeroObservedAnchorIncrement
  change Integrable (fun z => F z (a (anchorCellUnit i) z) - F z (a q z)) μ
  rw [← hq']
  exact hI

end LorentzMirror.Homogenization

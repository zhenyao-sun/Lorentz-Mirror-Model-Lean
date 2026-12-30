import LorentzMirror.Homogenization.PhysicalAnchorPalmCube
import LorentzMirror.Homogenization.RareRoot.RootedComparison

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval InnerProductSpace

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

theorem groundedFourierPayoff_eq_midpointFourierPayoff (k : Space d) (ε : ℝ) :
    groundedFourierPayoff (fun i => k i) ε = midpointFourierPayoff k ε := by
  funext a
  have hi : ⟪k,bondMidpoint a⟫_ℝ = ∑ i, k i * bondMidpoint a i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm (bondMidpoint a i) (k i))
  unfold groundedFourierPayoff midpointFourierPayoff
  rw [hi,mul_comm Complex.I]

/-- Both physical sources are read at the same head in (24) and the
clock amplitude. -/
theorem rootedObservedWalkValue_planted_eq_rootedSourceFourierValue
    (L M K h : ℝ) (rank : State d → ℕ) (k : Space d) (ε : ℝ)
    (a : State d) (side : Bool) (z : RootedSignedSample b d) :
    rootedObservedWalkValue (B := B) L M K h rank a
      (groundedFourierPayoff (fun i => k i) ε) (.inr (plantedTerminalName a side)) z =
    rootedSourceFourierValue (B := B) L M K h rank k ε (plantedTerminalName a side) z := by
  have ha : plantedTerminalName a side = a ∨ plantedTerminalName a side = reverseState a := by
    cases side <;> simp [plantedTerminalName]
  simp only [rootedObservedWalkValue,ha,if_true,groundedFourierPayoff_eq_midpointFourierPayoff]
  rfl

private theorem physicalRootedError_cond_le (a : State d) (rank : State d → ℕ)
    (p : ℝ) (rate : I) (G : RootedSignedSample b d → ℝ)
    (hm : Measurable G) (hG : ∀ z, 0 ≤ G z) (C : ℝ) (hC : ∀ z, G z ≤ C)
    (hA : 1/2 ≤ (predictionDoubleSourceLaw (b := b) p rate a rank).real (predictionEscapeEvent a)) :
    (∫ z, G z ∂escapingSignedPalm (b := b) p rate a rank) ≤
      2 * ∫ z, G z ∂predictionDoubleSourceLaw (b := b) p rate a rank := by
  let μ := predictionDoubleSourceLaw (b := b) p rate a rank
  let A := predictionEscapeEvent (b := b) a
  have hset : MeasurableSet A := measurableSet_predictionEscapeEvent a
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p rate) _))
  have hg : Integrable G μ := Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hG z)]; exact hC z)
  have hmono : (∫ z in A, G z ∂μ) ≤ ∫ z, G z ∂μ :=
    setIntegral_le_integral hg (Eventually.of_forall hG)
  change (∫ z, G z ∂ProbabilityTheory.cond (rootedSignedLaw b d p rate) (predictionEscapingGate a rank)) ≤ _
  rw [← predictionDoubleSourceLaw_escaping_cond p rate a rank,
    ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]
  change ((μ.real A)⁻¹) * (∫ z in A, G z ∂μ) ≤ 2 * ∫ z, G z ∂μ
  have hinv : (μ.real A)⁻¹ ≤ 2 := by
    rw [← one_div,(div_le_iff₀ (by linarith : 0 < μ.real A))]
    linarith
  exact mul_le_mul hinv hmono (setIntegral_nonneg hset (fun z _ => hG z)) (by norm_num)

set_option maxHeartbeats 800000 in
/-- The proved ordered rare-root comparison supplies the source
premise of the actual Palm cube concentration at the physical rates. -/
theorem rootedSourceAmplitude_tendsto_of_ordinaryAnchor {n : ℕ}
    (p : ℝ) (hp : 0 < density p) (s : ℝ) (hs : 0 < s)
    (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N+(2*(M+1))*K ≤ B/3+1)
    (h c₀ κ : ℝ) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c₀ + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N)
    (witness : ∀ (q : Site (n+3)) top,
      FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (r : PositiveRootSlot (n+3)) (hcell : r.1 ∈ CutVolume.cellSites 0 B)
    (hθ : 0 < (environmentLaw (n+3) p).real {ω | Nonreturning ω r.state})
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (ref : Port (n+3)) (k : Space (n+3)) (c : ℂ) (side : Bool)
    (hroot : Tendsto (fun m => ∫ z, ‖spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff k (Real.sqrt (physicalWindowRate s m : ℝ))) ref 0 z - c‖
      ∂rootedSignedLaw b (n+3) p (physicalWindowRate s m)) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z, ‖rootedSourceFourierValue (B := B) L M K h rank k
      (Real.sqrt (physicalWindowRate s m : ℝ)) (plantedTerminalName r.state side) z-c‖
      ∂escapingSignedPalm (b := b) p (physicalWindowRate s m) r.state rank) atTop (𝓝 0) := by
  let d := n+3
  let a := r.state
  let t := plantedTerminalName a side
  let rate := physicalWindowRate s
  let ε m := Real.sqrt (rate m : ℝ)
  have hrpos (m : ℕ) : 0 < (rate m : ℝ) := physicalWindowRate_pos s m
  have he (m : ℕ) : 0 < ε m := Real.sqrt_pos.mpr (hrpos m)
  have hr (m : ℕ) : (rate m : ℝ) = (ε m)^2 := (Real.sq_sqrt (hrpos m).le).symm
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,ε,rate,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      ((predictionWindowRate_tendsto s hs).mono_right nhdsWithin_le_nhds)
  have hlim' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨hlim,tendsto_principal.mpr (Eventually.of_forall he)⟩
  have hesc : environmentLaw d p {ω | Nonreturning ω a} ≠ 0 :=
    fun hz => hθ.ne' (by change ((environmentLaw d p) {ω | Nonreturning ω a}).toReal = 0; simp [hz])
  have hb' : 1 < b := by
    have hlarge := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  apply rootedSourceAmplitude_tendsto_of_ordinaryAnchor_and_rareRoot
    (B := B) (by omega : 3 ≤ n+3) hb' L M K h p rank hrank rate ε he hr hlim a t hθ ref k c hroot
  intro η hη
  have hδ := rootedFourier_rareRootComparison (B := B) (b := b) p hp hB hb transverse hne
    L K M N hbudget h c₀ κ hc₀ hκ hcap hsize hpos hsmallκ hcost witness r hcell hesc rank hrank
    (fun i => k i) ref side (ENNReal.ofReal (η/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 η :=
    Ioo_mem_nhdsGT hη
  obtain ⟨δ,hnear,hδ⟩ := (hsmall.and hδ).exists
  refine ⟨δ,hnear,?_⟩
  have hcut := predictionDoubleSourceLaw_escape_tendsto (b := b) p a rank s hs hθ
  filter_upwards [hlim'.eventually hδ,hlim.eventually_lt_const zero_lt_one,
    hcut.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < 1))] with m hm hsmallm hmass
  let μ := predictionDoubleSourceLaw (b := b) p (rate m) a rank
  let W := rootedSourceFourierValue (B := B) (b := b) L M K h rank k (ε m) t
  let U := rootedAnchorMean (B := B) (b := b) L M K h rank (midpointFourierPayoff k (ε m)) ref 0
    ⌊δ/(ε m*(B : ℝ))⌋₊
  let G (z : RootedSignedSample b d) := ‖W z-U z‖
  have hG : Measurable G := ((measurable_rootedSourceFourierValue (B := B) L M K h rank k (ε m) t).sub
    (measurable_rootedAnchorMean (B := B) L M K h rank _ (fun x => (norm_midpointFourierPayoff k (ε m) x).le)
      ref 0 ⌊δ/(ε m*(B : ℝ))⌋₊)).norm
  have hbound (z : RootedSignedSample b d) : G z ≤ 2 := by
    apply (norm_sub_le (W z) (U z)).trans
    exact (add_le_add
      (norm_rootedSourceFourierValue_le (B := B) L M K h rank k (ε m) t z)
      (norm_rootedAnchorMean_le (B := B) L M K h rank _ (fun x => (norm_midpointFourierPayoff k (ε m) x).le)
        ref 0 ⌊δ/(ε m*(B : ℝ))⌋₊ z)).trans_eq (by norm_num)
  have hrate : rareRootCutRate (ε m) = rate m :=
    Subtype.ext ((rareRootCutRate_coe ⟨he m,hsmallm⟩).trans (hr m).symm)
  rw [hrate] at hm
  simp_rw [rootedObservedWalkValue_planted_eq_rootedSourceFourierValue,
    groundedFourierPayoff_eq_midpointFourierPayoff] at hm
  change (∫⁻ z, ENNReal.ofReal (G z) ∂μ) < _ at hm
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    (ProbabilityTheory.cond (rootedSignedLaw b d p (rate m)) _))
  have hI : Integrable G μ := Integrable.of_bound hG.aestronglyMeasurable 2
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbound z)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => norm_nonneg _)] at hm
  have hμ := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < η/2)).mp hm
  exact (physicalRootedError_cond_le a rank p (rate m) G hG (fun _ => norm_nonneg _) 2 hbound
    hmass.le).trans (by linarith)

end LorentzMirror.Homogenization

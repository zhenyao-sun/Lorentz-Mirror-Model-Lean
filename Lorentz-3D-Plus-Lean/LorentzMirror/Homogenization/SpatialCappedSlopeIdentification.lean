import LorentzMirror.Homogenization.SpatialCappedZeroSlope
import LorentzMirror.Homogenization.SpatialCappedTestedSlope

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- The same finite slot functional used by the positive-cut weak
passage is the signed capped path integral on the actual uncut view. -/
theorem cappedZeroAnchorIntegral_eq_finite_letter_sum
    (L M K h : ℝ) (i : Fin d) (J : ℕ)
    (w : PhysicalDart d → ℂ) (z : RootedZeroSignedSample b d) :
    let W := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
    let T (word : OriginalRouteWord d) (a : OriginalRouteLetter d) (s : Bool) :=
      let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z
      cappedLetterCoefficient a s c * w (cappedLetterSlot B a s)
    cappedZeroAnchorIntegral (B := B) L M K h i J (fun a => w (.inl a)) z =
      ∑ word ∈ W, ∑ l : Fin word.length, (T word word[l] true + T word word[l] false) := by
  intro W T
  let F (word : OriginalRouteWord d) := ∑ l : Fin word.length, (T word word[l] true + T word word[l] false)
  change _ = ∑ word ∈ W, F word
  have hvanish (word : OriginalRouteWord d)
      (hn : cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1 ≠ some word) : F word = 0 := by
    have hn' (a : OriginalRouteLetter d) :
        ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z).1 = false :=
      decide_eq_false hn
    apply Finset.sum_eq_zero
    intro l _
    simp [F,T,cappedLetterCoefficient,cappedAnchorFirstCoefficient,cappedAnchorLastCoefficient,hn']
  cases hcase : cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1 with
  | none =>
    simp only [cappedZeroAnchorIntegral,hcase]
    exact (Finset.sum_eq_zero fun word _ => hvanish word (by simp [hcase])).symm
  | some word =>
    have hw : word ∈ W := by
      unfold W
      rw [Set.Finite.mem_toFinset]
      exact ⟨z.1,hcase⟩
    rw [Finset.sum_eq_single_of_mem word hw fun v _ hv => hvanish v (by simp [hcase,Ne.symm hv])]
    simp only [cappedZeroAnchorIntegral,hcase,F,← List.ofFn_getElem_eq_map,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro l _
    rfl

set_option maxHeartbeats 700000 in
/-- The finite weak-limit slot sum equals the tested zero-cut route
integral at cap J with the original geometry law and actual signs. -/
theorem cappedZeroAnchorIntegral_tested_eq_finite_sum
    (L M K h p : ℝ) (rank : State d → ℕ) (i : Fin d) (J : ℕ)
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (ψ : Space d → ℂ)
    (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
    (w : PhysicalDart d → Lp ℂ 2 (τ.prod (zeroObservedLaw b d p rank))) :
    let μ₀ := zeroObservedLaw b d p rank
    let words := (finite_cappedOriginalAnchorWords (B := B) (b := b) L M K h 0 i J).toFinset
    let c word a t (z : RootedZeroSignedSample b d) :=
      cappedLetterCoefficient a t ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero
        (B := B) L M K h z)
    let slope word a t := ∫ v, star (w (cappedLetterSlot B a t) v) *
      (ψ v.1 * star (c word a t v.2)) ∂τ.prod μ₀
    (∫ v, ψ v.1 * star (cappedZeroAnchorIntegral (B := B) L M K h i J
        (fun a => w (.inl a) v) v.2) ∂τ.prod μ₀) =
      ∑ word ∈ words, ∑ l : Fin word.length, (slope word word[l] true + slope word word[l] false) := by
  intro μ₀ words c slope
  let _ : IsFiniteMeasure μ₀ := by
    unfold μ₀ zeroObservedLaw rootedZeroSignedLaw gridDigitLaw commonSignLaw markedEnvironmentLaw
    infer_instance
  let G (word : OriginalRouteWord d) (a : OriginalRouteLetter d) (t : Bool)
      (v : Space d × RootedZeroSignedSample b d) :=
    star (w (cappedLetterSlot B a t) v) * (ψ v.1 * star (c word a t v.2))
  have hG (word : OriginalRouteWord d) (a : OriginalRouteLetter d) (t : Bool) : Integrable (G word a t) (τ.prod μ₀) := by
    have hc : Measurable (c word a t) := (measurable_of_finite (cappedLetterCoefficient a t)).comp
      ((cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).measurable_zero (B := B) L M K h)
    have ht : MemLp (fun v : Space d × RootedZeroSignedSample b d => ψ v.1 * star (c word a t v.2))
        2 (τ.prod μ₀) := by
      refine MemLp.of_bound ((hψ.comp measurable_fst).mul
        ((Complex.continuous_conj.measurable.comp hc).comp measurable_snd)).aestronglyMeasurable Mψ ?_
      exact Eventually.of_forall fun v => by
        change ‖ψ v.1 * star (c word a t v.2)‖ ≤ Mψ
        rw [norm_mul,norm_star]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_cappedLetterCoefficient_le _ _ _)).trans (hψb _)
    exact (Lp.memLp (w (cappedLetterSlot B a t))).star.integrable_mul ht
  let H (word : OriginalRouteWord d) (v : Space d × RootedZeroSignedSample b d) :=
    ∑ l : Fin word.length, (G word word[l] true v + G word word[l] false v)
  have hH (word : OriginalRouteWord d) : Integrable (H word) (τ.prod μ₀) :=
    integrable_finsetSum _ fun l _ => (hG _ _ _).add (hG _ _ _)
  have he (word : OriginalRouteWord d) :
      (∑ l : Fin word.length, (slope word word[l] true + slope word word[l] false)) =
        ∫ v, H word v ∂τ.prod μ₀ := by
    change _ = ∫ v, (∑ l : Fin word.length, (G word word[l] true v + G word word[l] false v)) ∂τ.prod μ₀
    rw [integral_finsetSum (f := fun (l : Fin word.length) v => G word word[l] true v + G word word[l] false v)
      (Finset.univ : Finset (Fin word.length)) (fun l _ => (hG word word[l] true).add (hG word word[l] false))]
    apply Finset.sum_congr rfl
    intro l _
    exact (integral_add (hG word word[l] true) (hG word word[l] false)).symm
  rw [Finset.sum_congr rfl (fun word _ => he word),← integral_finsetSum (f := H) words (fun word _ => hH word)]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    dsimp only
    rw [cappedZeroAnchorIntegral_eq_finite_letter_sum (B := B) L M K h i J (fun a => w a v) v.2]
    simp only [words,H,star_sum,star_add,Finset.mul_sum,mul_add,star_mul]
    apply Finset.sum_congr rfl
    intro word _
    apply Finset.sum_congr rfl
    intro l _
    simp only [G,c]
    ring

end LorentzMirror.Homogenization

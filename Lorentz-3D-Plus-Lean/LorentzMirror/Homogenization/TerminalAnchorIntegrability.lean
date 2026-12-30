import LorentzMirror.Homogenization.TerminalMassContinuumPairing
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped Classical BigOperators Topology unitInterval ENNReal NNReal

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
variable {d b : ℕ} [NeZero b]

theorem measurable_terminalAnchorAverageField_joint {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → Site d → ℂ) (hU : ∀ q, Measurable fun s => U s q)
    (mesh δ : ℝ) :
    Measurable (fun z : Ω × Space d => terminalAnchorAverageField (U z.1) mesh δ z.2) := by
  let N := ⌊δ / mesh⌋₊
  let A (z : Ω × Site d) : ℂ := terminalAnchorAverage (U z.1) N z.2
  have hA : Measurable A := by
    apply measurable_from_prod_countable_left
    intro q
    change Measurable fun s => ((2*(N:ℝ)+1)^d)⁻¹ • ∑ j ∈ terminalAnchorWindow N q, U s j
    exact (measurable_const (a := ((2*(N:ℝ)+1)^d)⁻¹)).smul
      (Finset.measurable_sum (terminalAnchorWindow N q) fun j _ => hU j)
  let P (z : Ω × Space d) := (z.1, terminalAnchorIndex mesh z.2)
  have hP : Measurable P := measurable_fst.prodMk
    ((measurable_terminalAnchorIndex mesh).comp measurable_snd)
  change Measurable (A ∘ P)
  exact hA.comp hP

theorem measurable_terminalAnchorAverageField_eval {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → Site d → ℂ) (hU : ∀ q, Measurable fun s => U s q)
    (mesh δ : ℝ) (x : Space d) :
    Measurable (fun s => terminalAnchorAverageField (U s) mesh δ x) := by
  let N := ⌊δ/mesh⌋₊
  let W := terminalAnchorWindow N (terminalAnchorIndex mesh x)
  change Measurable (fun s => ((2*(N:ℝ)+1)^d)⁻¹ • ∑ j ∈ W, U s j)
  exact (measurable_const (a := ((2*(N:ℝ)+1)^d)⁻¹)).smul
    (Finset.measurable_sum W fun j _ => hU j)

private theorem terminalMass_integrable_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℂ} (hg : Measurable g)
    (C : ℝ) (hC : ∀ s, ‖g s‖ ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

theorem terminalMassContinuumFieldPairing_integrable
    (μ : Measure (RootedSignedSample b d)) [IsFiniteMeasure μ]
    (p : ℝ) (v : Port d) (l u : Space d) (hlu : ∀ i, l i ≤ u i)
    (φ f : Space d → ℂ) (hφ : Measurable φ) (hf : Measurable f)
    (hφ₁ : ∀ x, ‖φ x‖ ≤ 1) (hf₁ : ∀ x, ‖f x‖ ≤ 1)
    (U : RootedSignedSample b d → Site d → ℂ) (hU : ∀ q, Measurable fun s => U s q)
    (hU₁ : ∀ s q, ‖U s q‖ ≤ 1) (mesh δ : ℝ) :
    Integrable (terminalMassContinuumFieldPairing p v l u φ f
      (fun s => terminalAnchorAverageField (U s) mesh δ)) μ := by
  let ν : Measure (Space d) := volume.restrict (terminalMassBox l u)
  have : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ,terminalMassBox_volume l u hlu]
    exact ENNReal.ofReal_lt_top⟩
  let g (z : RootedSignedSample b d × Space d) :=
    φ z.2 * (f z.2-terminalAnchorAverageField (U z.1) mesh δ z.2)
  have hg : Measurable g := (hφ.comp measurable_snd).mul ((hf.comp measurable_snd).sub
    (measurable_terminalAnchorAverageField_joint U hU mesh δ))
  let C := (d : ℝ)*terminalEscapeDensity p v
  have hmg : Measurable fun s => ∫ x, g (s,x) ∂ν :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hgb (s : RootedSignedSample b d) (x : Space d) : ‖g (s,x)‖ ≤ 2 := by
    dsimp only [g]
    rw [norm_mul]
    have hm : ‖terminalAnchorAverageField (U s) mesh δ x‖ ≤ 1 :=
      norm_terminalAnchorAverage_le (U s) (hU₁ s) _ _
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ₁ x)).trans
      ((norm_sub_le _ _).trans (by linarith [hf₁ x,hm]))
  change Integrable (fun s => C • ∫ x, g (s,x) ∂ν) μ
  apply terminalMass_integrable_bound ((measurable_const (a := C)).smul hmg)
    (‖C‖ * (2 * ν.real univ))
  intro s
  change ‖C • (∫ x, g (s,x) ∂ν)‖ ≤ _
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 2)
      (ae_of_all _ (hgb s))).trans_eq ?_)
  rw [integral_const,smul_eq_mul,mul_comm]

theorem terminalMassFieldPairing_integrable
    (μ : Measure (RootedSignedSample b d)) [IsFiniteMeasure μ]
    (p : ℝ) (rate : I) (ε : ℝ) (hε : 0 < ε) (l u : Space d) (rank : State d → ℕ)
    (φ f : Space d → ℂ) (hφ₁ : ∀ x, ‖φ x‖ ≤ 1) (hf₁ : ∀ x, ‖f x‖ ≤ 1)
    (U : RootedSignedSample b d → Site d → ℂ) (hU : ∀ q, Measurable fun s => U s q)
    (hU₁ : ∀ s q, ‖U s q‖ ≤ 1) (mesh δ : ℝ) :
    Integrable (terminalMassFieldPairing ε l u rank φ f
      (fun s => terminalAnchorAverageField (U s) mesh δ)) μ := by
  let P := terminalMassMeshPoint (d := d) ε
  unfold terminalMassFieldPairing terminalMassPairing
  apply integrable_finsetSum
  intro x _
  let W (s : RootedSignedSample b d) := terminalMassAtom ε rank (rootedDoubleSourceProjection s) x
  have hW : Measurable W := by
    unfold W terminalMassAtom
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_const.indicator (measurableSet_doubleSourceEvent _ _)).comp
      (rootedDoubleSourceProjection_preserves p rate).measurable)
  let A (s : RootedSignedSample b d) := terminalAnchorAverageField (U s) mesh δ (P x)
  have hA : Measurable A := measurable_terminalAnchorAverageField_eval U hU mesh δ (P x)
  have hA₁ (s : RootedSignedSample b d) : ‖A s‖ ≤ 1 :=
    norm_terminalAnchorAverage_le _ (hU₁ s) _ _
  change Integrable (fun s => W s • (φ (P x) * (f (P x)-A s))) μ
  apply terminalMass_integrable_bound (hW.smul (measurable_const.mul (measurable_const.sub hA)))
    (ε^(d-2) * ((d : ℝ)*4) * 2)
  intro s
  change ‖W s • (φ (P x) * (f (P x)-A s))‖ ≤ _
  rw [norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (terminalMassAtom_nonneg hε _ _ _)]
  have hWc : W s ≤ ε^(d-2)*(d*4) := by
    unfold W terminalMassAtom
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε.le _)
    calc
      _ ≤ ∑ _ : Fin d, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold Set.indicator
        split <;> norm_num
      _ = _ := by simp
  exact mul_le_mul hWc
    ((mul_le_of_le_one_left (norm_nonneg _) (hφ₁ _)).trans
      ((norm_sub_le _ _).trans (by linarith [hf₁ (P x),hA₁ s]))) (by positivity) (by positivity)

theorem rootedDoubleSourceBoxMass_integrable
    (μ : Measure (RootedSignedSample b d)) [IsFiniteMeasure μ] (p : ℝ) (rate : I)
    (ε : ℝ) (l u : Space d) (rank : State d → ℕ)
    (φ : Site d → ℝ) (f : Site d → ℂ)
    (hφ : ∀ x, |φ x| ≤ 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (harmonic : State d → RootedSignedSample b d → ℂ)
    (hU : ∀ q, Measurable (harmonic q)) (hU₁ : ∀ q s, ‖harmonic q s‖ ≤ 1) :
    Integrable (rootedDoubleSourceBoxMass ε l u rank φ f harmonic) μ := by
  change Integrable ((ε^(d-2) : ℝ) • (fun s =>
    ∑ x ∈ terminalMassSites ε l u, ∑ i : Fin d,
      rootedDoubleSourceMassSlot rank (x,(i,true)) (fun _ => φ x) (fun _ => f x) harmonic s)) μ
  apply Integrable.smul
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro i _
  let a : State d := (x,(i,true))
  let D := terminalMassPalmGate (b := b) rank a
  let g (s : RootedSignedSample b d) :=
    (2 * φ x) • (f x - harmonic a s + (f x - harmonic (reverseState a) s))
  have hD := terminalMassPalmGate_measurableSet (b := b) p rate rank a
  have hg : Integrable g μ := by
    apply terminalMass_integrable_bound
      ((measurable_const (a := 2 * φ x)).smul
        ((measurable_const.sub (hU a)).add (measurable_const.sub (hU (reverseState a))))) 8
    intro s
    change ‖(2 * φ x) • (f x - harmonic a s + (f x - harmonic (reverseState a) s))‖ ≤ 8
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_two]
    refine (mul_le_mul (show 2 * |φ x| ≤ 2 by linarith [hφ x]) ?_ (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num : (2:ℝ) * 4 = 8)
    have h₁ : ‖f x - harmonic a s‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hf x,hU₁ a s])
    have h₂ : ‖f x - harmonic (reverseState a) s‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hf x,hU₁ (reverseState a) s])
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by norm_num))
  exact hg.indicator hD

/-- Fixed-radius continuum pairing for bounded measurable physical
harmonic payoffs. The only non-vanishing error is the explicit original
Palm harmonic replacement error. -/
theorem rootedDoubleSourceBoxMass_continuum_pairing_of_measurable
    (hd : 2 < d) (p : ℝ) (v : Port d)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (mesh : ℕ → ℝ) (hmesh : ∀ k, 0 < mesh k)
    (hmeshlim : Filter.Tendsto mesh Filter.atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (l u : Space d) (hlu : ∀ j, l j < u j) (rank : State d → ℕ)
    (U : ℕ → RootedSignedSample b d → Site d → ℂ)
    (hU : ∀ k q, Measurable fun s => U k s q) (hU₁ : ∀ k s q, ‖U k s q‖ ≤ 1)
    (φ : Space d → ℝ) (f : Space d → ℂ) {Cφ Cf : ℝ≥0}
    (hφ : LipschitzWith Cφ fun x => (φ x : ℂ)) (hf : LipschitzWith Cf f)
    (hφ₁ : ∀ x, |φ x| ≤ 1) (hf₁ : ∀ x, ‖f x‖ ≤ 1)
    (harmonic : ℕ → State d → RootedSignedSample b d → ℂ)
    (hHar : ∀ k q, Measurable (harmonic k q)) (hHar₁ : ∀ k q s, ‖harmonic k q s‖ ≤ 1)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ k s, ‖Z k s‖ ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let μ k := rootedSignedLaw b d p (rate k)
    let P k := terminalMassMeshPoint (d := d) (ε k)
    let M k (s : RootedSignedSample b d) := terminalAnchorAverageField (U k s) (mesh k) δ
    let A k := rootedDoubleSourceBoxMass (ε k) l u rank (φ ∘ P k) (f ∘ P k) (harmonic k)
    let L k := terminalMassContinuumFieldPairing p v l u (fun x => (φ x : ℂ)) f (M k)
    ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (𝓝 0) ∧ ∀ k,
      ‖∫ s, Z k s * (A k s-L k s) ∂μ k‖ ≤
        2 * terminalBoxPalmError p (ε k) (rate k) l u rank (harmonic k) (fun x s => M k s (P k x))
          + e k := by
  intro rate μ P M A L
  have hμ (k : ℕ) : IsProbabilityMeasure (μ k) := by
    unfold μ rootedSignedLaw gridDigitLaw markedCutSampleLaw markedEnvironmentLaw latticeCutLaw commonSignLaw
    infer_instance
  have hφC (x : Space d) : ‖(φ x : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hφ₁ x
  have hAi (k : ℕ) : Integrable (A k) (μ k) := by
    have := hμ k
    exact rootedDoubleSourceBoxMass_integrable (μ k) p (rate k) (ε k) l u rank _ _
      (fun x => hφ₁ (P k x)) (fun x => hf₁ (P k x)) _ (hHar k) (hHar₁ k)
  have hBi (k : ℕ) : Integrable (terminalMassFieldPairing (ε k) l u rank
      (fun x => (φ x : ℂ)) f (M k)) (μ k) := by
    have := hμ k
    exact terminalMassFieldPairing_integrable (μ k) p (rate k) (ε k) (hε k) l u rank
      _ _ hφC hf₁ (U k) (hU k) (hU₁ k) (mesh k) δ
  have hLi (k : ℕ) : Integrable (L k) (μ k) := by
    have := hμ k
    exact terminalMassContinuumFieldPairing_integrable (μ k) p v l u (fun j => (hlu j).le)
      _ _ hφ.continuous.measurable hf.continuous.measurable hφC hf₁ (U k) (hU k) (hU₁ k) (mesh k) δ
  apply rootedDoubleSourceBoxMass_continuum_pairing hd p v ε hε hle hlim mesh hmesh hmeshlim
    δ hδ l u hlu rank U hU₁ φ f hφ hf hφ₁ hf₁ harmonic Z hZ
  · intro k x _ i
    have := hμ k
    have hm : Measurable fun s => M k s (P k x) :=
      measurable_terminalAnchorAverageField_eval (U k) (hU k) (mesh k) δ (P k x)
    have hm₁ (s : RootedSignedSample b d) : ‖M k s (P k x)‖ ≤ 1 :=
      norm_terminalAnchorAverage_le _ (hU₁ k s) _ _
    have hI : Integrable (fun s => M k s (P k x)) (μ k) :=
      terminalMass_integrable_bound hm 1 hm₁
    have hPay (q : State d) : Integrable (harmonic k q) (μ k) :=
      terminalMass_integrable_bound (hHar k q) 1 (hHar₁ k q)
    exact (((hPay _).sub hI).norm.add ((hPay _).sub hI).norm).integrableOn
  · exact fun k => ((hAi k).sub (hBi k)).norm
  · exact fun k => ((hBi k).sub (hLi k)).norm

end
end LorentzMirror.Homogenization

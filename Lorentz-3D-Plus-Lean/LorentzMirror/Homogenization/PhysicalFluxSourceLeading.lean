import LorentzMirror.Homogenization.PhysicalFluxSourceAffineTests
import LorentzMirror.Homogenization.PhysicalFluxLeadingLimit

open MeasureTheory Filter Set
open scoped Classical ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

variable {P : ℕ → Finset (State d)}

/-- The whole compact leading expectation uses one coordinate of
the actual joint affine test family included in the common
physical weak extraction. -/
theorem physicalFluxSourceLeading_tendsto
    (D : ∀ j, DeparturePartition b d (P j) (Fin j → Bool))
    (E : ℕ → Set (RootedZeroSignedSample b d)) (L M K h p : ℝ)
    (hplus : ∀ j (z : RootedSignedSample b d) (l : Fin j),
      (D j).positive (B := B) L M K h z l =
        decide ((forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) ∈ E l))
    (hzero : ∀ j (z : RootedZeroSignedSample b d) (l : Fin j),
      (D j).zero (B := B) L M K h z l =
        decide (zeroDepartureView (B := B) L M K h z ∈ E l))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hlim : Tendsto ε atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K h rank p (rates (r n)))
      atTop (𝓝 0))
    (V : Set (Space d)) (hV : MeasurableSet V) (hVf : (volume : Measure (Space d)) V ≠ ⊤)
    (k : Space d) (ref : Port d) (i : Fin d)
    (Z : ℕ → RootedSignedSample b d → ℂ) (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (H : (n : ℕ) → State d → Lp ℝ 2 (positiveObservedLaw b d p (rates n) rank))
    (H₀ : State d → Lp ℝ 2 (zeroObservedLaw b d p rank))
    (hHcov : ∀ n q a, ∀ᵐ z ∂positiveObservedLaw b d p (rates n) rank,
      H n a (shiftPositiveObserved (B := B) q z) = H n (shiftState (cellOffset B q) a) z)
    (U : ℝ≥0∞) (hU : U ≠ ∞)
    (hU₁ : ∀ n a, eLpNorm (H n a : _ → ℝ) 2 (positiveObservedLaw b d p (rates n) rank) ≤ U)
    (A : ℝ≥0∞) (hA : A ≠ ∞)
    (hFourth : ∀ n (a : PhysicalDart d) i,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p (rates n)) ≤ A)
    (V₀ : ℕ → ℝ≥0∞)
    (hV₀ : Tendsto V₀ atTop (𝓝 0))
    (hV₀' : ∀ n, (∫⁻ z, ∑' q : Site d, positiveObservedSourceTransport (B := B) L M K h
      (fun a z => ENNReal.ofReal ((H n a z)^2)) 0 q z ∂positiveObservedLaw b d p (rates n) rank) ≤ V₀ n)
    (W Q : ℕ → Finset (Site d)) (ψ : Space d → ℂ) (C : ℝ≥0) (hψ : LipschitzWith C ψ)
    (Mψ Nψ : ℝ) (hMψ : 0 ≤ Mψ) (hNψ : 0 ≤ Nψ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
    (R : ℝ) (hR : ∀ x ∉ Metric.closedBall (0 : Space d) R, ψ x = 0)
    (hψV : ∀ x ∉ V, ψ x = 0)
    (hW : ∀ n (a : State d), a.1 ∉ W n → ψ (ε (r n) • rootedDartPosition (.inl a)) = 0)
    (hQ : ∀ n (a : State d), walkCellIndex B a.1 ∉ Q n → ψ (ε (r n) • rootedDartPosition (.inl a)) = 0)
    (hWcard : ∀ n, (ε (r n))^d * ((W n ×ˢ (Finset.univ : Finset (Port d))).card : ℝ) ≤ Nψ) :
    let τ := (volume : Measure (Space d)).restrict V
    let μ := τ.prod (zeroObservedLaw b d p rank)
    let F (t : WalkCellPort d B) n := observedAffineCoreCoefficient (B := B) L M K h
      (walkCellState 0 t) i (H n (walkCellState 0 t))
    let F₀ (t : WalkCellPort d B) := zeroObservedAffineCoreCoefficient (B := B) L M K h
      (walkCellState 0 t) i (H₀ (walkCellState 0 t))
    ∀ (g : WalkCellPort d B → ℕ → RootedZeroSignedSample b d → ℤ) (S : WalkCellPort d B → ℕ → Finset ℤ),
      (∀ t j z, g t j z ∈ S t j) → (∀ t j v, v ∈ S t j → {z | g t j z = v} ∈ Set.range E) →
      (∀ t (j : ℕ), ∀ᶠ n in atTop, eLpNorm (fun z => F t n z - (1/((j:ℝ)+1)) *
        (g t j (forgetRootedCuts z,fun a => positiveObservedOutgoing (B := B) L M K h a z) : ℝ))
        2 (positiveObservedLaw b d p (rates n) rank) ≤ ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) →
      (∀ t (j : ℕ), eLpNorm (fun z => F₀ t z - (1/((j:ℝ)+1)) *
        (g t j (zeroDepartureView (B := B) L M K h z) : ℝ)) 2 (zeroObservedLaw b d p rank) ≤
        ENNReal.ofReal (2 * (1/((j:ℝ)+1)))) →
      ∀ (w : PhysicalDart d → Lp ℂ 2 μ),
      (∀ a (g : Lp ℂ 2 μ), Tendsto (fun n => ∫ z,
        star (normalizedDepartureSlotField (B := B) (D (m n)) L M K h rank p
          (rates (r n)) (ε (r n)) k a (Z (r n)) z) * g z ∂μ) atTop (𝓝 (inner ℂ (w a) g))) →
      Tendsto (fun n => physicalFluxLeadingExpectation (B := B) L M K h p rank (rates (r n)) (ε (r n))
        k i (W n) (fun a z => H (r n) a z) (Z (r n)) ψ) atTop
        (𝓝 ((((B : ℝ)^d)⁻¹ : ℝ) • ∑ t, ∫ z, star (w (.inl (walkCellState 0 t)) z) *
          (ψ z.1 * star (F₀ t z.2 : ℂ)) ∂μ)) := by
  intro τ μ F F₀ g S hg hS hApprox hApprox₀ w hw
  have hp (l : ℕ) : 0 < (rates l : ℝ) := by rw [hrate]; exact pow_pos (hε l) _
  have hrate' : Tendsto (fun l => (rates l : ℝ)) atTop (𝓝 0) := by
    simpa only [hrate,zero_pow (by decide : (2:ℕ) ≠ 0)] using hlim.pow 2
  have hmH (n : ℕ) (a : State d) : Measurable (H n a : RootedSignedSample b d → ℝ) :=
    (Lp.stronglyMeasurable (H n a)).measurable
  have hmH₀ (a : State d) : Measurable (H₀ a : RootedZeroSignedSample b d → ℝ) :=
    (Lp.stronglyMeasurable (H₀ a)).measurable
  let J (n : ℕ) (a : State d) := H n a ∘ observePositiveSigns rank
  let U₁ := (1+A)^(1/2 : ℝ)+U
  have hFin : U₁ ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨(ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_ne_top.mpr ⟨by simp,hA⟩)).ne,hU⟩
  have hF (t : WalkCellPort d B) n : eLpNorm (F t n) 2 (positiveObservedLaw b d p (rates n) rank) ≤ U₁ := by
    let a := walkCellState (B := B) 0 t
    have hd := observedDepartureDisplacement_eLpNorm_le (B := B) L M K h p rank hr hb hmiss rates
      hp hrate' a i A (fun n => hFourth n (.inl a) i)
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add (hd.2 n) (hU₁ n a))
  have hFi (t : WalkCellPort d B) n : MemLp (F t n) 2 (positiveObservedLaw b d p (rates n) rank) :=
    (hF t n).trans_lt (lt_top_iff_ne_top.mpr hFin)
  have hFi₀ (t : WalkCellPort d B) : MemLp (F₀ t) 2 (zeroObservedLaw b d p rank) :=
    (observedAffineCoreCoefficient_memLp (B := B) L M K h p rank hr hb hmiss (walkCellState 0 t) i
      rates hp hrate' (fun n => H n (walkCellState 0 t)) (H₀ (walkCellState 0 t)) A
        (lt_top_iff_ne_top.mpr hA) (fun n => hFourth n _ i)).2
  obtain ⟨U₂,hU₂,hU₂'⟩ := exists_uniform_terminalAffineCoefficient_sq_tendsto_zero (B := B) L M K h p
    rank hr hb rates hp hrate' ref i (fun n a z => H n a z) hmH hHcov A hA
    (fun n a => hFourth n (.inr a) i) V₀ hV₀ hV₀'
  apply physicalFluxLeadingExpectation_tendsto (B := B) L M K h p rank hr hb (rates ∘ r) (ε ∘ r)
    (fun n => hε (r n)) (fun n => hrate (r n)) k i (J ∘ r) (fun n a z => H (r n) a z)
    (fun n a => hmH (r n) a) (fun _ _ => EventuallyEq.rfl) (Z ∘ r)
    (fun n => hZ (r n)) (fun n => hZb (r n)) W Q ψ Mψ Nψ hMψ hNψ hψb hW hQ hWcard
    (U₂ ∘ r) (hU₂.comp hr'.tendsto_atTop) (fun n a => hU₂' (r n) a)
  apply physicalFlux_affineCore_ports_tendsto (B := B) D E L M K h p hplus hzero rank hr hb rates ε
    hε hrate hlim r m hr' hm hnull V hV hVf k ref i Z hZ hZb (fun n a z => H n a z) J
    (fun a z => H₀ a z) hmH hmH₀ hHcov (fun _ _ => EventuallyEq.rfl)
    Q ψ C hψ Mψ hMψ hψb R hR hψV ?_ U₁.toReal ENNReal.toReal_nonneg hFi hFi₀
    (fun t n => (hF t n).trans_eq (ENNReal.ofReal_toReal hFin).symm) g S hg hS hApprox hApprox₀ w hw
  intro n q t hq
  apply hQ n
  rw [walkCellState_shift,add_zero]
  simpa only [walkCellState,walkCellIndex_site] using hq

end LorentzMirror.Homogenization

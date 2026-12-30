import LorentzMirror.Homogenization.SpatialCycleAE
import LorentzMirror.Homogenization.SpatialCycleCylinders
import LorentzMirror.Homogenization.SpatialWeakStarAE

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 450000 in
/-- On the actual uncut law, the common countable field obeys the core
star and every finite named-cycle identity simultaneously. The
refining observations include the actual finite named-arrow cylinders. -/
theorem commonDeparture_ae_cycle_and_baseStar
    (L M K slope : ℝ)
    (E : ℕ → Set (RootedZeroSignedSample b d)) (S : ℕ → Finset (State d))
    (D : ∀ n, DeparturePartition b d (S n) (Fin n → Bool))
    (hinclude : Set.range (namedArrowCylinder (B := B) (b := b) (d := d) L M K slope) ⊆ Set.range E)
    (hzero : ∀ n (z : RootedZeroSignedSample b d) (j : Fin n),
      (D n).zero (B := B) L M K slope z j = decide (zeroDepartureView (B := B) L M K slope z ∈ E j))
    (hplus : ∀ n (z : RootedSignedSample b d) (j : Fin n),
      (D n).positive (B := B) L M K slope z j =
        decide ((forgetRootedCuts z, fun a => positiveObservedOutgoing (B := B) L M K slope a z) ∈ E j))
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (hεlim : Tendsto ε atTop (𝓝 0))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r) (hm : StrictMono m)
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (port : Port d)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let W a n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k a (Z (r n))
    ∀ w : PhysicalDart d → Lp ℂ 2 (τ.prod μ₀),
      (∀ a (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W a n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w a) g))) →
      ∀ᵐ v ∂τ.prod μ₀,
        (∀ y : AmbientCell d B, (∑ a : Port d, w (.inl (walkCellState 0 (y,a))) v) = 0) ∧
        (∀ C : PhysicalCycle d, C.presentReadout (B := B) L M K slope v.2.1
          (fun a => zeroObservedOutgoing (B := B) L M K slope a v.2) →
          (∑ i ∈ Finset.range C.length, C.sign i * w (.inl (C.slot i)) v) = 0) := by
  intro μ₀ W w hw
  have hstar (y : AmbientCell d B) := commonDeparture_ae_star_eq_zero (B := B) D L M K slope
    rank hr hb p rates ε hε hrate hεlim r m hr' τ y port k Z hZ hZb _ (fun a => hw (.inl (walkCellState 0 (y,a))))
  refine (ae_all_iff.mpr hstar).and (ae_all_physicalCycles (B := B) (τ.prod μ₀)
    (fun v => zeroDepartureView (B := B) L M K slope v.2) (fun v a => w (.inl a) v)
    L M K slope (fun C => ?_))
  let A := List.ofFn fun i : Fin C.length => (C.slot i,C.head i)
  let F := namedArrowCylinder (B := B) (b := b) L M K slope A
  let M₁ := zeroDepartureView (B := B) (b := b) (d := d) L M K slope
  let H := M₁ ⁻¹' F
  have hF : MeasurableSet F := by
    obtain ⟨P,V,hV,hPV⟩ := namedArrowCylinder_mem_observedSignCylinders (B := B) (b := b) L M K slope A
    change F = _ at hPV
    rw [hPV]
    exact (measurable_fst.prodMk (measurable_pi_iff.mpr fun a : P =>
      (measurable_pi_apply a.val).comp measurable_snd)) hV
  have hH : MeasurableSet H := measurable_zeroDepartureView (B := B) L M K slope hF
  have hC (z : RootedZeroSignedSample b d) : z ∈ H ↔
      C.presentReadout (B := B) L M K slope (M₁ z).1 (M₁ z).2 :=
    (C.presentReadout_iff_mem_namedArrowCylinder (B := B) L M K slope (M₁ z)).symm
  obtain ⟨β,hβ⟩ := C.exists_refiningMask (B := B) L M K slope E S D hinclude hzero hplus m hm
  have hmask : ∀ᶠ n in atTop,
      (∀ z, β n ((D (m n)).zero (B := B) L M K slope z) = true ↔ z ∈ H) ∧
      (∀ z, β n ((D (m n)).positive (B := B) L M K slope z) = true →
        C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
          (fun a => positiveObservedOutgoing (B := B) L M K slope a z)) := by
    filter_upwards [hβ] with n hn
    exact ⟨fun z => (hn.1 z).trans (hC z).symm,fun z hz => (hn.2 z).mp hz⟩
  have hz := C.commonDeparture_ae_cycle (B := B) D L M K slope rank hr hb p hmiss rates ε hε hrate
    hlim r m hr' τ port k Z hZ hZb H hH β hmask _ (fun i => hw (.inl (C.slot i)))
  exact hz.mono fun z hz h => hz ((hC z.2).mpr h)

end LorentzMirror.Homogenization

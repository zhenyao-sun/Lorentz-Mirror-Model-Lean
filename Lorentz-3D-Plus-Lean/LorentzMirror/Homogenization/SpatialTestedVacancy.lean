import LorentzMirror.Homogenization.RefinedDeparturePairing

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {P A : Type*} [Fintype P] [Fintype A]
variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Testing the actual physical slot against a coefficient carried by
vacant departures gives zero, even for a multiplier on the whole original
signed sample and an arbitrary spatial cell. -/
theorem spatialDeparture_pairing_eq_zero_of_vacant
    (D : DeparturePartition b d P A) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) (ε : ℝ) (hε : 0 < ε)
    (k : Space d) (Z : RootedSignedSample b d → ℂ)
    (hZ : Measurable Z) (hZb : ∀ z, ‖Z z‖ ≤ 1)
    (x : Space d) (a : State d) (c : A → ℂ)
    (hc : ∀ z, positiveObservedOutgoing (B := B) L M K slope a z = true →
      c (D.positive (B := B) L M K slope z) = 0) :
    (∑ i, c i * spatialDepartureAtomExpectation (B := B) D L M K slope rank p
      rate ε k (.inl a) Z (x,i)) = 0 := by
  rw [spatialDepartureAtomExpectation_pairing (B := B) D L M K slope rank p rate ε hε k
    (.inl a) Z hZ hZb x c, ← integral_zero (α := RootedSignedSample b d) (G := ℂ)]
  apply integral_congr_ae
  let q : Site d := fun i => ⌊x i / (ε * B)⌋
  let T := shiftPositiveObserved (B := B) q ∘ observePositiveSigns (b := b) rank
  let s := shiftState (cellOffset B q) a
  filter_upwards [(observePositiveSigns_preserves (b := b) p rate rank).quasiMeasurePreserving.ae
    (ae_positiveObservedOutgoing_translate (B := B) L M K slope p rate hpos rank hr hb)] with z hz
  change Z z * c (D.positive (B := B) L M K slope (T z)) *
    (rootedGroundedWalkGradient (B := B) L M K slope rank (midpointFourierPayoff k ε)
      (.inl s) z / (ε : ℂ)) = 0
  by_cases h : positiveObservedOutgoing (B := B) L M K slope a (T z) = true
  · rw [hc _ h,mul_zero,zero_mul]
  · have hh := hz q a
    change positiveObservedOutgoing (B := B) L M K slope a (T z) =
      positiveObservedOutgoing (B := B) L M K slope s (observePositiveSigns rank z) at hh
    rw [hh,positiveObservedOutgoing_eq_chart,positiveObservedReport_pullback,decide_eq_true_eq] at h
    simp only [rootedGroundedWalkGradient, h, ite_false, zero_div, mul_zero]


variable {PP AA : ℕ → Type*} [∀ m, Fintype (PP m)] [∀ m, Fintype (AA m)]
variable [∀ m, MeasurableSpace (AA m)] [∀ m, MeasurableSingletonClass (AA m)]

set_option maxHeartbeats 800000 in
/-- The common limit annihilates tests restricted to an actual vacant
departure flag. The flag can be read at any coarse level that includes
that physical slot. -/
theorem refinedDeparture_tested_vacancy_eq_zero
    (D : ∀ m, DeparturePartition b d (PP m) (AA m)) (j : ℕ)
    (forget : ∀ m, j ≤ m → AA m → AA j) (L M K slope : ℝ)
    (hplus : ∀ m (h : j ≤ m) z, forget m h ((D m).positive (B := B) L M K slope z) =
      (D j).positive (B := B) L M K slope z)
    (hzero : ∀ m (h : j ≤ m) z, forget m h ((D m).zero (B := B) L M K slope z) =
      (D j).zero (B := B) L M K slope z)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ) (hm : StrictMono m)
    (hnull : Tendsto (fun n => (D (m n)).discardedMass (B := B) L M K slope rank p (rates (r n)))
      atTop (𝓝 0))
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (a : State d)
    (flag : AA j → Bool)
    (hflag : ∀ z, flag ((D j).positive (B := B) L M K slope z) =
      positiveObservedOutgoing (B := B) L M K slope a z)
    (hflag₀ : ∀ z, flag ((D j).zero (B := B) L M K slope z) =
      zeroObservedOutgoing (B := B) L M K slope a z)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1) :
    let μ₀ := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (.inl a) (Z (r n))
    ∀ (w : Lp ℂ 2 (τ.prod μ₀)),
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v, star (W n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) →
      ∀ (ψ : Space d → ℂ) (hψ : Measurable ψ) (Mψ : ℝ) (hψb : ∀ x, ‖ψ x‖ ≤ Mψ)
        (c : AA j → ℂ) (C : ℝ) (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C),
      (∫ v, star (w v) * (ψ v.1 * (if zeroObservedOutgoing (B := B) L M K slope a v.2
        then 0 else c ((D j).zero (B := B) L M K slope v.2))) ∂τ.prod μ₀) = 0 := by
  intro μ₀ W w hw ψ hψ Mψ hψb c C hC hc
  let c' (i : AA j) := if flag i then 0 else c i
  have hc' (i : AA j) : ‖c' i‖ ≤ C := by
    unfold c'
    split
    · simpa using hC
    · exact hc i
  have htest := refinedDeparture_tested_limit (B := B) D j forget L M K slope
    hplus hzero rank hr hb p rates ε hε hrate r m hm hnull τ k (.inl a) Z hZ hZb
    w hw ψ hψ Mψ hψb c' C hC hc'
  have hvac (n : ℕ) (x : Space d) :
      (∑ i, star (c' i) * spatialDepartureAtomExpectation (B := B) (D j) L M K slope rank p
        (rates (r n)) (ε (r n)) k (.inl a) (Z (r n)) (x,i)) = 0 := by
    apply spatialDeparture_pairing_eq_zero_of_vacant (B := B) (D j) L M K slope rank hr hb p
      (rates (r n)) (by rw [hrate]; exact pow_pos (hε (r n)) _) (ε (r n)) (hε (r n))
      k (Z (r n)) (hZ (r n)) (hZb (r n)) x a (fun i => star (c' i))
    intro z hz
    simp [c',hflag,hz]
  simp only [hvac,star_zero,mul_zero,integral_zero,c',hflag₀] at htest
  exact tendsto_nhds_unique htest tendsto_const_nhds
end LorentzMirror.Homogenization

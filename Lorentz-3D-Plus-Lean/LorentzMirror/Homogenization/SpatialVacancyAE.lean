import LorentzMirror.Homogenization.SpatialTestedVacancy

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {PP AA : ℕ → Type*} [∀ m, Fintype (PP m)] [∀ m, Fintype (AA m)]
variable [∀ m, MeasurableSpace (AA m)] [∀ m, MeasurableSingletonClass (AA m)]

set_option maxHeartbeats 400000 in
/-- The extracted field is zero on vacant named departures, once the
physical flag is read at every sufficiently fine partition. -/
theorem commonDeparture_ae_vacant_eq_zero
    (D : ∀ m, DeparturePartition b d (PP m) (AA m)) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2) (r m : ℕ → ℕ)
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (a : State d)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (flag : ∀ n, AA (m n) → Bool)
    (hflag : ∀ᶠ n in atTop,
      (∀ z, flag n ((D (m n)).positive (B := B) L M K slope z) =
        positiveObservedOutgoing (B := B) L M K slope a z) ∧
      (∀ z, flag n ((D (m n)).zero (B := B) L M K slope z) =
        zeroObservedOutgoing (B := B) L M K slope a z)) :
    let μ₀ := zeroObservedLaw b d p rank
    let W n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (.inl a) (Z (r n))
    ∀ (w : Lp ℂ 2 (τ.prod μ₀)),
      (∀ g : Lp ℂ 2 (τ.prod μ₀), Tendsto (fun n => ∫ v, star (W n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ w g))) →
      ∀ᵐ v ∂τ.prod μ₀, zeroObservedOutgoing (B := B) L M K slope a v.2 = false → w v = 0 := by
  intro μ₀ W w hw
  let ν := τ.prod μ₀
  let V : Set (Space d × RootedZeroSignedSample b d) :=
    {v | zeroObservedOutgoing (B := B) L M K slope a v.2 = false}
  have hV : MeasurableSet V := measurableSet_eq_fun
    ((measurable_zeroObservedOutgoing (B := B) L M K slope a).comp measurable_snd) measurable_const
  have hmW : ∀ᶠ n in atTop, ∀ v ∈ V, W n v = 0 := by
    filter_upwards [hflag] with n hn v hv
    let i := (D (m n)).zero (B := B) L M K slope v.2
    have hi : flag n i = false := (hn.2 v.2).trans hv
    let c (j : AA (m n)) : ℂ := if i = j then 1 else 0
    have hh := spatialDeparture_pairing_eq_zero_of_vacant (B := B) (D (m n)) L M K slope rank hr hb p
      (rates (r n)) (by rw [hrate]; exact pow_pos (hε (r n)) _) (ε (r n)) (hε (r n))
      k (Z (r n)) (hZ (r n)) (hZb (r n)) v.1 a c (fun z hz => by
        have hne : i ≠ (D (m n)).positive (B := B) L M K slope z := by
          intro he
          rw [he,hn.1 z,hz] at hi
          contradiction
        simp [c,hne])
    simp only [c,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hh
    change spatialDepartureAtomExpectation (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (.inl a) (Z (r n)) (v.1,i) / _ = 0
    rw [hh,zero_div]
  have hMem : MemLp (V.indicator (fun v => w v)) 2 ν :=
    (Lp.memLp w).indicator hV.nullMeasurableSet
  let wV := hMem.toLp (V.indicator (fun v => w v))
  have hcoe : (fun v => wV v) =ᵐ[ν] V.indicator (fun v => w v) := MemLp.coeFn_toLp hMem
  have he : (fun n => ∫ v, star (W n v) * wV v ∂ν) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hmW] with n hn
    rw [← integral_zero (μ := ν) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [hcoe] with v hv
    rw [hv]
    by_cases hh : v ∈ V
    · simp [hn v hh]
    · simp [hh]
  have hz := tendsto_nhds_unique ((hw wV).congr' he) tendsto_const_nhds
  have hh : inner ℂ wV wV = inner ℂ w wV := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hcoe] with v hv
    rw [hv]
    by_cases hm : v ∈ V <;> simp [hm]
  have hzV : wV = 0 := inner_self_eq_zero.mp (hh.trans hz)
  filter_upwards [hcoe,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν)] with v hv hv₀ h
  have hmem : v ∈ V := h
  rw [hzV,hv₀,indicator_of_mem hmem] at hv
  exact hv.symm

end LorentzMirror.Homogenization

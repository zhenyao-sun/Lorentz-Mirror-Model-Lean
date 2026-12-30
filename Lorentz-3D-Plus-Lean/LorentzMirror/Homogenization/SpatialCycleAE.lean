import LorentzMirror.Homogenization.SpatialCycleMaskedEnergy
import LorentzMirror.Homogenization.SpatialWeakStarBound

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]
variable {PP AA : ℕ → Type*} [∀ m, Fintype (PP m)] [∀ m, Fintype (AA m)]
variable [∀ m, MeasurableSpace (AA m)] [∀ m, MeasurableSingletonClass (AA m)]

set_option maxHeartbeats 450000 in
/-- Pass the physical cycle identity to the common field almost surely
on its uncut event. The mask is an actual named-arrow cylinder read by
each sufficiently fine observation. -/
theorem PhysicalCycle.commonDeparture_ae_cycle
    (C : PhysicalCycle d) (D : ∀ m, DeparturePartition b d (PP m) (AA m)) (L M K slope : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (rates : ℕ → I) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hrate : ∀ n, (rates n : ℝ) = (ε n)^2)
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (r m : ℕ → ℕ) (hr' : StrictMono r)
    (τ : Measure (Space d)) [IsFiniteMeasure τ] (port : Port d)
    (k : Space d) (Z : ℕ → RootedSignedSample b d → ℂ)
    (hZ : ∀ n, Measurable (Z n)) (hZb : ∀ n z, ‖Z n z‖ ≤ 1)
    (E : Set (RootedZeroSignedSample b d)) (hE : MeasurableSet E)
    (β : ∀ n, AA (m n) → Bool)
    (hmask : ∀ᶠ n in atTop, (∀ z, β n ((D (m n)).zero (B := B) L M K slope z) = true ↔ z ∈ E) ∧
      (∀ z, β n ((D (m n)).positive (B := B) L M K slope z) = true →
        C.presentReadout (B := B) L M K slope (forgetRootedCuts z)
          (fun a => positiveObservedOutgoing (B := B) L M K slope a z))) :
    let μ₀ := zeroObservedLaw b d p rank
    let slot (i : ℕ) : PhysicalDart d := .inl (C.slot i)
    let W i n := normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank p
      (rates (r n)) (ε (r n)) k (slot i) (Z (r n))
    ∀ (w : ℕ → Lp ℂ 2 (τ.prod μ₀)),
      (∀ i (g : Lp ℂ 2 (τ.prod μ₀)), Tendsto (fun n => ∫ v, star (W i n v) * g v ∂τ.prod μ₀)
        atTop (𝓝 (inner ℂ (w i) g))) →
      ∀ᵐ v ∂τ.prod μ₀, v.2 ∈ E → (∑ i ∈ Finset.range C.length, C.sign i * w i v) = 0 := by
  intro μ₀ slot W w hw
  let _ : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure (rootedZeroSignedLaw b d p) := by unfold rootedZeroSignedLaw; infer_instance
  let _ : IsFiniteMeasure μ₀ := by unfold μ₀ zeroObservedLaw; infer_instance
  let ν := τ.prod μ₀
  let E' : Set (Space d × RootedZeroSignedSample b d) := Prod.snd ⁻¹' E
  have hE' : MeasurableSet E' := measurable_snd hE
  let H n (v : Space d × RootedZeroSignedSample b d) := ∑ i ∈ Finset.range C.length, C.sign i * W i n v
  let u : Lp ℂ 2 ν := ∑ i ∈ Finset.range C.length, C.sign i • w i
  have hW (n i : ℕ) : MemLp (W i n) 2 ν :=
    memLp_normalizedDepartureSlotField (B := B) (D (m n)) L M K slope rank hr hb p
      (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) τ k (slot i) (Z (r n)) (hZ (r n)) (hZb (r n))
  have hI (n : ℕ) : Integrable (H n) ν := integrable_finsetSum _ fun i _ =>
    ((hW n i).integrable (by norm_num)).const_mul (C.sign i)
  let Hd (n : ℕ) := E'.indicator (H n)
  let bad n := (positiveObservedLaw b d p (rates n) rank).real (C.badHeads (B := B) L M K slope)
  let K₀ := (C.length : ℝ) * Real.sqrt ((B : ℝ)^d * (4 * (d : ℝ)) + 1)
  have hpos n : 0 < (rates n : ℝ) := by rw [hrate]; exact pow_pos (hε n) _
  have hbad : Tendsto (fun n => bad (r n)) atTop (𝓝 0) :=
    (C.badHeads_real_tendsto_zero (B := B) L M K slope p rank hb hmiss rates hpos hlim port).comp
      hr'.tendsto_atTop
  have hId (n : ℕ) : Integrable (Hd n) ν := (hI n).indicator hE'
  have hsmall : Tendsto (fun n => ∫ v, ‖Hd n v‖ ∂ν) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun n => K₀ * Real.sqrt (bad (r n)) * τ.real univ)
      (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hmask] with n hn
      rw [integral_prod _ (hId n).norm]
      have hf (x : Space d) : (∫ z, ‖Hd n (x,z)‖ ∂μ₀) ≤ K₀ * Real.sqrt (bad (r n)) := by
        have hpoint : (fun z => ‖Hd n (x,z)‖) = fun z => ‖if β n ((D (m n)).zero
            (B := B) L M K slope z) then H n (x,z) else 0‖ := by
          funext z
          by_cases hz : z ∈ E
          · simp [Hd,E',hz,(hn.1 z).mpr hz]
          · have hβ : β n ((D (m n)).zero (B := B) L M K slope z) = false :=
              Bool.eq_false_iff.mpr (fun hh => hz ((hn.1 z).mp hh))
            simp [Hd,E',hz,hβ]
        rw [hpoint]
        have h := C.normalizedCycle_integral_norm_le (B := B) (D (m n)) L M K slope rank hr hb p
          (rates (r n)) (ε (r n)) (hε (r n)) (hrate (r n)) k (Z (r n)) (hZ (r n)) (hZb (r n))
          x (β n) hn.2
        simpa only [K₀,bad,mul_assoc] using h
      exact (integral_mono (hId n).norm.integral_prod_left (integrable_const _) hf).trans_eq
        (by rw [integral_const,smul_eq_mul,mul_comm])
    · simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero,zero_mul] using
        ((Real.continuous_sqrt.continuousAt.tendsto.comp hbad).const_mul K₀).mul_const (τ.real univ)
  have huFn : (fun v => u v) =ᵐ[ν] fun v => ∑ i ∈ Finset.range C.length, C.sign i * w i v := by
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (C.sign i) (w i))] with v hv
    exact Finset.sum_congr rfl (fun i _ => hv i)
  have huMem : MemLp (E'.indicator (fun v => u v)) 2 ν := (Lp.memLp u).indicator hE'.nullMeasurableSet
  let ud := huMem.toLp (E'.indicator (fun v => u v))
  have hud : (fun v => ud v) =ᵐ[ν] E'.indicator (fun v => u v) := MemLp.coeFn_toLp huMem
  have hwH (g : Lp ℂ 2 ν) : Tendsto (fun n => ∫ v, star (H n v) * g v ∂ν)
      atTop (𝓝 (inner ℂ u g)) := by
    have hs := tendsto_finsetSum (Finset.range C.length) fun i _ =>
      (hw i g).const_mul (star (C.sign i))
    have he : inner ℂ u g = ∑ i ∈ Finset.range C.length, star (C.sign i) * inner ℂ (w i) g := by
      simp [u,sum_inner,inner_smul_left,Complex.star_def]
    rw [he]
    refine hs.congr fun n => ?_
    simp_rw [← integral_const_mul]
    have hi (i : ℕ) : Integrable (fun v => star (C.sign i) * (star (W i n v) * g v)) ν :=
      ((hW n i).star.integrable_mul (Lp.memLp g)).const_mul (star (C.sign i))
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    apply integral_congr_ae
    refine Eventually.of_forall fun v => ?_
    simp only [H,star_sum,star_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hp (g : Lp ℂ 2 ν) : Tendsto (fun n => ∫ v, star (Hd n v) * g v ∂ν)
      atTop (𝓝 (inner ℂ ud g)) := by
    have hgMem : MemLp (E'.indicator (fun v => g v)) 2 ν := (Lp.memLp g).indicator hE'.nullMeasurableSet
    let gd := hgMem.toLp (E'.indicator (fun v => g v))
    have hgd : (fun v => gd v) =ᵐ[ν] E'.indicator (fun v => g v) := MemLp.coeFn_toLp hgMem
    have he : inner ℂ u gd = inner ℂ ud g := by
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hgd,hud] with v hv hv'
      rw [hv,hv']
      by_cases hh : v ∈ E' <;> simp [hh]
    rw [← he]
    refine (hwH gd).congr fun n => ?_
    apply integral_congr_ae
    filter_upwards [hgd] with v hv
    rw [hv]
    by_cases hh : v ∈ E' <;> simp [Hd,hh]
  have hz := weakLp_ae_zero_of_integral_norm_zero ν Hd hId ud hsmall hp
  filter_upwards [hz,hud,huFn] with v hv hvd hvu hve
  have hve' : v ∈ E' := hve
  rw [hvd,indicator_of_mem hve',hvu] at hv
  exact hv


/-- Only the finitely many traversed slot names, head names and
directions matter for the cycle event and its line integral. -/
def PhysicalCycle.testKey (C : PhysicalCycle d) :
    Σ n : ℕ, (Fin n → State d × State d × Bool) :=
  ⟨C.length,fun i => (C.slot i,C.head i,C.backward i)⟩

private theorem PhysicalCycle.testKey_agrees {C A : PhysicalCycle d}
    (h : C.testKey = A.testKey) :
    C.length = A.length ∧
      ∀ i < C.length, C.slot i = A.slot i ∧ C.head i = A.head i ∧ C.backward i = A.backward i := by
  have hl := congrArg Sigma.fst h
  change C.length = A.length at hl
  refine ⟨hl,fun i hi => ?_⟩
  have hd := (Sigma.mk.inj h).2
  change HEq (fun j : Fin C.length => (C.slot j,C.head j,C.backward j))
    (fun j : Fin A.length => (A.slot j,A.head j,A.backward j)) at hd
  have he := (Fin.heq_fun_iff hl).mp hd ⟨i,hi⟩
  exact ⟨congrArg Prod.fst he,congrArg (fun x => x.2.1) he,congrArg (fun x => x.2.2) he⟩

/-- The simultaneous almost-sure identity uses countably many finite
named itineraries. Its index is determined by physical data within the
itinerary, independent of any extensions after the last step. -/
theorem ae_all_physicalCycles {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Ω → RootedZeroSignedSample b d) (W : Ω → State d → ℂ) (L M K slope : ℝ)
    (h : ∀ C : PhysicalCycle d, ∀ᵐ z ∂μ,
      C.presentReadout (B := B) L M K slope (G z).1 (G z).2 →
        (∑ i ∈ Finset.range C.length, C.sign i * W z (C.slot i)) = 0) :
    ∀ᵐ z ∂μ, ∀ C : PhysicalCycle d, C.presentReadout (B := B) L M K slope (G z).1 (G z).2 →
      (∑ i ∈ Finset.range C.length, C.sign i * W z (C.slot i)) = 0 := by
  let R := Set.range (PhysicalCycle.testKey (d := d))
  have hR (a : R) : ∃ C : PhysicalCycle d, C.testKey = a.val := a.property
  choose rep hrep using hR
  filter_upwards [ae_all_iff.mpr (fun a : R => h (rep a))] with z hz
  intro C hC
  let a : R := ⟨C.testKey,Set.mem_range_self C⟩
  let A := rep a
  obtain ⟨hl,hs⟩ := PhysicalCycle.testKey_agrees (show C.testKey = A.testKey from (hrep a).symm)
  have ha : A.presentReadout (B := B) L M K slope (G z).1 (G z).2 := by
    intro i hi
    have hi' : i < C.length := hl.symm ▸ hi
    obtain ⟨hslot,hhead,_⟩ := hs i hi'
    rw [← hslot,← hhead]
    exact hC i hi'
  calc
    _ = ∑ i ∈ Finset.range A.length, A.sign i * W z (A.slot i) := by
      apply Finset.sum_congr (congrArg Finset.range hl)
      intro i hi
      have hi' : i < A.length := Finset.mem_range.mp hi
      obtain ⟨hslot,_,hdir⟩ := hs i (hl.symm ▸ hi')
      simp [PhysicalCycle.sign,hslot,hdir]
    _ = 0 := hz a ha

end LorentzMirror.Homogenization

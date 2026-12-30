import LorentzMirror.Escape.Retention.PhysicalWitnessFamilyCount
import LorentzMirror.Escape.Retention.ClippedProbeWitnessRates
import LorentzMirror.Escape.Retention.MarkedLaw

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators

/-- A deterministic witness list supports all leaf subfamilies and
all assignments of the finite plane specifications. In the original
marked law this finite entropy is absorbed by the two Section 4
exponential costs, uniformly in the witness height. -/
theorem originalLaw_witnessUnion_eventually
    (b d a rate : ℕ) (hb : 3 ≤ b) {C c c' : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hc' : 0 < c') :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (h : ℕ) (root : Site d) (Plane : Type) [Fintype Plane],
      (Fintype.card Plane:ℝ) ≤ C*(box p:ℝ)^a →
      ∀ (localEvent : (w : BadWitnessCode b d h) → Fin 3 → (w.leaves h root).powerset →
          Set (Site d → Bool × Matching d))
        (defectEvent : (w : BadWitnessCode b d h) → (w.leaves h root).powerset →
          (w.leaves h root → Plane) → Set (Site d → Bool × Matching d)),
        (∀ w i S, markedEnvironmentLaw d p (localEvent w i S) ≤
          ENNReal.ofReal (Real.exp (-c*(2^h:ℝ)*p*(box p:ℝ)))) →
        (∀ w S plane, markedEnvironmentLaw d p (defectEvent w S plane) ≤
          ENNReal.ofReal (2*Real.exp (-c'*(2^h:ℝ)*logDensity p^8/(p*(box p:ℝ))))) →
        markedEnvironmentLaw d p
          ((⋃ w, ⋃ i, ⋃ S, localEvent w i S) ∪ (⋃ w, ⋃ S, ⋃ plane, defectEvent w S plane)) ≤
        ENNReal.ofReal (p^(rate*2^h)) := by
  let M : ℝ := 6*((b^(2*d):ℕ):ℝ)*C
  have hM : 0 < M := by
    have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hcc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    unfold M
    push_cast
    positivity
  filter_upwards [self_mem_nhdsWithin,witnessError_eventually_le hM hc hc' a rate]
    with p hp hrate h root Plane inst hPlane localEvent defectEvent hlocal hdefect
  change 0 < p at hp
  let s := 2^h
  have hs : 0 < s := by positivity
  let A := ENNReal.ofReal (Real.exp (-c*(s:ℝ)*p*(box p:ℝ)))
  let D := ENNReal.ofReal (2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))))
  let N := Fintype.card (BadWitnessCode b d h)
  let Q := max 1 (Fintype.card Plane)
  let μ := markedEnvironmentLaw d p
  have hpB : 1 ≤ (box p:ℝ) := by
    obtain ⟨n,hn⟩ := odd_box p
    exact_mod_cast (show 1 ≤ box p by omega)
  have hQ : (Q:ℝ) ≤ C*(box p:ℝ)^a := by
    have h1 : 1 ≤ C*(box p:ℝ)^a := by
      have h := one_le_pow₀ hpB (n := a)
      nlinarith only [h,hC,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hC)]
    dsimp [Q]
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le_iff.mpr ⟨h1,hPlane⟩
  have hsub (w : BadWitnessCode b d h) :
      ((w.leaves h root).powerset).card ≤ 2^s := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) (w.leaves_card_le root)
  have hplanes (w : BadWitnessCode b d h) :
      Fintype.card (w.leaves h root → Plane) ≤ Q^s := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (le_max_left 1 _) (w.leaves_card_le root))
  have hlocalSum : μ (⋃ w, ⋃ i, ⋃ S, localEvent w i S) ≤
      (N:ℝ≥0∞)*3*(2:ℝ≥0∞)^s*A := by
    have he (w : BadWitnessCode b d h) (i : Fin 3) :
        μ (⋃ S, localEvent w i S) ≤ (2:ℝ≥0∞)^s*A := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : (w.leaves h root).powerset, A := Finset.sum_le_sum fun S _ => by simpa [μ,A,s] using hlocal w i S
        _ = (((w.leaves h root).powerset).card:ℝ≥0∞)*A := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have h : (((w.leaves h root).powerset).card:ℝ≥0∞) ≤ ((2^s:ℕ):ℝ≥0∞) := by exact_mod_cast hsub w
          push_cast at h
          gcongr
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc
      _ ≤ ∑ w : BadWitnessCode b d h, ∑ _ : Fin 3, (2:ℝ≥0∞)^s*A :=
        Finset.sum_le_sum fun w _ => (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun i _ => he w i)
      _ = _ := by simp [N,nsmul_eq_mul,mul_assoc]
  have hdefSum : μ (⋃ w, ⋃ S, ⋃ plane, defectEvent w S plane) ≤
      (N:ℝ≥0∞)*(2:ℝ≥0∞)^s*(Q:ℝ≥0∞)^s*D := by
    have he (w : BadWitnessCode b d h) (S : (w.leaves h root).powerset) :
        μ (⋃ plane, defectEvent w S plane) ≤ (Q:ℝ≥0∞)^s*D := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : w.leaves h root → Plane, D := Finset.sum_le_sum fun plane _ => by simpa [μ,D,s] using hdefect w S plane
        _ = (Fintype.card (w.leaves h root → Plane):ℝ≥0∞)*D := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have h : (Fintype.card (w.leaves h root → Plane):ℝ≥0∞) ≤ ((Q^s:ℕ):ℝ≥0∞) := by exact_mod_cast hplanes w
          push_cast at h
          gcongr
    have hf (w : BadWitnessCode b d h) :
        μ (⋃ S, ⋃ plane, defectEvent w S plane) ≤ (2:ℝ≥0∞)^s*((Q:ℝ≥0∞)^s*D) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : (w.leaves h root).powerset, (Q:ℝ≥0∞)^s*D :=
          Finset.sum_le_sum fun S _ => he w S
        _ = (((w.leaves h root).powerset).card:ℝ≥0∞)*((Q:ℝ≥0∞)^s*D) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have h : (((w.leaves h root).powerset).card:ℝ≥0∞) ≤ ((2^s:ℕ):ℝ≥0∞) := by exact_mod_cast hsub w
          push_cast at h
          gcongr
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : BadWitnessCode b d h, (2:ℝ≥0∞)^s*((Q:ℝ≥0∞)^s*D) :=
        Finset.sum_le_sum fun w _ => hf w
      _ = _ := by simp [N,nsmul_eq_mul,mul_assoc]
  have hN : N ≤ (b^(2*d))^s := by
    unfold N
    rw [card_badWitnessCode]
    exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
  have hbound : (N:ℝ)*3*(2:ℝ)^s*(Q:ℝ)^s ≤ (M*(box p:ℝ)^a)^s := by
    have hb' : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hN' : (N:ℝ) ≤ (((b^(2*d):ℕ):ℝ))^s := by exact_mod_cast hN
    have hQ' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Q) hQ s
    have hthree : (3:ℝ) ≤ 3^s := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ s from hs)
    calc
      _ ≤ (((b^(2*d):ℕ):ℝ))^s*3^s*(2:ℝ)^s*(C*(box p:ℝ)^a)^s := by gcongr
      _ = _ := by rw [← mul_pow,← mul_pow,← mul_pow]; congr 1; dsimp [M]; ring
  have hC1 : (1:ℝ) ≤ (Q:ℝ)^s := one_le_pow₀ (by exact_mod_cast le_max_left 1 (Fintype.card Plane))
  refine (measure_union_le _ _).trans ((add_le_add hlocalSum hdefSum).trans ?_)
  rw [show (N:ℝ≥0∞) * 3 * (2:ℝ≥0∞)^s * A =
      ENNReal.ofReal ((N:ℝ)*3*(2:ℝ)^s*Real.exp (-c*(s:ℝ)*p*(box p:ℝ))) by
    unfold A
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_natCast]
    norm_num,
    show (N:ℝ≥0∞)*(2:ℝ≥0∞)^s*(Q:ℝ≥0∞)^s*D =
      ENNReal.ofReal ((N:ℝ)*(2:ℝ)^s*(Q:ℝ)^s*(2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))))) by
    have eN : ENNReal.ofReal (N:ℝ) = (N:ℝ≥0∞) := ENNReal.ofReal_natCast _
    have e2 : ENNReal.ofReal ((2:ℝ)^s) = (2:ℝ≥0∞)^s := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have eQ : ENNReal.ofReal ((Q:ℝ)^s) = (Q:ℝ≥0∞)^s := by
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
    rw [← eN,← e2,← eQ,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)],
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (hrate s hs)
  have he := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (show 0 ≤ (N:ℝ)*3*(2:ℝ)^s by positivity) hC1)
    (Real.exp_nonneg (-c*(s:ℝ)*p*(box p:ℝ)))
  have hf : (N:ℝ)*(2:ℝ)^s*(Q:ℝ)^s ≤ (N:ℝ)*3*(2:ℝ)^s*(Q:ℝ)^s := by
    nlinarith [show 0 ≤ (N:ℝ)*(2:ℝ)^s*(Q:ℝ)^s by positivity]
  have hg := mul_le_mul_of_nonneg_right hbound (show 0 ≤
    Real.exp (-c*(s:ℝ)*p*(box p:ℝ))+2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))) by positivity)
  have hh := mul_le_mul_of_nonneg_right hf (show 0 ≤
    2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))) by positivity)
  rw [show -c*(s:ℝ)*(p*(box p:ℝ)) = -c*(s:ℝ)*p*(box p:ℝ) by ring]
  exact (add_le_add he hh).trans (by simpa only [mul_add] using hg)

/-- The local spacing certificates and the clipped defects may both
carry an assignment of finitely many physical plane specifications. -/
theorem originalLaw_witnessPlaneUnion_eventually
    (b d a rate : ℕ) (hb : 3 ≤ b) {C c c' : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (hc' : 0 < c') :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (h : ℕ) (root : Site d) (Plane : Type) [Fintype Plane],
      (Fintype.card Plane:ℝ) ≤ C*(box p:ℝ)^a →
      ∀ (localEvent : (w : BadWitnessCode b d h) → Fin 3 → (w.leaves h root).powerset →
          (w.leaves h root → Plane) → Set (Site d → Bool × Matching d))
        (defectEvent : (w : BadWitnessCode b d h) → (w.leaves h root).powerset →
          (w.leaves h root → Plane) → Set (Site d → Bool × Matching d)),
        (∀ w i S plane, markedEnvironmentLaw d p (localEvent w i S plane) ≤
          ENNReal.ofReal (Real.exp (-c*(2^h:ℝ)*p*(box p:ℝ)))) →
        (∀ w S plane, markedEnvironmentLaw d p (defectEvent w S plane) ≤
          ENNReal.ofReal (2*Real.exp (-c'*(2^h:ℝ)*logDensity p^8/(p*(box p:ℝ))))) →
        markedEnvironmentLaw d p
          ((⋃ w, ⋃ i, ⋃ S, ⋃ plane, localEvent w i S plane) ∪ (⋃ w, ⋃ S, ⋃ plane, defectEvent w S plane)) ≤
        ENNReal.ofReal (p^(rate*2^h)) := by
  let M : ℝ := 6*((b^(2*d):ℕ):ℝ)*C
  have hM : 0 < M := by
    have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hcc : 0 < C := lt_of_lt_of_le zero_lt_one hC
    unfold M
    push_cast
    positivity
  filter_upwards [self_mem_nhdsWithin,witnessError_eventually_le hM hc hc' a rate]
    with p hp hrate h root Plane inst hPlane localEvent defectEvent hlocal hdefect
  change 0 < p at hp
  let s := 2^h
  have hs : 0 < s := by positivity
  let A := ENNReal.ofReal (Real.exp (-c*(s:ℝ)*p*(box p:ℝ)))
  let D := ENNReal.ofReal (2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))))
  let N := Fintype.card (BadWitnessCode b d h)
  let Q := max 1 (Fintype.card Plane)
  let μ := markedEnvironmentLaw d p
  have hpB : 1 ≤ (box p:ℝ) := by
    obtain ⟨n,hn⟩ := odd_box p
    exact_mod_cast (show 1 ≤ box p by omega)
  have hQ : (Q:ℝ) ≤ C*(box p:ℝ)^a := by
    have h1 : 1 ≤ C*(box p:ℝ)^a := by
      have h := one_le_pow₀ hpB (n := a)
      nlinarith only [h,hC,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hC)]
    dsimp [Q]
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le_iff.mpr ⟨h1,hPlane⟩
  have hsub (w : BadWitnessCode b d h) :
      ((w.leaves h root).powerset).card ≤ 2^s := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) (w.leaves_card_le root)
  have hplanes (w : BadWitnessCode b d h) :
      Fintype.card (w.leaves h root → Plane) ≤ Q^s := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (le_max_left 1 _) (w.leaves_card_le root))
  have hlocalSum : μ (⋃ w, ⋃ i, ⋃ S, ⋃ plane, localEvent w i S plane) ≤
      (N:ℝ≥0∞)*3*(2:ℝ≥0∞)^s*(Q:ℝ≥0∞)^s*A := by
    have hplane (w : BadWitnessCode b d h) (i : Fin 3) (S : (w.leaves h root).powerset) :
        μ (⋃ plane, localEvent w i S plane) ≤ (Q:ℝ≥0∞)^s*A := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : w.leaves h root → Plane, A :=
          Finset.sum_le_sum fun plane _ => by simpa [μ,A,s] using hlocal w i S plane
        _ = (Fintype.card (w.leaves h root → Plane):ℝ≥0∞)*A := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have hh : (Fintype.card (w.leaves h root → Plane):ℝ≥0∞) ≤ ((Q^s:ℕ):ℝ≥0∞) := by
            exact_mod_cast hplanes w
          push_cast at hh
          gcongr
    have he (w : BadWitnessCode b d h) (i : Fin 3) :
        μ (⋃ S, ⋃ plane, localEvent w i S plane) ≤ (2:ℝ≥0∞)^s*((Q:ℝ≥0∞)^s*A) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : (w.leaves h root).powerset, (Q:ℝ≥0∞)^s*A :=
          Finset.sum_le_sum fun S _ => hplane w i S
        _ = (((w.leaves h root).powerset).card:ℝ≥0∞)*((Q:ℝ≥0∞)^s*A) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have hh : (((w.leaves h root).powerset).card:ℝ≥0∞) ≤ ((2^s:ℕ):ℝ≥0∞) := by exact_mod_cast hsub w
          push_cast at hh
          gcongr
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc
      _ ≤ ∑ w : BadWitnessCode b d h, ∑ _ : Fin 3, (2:ℝ≥0∞)^s*((Q:ℝ≥0∞)^s*A) :=
        Finset.sum_le_sum fun w _ => (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun i _ => he w i)
      _ = _ := by simp [N,nsmul_eq_mul,mul_assoc]
  have hdefSum : μ (⋃ w, ⋃ S, ⋃ plane, defectEvent w S plane) ≤
      (N:ℝ≥0∞)*(2:ℝ≥0∞)^s*(Q:ℝ≥0∞)^s*D := by
    have he (w : BadWitnessCode b d h) (S : (w.leaves h root).powerset) :
        μ (⋃ plane, defectEvent w S plane) ≤ (Q:ℝ≥0∞)^s*D := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : w.leaves h root → Plane, D := Finset.sum_le_sum fun plane _ => by simpa [μ,D,s] using hdefect w S plane
        _ = (Fintype.card (w.leaves h root → Plane):ℝ≥0∞)*D := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have h : (Fintype.card (w.leaves h root → Plane):ℝ≥0∞) ≤ ((Q^s:ℕ):ℝ≥0∞) := by exact_mod_cast hplanes w
          push_cast at h
          gcongr
    have hf (w : BadWitnessCode b d h) :
        μ (⋃ S, ⋃ plane, defectEvent w S plane) ≤ (2:ℝ≥0∞)^s*((Q:ℝ≥0∞)^s*D) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : (w.leaves h root).powerset, (Q:ℝ≥0∞)^s*D :=
          Finset.sum_le_sum fun S _ => he w S
        _ = (((w.leaves h root).powerset).card:ℝ≥0∞)*((Q:ℝ≥0∞)^s*D) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have h : (((w.leaves h root).powerset).card:ℝ≥0∞) ≤ ((2^s:ℕ):ℝ≥0∞) := by exact_mod_cast hsub w
          push_cast at h
          gcongr
    refine (measure_iUnion_fintype_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : BadWitnessCode b d h, (2:ℝ≥0∞)^s*((Q:ℝ≥0∞)^s*D) :=
        Finset.sum_le_sum fun w _ => hf w
      _ = _ := by simp [N,nsmul_eq_mul,mul_assoc]
  have hN : N ≤ (b^(2*d))^s := by
    unfold N
    rw [card_badWitnessCode]
    exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)
  have hbound : (N:ℝ)*3*(2:ℝ)^s*(Q:ℝ)^s ≤ (M*(box p:ℝ)^a)^s := by
    have hb' : (1:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
    have hN' : (N:ℝ) ≤ (((b^(2*d):ℕ):ℝ))^s := by exact_mod_cast hN
    have hQ' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Q) hQ s
    have hthree : (3:ℝ) ≤ 3^s := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ s from hs)
    calc
      _ ≤ (((b^(2*d):ℕ):ℝ))^s*3^s*(2:ℝ)^s*(C*(box p:ℝ)^a)^s := by gcongr
      _ = _ := by rw [← mul_pow,← mul_pow,← mul_pow]; congr 1; dsimp [M]; ring
  refine (measure_union_le _ _).trans ((add_le_add hlocalSum hdefSum).trans ?_)
  rw [show (N:ℝ≥0∞) * 3 * (2:ℝ≥0∞)^s * (Q:ℝ≥0∞)^s * A =
      ENNReal.ofReal ((N:ℝ)*3*(2:ℝ)^s*(Q:ℝ)^s*Real.exp (-c*(s:ℝ)*p*(box p:ℝ))) by
    unfold A
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
    norm_num,
    show (N:ℝ≥0∞)*(2:ℝ≥0∞)^s*(Q:ℝ≥0∞)^s*D =
      ENNReal.ofReal ((N:ℝ)*(2:ℝ)^s*(Q:ℝ)^s*(2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))))) by
    have eN : ENNReal.ofReal (N:ℝ) = (N:ℝ≥0∞) := ENNReal.ofReal_natCast _
    have e2 : ENNReal.ofReal ((2:ℝ)^s) = (2:ℝ≥0∞)^s := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have eQ : ENNReal.ofReal ((Q:ℝ)^s) = (Q:ℝ≥0∞)^s := by
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
    rw [← eN,← e2,← eQ,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)],
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (hrate s hs)
  have hf : (N:ℝ)*(2:ℝ)^s*(Q:ℝ)^s ≤ (N:ℝ)*3*(2:ℝ)^s*(Q:ℝ)^s := by
    nlinarith [show 0 ≤ (N:ℝ)*(2:ℝ)^s*(Q:ℝ)^s by positivity]
  have hg := mul_le_mul_of_nonneg_right hbound (show 0 ≤
    Real.exp (-c*(s:ℝ)*p*(box p:ℝ))+2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))) by positivity)
  have hh := mul_le_mul_of_nonneg_right hf (show 0 ≤
    2*Real.exp (-c'*(s:ℝ)*logDensity p^8/(p*(box p:ℝ))) by positivity)
  rw [show -c*(s:ℝ)*(p*(box p:ℝ)) = -c*(s:ℝ)*p*(box p:ℝ) by ring]
  exact (add_le_add (le_refl _) hh).trans (by simpa only [mul_add] using hg)

end LorentzMirror.Retention.ClippedProbeScale

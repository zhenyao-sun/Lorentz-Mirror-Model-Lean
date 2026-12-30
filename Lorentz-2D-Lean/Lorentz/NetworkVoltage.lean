module

public import Lorentz.Network

@[expose] public section

namespace Lorentz.Network

/-- Apply a scalar test to the voltage, keeping the homogeneous fixed
endpoints at zero by subtracting the test's value at ground. -/
def voltageTest (φ : ℝ → ℝ) (f : V → ℝ) (x : V) : ℝ := φ (f x) - φ 0

theorem Wire.drop_voltageTest (e : Wire V) (φ : ℝ → ℝ) (f : V → ℝ) :
    e.drop (voltageTest φ f) = φ (e.tail.variation f) - φ (e.head.variation f) := by
  rcases e with ⟨a, b, weight, hw⟩
  cases a <;> cases b <;> simp [Wire.drop, Endpoint.variation, voltageTest]

noncomputable def clamp (lo hi x : ℝ) : ℝ := min (max x lo) hi

noncomputable def cutIndicator (t x : ℝ) : ℝ := if t < x then 1 else 0

theorem clamp_mono (lo hi : ℝ) : Monotone (clamp lo hi) :=
  fun _ _ h => min_le_min (max_le_max_right lo h) le_rfl

private theorem clamp_sub_le {lo hi x y : ℝ} (hxy : y ≤ x) :
    clamp lo hi x - clamp lo hi y ≤ x - y := by
  unfold clamp
  simp only [min_def, max_def]
  split_ifs <;> linarith

private theorem clamp_sub_sq_le_mul (lo hi x y : ℝ) :
    (clamp lo hi x - clamp lo hi y) ^ 2 ≤
      (x - y) * (clamp lo hi x - clamp lo hi y) := by
  rcases le_total y x with h | h
  · simpa only [pow_two] using
      mul_le_mul_of_nonneg_right (clamp_sub_le (lo := lo) (hi := hi) h) (sub_nonneg.mpr (clamp_mono lo hi h))
  · have hp := mul_le_mul_of_nonneg_right (clamp_sub_le (lo := lo) (hi := hi) h) (sub_nonneg.mpr (clamp_mono lo hi h))
    nlinarith only [hp]

theorem clamp_sq_drop_le (lo hi x y : ℝ) :
    (clamp lo hi x - clamp lo hi y) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total y x with h | h
  · exact pow_le_pow_left₀ (sub_nonneg.mpr (clamp_mono lo hi h)) (clamp_sub_le h) 2
  · have := pow_le_pow_left₀ (sub_nonneg.mpr (clamp_mono lo hi h))
      (clamp_sub_le (lo := lo) (hi := hi) h) 2
    nlinarith only [this]

/-- The energy of a clipped voltage is bounded by the corresponding
Euler pairing against the original voltage. -/
theorem clamp_energy_le_form [Fintype E] (G : Graph V E) (f : V → ℝ) (lo hi : ℝ) :
    variationEnergy G (voltageTest (clamp lo hi) f) ≤ form G f (voltageTest (clamp lo hi) f) := by
  apply Finset.sum_le_sum
  intro e _
  rw [Wire.drop_voltageTest, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (clamp_sub_sq_le_mul lo hi ((G e).tail.variation f) ((G e).head.variation f))
    (G e).weight_nonneg

/-- Clipping a unit-current voltage to an interval of width `hi - lo`
costs at most that width, including the weak and pinned wires. -/
theorem IsUnitCurrent.clamp_energy_le [Fintype E] {G : Graph V E} {a b : V} {f : V → ℝ}
    (h : IsUnitCurrent G a b f) {lo hi : ℝ} (hlo : lo ≤ hi) :
    variationEnergy G (voltageTest (clamp lo hi) f) ≤ hi - lo := by
  apply (clamp_energy_le_form G f lo hi).trans
  rw [show form G f (voltageTest (clamp lo hi) f) =
    voltageTest (clamp lo hi) f a - voltageTest (clamp lo hi) f b from h _]
  unfold voltageTest clamp
  have ha := min_le_right (max (f a) lo) hi
  have hb := le_min (le_max_right (f b) lo) hlo
  linarith

private theorem cutIndicator_mono (t : ℝ) : Monotone (cutIndicator t) := by
  intro x y h
  unfold cutIndicator
  split_ifs <;> linarith

private theorem cut_flux_nonneg (e : Wire V) (f : V → ℝ) (t : ℝ) :
    0 ≤ e.weight * e.drop f * e.drop (voltageTest (cutIndicator t) f) := by
  rw [mul_assoc, Wire.drop_voltageTest]
  apply mul_nonneg e.weight_nonneg
  unfold Wire.drop
  rcases le_total (e.tail.variation f) (e.head.variation f) with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (cutIndicator_mono t h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (cutIndicator_mono t h))

/-- Each edge current is bounded by the maximal current through a superlevel cut. -/
theorem wire_current_le_of_cut [Fintype E] {G : Graph V E} {f : V → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ t, form G f (voltageTest (cutIndicator t) f) ≤ B)
    (e : E) : (G e).weight * |(G e).drop f| ≤ B := by
  let x := (G e).tail.variation f
  let y := (G e).head.variation f
  let t := min x y
  let g := voltageTest (cutIndicator t) f
  have hsum : (G e).weight * (G e).drop f * (G e).drop g ≤ form G f g :=
    Finset.single_le_sum (s := Finset.univ) (fun i _ => cut_flux_nonneg (G i) f t)
      (Finset.mem_univ e)
  have hb : form G f g ≤ B := hcut t
  have htest : (G e).drop g = cutIndicator t x - cutIndicator t y :=
    (G e).drop_voltageTest _ _
  change (G e).weight * |x - y| ≤ B
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [htest, show t = x from min_eq_left hxy.le] at hsum
    simp only [cutIndicator, lt_irrefl, hxy, ite_false, ite_true] at hsum
    rw [abs_of_neg (sub_neg.mpr hxy)]
    change (G e).weight * (x - y) * (0 - 1) ≤ _ at hsum
    linarith only [hsum, hb]
  · simpa [hxy] using hB
  · rw [htest, show t = y from min_eq_right hxy.le] at hsum
    simp only [cutIndicator, lt_irrefl, hxy, ite_false, ite_true] at hsum
    rw [abs_of_pos (sub_pos.mpr hxy)]
    change (G e).weight * (x - y) * (1 - 0) ≤ _ at hsum
    linarith only [hsum, hb]

/-- No individual edge carries more than one unit of current. -/
theorem IsUnitCurrent.wire_current_le [Fintype E] {G : Graph V E} {a b : V} {f : V → ℝ}
    (h : IsUnitCurrent G a b f) (e : E) : (G e).weight * |(G e).drop f| ≤ 1 := by
  refine wire_current_le_of_cut zero_le_one (fun t => ?_) e
  rw [show form G f (voltageTest (cutIndicator t) f) =
    voltageTest (cutIndicator t) f a - voltageTest (cutIndicator t) f b from h _]
  simp only [voltageTest, cutIndicator]
  split_ifs <;> norm_num

/-- The two voltage estimates needed for ordinary-wire stopped traversals. -/
structure UnitVoltageBounds [Fintype E] (G : Graph V E) (f : V → ℝ) : Prop where
  clamp_energy_le : ∀ {lo hi : ℝ}, lo ≤ hi →
    variationEnergy G (voltageTest (clamp lo hi) f) ≤ hi - lo
  wire_current_le : ∀ e, (G e).weight * |(G e).drop f| ≤ 1

theorem IsUnitCurrent.voltageBounds [Fintype E] {G : Graph V E} {a b : V} {f : V → ℝ}
    (h : IsUnitCurrent G a b f) : UnitVoltageBounds G f :=
  ⟨h.clamp_energy_le, h.wire_current_le⟩

theorem groundResponse_voltageBounds [Fintype E] {G : Graph V E} {a : V} {f : V → ℝ}
    (h : IsResponse G (fun g => g a) f) : UnitVoltageBounds G f := by
  constructor
  · intro lo hi hlo
    apply (clamp_energy_le_form G f lo hi).trans
    rw [show form G f (voltageTest (clamp lo hi) f) =
      voltageTest (clamp lo hi) f a from h _]
    unfold voltageTest clamp
    have ha := min_le_right (max (f a) lo) hi
    have hg := le_min (le_max_right (0 : ℝ) lo) hlo
    linarith only [ha, hg]
  · intro e
    refine wire_current_le_of_cut zero_le_one (fun t => ?_) e
    rw [show form G f (voltageTest (cutIndicator t) f) =
      voltageTest (cutIndicator t) f a from h _]
    simp only [voltageTest, cutIndicator]
    split_ifs <;> norm_num

/-- Ground currents split the drop of the two-point current by linearity. -/
theorem split_ground_drop [Fintype E] {G : Graph V E} {a b : V} {f fa fb : V → ℝ}
    (hf : IsUnitCurrent G a b f)
    (ha : IsResponse G (fun g => g a) fa) (hb : IsResponse G (fun g => g b) fb) :
    variationEnergy G f = (fa a - fa b) + (fb b - fb a) := by
  have hA : form G fa f = f a := ha f
  have hB : form G fb f = f b := hb f
  rw [hf.energy_eq, ← hA, ← hB, form_symm G fa f, form_symm G fb f]
  rw [show form G f fa = fa a - fa b from hf fa, show form G f fb = fb a - fb b from hf fb]
  ring

theorem Wire.drop_neg (e : Wire V) (f : V → ℝ) : e.drop (-f) = -e.drop f := by
  rcases e with ⟨a, b, weight, hw⟩
  cases a <;> cases b <;> simp [Wire.drop, Endpoint.variation, Pi.neg_apply]
  ring

theorem form_neg_left [Fintype E] (G : Graph V E) (f g : V → ℝ) :
    form G (-f) g = -form G f g := by
  simp [form, Wire.drop_neg, ← Finset.sum_neg_distrib]

private theorem maximum_of_upper_clip [Fintype E] (G : Graph V E) (hG : IsGrounded G)
    {f : V → ℝ} {hi : ℝ} {x₀ : V} (hx₀ : f x₀ ≤ hi)
    (hform : ∀ U, hi ≤ U → form G f (voltageTest (clamp hi U) f) ≤ 0) :
    0 ≤ hi ∧ ∀ x, f x ≤ hi := by
  have hclip (U : ℝ) (hU : hi ≤ U) (x : V) : clamp hi U (f x) = clamp hi U 0 := by
    let g := voltageTest (clamp hi U) f
    have he : variationEnergy G g = 0 :=
      le_antisymm ((clamp_energy_le_form G f hi U).trans (hform U hU)) (variationEnergy_nonneg G g)
    have hg : g x = 0 := congrFun (hG g he) x
    exact sub_eq_zero.mp hg
  have h0 : 0 ≤ hi := by
    by_contra h
    have hneg : hi < 0 := lt_of_not_ge h
    have h := hclip 0 hneg.le x₀
    simp [clamp, max_eq_right hx₀, max_eq_left hneg.le, min_eq_left hneg.le] at h
    linarith
  refine ⟨h0, fun x => ?_⟩
  have h := hclip (max (f x) hi) (le_max_right _ _) x
  simp only [clamp, min_self, max_eq_right h0, min_eq_left (le_max_right (f x) hi)] at h
  exact (le_max_left _ _).trans_eq h

/-- A balanced two-source response on a grounded network attains its
global upper voltage at one of the positive ports, with ground included. -/
theorem two_source_maximum [Fintype E] (G : Graph V E) (hG : IsGrounded G)
    {f : V → ℝ} {a b c d : V} (hf : IsResponse G (fun g => g a + g b - g c - g d) f) :
    let hi := max (f a) (f b)
    0 ≤ hi ∧ ∀ x, f x ≤ hi := by
  let hi := max (f a) (f b)
  have hfa : f a ≤ hi := le_max_left _ _
  have hfb : f b ≤ hi := le_max_right _ _
  apply maximum_of_upper_clip G hG hfa
  intro U hU
  rw [hf]
  simp only [voltageTest, clamp, max_eq_right hfa, max_eq_right hfb, min_eq_left hU]
  have hc : hi ≤ min (max (f c) hi) U := le_min (le_max_right _ _) hU
  have hd : hi ≤ min (max (f d) hi) U := le_min (le_max_right _ _) hU
  linarith only [hc, hd]

theorem IsUnitCurrent.maximum [Fintype E] {G : Graph V E} (hG : IsGrounded G)
    {a b : V} {f : V → ℝ} (hf : IsUnitCurrent G a b f) : 0 ≤ f a ∧ ∀ x, f x ≤ f a := by
  apply maximum_of_upper_clip G hG (x₀ := a) (hi := f a) (le_refl _)
  intro U hU
  have h := hf (voltageTest (clamp (f a) U) f)
  change form G f (voltageTest (clamp (f a) U) f) = _ at h
  rw [h]
  simp only [voltageTest, clamp, max_self, min_eq_left hU]
  have hb : f a ≤ min (max (f b) (f a)) U := le_min (le_max_right _ _) hU
  linarith only [hb]

/-- Reciprocity and the maximum principle give the voltage estimate
used after a return to a small resistance ball. -/
theorem IsUnitCurrent.transfer_drop_le_resistance [Fintype E] {G : Graph V E}
    (hG : IsGrounded G) {y x b : V} {f g : V → ℝ}
    (hf : IsUnitCurrent G y x f) (hg : IsUnitCurrent G b x g) :
    f b - f x ≤ variationEnergy G g := by
  rw [← hf.reciprocity hg, hg.energy_eq]
  exact sub_le_sub_right ((hg.maximum hG).2 y) _


theorem variationEnergy_scale [Fintype E] (G : Graph V E) (g : V → ℝ) (c : ℝ) :
    variationEnergy G (fun x => c * g x) = c ^ 2 * variationEnergy G g := by
  unfold variationEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : (G e).drop (fun x => c * g x) = c * (G e).drop g := by
    rcases G e with ⟨a, b, weight, hw⟩
    cases a <;> cases b <;> simp [Wire.drop, Endpoint.variation, mul_sub]
  rw [he]
  ring

/-- The stopped-voltage test across a three-unit loss. Its energy bound
also holds after restricting the sum to ordinary wires, by nonnegativity. -/
theorem IsUnitCurrent.loss_three_trial [Fintype E] {G : Graph V E} {a b : V} {f : V → ℝ}
    (hf : IsUnitCurrent G a b f) (x : V) :
    let g := fun y => (1 / 3 : ℝ) * voltageTest (clamp (f x - 3) (f x)) f y
    (∀ y, f y ≤ f x - 3 → g x - g y = 1) ∧ variationEnergy G g ≤ 1 / 3 := by
  dsimp only
  constructor
  · intro y hy
    unfold voltageTest clamp
    rw [max_eq_left (show f x - 3 ≤ f x by linarith), min_self, max_eq_right hy,
      min_eq_left (show f x - 3 ≤ f x by linarith)]
    ring
  · rw [variationEnergy_scale]
    have h := hf.clamp_energy_le (lo := f x - 3) (hi := f x) (by linarith)
    linarith only [h]

end Lorentz.Network

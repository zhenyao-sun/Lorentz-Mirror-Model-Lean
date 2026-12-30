module

public import Lorentz.NetworkComparison

/-! Local four-port response. The output charges are nonnegative and can
therefore be summed before applying separate comparisons of the output laws. -/

@[expose] public section

namespace Lorentz.Network

noncomputable def responseCharge (Y r I J : ℝ) : ℝ :=
  Y * min (I ^ 2) (J ^ 2) + if r ≤ Y / 256 then Y * (I ^ 2 + J ^ 2) else 0

theorem responseCharge_nonneg {Y r I J : ℝ} (hY : 0 ≤ Y) :
    0 ≤ responseCharge Y r I J := by
  unfold responseCharge
  split <;> positivity

/-- Squared Euclidean step charge, with one resistance shared across
coordinates. The minimum is taken after adding the coordinate squares. -/
noncomputable def coordinateCharge [Fintype D] (Y r : ℝ) (I J : D → ℝ) : ℝ :=
  Y * min (∑ d, I d ^ 2) (∑ d, J d ^ 2) +
    if r ≤ Y / 256 then Y * ((∑ d, I d ^ 2) + (∑ d, J d ^ 2)) else 0

theorem sum_responseCharge_le [Fintype D] {Y r : ℝ} (hY : 0 ≤ Y) (I J : D → ℝ) :
    (∑ d, responseCharge Y r (I d) (J d)) ≤ coordinateCharge Y r I J := by
  have hm : (∑ d, min (I d ^ 2) (J d ^ 2)) ≤ min (∑ d, I d ^ 2) (∑ d, J d ^ 2) :=
    le_min (Finset.sum_le_sum fun d _ => min_le_left _ _)
      (Finset.sum_le_sum fun d _ => min_le_right _ _)
  have hh := mul_le_mul_of_nonneg_left hm hY
  unfold responseCharge coordinateCharge
  by_cases hr : r ≤ Y / 256
  · simp only [ite_eq_left hr, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hh]
  · simpa only [ite_eq_right hr, add_zero, ← Finset.mul_sum] using hh

private theorem sum_step_sq_le (I J : ℝ) :
    (I + J) ^ 2 ≤ 2 * (I - J) ^ 2 + 8 * min (I ^ 2) (J ^ 2) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), add_min]
  exact le_min (by nlinarith [sq_nonneg (3 * I - J)]) (by nlinarith [sq_nonneg (I - 3 * J)])

/-- The case split that turns the two individual response bounds into
a sum of two nonnegative charges. The transfer estimate is used only when
the second output resistance exceeds the threshold. -/
theorem two_output_charge {K S A₁ A₂ Y r₁ r₂ I₁ J₁ I₂ J₂ : ℝ}
    (hK : 0 ≤ K) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hY : 0 ≤ Y)
    (h₁ : S ≤ K * (A₁ + Y * (I₁ + J₁) ^ 2))
    (h₂ : S ≤ K * (A₂ + Y * (I₂ + J₂) ^ 2))
    (htransfer : r₂ * (I₁ - J₁) ^ 2 ≤ K * (A₁ + A₂)) :
    S ≤ K * (9 + 512 * K) *
      (A₁ + A₂ + responseCharge Y r₁ I₁ J₁ + responseCharge Y r₂ I₂ J₂) := by
  let C₁ := responseCharge Y r₁ I₁ J₁
  let C₂ := responseCharge Y r₂ I₂ J₂
  have hC₁ : 0 ≤ C₁ := responseCharge_nonneg hY
  have hC₂ : 0 ≤ C₂ := responseCharge_nonneg hY
  have htotal : 0 ≤ A₁ + A₂ + C₁ + C₂ := by linarith
  change S ≤ K * (9 + 512 * K) * (A₁ + A₂ + C₁ + C₂)
  rw [mul_assoc]
  by_cases hr : r₂ ≤ Y / 256
  · apply h₂.trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hcharge : Y * (I₂ ^ 2 + J₂ ^ 2) ≤ C₂ := by
      simp only [C₂, responseCharge, ite_eq_left hr]
      have := mul_nonneg hY (le_min (sq_nonneg I₂) (sq_nonneg J₂))
      linarith
    have hsum := mul_le_mul_of_nonneg_left
      (show (I₂ + J₂) ^ 2 ≤ 2 * (I₂ ^ 2 + J₂ ^ 2) by
        nlinarith [sq_nonneg (I₂ - J₂)]) hY
    have hextra := mul_nonneg hK htotal
    nlinarith only [hsum, hcharge, hextra, hA₁, hA₂, hC₁, hC₂]
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hK
    have hlarge : Y ≤ 256 * r₂ := by linarith
    have hdiff := (mul_le_mul_of_nonneg_right hlarge (sq_nonneg (I₁ - J₁))).trans
      (show 256 * r₂ * (I₁ - J₁) ^ 2 ≤ 256 * (K * (A₁ + A₂)) by
        linarith only [htransfer])
    have hmin : Y * min (I₁ ^ 2) (J₁ ^ 2) ≤ C₁ := by
      unfold C₁ responseCharge
      split <;> have := mul_nonneg hY (add_nonneg (sq_nonneg I₁) (sq_nonneg J₁)) <;> linarith
    have hsum := mul_le_mul_of_nonneg_left (sum_step_sq_le I₁ J₁) hY
    have hextra := mul_nonneg hK (add_nonneg hC₁ hC₂)
    nlinarith only [hdiff, hmin, hsum, hextra, hA₁, hA₂, hC₁, hC₂]

/-- Ordered names for the ports of the two-edge replacement. Their vertices
may coincide, and each displayed wire still has its own name. -/
structure FourPorts (V : Type*) where
  a : V
  b : V
  c : V
  d : V

def Wire.unit (a b : V) : Wire V := ⟨.free a, .free b, 1, zero_le_one⟩

namespace FourPorts

variable {V E : Type*} [Fintype E]

/-- Wire pairs (ab,cd), (ac,bd), and (ad,bc). -/
def wires (p : FourPorts V) (q : Fin 3) : Graph V (Fin 2) :=
  ![![Wire.unit p.a p.b, Wire.unit p.c p.d],
    ![Wire.unit p.a p.c, Wire.unit p.b p.d],
    ![Wire.unit p.a p.d, Wire.unit p.b p.c]] q

def graph (p : FourPorts V) (C : Graph V E) (q : Fin 3) : Graph V (E ⊕ Fin 2) :=
  C.join (p.wires q)

def gap (p : FourPorts V) (u : V → ℝ) : ℝ := u p.a - u p.b

def I (p : FourPorts V) (q : Fin 3) (u : V → ℝ) : ℝ := (p.wires q 0).step u

def J (p : FourPorts V) (q : Fin 3) (u : V → ℝ) : ℝ := (p.wires q 1).step u

def portBudget (p : FourPorts V) (q : Fin 3) (u : V → ℝ) : ℝ :=
  p.I q u ^ 2 + p.J q u ^ 2 + p.gap u ^ 2

@[simp] theorem I_one (p : FourPorts V) (u : V → ℝ) : p.I 1 u = u p.a - u p.c := rfl
@[simp] theorem J_one (p : FourPorts V) (u : V → ℝ) : p.J 1 u = u p.b - u p.d := rfl
@[simp] theorem I_two (p : FourPorts V) (u : V → ℝ) : p.I 2 u = u p.a - u p.d := rfl
@[simp] theorem J_two (p : FourPorts V) (u : V → ℝ) : p.J 2 u = u p.b - u p.c := rfl

theorem response_between_outputs (p : FourPorts V) (C : Graph V E)
    {u₁ u₂ : V → ℝ} (h₁ : IsHarmonic (p.graph C 1) u₁)
    (h₂ : IsHarmonic (p.graph C 2) u₂) (f : V → ℝ) :
    form (p.graph C 2) (fun x => u₂ x - u₁ x) f =
      (p.I 1 u₁ - p.J 1 u₁) * p.gap f + p.gap u₁ * (p.J 2 f - p.I 2 f) := by
  rw [graph, comparison_identity C (p.wires 1) (p.wires 2) h₁ h₂]
  simp [firstVariation, Fin.sum_univ_two, wires, Wire.unit, Wire.step, Wire.drop,
    Endpoint.label, Endpoint.variation, gap]
  ring

private theorem output_two_variation_le (p : FourPorts V) (C : Graph V E) (f : V → ℝ) :
    p.I 2 f ^ 2 + p.J 2 f ^ 2 ≤ variationEnergy (p.graph C 2) f := by
  rw [graph, variationEnergy_join]
  have h : variationEnergy (p.wires 2) f = p.I 2 f ^ 2 + p.J 2 f ^ 2 := by
    simp [variationEnergy, Fin.sum_univ_two, wires, Wire.unit, Wire.drop, Endpoint.variation]
  rw [h]
  linarith [variationEnergy_nonneg C f]

theorem output_correction_energy (p : FourPorts V) (C : Graph V E)
    {u₁ u₂ : V → ℝ} (h₁ : IsHarmonic (p.graph C 1) u₁)
    (h₂ : IsHarmonic (p.graph C 2) u₂) :
    variationEnergy (p.graph C 2) (fun x => u₂ x - u₁ x) ≤
      8 * (p.portBudget 1 u₁ + p.portBudget 2 u₂) := by
  let w : V → ℝ := fun x => u₂ x - u₁ x
  have h := p.response_between_outputs C h₁ h₂ w
  rw [form_self, show p.gap w = p.gap u₂ - p.gap u₁ by unfold gap w; ring,
    show p.J 2 w - p.I 2 w =
      (p.J 2 u₂ - p.I 2 u₂) - (p.I 1 u₁ - p.J 1 u₁) + 2 * p.gap u₁ by
      simp [w, gap]; ring] at h
  change variationEnergy (p.graph C 2) w ≤ _
  rw [h]
  unfold portBudget
  let D := p.I 1 u₁ - p.J 1 u₁
  let Q := p.J 2 u₂ - p.I 2 u₂
  let g₁ := p.gap u₁
  let g₂ := p.gap u₂
  change D * (g₂ - g₁) + g₁ * (Q - D + 2 * g₁) ≤ _
  calc
    _ ≤ 3 / 2 * D ^ 2 + 7 / 2 * g₁ ^ 2 + (g₂ ^ 2 + Q ^ 2) / 2 := by
      nlinarith only [sq_nonneg (D - g₂), sq_nonneg (D + g₁), sq_nonneg (g₁ - Q)]
    _ ≤ _ := by
      unfold D Q g₁ g₂
      nlinarith only [sq_nonneg (p.I 1 u₁ + p.J 1 u₁), sq_nonneg (p.J 2 u₂ + p.I 2 u₂),
        sq_nonneg (p.I 1 u₁), sq_nonneg (p.J 1 u₁), sq_nonneg (p.I 2 u₂),
        sq_nonneg (p.J 2 u₂), sq_nonneg (p.gap u₁), sq_nonneg (p.gap u₂)]

/-- Testing the change of output against the unit current controls the
difference of the two old port steps at the resistance scale. -/
theorem output_transfer (p : FourPorts V) (C : Graph V E)
    {u₁ u₂ f : V → ℝ} (h₁ : IsHarmonic (p.graph C 1) u₁)
    (h₂ : IsHarmonic (p.graph C 2) u₂) (hf : IsUnitCurrent (p.graph C 2) p.a p.b f) :
    p.gap f * (p.I 1 u₁ - p.J 1 u₁) ^ 2 ≤
      20 * (p.portBudget 1 u₁ + p.portBudget 2 u₂) := by
  let w : V → ℝ := fun x => u₂ x - u₁ x
  let X := variationEnergy (p.graph C 2) w
  let r := p.gap f
  let D := p.I 1 u₁ - p.J 1 u₁
  let g := p.gap u₁
  let B := p.portBudget 1 u₁ + p.portBudget 2 u₂
  have hr : variationEnergy (p.graph C 2) f = r := hf.energy_eq
  have hr₀ : 0 ≤ r := hr ▸ variationEnergy_nonneg (p.graph C 2) f
  have hB : 0 ≤ B := by unfold B portBudget; positivity
  have hg : g ^ 2 ≤ B := by
    unfold g B portBudget
    nlinarith only [sq_nonneg (p.I 1 u₁), sq_nonneg (p.J 1 u₁),
      sq_nonneg (p.I 2 u₂), sq_nonneg (p.J 2 u₂), sq_nonneg (p.gap u₂)]
  have hX : X ≤ 8 * B := p.output_correction_energy C h₁ h₂
  change r * D ^ 2 ≤ 20 * B
  by_cases hp : 0 < r
  · have hform := form_sq_le (p.graph C 2) w f
    rw [hr] at hform
    change _ ≤ X * r at hform
    have hstep := p.output_two_variation_le C f
    rw [hr] at hstep
    have hdiff : (p.J 2 f - p.I 2 f) ^ 2 ≤ 2 * r := by
      nlinarith only [hstep, sq_nonneg (p.J 2 f + p.I 2 f)]
    have herr := mul_le_mul_of_nonneg_left hdiff (sq_nonneg g)
    have hid := p.response_between_outputs C h₁ h₂ f
    change form (p.graph C 2) w f = D * r + g * (p.J 2 f - p.I 2 f) at hid
    have hsq : (D * r) ^ 2 ≤ (2 * X + 4 * g ^ 2) * r := by
      calc
        _ = (form (p.graph C 2) w f - g * (p.J 2 f - p.I 2 f)) ^ 2 := by rw [hid]; ring
        _ ≤ 2 * (form (p.graph C 2) w f ^ 2 + (g * (p.J 2 f - p.I 2 f)) ^ 2) := by
          nlinarith [sq_nonneg (form (p.graph C 2) w f + g * (p.J 2 f - p.I 2 f))]
        _ ≤ _ := by nlinarith only [hform, herr]
    have hbnd : r * D ^ 2 ≤ 2 * X + 4 * g ^ 2 :=
      le_of_mul_le_mul_right (by nlinarith only [hsq]) hp
    linarith only [hbnd, hX, hg]
  · have hz : r = 0 := le_antisymm (le_of_not_gt hp) hr₀
    simp only [hz, zero_mul]
    positivity

def centeredLoad (p : FourPorts V) (f : V → ℝ) : ℝ :=
  f p.a + f p.b - f p.c - f p.d

def innerGap (p : FourPorts V) (f : V → ℝ) : ℝ := f p.c - f p.d

def outputSign (q : Fin 3) : ℝ := if q = 1 then 1 else -1

theorem old_response (p : FourPorts V) (C : Graph V E) {q : Fin 3} (hq : q ≠ 0)
    {u₀ u : V → ℝ} (h₀ : IsHarmonic (p.graph C 0) u₀)
    (hu : IsHarmonic (p.graph C q) u) (f : V → ℝ) :
    form (p.graph C 0) (fun x => u₀ x - u x) f =
      (p.I q u + p.J q u) / 2 * p.centeredLoad f +
      ((p.I q u - p.J q u) / 2 - p.gap u) * (p.gap f + outputSign q * p.innerGap f) := by
  rw [graph, comparison_identity C (p.wires q) (p.wires 0) hu h₀]
  fin_cases q
  · exact (hq rfl).elim
  all_goals
    simp [firstVariation, Fin.sum_univ_two, wires, Wire.unit, Wire.step, Wire.drop,
      Endpoint.label, Endpoint.variation, centeredLoad, gap, innerGap, outputSign]
    ring

private theorem form_scalar_sub (G : Graph V E) (a b f : V → ℝ) (t : ℝ) :
    form G (fun x => a x - t * b x) f = form G a f - t * form G b f := by
  unfold form
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [(G e).drop_sub]
  have ht : (G e).drop (fun x => t * b x) = t * (G e).drop b := by
    rcases G e with ⟨ea, eb, weight, hw⟩
    cases ea <;> cases eb <;> simp [Wire.drop, Endpoint.variation, mul_sub]
  rw [ht]
  ring

/-- Removing the common source response leaves only loads on the two
old edges, whose own energy bounds the remaining response. -/
theorem residual_energy_le (p : FourPorts V) (C : Graph V E) {q : Fin 3} (hq : q ≠ 0)
    {u₀ u v : V → ℝ} (h₀ : IsHarmonic (p.graph C 0) u₀)
    (hu : IsHarmonic (p.graph C q) u)
    (hv : IsResponse (p.graph C 0) p.centeredLoad v) :
    variationEnergy (p.graph C 0) (fun x => (u₀ x - u x) - (p.I q u + p.J q u) / 2 * v x) ≤
      4 * p.portBudget q u := by
  let t := (p.I q u + p.J q u) / 2
  let w : V → ℝ := fun x => (u₀ x - u x) - t * v x
  let X := variationEnergy (p.graph C 0) w
  let Z := (p.I q u - p.J q u) / 2 - p.gap u
  have hX : 0 ≤ X := variationEnergy_nonneg _ _
  have hB : 0 ≤ p.portBudget q u := by unfold portBudget; positivity
  have hE : p.gap w ^ 2 + p.innerGap w ^ 2 ≤ X := by
    unfold X
    rw [graph, variationEnergy_join]
    have h : variationEnergy (p.wires 0) w = p.gap w ^ 2 + p.innerGap w ^ 2 := by
      simp [variationEnergy, Fin.sum_univ_two, wires, Wire.unit, Wire.drop,
        Endpoint.variation, gap, innerGap]
    rw [h]
    linarith [variationEnergy_nonneg C w]
  have heq : X = Z * (p.gap w + outputSign q * p.innerGap w) := by
    unfold X
    rw [← form_self]
    change form (p.graph C 0) (fun x => (u₀ x - u x) - t * v x) w = _
    rw [form_scalar_sub, hv w, p.old_response C hq h₀ hu]
    unfold Z t
    ring
  have hZ : Z ^ 2 ≤ 2 * p.portBudget q u := by
    unfold Z portBudget
    nlinarith only [sq_nonneg (p.I q u + p.J q u),
      sq_nonneg ((p.I q u - p.J q u) / 2 + p.gap u),
      sq_nonneg (p.I q u), sq_nonneg (p.J q u)]
  have hW : (p.gap w + outputSign q * p.innerGap w) ^ 2 ≤ 2 * X := by
    by_cases h : q = 1
    · simp [outputSign, h]
      nlinarith only [hE, sq_nonneg (p.gap w - p.innerGap w)]
    · simp [outputSign, h]
      nlinarith only [hE, sq_nonneg (p.gap w + p.innerGap w)]
  change X ≤ 4 * p.portBudget q u
  by_cases hp : 0 < X
  · apply le_of_mul_le_mul_right _ hp
    have hmul := mul_le_mul hZ hW (sq_nonneg _) (mul_nonneg (by norm_num) hB)
    calc
      X * X = Z ^ 2 * (p.gap w + outputSign q * p.innerGap w) ^ 2 := by
        rw [heq]; ring
      _ ≤ _ := by linarith only [hmul]
  · have hz : X = 0 := le_antisymm (le_of_not_gt hp) hX
    rw [hz]
    positivity

/-- One output controls the old incidence star through its trial energy,
its port budget, and the response of the centered source. -/
theorem single_output_star (p : FourPorts V) (C : Graph V E) {q : Fin 3} (hq : q ≠ 0)
    {u₀ u v : V → ℝ} (h₀ : IsHarmonic (p.graph C 0) u₀)
    (hu : IsHarmonic (p.graph C q) u)
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (S : Finset (Incidence (E ⊕ Fin 2))) (hS : ∀ i ∈ S, (p.graph C 0 i.1).weight = 1)
    {A : ℝ} (hA : incidenceEnergy (p.graph C 0) S u + p.portBudget q u ≤ A) :
    incidenceEnergy (p.graph C 0) S u₀ ≤ 24 * (A +
      incidenceVariation (p.graph C 0) S v * (p.I q u + p.J q u) ^ 2) := by
  let t := (p.I q u + p.J q u) / 2
  let w : V → ℝ := fun x => (u₀ x - u x) - t * v x
  have hdecomp : (fun x => u x + t * v x + w x) = u₀ := by ext x; dsimp [w]; ring
  have h := incidenceEnergy_decompose (p.graph C 0) S u v w t
  rw [hdecomp] at h
  have hw := (incidenceVariation_le (p.graph C 0) S hS w).trans
    (mul_le_mul_of_nonneg_left (p.residual_energy_le C hq h₀ hu hv) (by norm_num : (0 : ℝ) ≤ 2))
  have hU := incidenceEnergy_nonneg (p.graph C 0) S u
  have hY := incidenceEnergy_nonneg (homogeneous (p.graph C 0)) S v
  change 0 ≤ incidenceVariation (p.graph C 0) S v at hY
  have hyt := mul_nonneg hY (sq_nonneg (p.I q u + p.J q u))
  unfold t at h
  nlinarith only [h, hw, hA, hU, hyt]

/-- Four-port inequality on a set of old directed incidences. An output's
budget must dominate its port budget plus the old star evaluated on the
output's labels. -/
theorem two_output_star (p : FourPorts V) (C : Graph V E)
    {u₀ u₁ u₂ v f₁ f₂ : V → ℝ}
    (h₀ : IsHarmonic (p.graph C 0) u₀)
    (h₁ : IsHarmonic (p.graph C 1) u₁) (h₂ : IsHarmonic (p.graph C 2) u₂)
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (hf₂ : IsUnitCurrent (p.graph C 2) p.a p.b f₂)
    (S : Finset (Incidence (E ⊕ Fin 2))) (hS : ∀ i ∈ S, (p.graph C 0 i.1).weight = 1)
    {A₁ A₂ : ℝ}
    (hA₁ : incidenceEnergy (p.graph C 0) S u₁ + p.portBudget 1 u₁ ≤ A₁)
    (hA₂ : incidenceEnergy (p.graph C 0) S u₂ + p.portBudget 2 u₂ ≤ A₂) :
    let Y := incidenceVariation (p.graph C 0) S v
    incidenceEnergy (p.graph C 0) S u₀ ≤ 295128 *
      (A₁ + A₂ + responseCharge Y (p.gap f₁) (p.I 1 u₁) (p.J 1 u₁) +
        responseCharge Y (p.gap f₂) (p.I 2 u₂) (p.J 2 u₂)) := by
  dsimp only
  have hN₁ := incidenceEnergy_nonneg (p.graph C 0) S u₁
  have hN₂ := incidenceEnergy_nonneg (p.graph C 0) S u₂
  have hP₁ : 0 ≤ p.portBudget 1 u₁ := by unfold portBudget; positivity
  have hP₂ : 0 ≤ p.portBudget 2 u₂ := by unfold portBudget; positivity
  have hA₁' : 0 ≤ A₁ := by linarith
  have hA₂' : 0 ≤ A₂ := by linarith
  have ht := p.output_transfer C h₁ h₂ hf₂
  have ht' : p.gap f₂ * (p.I 1 u₁ - p.J 1 u₁) ^ 2 ≤ 24 * (A₁ + A₂) := by
    linarith only [ht, hA₁, hA₂, hN₁, hN₂, hA₁', hA₂']
  have hh₁ := p.single_output_star C (q := 1) (by decide) h₀ h₁ hv S hS hA₁
  have hh₂ := p.single_output_star C (q := 2) (by decide) h₀ h₂ hv S hS hA₂
  have hy : 0 ≤ incidenceVariation (p.graph C 0) S v :=
    incidenceEnergy_nonneg (homogeneous (p.graph C 0)) S v
  simpa only [show (24 : ℝ) * (9 + 512 * 24) = 295128 by norm_num] using
    two_output_charge (Y := incidenceVariation (p.graph C 0) S v) (r₁ := p.gap f₁) (by norm_num : (0 : ℝ) ≤ 24) hA₁' hA₂' hy hh₁ hh₂ ht'

def commonEmbedding : Incidence E ↪ Incidence (E ⊕ Fin 2) where
  toFun i := (Sum.inl i.1, i.2)
  inj' := by rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h

def portEmbedding : Incidence (Fin 2) ↪ Incidence (E ⊕ Fin 2) where
  toFun i := (Sum.inr i.1, i.2)
  inj' := by rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h

/-- An arc keeps its exterior incidences. The incidences of the two rewired
edges are selected separately in each version of the graph. -/
def arcIncidences (common : Finset (Incidence E)) (ports : Finset (Incidence (Fin 2))) :
    Finset (Incidence (E ⊕ Fin 2)) :=
  (common.map commonEmbedding).disjUnion (ports.map portEmbedding) (by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨⟨a, aDir⟩, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨⟨b, bDir⟩, _, h⟩ := Finset.mem_map.mp hj
    change (Sum.inr b, bDir) = (Sum.inl a, aDir) at h
    cases h)

omit [Fintype E] in
theorem arcIncidences_energy (p : FourPorts V) (C : Graph V E) (q : Fin 3)
    (common : Finset (Incidence E)) (ports : Finset (Incidence (Fin 2))) (u : V → ℝ) :
    incidenceEnergy (p.graph C q) (arcIncidences common ports) u =
      incidenceEnergy C common u + incidenceEnergy (p.wires q) ports u := by
  unfold incidenceEnergy arcIncidences
  rw [Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  rfl

omit [Fintype E] in
theorem arcIncidences_unit (p : FourPorts V) (C : Graph V E) (q : Fin 3)
    {common : Finset (Incidence E)} {ports : Finset (Incidence (Fin 2))}
    (hc : ∀ i ∈ common, (C i.1).weight = 1) :
    ∀ i ∈ arcIncidences common ports, (p.graph C q i.1).weight = 1 := by
  intro i hi
  rw [arcIncidences, Finset.mem_disjUnion] at hi
  rcases hi with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
    exact hc j hj
  · obtain ⟨⟨j, _⟩, _, rfl⟩ := Finset.mem_map.mp h
    fin_cases q <;> fin_cases j <;> rfl

private theorem old_portEnergy_le (p : FourPorts V) {q : Fin 3} (hq : q ≠ 0)
    (ports : Finset (Incidence (Fin 2))) (u : V → ℝ) :
    incidenceEnergy (p.wires 0) ports u ≤ 8 * p.portBudget q u := by
  have hu : ∀ i ∈ ports, (p.wires 0 i.1).weight = 1 := by
    rintro ⟨j, _⟩ _
    fin_cases j <;> rfl
  apply (incidenceEnergy_le (p.wires 0) ports hu u).trans
  have he : energy (p.wires 0) u = p.gap u ^ 2 + p.innerGap u ^ 2 := by
    simp [energy, wires, Fin.sum_univ_two, Wire.unit, Wire.step, Endpoint.label, gap, innerGap]
  rw [he]
  have hdiff : p.innerGap u ^ 2 ≤ 4 * p.I q u ^ 2 + 4 * p.J q u ^ 2 + 2 * p.gap u ^ 2 := by
    have h (a b c : ℝ) : (a - b + c) ^ 2 ≤ 4 * b ^ 2 + 4 * c ^ 2 + 2 * a ^ 2 := by
      nlinarith only [sq_nonneg (a + b - c), sq_nonneg (b + c)]
    fin_cases q
    · exact (hq rfl).elim
    · have hgap : p.innerGap u = p.gap u - p.I 1 u + p.J 1 u := by
        simp [innerGap, gap]
      rw [hgap]
      exact h _ _ _
    · have hgap : p.innerGap u = -p.gap u - p.J 2 u + p.I 2 u := by
        simp [innerGap, gap]
      rw [hgap]
      change _ ≤ 4 * p.I 2 u ^ 2 + 4 * p.J 2 u ^ 2 + 2 * p.gap u ^ 2
      nlinarith only [h (-p.gap u) (p.J 2 u) (p.I 2 u)]
  unfold portBudget
  linarith only [hdiff, sq_nonneg (p.gap u)]

private theorem output_portEnergy_ge (p : FourPorts V) (q : Fin 3)
    {ports : Finset (Incidence (Fin 2))}
    (ha : (0, false) ∈ ports) (hb : (1, false) ∈ ports) (u : V → ℝ) :
    p.I q u ^ 2 + p.J q u ^ 2 ≤ incidenceEnergy (p.wires q) ports u := by
  classical
  have hsub : ({(0, false), (1, false)} : Finset (Incidence (Fin 2))) ⊆ ports := by
    simp [Finset.insert_subset_iff, ha, hb]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => directedStep (p.wires q) u i ^ 2) (fun i _ _ => sq_nonneg _)
  have hne : (0, false) ≠ ((1 : Fin 2), false) := by decide
  simpa [incidenceEnergy, Finset.sum_insert, hne, directedStep, I, J] using hle

omit [Fintype E] in
/-- The old star at the output labels is bounded by the output star and its
endpoint gap. Each outgoing displayed wire occurs at its named tail. -/
theorem arc_budget (p : FourPorts V) (C : Graph V E) {q : Fin 3} (hq : q ≠ 0)
    (common : Finset (Incidence E)) (old new : Finset (Incidence (Fin 2)))
    (ha : (0, false) ∈ new) (hb : (1, false) ∈ new) (u : V → ℝ) :
    incidenceEnergy (p.graph C 0) (arcIncidences common old) u + p.portBudget q u ≤
      9 * (incidenceEnergy (p.graph C q) (arcIncidences common new) u + p.gap u ^ 2) := by
  rw [p.arcIncidences_energy, p.arcIncidences_energy]
  have hOld := p.old_portEnergy_le hq old u
  have hNew := p.output_portEnergy_ge q ha hb u
  have hcommon := incidenceEnergy_nonneg C common u
  unfold portBudget at hOld ⊢
  linarith only [hOld, hNew, hcommon]

/-- The two-output inequality with each budget equal to the output arc
star plus its squared endpoint gap. Both charges are included separately. -/
theorem two_output_arc (p : FourPorts V) (C : Graph V E)
    {u₀ u₁ u₂ v f₁ f₂ : V → ℝ}
    (h₀ : IsHarmonic (p.graph C 0) u₀)
    (h₁ : IsHarmonic (p.graph C 1) u₁) (h₂ : IsHarmonic (p.graph C 2) u₂)
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (hf₁ : IsUnitCurrent (p.graph C 1) p.a p.b f₁)
    (hf₂ : IsUnitCurrent (p.graph C 2) p.a p.b f₂)
    (common : Finset (Incidence E)) (old new₁ new₂ : Finset (Incidence (Fin 2)))
    (hc : ∀ i ∈ common, (C i.1).weight = 1)
    (ha₁ : (0, false) ∈ new₁) (hb₁ : (1, false) ∈ new₁)
    (ha₂ : (0, false) ∈ new₂) (hb₂ : (1, false) ∈ new₂) :
    let S := arcIncidences common old
    let A₁ := incidenceEnergy (p.graph C 1) (arcIncidences common new₁) u₁ + p.gap u₁ ^ 2
    let A₂ := incidenceEnergy (p.graph C 2) (arcIncidences common new₂) u₂ + p.gap u₂ ^ 2
    let Y := incidenceVariation (p.graph C 0) S v
    incidenceEnergy (p.graph C 0) S u₀ ≤ 2656152 *
      (A₁ + A₂ + responseCharge Y (variationEnergy (p.graph C 1) f₁) (p.I 1 u₁) (p.J 1 u₁) +
        responseCharge Y (variationEnergy (p.graph C 2) f₂) (p.I 2 u₂) (p.J 2 u₂)) := by
  dsimp only
  rw [hf₁.energy_eq, hf₂.energy_eq]
  change _ ≤ 2656152 * (_ + _ + responseCharge _ (p.gap f₁) _ _ +
    responseCharge _ (p.gap f₂) _ _)
  let S : Finset (Incidence (E ⊕ Fin 2)) := arcIncidences common old
  have h := p.two_output_star C (f₁ := f₁) h₀ h₁ h₂ hv hf₂ S
    (p.arcIncidences_unit C 0 hc) (p.arc_budget C (q := 1) (by decide) common old new₁ ha₁ hb₁ u₁)
    (p.arc_budget C (q := 2) (by decide) common old new₂ ha₂ hb₂ u₂)
  have hy := incidenceEnergy_nonneg (homogeneous (p.graph C 0)) S v
  change 0 ≤ incidenceVariation (p.graph C 0) S v at hy
  have hn₁ := responseCharge_nonneg (r := p.gap f₁) (I := p.I 1 u₁) (J := p.J 1 u₁) hy
  have hn₂ := responseCharge_nonneg (r := p.gap f₂) (I := p.I 2 u₂) (J := p.J 2 u₂) hy
  dsimp only at h
  linarith only [h, hn₁, hn₂]

/-- The arc inequality for a finite number of Euclidean coordinates,
with the common scalar response and resistance tests used in every
coordinate. -/
theorem two_output_arc_coordinates [Fintype D] (p : FourPorts V) (C : Graph V E)
    {u₀ u₁ u₂ : D → V → ℝ} {v f₁ f₂ : V → ℝ}
    (h₀ : ∀ d, IsHarmonic (p.graph C 0) (u₀ d))
    (h₁ : ∀ d, IsHarmonic (p.graph C 1) (u₁ d))
    (h₂ : ∀ d, IsHarmonic (p.graph C 2) (u₂ d))
    (hv : IsResponse (p.graph C 0) p.centeredLoad v)
    (hf₁ : IsUnitCurrent (p.graph C 1) p.a p.b f₁)
    (hf₂ : IsUnitCurrent (p.graph C 2) p.a p.b f₂)
    (common : Finset (Incidence E)) (old new₁ new₂ : Finset (Incidence (Fin 2)))
    (hc : ∀ i ∈ common, (C i.1).weight = 1)
    (ha₁ : (0, false) ∈ new₁) (hb₁ : (1, false) ∈ new₁)
    (ha₂ : (0, false) ∈ new₂) (hb₂ : (1, false) ∈ new₂) :
    let S := arcIncidences common old
    let Y := incidenceVariation (p.graph C 0) S v
    let A₁ := ∑ d, (incidenceEnergy (p.graph C 1) (arcIncidences common new₁) (u₁ d) +
      p.gap (u₁ d) ^ 2)
    let A₂ := ∑ d, (incidenceEnergy (p.graph C 2) (arcIncidences common new₂) (u₂ d) +
      p.gap (u₂ d) ^ 2)
    (∑ d, incidenceEnergy (p.graph C 0) S (u₀ d)) ≤ 2656152 * (
      A₁ + A₂ +
        coordinateCharge Y (variationEnergy (p.graph C 1) f₁) (p.I 1 ∘ u₁) (p.J 1 ∘ u₁) +
        coordinateCharge Y (variationEnergy (p.graph C 2) f₂) (p.I 2 ∘ u₂) (p.J 2 ∘ u₂)) := by
  dsimp only
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun d _ =>
    p.two_output_arc C (h₀ d) (h₁ d) (h₂ d) hv hf₁ hf₂ common old new₁ new₂ hc ha₁ hb₁ ha₂ hb₂)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum ⊢
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2656152)
  have hy : 0 ≤ incidenceVariation (p.graph C 0) (arcIncidences common old) v :=
    incidenceEnergy_nonneg _ _ _
  have hR₁ := sum_responseCharge_le (r := variationEnergy (p.graph C 1) f₁) hy
    (p.I 1 ∘ u₁) (p.J 1 ∘ u₁)
  have hR₂ := sum_responseCharge_le (r := variationEnergy (p.graph C 2) f₂) hy
    (p.I 2 ∘ u₂) (p.J 2 ∘ u₂)
  simp only [Function.comp_apply] at hR₁ hR₂
  linarith only [hR₁, hR₂]

end FourPorts

end Lorentz.Network

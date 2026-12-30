module

public import Lorentz.Transport.ResponseArc

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire Network.PhysicalEnergy

variable {inside active : Finset Vertex}

noncomputable def responseBinScale (b : ℕ) : ℝ := 2048 * (2 : ℝ) ^ b

private theorem exists_responseBin {Y : ℝ} (hY : 2048 < Y) {B : ℕ}
    (hB : Y ≤ responseBinScale B) :
    ∃ b : Fin B, responseBinScale b.val ≤ Y ∧ Y ≤ 2 * responseBinScale b.val := by
  have hstep (b : ℕ) : responseBinScale (b + 1) = 2 * responseBinScale b := by
    unfold responseBinScale
    rw [pow_succ]
    ring
  have hB₀ : 0 < B := by
    by_contra! hn
    rw [show B = 0 by omega, responseBinScale, pow_zero, mul_one] at hB
    exact hY.not_ge hB
  have hx : ∃ b, Y ≤ 2 * responseBinScale b :=
    ⟨B - 1, by rw [← hstep, Nat.sub_add_cancel hB₀]; exact hB⟩
  let b := Nat.find hx
  have hlt : b < B := by
    have hmin := Nat.find_min' hx (show Y ≤ 2 * responseBinScale (B - 1) by
      rw [← hstep, Nat.sub_add_cancel hB₀]
      exact hB)
    omega
  refine ⟨⟨b,hlt⟩, ?_, Nat.find_spec hx⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · simpa [hb, responseBinScale] using hY.le
  · have hn := Nat.find_min hx (show b - 1 < Nat.find hx by omega)
    rw [← hstep, Nat.sub_add_cancel hb] at hn
    exact (not_le.mp hn).le

private theorem responseMultiplicity_sum_le {I J : Type*} [Fintype I] [DecidableEq I]
    (S : Finset J) (entry : J → I) (cost : I → ℝ) (hc : ∀ i, 0 ≤ cost i) (K : ℕ)
    (hK : ∀ i, (S.filter (fun j ↦ entry j = i)).card ≤ K) :
    (∑ j ∈ S, cost (entry j)) ≤ K * ∑ i, cost i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun j (_ : j ∈ S) ↦ Finset.mem_univ (entry j)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ((S.filter fun j ↦ entry j = i).card : ℝ) * cost i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hK i) (hc i)

noncomputable def responseEnvelopeCharge (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (n B : ℕ) (d : Incidence (Wires inside active ω)) (b : Fin B)
    (color : ExposedVertex inside active → Fin 3) : ℝ :=
  responseStartCost geo axis ω d * (4 * responseBinScale b.val) *
      eventWeight (physicalResponseEvent geo axis ω hweak d n (responseBinScale b.val) color) 1

private theorem responseEnvelopeCharge_nonneg (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (n B : ℕ) (d : Incidence (Wires inside active ω)) (b : Fin B)
    (color : ExposedVertex inside active → Fin 3) :
    0 ≤ responseEnvelopeCharge geo axis ω hweak n B d b color := by
  unfold responseEnvelopeCharge responseBinScale
  apply mul_nonneg (mul_nonneg (responseStartCost_nonneg geo axis ω d) (by positivity))
  unfold eventWeight
  split <;> norm_num

/-- A single entering wire controls the response charge of any admissible
inserted arc starting there, even if the arc is picked after the walk. -/
noncomputable def responseEnvelope (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (n B : ℕ) (d : Incidence (Wires inside active ω))
    (color : ExposedVertex inside active → Fin 3) : ℝ :=
  4096 * responseStartCost geo axis ω d + ∑ b : Fin B, responseEnvelopeCharge geo axis ω hweak n B d b color

theorem responseEnvelope_nonneg (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (n B : ℕ) (d : Incidence (Wires inside active ω))
    (color : ExposedVertex inside active → Fin 3) : 0 ≤ responseEnvelope geo axis ω hweak n B d color :=
  add_nonneg (mul_nonneg (by norm_num) (responseStartCost_nonneg geo axis ω d))
    (Finset.sum_nonneg fun b _ ↦ responseEnvelopeCharge_nonneg geo axis ω hweak n B d b color)

/-- Pointwise domination before summing over any selected input records. -/
theorem physicalArcResponse_le_envelopes (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (n B : ℕ) {color : ExposedVertex inside active → Fin 3}
    (P : PhysicalResponseArc ω color) {Y : ℝ} (hY : 0 ≤ Y) (hupper : Y ≤ responseBinScale B)
    (horizon : P.length ≤ n + 1)
    (hfoldL : ∃ i ≤ P.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive P.left) (responseArrival ω P.left color i)))
    (hfoldR : ∃ i ≤ P.length, Y ≤ 32 * (1 + responseResistance geo axis ω hweak
      ((exterior ω).arrive P.right) (responseArrival ω P.right color i))) :
    physicalArcResponse geo axis ω hweak P Y ≤
      responseEnvelope geo axis ω hweak n B P.left color +
        responseEnvelope geo axis ω hweak n B P.right color := by
  let cost (d : Incidence (Wires inside active ω)) := responseStartCost geo axis ω d
  let charge (d : Incidence (Wires inside active ω)) (b : Fin B) :=
    responseEnvelopeCharge geo axis ω hweak n B d b color
  let cap (d : Incidence (Wires inside active ω)) := responseEnvelope geo axis ω hweak n B d color
  have hcharge (d : Incidence (Wires inside active ω)) (b : Fin B) : 0 ≤ charge d b :=
    responseEnvelopeCharge_nonneg geo axis ω hweak n B d b color
  change _ ≤ cap P.left + cap P.right
  by_cases hsmall : Y ≤ 2048
  · have h := physicalArcResponse_small_le geo axis ω hweak P hY hsmall
    have h₁ : 0 ≤ ∑ b : Fin B, charge P.left b :=
      Finset.sum_nonneg fun b _ ↦ hcharge P.left b
    have h₂ : 0 ≤ ∑ b : Fin B, charge P.right b :=
      Finset.sum_nonneg fun b _ ↦ hcharge P.right b
    have he (d : Incidence (Wires inside active ω)) : cap d = 4096 * cost d + ∑ b, charge d b := rfl
    change physicalArcResponse geo axis ω hweak P Y ≤ 4096 * (cost P.left + cost P.right) at h
    rw [he,he]
    linarith only [h,h₁,h₂]
  · obtain ⟨b, hb, hupper'⟩ := exists_responseBin (lt_of_not_ge hsmall) hupper
    have hz : 64 ≤ responseBinScale b.val := by
      unfold responseBinScale
      have hp : 1 ≤ (2 : ℝ) ^ b.val := one_le_pow₀ (by norm_num)
      linarith
    have h := physicalArcResponse_large_le geo axis ω hweak P n (horizon)
      hz hb hupper' hfoldL hfoldR
    have he d : 4 * responseBinScale b.val *
        eventWeight (physicalResponseEvent geo axis ω hweak d n (responseBinScale b.val) color)
          (responseStartCost geo axis ω d) = charge d b := by
      unfold charge responseEnvelopeCharge eventWeight
      split <;> ring
    rw [mul_add, he, he] at h
    have hc (d : Incidence (Wires inside active ω)) : charge d b ≤ cap d := by
      change charge d b ≤ 4096 * cost d + ∑ i, charge d i
      exact (Finset.single_le_sum (fun i _ ↦ hcharge d i) (Finset.mem_univ b)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) (responseStartCost_nonneg geo axis ω d)))
    exact h.trans (add_le_add (hc P.left) (hc P.right))


theorem responseEnvelope_sum_mean_le (geo : Geometry) (axis : Bool) (ω : Config)
    (hweak : 0 < geo.weak) (B n : ℕ) :
    let mass := fun _ : ExposedVertex inside active → Fin 3 ↦
      (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)⁻¹
    weightedMean mass (fun color ↦ ∑ d : Incidence (Wires inside active ω),
      responseEnvelope geo axis ω hweak n B d color) ≤
      73728 * subtracted (inside := inside) (active := active) geo axis ω (minimizer geo axis ω) := by
  intro mass
  let cost (d : Incidence (Wires inside active ω)) := responseStartCost geo axis ω d
  let charge := responseEnvelopeCharge (inside := inside) (active := active) geo axis ω hweak n B
  let cap (color : ExposedVertex inside active → Fin 3) (d : Incidence (Wires inside active ω)) :=
    responseEnvelope geo axis ω hweak n B d color
  have hcard : 0 < (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩)
  have hm (color : ExposedVertex inside active → Fin 3) : 0 ≤ mass color :=
    inv_nonneg.mpr hcard.le
  have hmass : (∑ color, mass color) = 1 := by simp [mass, nsmul_eq_mul]
  have hlarge : weightedMean mass (fun color ↦ ∑ d, ∑ b, charge d b color) ≤ 32768 * ∑ d, cost d := by
    apply (portTrace ω).weighted_dyadic_incidence_charges_le (responseGraph geo axis ω)
      (responseOrdinaryWire geo ω) Sum.inl
      (fun e ↦ by rw [responseGraph_ordinary]; rfl)
      (fun e ↦ by rw [responseGraph_ordinary]; rfl)
      (fun e ↦ by rw [responseGraph_ordinary]; rfl)
      (responseGraph_isGrounded geo axis ω hweak) B n (fun d ↦ ⟨d, ∅⟩)
      (responseGroundVoltage geo axis ω hweak) (responseGroundVoltage_isResponse geo axis ω hweak)
      mass hm hmass (fun _ _ _ _ ↦ rfl) cost (responseStartCost_nonneg geo axis ω) charge
    intro d b color
    exact le_rfl
  have hsum (color : ExposedVertex inside active → Fin 3) :
      (∑ d, cap color d) = 4096 * (∑ d, cost d) + ∑ d, ∑ b, charge d b color := by
    change (∑ d, (4096 * cost d + ∑ b, charge d b color)) = _
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  change weightedMean mass (fun color ↦ ∑ d, cap color d) ≤ _
  calc
    _ = 4096 * (∑ d, cost d) + weightedMean mass (fun color ↦ ∑ d, ∑ b, charge d b color) := by
      simp_rw [weightedMean,hsum,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hmass,one_mul]
    _ ≤ (4096 + 32768) * ∑ d, cost d := by linarith only [hlarge]
    _ ≤ _ := by
      have h := responseStartCost_sum_le (inside := inside) (active := active) geo axis ω
      change (∑ d, cost d) ≤ _ at h
      linarith only [h]

/-- Expected response of a whole list selected from the completed physical
field. The multiplicity is counted at each fixed directed start; the list
itself may use all hidden pairings. -/
theorem physicalResponse_list_mean_le {J : Type*}
    (geo : Geometry) (axis : Bool) (ω : Config) (hweak : 0 < geo.weak) (K B n : ℕ)
    (records : (ExposedVertex inside active → Fin 3) → Finset J)
    (arc : ∀ color, J → PhysicalResponseArc ω color)
    (load : (ExposedVertex inside active → Fin 3) → J → ℝ)
    (hmulL : ∀ color d, ((records color).filter fun j ↦ (arc color j).left = d).card ≤ K)
    (hmulR : ∀ color d, ((records color).filter fun j ↦ (arc color j).right = d).card ≤ K)
    (hload : ∀ color j, j ∈ records color → 0 ≤ load color j ∧ load color j ≤ responseBinScale B)
    (horizon : ∀ color j, j ∈ records color → (arc color j).length ≤ n + 1)
    (hfoldL : ∀ color j, j ∈ records color → ∃ i ≤ (arc color j).length,
      load color j ≤ 32 * (1 + responseResistance geo axis ω hweak
        ((exterior ω).arrive (arc color j).left) (responseArrival ω (arc color j).left color i)))
    (hfoldR : ∀ color j, j ∈ records color → ∃ i ≤ (arc color j).length,
      load color j ≤ 32 * (1 + responseResistance geo axis ω hweak
        ((exterior ω).arrive (arc color j).right) (responseArrival ω (arc color j).right color i))) :
    let mass := fun _ : ExposedVertex inside active → Fin 3 ↦
      (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)⁻¹
    weightedMean mass (fun color ↦ ∑ j ∈ records color,
      physicalArcResponse geo axis ω hweak (arc color j) (load color j)) ≤
      (147456 * (K : ℝ)) * subtracted (inside := inside) (active := active) geo axis ω (minimizer geo axis ω) := by
  classical
  intro mass
  let cap (color : ExposedVertex inside active → Fin 3) (d : Incidence (Wires inside active ω)) :=
    responseEnvelope geo axis ω hweak n B d color
  have hcap (color : ExposedVertex inside active → Fin 3) (d : Incidence (Wires inside active ω)) :=
    responseEnvelope_nonneg geo axis ω hweak n B d color
  have hsel color j (hj : j ∈ records color) :
      physicalArcResponse geo axis ω hweak (arc color j) (load color j) ≤
      cap color (arc color j).left + cap color (arc color j).right :=
    physicalArcResponse_le_envelopes geo axis ω hweak n B (arc color j) (hload color j hj).1
      (hload color j hj).2 (horizon color j hj) (hfoldL color j hj) (hfoldR color j hj)
  have hpoint color : (∑ j ∈ records color, physicalArcResponse geo axis ω hweak (arc color j) (load color j)) ≤
      (2 * (K : ℝ)) * ∑ d, cap color d := by
    calc
      _ ≤ ∑ j ∈ records color, (cap color (arc color j).left + cap color (arc color j).right) :=
        Finset.sum_le_sum (hsel color)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        have hl := responseMultiplicity_sum_le (records color) (fun j ↦ (arc color j).left)
          (cap color) (hcap color) K (hmulL color)
        have hr := responseMultiplicity_sum_le (records color) (fun j ↦ (arc color j).right)
          (cap color) (hcap color) K (hmulR color)
        linarith only [hl, hr]
  calc
    _ ≤ weightedMean mass (fun color ↦ (2 * (K : ℝ)) * ∑ d, cap color d) :=
      Finset.sum_le_sum (fun color _ ↦ mul_le_mul_of_nonneg_left (hpoint color) (by unfold mass; positivity))
    _ = (2 * (K : ℝ)) * weightedMean mass (fun color ↦ ∑ d, cap color d) := by
      simp_rw [weightedMean,mul_left_comm (mass _),← Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (responseEnvelope_sum_mean_le (inside := inside) (active := active)
        geo axis ω hweak B n) (show 0 ≤ 2 * (K : ℝ) by positivity)
      exact h.trans_eq (by ring)

end Lorentz.Transport

module

public import Lorentz.NetworkGridRoute

@[expose] public section

namespace Lorentz.Network

/-- Sites of a triangular fan, with diagonal number followed by
horizontal displacement. -/
abbrev FanSite (m : ℕ) := Σ l : Fin (m + 1), Fin (l.val + 1)

/-- A fan edge has a source on a diagonal strictly below the last one,
and a direction (`false` east, `true` north). -/
abbrev FanEdge (m : ℕ) := (Σ l : Fin m, Fin (l.val + 1)) × Bool

def FanFits (a : GridPoint n) (m : ℕ) : Prop :=
  a.1.val + m ≤ n ∧ a.2.val + m ≤ n

def fanPoint (a : GridPoint n) {m : ℕ} (h : FanFits a m) (s : FanSite m) : GridPoint n :=
  (⟨a.1.val + s.2.val, by have := h.1; have := s.1.isLt; have := s.2.isLt; omega⟩,
   ⟨a.2.val + (s.1.val - s.2.val), by have := h.2; have := s.1.isLt; omega⟩)

def fanWire (a : GridPoint n) {m : ℕ} (h : FanFits a m) (e : FanEdge m) : GridEdge n :=
  if e.2 then
    .inr (⟨a.1.val + e.1.2.val, by have := h.1; have := e.1.1.isLt; have := e.1.2.isLt; omega⟩,
      ⟨a.2.val + (e.1.1.val - e.1.2.val), by have := h.2; have := e.1.1.isLt; omega⟩)
  else
    .inl (⟨a.2.val + (e.1.1.val - e.1.2.val), by have := h.2; have := e.1.1.isLt; omega⟩,
      ⟨a.1.val + e.1.2.val, by have := h.1; have := e.1.1.isLt; have := e.1.2.isLt; omega⟩)

theorem fanWire_injective (a : GridPoint n) {m : ℕ} (h : FanFits a m) :
    Function.Injective (fanWire a h) := by
  rintro ⟨⟨l, k⟩, v⟩ ⟨⟨l', k'⟩, v'⟩ he
  have hk := k.isLt
  have hk' := k'.isLt
  cases v <;> cases v' <;> simp [fanWire, Fin.mk.injEq] at he
  all_goals
    obtain ⟨he₁, he₂⟩ := he
    have hl : l = l' := Fin.ext (by omega)
    subst l'
    have heq : k = k' := Fin.ext (by omega)
    subst k'
    rfl

private theorem sum_extend_zero [Fintype I] [Fintype E] (embed : I → E)
    (hinj : Function.Injective embed) (c : I → ℝ) (F : E → ℝ → ℝ) (hzero : ∀ e, F e 0 = 0) :
    (∑ e, F e (Function.extend embed c 0 e)) = ∑ i, F (embed i) (c i) := by
  classical
  have hs :
      (∑ e ∈ Finset.univ.image embed, F e (Function.extend embed c 0 e)) =
        ∑ e, F e (Function.extend embed c 0 e) :=
    Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by
      have hnot : ¬∃ i, embed i = e := by simpa using he
      rw [Function.extend_apply' c (0 : E → ℝ) e hnot]
      exact hzero e)
  rw [← hs, Finset.sum_image hinj.injOn]
  simp only [hinj.extend_apply]

noncomputable def fanLocal (e : FanEdge m) : ℝ :=
  if e.2 then fanNorth e.1.1.val e.1.2.val else fanEast e.1.1.val e.1.2.val

noncomputable def gridFan (a : GridPoint n) {m : ℕ} (h : FanFits a m) : GridEdge n → ℝ :=
  Function.extend (fanWire a h) fanLocal 0

/-- The cost of the embedded fan is logarithmic; the embedding counts
each horizontal or vertical wire once. -/
theorem gridFan_cost_le (a : GridPoint n) {m : ℕ} (h : FanFits a m) :
    (∑ e, gridFan a h e ^ 2) ≤ Real.log ((m : ℝ) + 1) := by
  unfold gridFan
  rw [sum_extend_zero _ (fanWire_injective a h) _ (fun _ z => z ^ 2) (by simp)]
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [fanLocal, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  have he (l : Fin m) : (∑ k : Fin (l.val + 1),
      (fanEast l.val k.val ^ 2 + fanNorth l.val k.val ^ 2)) =
    ∑ k ∈ Finset.range (l.val + 1), (fanEast l.val k ^ 2 + fanNorth l.val k ^ 2) :=
    Fin.sum_univ_eq_sum_range (fun k => fanEast l.val k ^ 2 + fanNorth l.val k ^ 2) _
  have hswap (l k : ℕ) : fanNorth l k ^ 2 + fanEast l k ^ 2 =
      fanEast l k ^ 2 + fanNorth l k ^ 2 := add_comm _ _
  simp_rw [hswap, he]
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ k ∈ Finset.range (l + 1),
    (fanEast l k ^ 2 + fanNorth l k ^ 2))]
  exact fan_total_energy_le m


private noncomputable def fanLabels (a : GridPoint n) (u : GridPoint n → ℝ) (l k : ℕ) : ℝ :=
  if h₁ : a.1.val + k < n + 1 then
    if h₂ : a.2.val + (l - k) < n + 1 then u (⟨_, h₁⟩, ⟨_, h₂⟩) else 0
  else 0

private theorem fanLabels_apply (a : GridPoint n) (u : GridPoint n → ℝ) {m : ℕ}
    (h : FanFits a m) (i : FanSite m) :
    fanLabels a u i.1.val i.2.val = u (fanPoint a h i) := by
  have h₁ := h.1
  have h₂ := h.2
  have hi := i.1.isLt
  have hj := i.2.isLt
  unfold fanLabels
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  rfl

private theorem fanWire_drop (a : GridPoint n) (u : GridPoint n → ℝ) {m : ℕ}
    (h : FanFits a m) (e : FanEdge m) :
    (gridGraph n (fanWire a h e)).drop u =
      fanLabels a u e.1.1.val e.1.2.val -
        (if e.2 then fanLabels a u (e.1.1.val + 1) e.1.2.val
         else fanLabels a u (e.1.1.val + 1) (e.1.2.val + 1)) := by
  rcases e with ⟨⟨l, k⟩, side⟩
  have h₁ := h.1
  have h₂ := h.2
  have hl := l.isLt
  have hk := k.isLt
  cases side <;> simp only [fanWire, Bool.false_eq_true, ite_false, ite_true, gridGraph, Wire.unit,
    Wire.drop, Endpoint.variation, fanLabels, dite_eq_left (by omega : a.1.val + k.val < n + 1),
    dite_eq_left (by omega : a.1.val + (k.val + 1) < n + 1),
    dite_eq_left (by omega : a.2.val + (l.val - k.val) < n + 1),
    dite_eq_left (by omega : a.2.val + (l.val + 1 - k.val) < n + 1),
    dite_eq_left (by omega : a.2.val + (l.val + 1 - (k.val + 1)) < n + 1)]
  all_goals
    congr 2
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

/-- The embedded fan has source `a` and uniform mass on the chosen
terminal diagonal. -/
theorem gridFan_telescope (a : GridPoint n) (u : GridPoint n → ℝ) {m : ℕ}
    (h : FanFits a m) :
    (∑ e, gridFan a h e * (gridGraph n e).drop u) =
      u a - (∑ k : Fin (m + 1), u (fanPoint a h ⟨Fin.last m, k⟩)) / ((m : ℝ) + 1) := by
  unfold gridFan
  rw [sum_extend_zero _ (fanWire_injective a h) _ (fun e z => z * (gridGraph n e).drop u)
    (by simp), Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fintype.sum_bool]
  simp only [fanLocal, fanWire_drop, Bool.false_eq_true, ite_false, ite_true]
  let v := fanLabels a u
  change (∑ l : Fin m, ∑ k : Fin (l.val + 1),
    (fanNorth l.val k.val * (v l.val k.val - v (l.val + 1) k.val) +
      fanEast l.val k.val * (v l.val k.val - v (l.val + 1) (k.val + 1)))) = _
  have he (l : Fin m) :
      (∑ k : Fin (l.val + 1), (fanEast l.val k.val * (v l.val k.val - v (l.val + 1) (k.val + 1)) +
        fanNorth l.val k.val * (v l.val k.val - v (l.val + 1) k.val))) =
      fanStageDrop v l.val :=
    Fin.sum_univ_eq_sum_range (fun k => fanEast l.val k * (v l.val k - v (l.val+1) (k+1)) +
      fanNorth l.val k * (v l.val k - v (l.val+1) k)) _
  have hswap (l k : ℕ) :
      fanNorth l k * (v l k - v (l + 1) k) + fanEast l k * (v l k - v (l + 1) (k + 1)) =
        fanEast l k * (v l k - v (l + 1) (k + 1)) + fanNorth l k * (v l k - v (l + 1) k) :=
    add_comm _ _
  simp_rw [hswap, he]
  rw [Fin.sum_univ_eq_sum_range (fanStageDrop v), fanDrop_telescope]
  have ha : v 0 0 = u a := by
    unfold v fanLabels
    rw [dite_eq_left (by simpa using a.1.isLt), dite_eq_left (by simpa using a.2.isLt)]
    congr
  rw [ha, diagonalAverage]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (v m)]
  exact Finset.sum_congr rfl fun k _ => fanLabels_apply a u h ⟨Fin.last m, k⟩


theorem fanSite_card_real (m : ℕ) : (Fintype.card (FanSite m) : ℝ) =
    ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) + 1)]
  have h (n : ℕ) : (∑ k ∈ Finset.range n, ((k : ℝ) + 1)) = n * ((n : ℝ) + 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h]
  push_cast
  ring

noncomputable def fanMass {m : ℕ} (_ : FanSite m) : ℝ :=
  1 / (Fintype.card (FanSite m) : ℝ)

theorem fanMass_nonneg (i : FanSite m) : 0 ≤ fanMass i := by unfold fanMass; positivity

theorem fanMass_sum (m : ℕ) : ∑ i : FanSite m, fanMass i = 1 := by
  simp only [fanMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [fanSite_card_real]
  have h : ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 ≠ 0 := by positivity
  field_simp

private theorem fan_marginal_le (a : GridPoint n) {m : ℕ} (h : FanFits a m) (dir : Bool)
    (r : Fin (n + 1)) :
    marginal (fun i : FanSite m => if dir then (fanPoint a h i).1 else (fanPoint a h i).2)
      fanMass r ≤ 2 / ((m : ℝ) + 2) := by
  let pos (i : FanSite m) := if dir then (fanPoint a h i).1 else (fanPoint a h i).2
  let fiber := Finset.univ.filter (fun i => pos i = r)
  have hcard : fiber.card ≤ m + 1 := by
    rw [← Fintype.card_fin (m + 1), ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun i : FanSite m => i.1) (fun _ _ => Finset.mem_univ _) ?_
    intro i hi j hj hij
    have hr : pos i = pos j := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    rcases i with ⟨l,k⟩
    rcases j with ⟨l',k'⟩
    change l = l' at hij
    subst l'
    have hk := k.isLt
    have hk' := k'.isLt
    have hv := congrArg Fin.val hr
    cases hd : dir <;> simp [pos, hd, fanPoint] at hv
    all_goals
      have he : k = k' := Fin.ext (by omega)
      subst k'
      rfl
  change marginal pos fanMass r ≤ _
  unfold marginal
  rw [← Finset.sum_filter]
  change ∑ i ∈ fiber, fanMass i ≤ _
  simp only [fanMass, Finset.sum_const, nsmul_eq_mul]
  have hc : (fiber.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
  rw [fanSite_card_real]
  have hm₁ : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm₂ : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp

theorem fan_row_marginal_le (a : GridPoint n) {m : ℕ} (h : FanFits a m) (r : Fin (n + 1)) :
    marginal (fun i => (fanPoint a h i).2) fanMass r ≤ 2 / ((m : ℝ) + 2) :=
  fan_marginal_le a h false r

theorem fan_col_marginal_le (a : GridPoint n) {m : ℕ} (h : FanFits a m) (r : Fin (n + 1)) :
    marginal (fun i => (fanPoint a h i).1) fanMass r ≤ 2 / ((m : ℝ) + 2) :=
  fan_marginal_le a h true r

theorem fanFits_mono {a : GridPoint n} {m d : ℕ} (h : FanFits a m) (hd : d ≤ m) :
    FanFits a d := ⟨(Nat.add_le_add_left hd _).trans h.1, (Nat.add_le_add_left hd _).trans h.2⟩

noncomputable def fanDepthMass (l : Fin (m + 1)) : ℝ :=
  ((l.val : ℝ) + 1) / (Fintype.card (FanSite m) : ℝ)

theorem fanDepthMass_sum (m : ℕ) : ∑ l : Fin (m + 1), fanDepthMass l = 1 := by
  simp only [fanDepthMass, ← Finset.sum_div]
  have h : (∑ l : Fin (m + 1), ((l.val : ℝ) + 1)) = (Fintype.card (FanSite m) : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp
  rw [h, fanSite_card_real]
  exact div_self (by positivity)

/-- A convex mixture of the embedded fans, with depth chosen
proportionally to its diagonal size. The terminal law is uniform over
the triangular region. -/
noncomputable def mixedGridFan (a : GridPoint n) {m : ℕ} (h : FanFits a m) (e : GridEdge n) : ℝ :=
  ∑ l : Fin (m + 1), fanDepthMass l *
    gridFan a (fanFits_mono h (show l.val ≤ m by omega)) e

theorem mixedGridFan_telescope (a : GridPoint n) {m : ℕ} (h : FanFits a m) (u : GridPoint n → ℝ) :
    (∑ e, mixedGridFan a h e * (gridGraph n e).drop u) =
      u a - ∑ i : FanSite m, fanMass i * u (fanPoint a h i) := by
  unfold mixedGridFan
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, gridFan_telescope, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, fanDepthMass_sum, one_mul, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have he (k : Fin (l.val + 1)) :
      fanPoint a (fanFits_mono h (show l.val ≤ m by omega)) ⟨Fin.last l.val, k⟩ =
        fanPoint a h ⟨l, k⟩ := rfl
  simp_rw [he]
  unfold fanDepthMass fanMass
  rw [← Finset.mul_sum]
  have hpos : (l.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem convex_sq_le [Fintype I] (p x : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * x i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * x i)
  simp_rw [mul_pow, Real.sq_sqrt (hp _), ← mul_assoc, ← pow_two] at h
  simp only [Real.sq_sqrt (hp _), hs, one_mul] at h
  exact h

theorem mixedGridFan_cost_le (a : GridPoint n) {m : ℕ} (h : FanFits a m) :
    (∑ e, mixedGridFan a h e ^ 2) ≤ Real.log ((m : ℝ) + 1) := by
  calc
    _ ≤ ∑ e, ∑ l : Fin (m + 1), fanDepthMass l *
        gridFan a (fanFits_mono h (show l.val ≤ m by omega)) e ^ 2 :=
      Finset.sum_le_sum fun e _ => convex_sq_le _ _ (fun l => by unfold fanDepthMass; positivity)
        (fanDepthMass_sum m)
    _ = ∑ l : Fin (m + 1), fanDepthMass l *
        (∑ e, gridFan a (fanFits_mono h (show l.val ≤ m by omega)) e ^ 2) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ l : Fin (m + 1), fanDepthMass l * Real.log ((m : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ (by unfold fanDepthMass; positivity)
      apply (gridFan_cost_le _ _).trans
      have hl : l.val ≤ m := by omega
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1)
    _ = _ := by rw [← Finset.sum_mul, fanDepthMass_sum, one_mul]


/-- Join the two fan laws by their product route and reverse the second fan. -/
noncomputable def joinedGridFlow (a b : GridPoint n) {m : ℕ}
    (ha : FanFits a m) (hb : FanFits b m) (e : GridEdge n) : ℝ :=
  mixedGridFan a ha e +
    coupledRoute (fanPoint a ha) (fanPoint b hb) fanMass fanMass e -
    mixedGridFan b hb e

theorem joinedGridFlow_isUnitFlow (a b : GridPoint n) {m : ℕ}
    (ha : FanFits a m) (hb : FanFits b m) :
    IsUnitFlow (gridGraph n) (joinedGridFlow a b ha hb) a b := by
  intro u
  simp only [gridGraph_weight, one_mul, joinedGridFlow, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, mixedGridFan_telescope,
    coupledRoute_telescope _ _ _ _ (fanMass_sum m) (fanMass_sum m)]
  ring

theorem joinedGridFlow_cost_le (a b : GridPoint n) {m : ℕ}
    (ha : FanFits a m) (hb : FanFits b m) :
    (∑ e, joinedGridFlow a b ha hb e ^ 2) ≤ 6 * Real.log ((m : ℝ) + 1) +
      12 * n / ((m : ℝ) + 2) := by
  have hroute := coupledRoute_cost_le (fanPoint a ha) (fanPoint b hb) fanMass fanMass
    fanMass_nonneg fanMass_nonneg (fanMass_sum m) (fanMass_sum m)
    (fan_row_marginal_le a ha) (fan_col_marginal_le b hb)
  have h := calc
    (∑ e, joinedGridFlow a b ha hb e ^ 2) ≤
        (∑ e, 3 * (mixedGridFan a ha e ^ 2 +
          coupledRoute (fanPoint a ha) (fanPoint b hb) fanMass fanMass e ^ 2 +
          mixedGridFan b hb e ^ 2)) := by
      apply Finset.sum_le_sum
      intro e _
      unfold joinedGridFlow
      let x := mixedGridFan a ha e
      let y := coupledRoute (fanPoint a ha) (fanPoint b hb) fanMass fanMass e
      let z := mixedGridFan b hb e
      change (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2)
      nlinarith only [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z)]
    _ = 3 * ((∑ e, mixedGridFan a ha e ^ 2) +
          (∑ e, coupledRoute (fanPoint a ha) (fanPoint b hb) fanMass fanMass e ^ 2) +
          (∑ e, mixedGridFan b hb e ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnormalize : (n : ℝ) * (2 / ((m : ℝ) + 2) + 2 / ((m : ℝ) + 2)) =
      4 * n / ((m : ℝ) + 2) := by ring
  rw [hnormalize] at hroute
  apply h.trans
  calc
    _ ≤ 3 * (Real.log ((m : ℝ) + 1) + 4 * n / ((m : ℝ) + 2) + Real.log ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mixedGridFan_cost_le a ha) hroute) (mixedGridFan_cost_le b hb))
        (by norm_num)
    _ = _ := by ring

/-- The localized grid comparison. This only uses wires inside the
displayed square, and applies to every real label assignment. -/
theorem grid_drop_sq_le_log (a b : GridPoint n) {m : ℕ} (ha : FanFits a m) (hb : FanFits b m)
    (u : GridPoint n → ℝ) :
    (u a - u b) ^ 2 ≤ (6 * Real.log ((m : ℝ) + 1) + 12 * n / ((m : ℝ) + 2)) *
      variationEnergy (gridGraph n) u := by
  apply (drop_sq_le_flow (gridGraph n) (joinedGridFlow_isUnitFlow a b ha hb) u).trans
  simp only [gridGraph_weight, one_mul]
  exact mul_le_mul_of_nonneg_right (joinedGridFlow_cost_le a b ha hb)
    (variationEnergy_nonneg _ _)

theorem grid_drop_sq_le_local_patch {m : ℕ} (a b : GridPoint (2 * m))
    (ha : FanFits a m) (hb : FanFits b m) (u : GridPoint (2 * m) → ℝ) :
    (u a - u b) ^ 2 ≤ (6 * Real.log ((m : ℝ) + 1) + 24) *
      variationEnergy (gridGraph (2 * m)) u := by
  apply (grid_drop_sq_le_log a b ha hb u).trans
  apply mul_le_mul_of_nonneg_right _ (variationEnergy_nonneg _ _)
  apply add_le_add_right
  apply (div_le_iff₀ (by positivity)).2
  push_cast
  linarith


/-- Restrict the comparison to the square patch inside a larger network.
The embedding records precisely which ordinary grid wires are used,
and permits either orientation for each wire. -/
theorem grid_drop_sq_le_on_wires [Fintype E] {m : ℕ} (a b : GridPoint (2 * m))
    (ha : FanFits a m) (hb : FanFits b m) (u : GridPoint (2 * m) → ℝ)
    (patch : GridEdge (2 * m) ↪ E) (wireEnergy : E → ℝ)
    (hwire : ∀ e, (gridGraph (2 * m) e).drop u ^ 2 = wireEnergy (patch e)) :
    (u a - u b) ^ 2 ≤ (6 * Real.log ((m : ℝ) + 1) + 24) *
      (∑ e ∈ Finset.univ.map patch, wireEnergy e) := by
  have he : variationEnergy (gridGraph (2 * m)) u =
      ∑ e ∈ Finset.univ.map patch, wireEnergy e := by
    simp only [variationEnergy, gridGraph_weight, one_mul, Finset.sum_map, hwire]
  rw [← he]
  exact grid_drop_sq_le_local_patch a b ha hb u

end Lorentz.Network

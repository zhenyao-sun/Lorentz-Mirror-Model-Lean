import LorentzMirror.Homogenization.RareRoot.CubeExclusion
import LorentzMirror.Homogenization.RareRoot.SplitIncidenceExclusion
import Mathlib.Analysis.SpecificLimits.Basic

open scoped Classical BigOperators Topology
open Filter

namespace LorentzMirror.Homogenization

variable {d : ℕ} {V : Type*}

/-- Grid edges and core-slot gap terms have disjoint labels. -/
noncomputable def physicalCubeCharge (u : V → ℂ) (g : Site d → ℂ)
    (cell : V → Site d) : (Site d × Fin d) ⊕ V → ℝ
  | .inl e => ‖g (e.1 + Port.displacement (e.2,true)) - g e.1‖^2
  | .inr v => ‖u v - g (cell v)‖^2

/-- Every slot and positive grid edge in a physical comparison cube.
Finite radial windows suffice, including the two source slots. -/
noncomputable def physicalCubeChargeWindow (cell : V → Site d)
    (hproper : ∀ r, {v | exclusionCellRadius (cell v) < r}.Finite)
    (q : Site d) (r : ℕ) : Finset ((Site d × Fin d) ⊕ V) :=
  (exclusionCubeEdges q r).disjSum
    ((hproper (exclusionCellRadius q + r + 1)).toFinset.filter
      (fun v => cellWithin r (cell v) q))

theorem mem_physicalCubeChargeWindow_slot (cell : V → Site d) (hproper)
    (q : Site d) (r : ℕ) (v : V) :
    Sum.inr v ∈ physicalCubeChargeWindow cell hproper q r ↔ cellWithin r (cell v) q := by
  simp only [physicalCubeChargeWindow, Finset.inr_mem_disjSum, Finset.mem_filter,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun h => Nat.lt_succ_of_le (exclusionCellRadius_le_add h)

theorem physicalCubeChargeWindow_subset (cell : V → Site d) (hproper)
    {q Q : Site d} {r R : ℕ} (hr : r ≤ R) (hc : cellWithin (R-r) q Q) :
    physicalCubeChargeWindow cell hproper q r ⊆ physicalCubeChargeWindow cell hproper Q R := by
  intro x hx
  cases x with
  | inl e =>
      simp only [physicalCubeChargeWindow, Finset.inl_mem_disjSum] at hx ⊢
      exact exclusionCubeEdges_subset hr hc hx
  | inr v =>
      rw [mem_physicalCubeChargeWindow_slot] at hx ⊢
      simpa only [Nat.add_sub_of_le hr] using cellWithin_triangle hx hc

theorem physicalCubeChargeWindow_disjoint (cell : V → Site d) (hproper)
    (q q' : Site d) (r : ℕ)
    (h : exclusionCellRadius q + 2*r < exclusionCellRadius q') :
    Disjoint (physicalCubeChargeWindow cell hproper q r) (physicalCubeChargeWindow cell hproper q' r) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  cases x with
  | inl e =>
      simp only [physicalCubeChargeWindow, Finset.inl_mem_disjSum] at hx hy
      exact Finset.disjoint_left.mp (exclusionCubeEdges_disjoint_of_radial_separation q q' r h) hx hy
  | inr v =>
      rw [mem_physicalCubeChargeWindow_slot] at hx hy
      have hq : cellWithin (2*r) q' q := by
        simpa [two_mul] using cellWithin_triangle (cellWithin_comm.mp hy) hx
      exact (not_lt_of_ge (exclusionCellRadius_le_add hq)) h

theorem physicalCubeCharge_nonneg (u : V → ℂ) (g : Site d → ℂ) (cell : V → Site d)
    (a : (Site d × Fin d) ⊕ V) : 0 ≤ physicalCubeCharge u g cell a := by
  cases a <;> exact sq_nonneg _

theorem grid_add_slot_le_physicalCubeCharge (u : V → ℂ) (g : Site d → ℂ) (cell : V → Site d)
    (hproper) (v : V) (r : ℕ) :
    exclusionCubeEnergy g (cell v) r + ‖u v - g (cell v)‖^2 ≤
      ∑ e ∈ physicalCubeChargeWindow cell hproper (cell v) r, physicalCubeCharge u g cell e := by
  rw [physicalCubeChargeWindow, Finset.sum_disjSum, exclusionCubeEnergy_eq_sum]
  apply add_le_add_right
  exact Finset.single_le_sum (fun e _ => physicalCubeCharge_nonneg u g cell (.inr e))
    (by simpa only [physicalCubeChargeWindow, Finset.inr_mem_disjSum] using
      (mem_physicalCubeChargeWindow_slot cell hproper (cell v) r v).mpr (fun i => by simp))

/-- The final deterministic exclusion on a located named graph. All
packing charges are the actual positive-grid and slot squares, so
the only limiting inputs are the jump window, the vanishing cube means,
and the scaled total comparison charge. -/
theorem splitHarmonic_zero_of_physicalCubeBudgets {E : Type*}
    (G : LocallyFiniteArrows V E) (u : V → ℂ) (g : Site d → ℂ) (hd : 3 ≤ d)
    (cell : V → Site d) (hp : ∀ r, {v | exclusionCellRadius (cell v) < r}.Finite)
    (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s)
    (hharm : ∀ v, ∑ a ∈ G.outArrows v, (u v - u (G.head a)) = 0)
    (base ℓ N R : ℕ → ℕ)
    (hscale : ∀ v, ∀ᶠ k in atTop, exclusionCellRadius (cell v) < base k ∧ 0 < ℓ k ∧ 0 < N k)
    (hwidth : ∀ᶠ k in atTop, ∃ t : ℕ, ℓ k = 2^t)
    (hfits : ∀ᶠ k in atTop, base k + 4 * ℓ k * N k + ℓ k ≤ R k)
    (hjump : ∀ᶠ k in atTop, ∀ x y, G.Undirected x y →
      exclusionCellRadius (cell x) < base k + 4 * ℓ k * N k →
      exclusionCellRadius (cell y) ≤ exclusionCellRadius (cell x) + ℓ k)
    (hmean : ∀ a > 0, ∀ᶠ k in atTop, ∀ q,
      exclusionCellRadius q < base k + 4 * ℓ k * N k →
      ‖exclusionCubeMean g q (ℓ k)‖ ≤ a/2)
    (hbudget : Tendsto (fun k =>
      (∑ e ∈ physicalCubeChargeWindow cell hp 0 (R k), physicalCubeCharge u g cell e) / (N k : ℝ))
      atTop (𝓝 0)) :
    u = 0 := by
  apply G.complex_eq_zero_of_annularCharge u hbalance hreach hharm
    (fun v => exclusionCellRadius (cell v)) hp base ℓ N
    (fun k => physicalCubeChargeWindow cell hp 0 (R k))
    (fun k v => physicalCubeChargeWindow cell hp (cell v) (ℓ k))
    (physicalCubeCharge u g cell) hscale hjump _ _ (physicalCubeCharge_nonneg u g cell) hbudget
  · intro a ha
    let C := ((3:ℝ)^d + 4*(2:ℝ)^d) * Real.sqrt d
    refine ⟨a^2 / (4*(C+1)^2), by dsimp [C]; positivity, ?_⟩
    filter_upwards [hwidth, hfits, hmean a ha] with k hw hf hm x hx _ hrad
    have hc : cellWithin (R k - ℓ k) (cell x) 0 := by
      intro i
      have hi : ((cell x) i).natAbs ≤ exclusionCellRadius (cell x) :=
        Finset.le_sup (f := fun j => ((cell x) j).natAbs) (Finset.mem_univ i)
      have hle : ((cell x) i).natAbs ≤ R k - ℓ k := hi.trans (by omega)
      simpa using (show ((((cell x) i).natAbs : ℕ) : ℤ) ≤ (R k - ℓ k : ℕ) by exact_mod_cast hle)
    refine ⟨physicalCubeChargeWindow_subset cell hp (by omega) hc, ?_⟩
    refine (grid_add_slot_le_physicalCubeCharge u g cell hp x (ℓ k)).trans' ?_
    obtain ⟨t, ht⟩ := hw
    rw [ht]
    exact exclusionCubeEnergy_lower_of_high_core hd g (cell x) t (u x) a ha hx
      (ht ▸ hm _ hrad)
  · exact Eventually.of_forall fun k x y h =>
      physicalCubeChargeWindow_disjoint cell hp (cell x) (cell y) (ℓ k) h

/-- Actual dyadic specialization of the exclusion. The mixed comparison
charge divided by the local cube width tends to zero, which supplies
both the local mean estimate and the annular packing budget. -/
theorem splitHarmonic_zero_of_dyadic_limits {E : Type*}
    (G : LocallyFiniteArrows V E) (u : V → ℂ) (g : Site d → ℂ) (hd : 3 ≤ d)
    (cell : V → Site d) (hp : ∀ r, {v | exclusionCellRadius (cell v) < r}.Finite)
    (hbalance : ∀ v, (G.inArrows v).card ≤ (G.outArrows v).card)
    (hreach : ∀ v, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected v s)
    (hharm : ∀ v, ∑ a ∈ G.outArrows v, (u v - u (G.head a)) = 0)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hjump : ∀ᶠ k in atTop, ∀ x y, G.Undirected x y →
      exclusionCellRadius (cell x) < 2^(3*(m k+3)) →
      exclusionCellRadius (cell y) ≤ exclusionCellRadius (cell x) + 2^(m k+3))
    (hmean : Tendsto (fun k => exclusionCubeMean g 0 (2*2^(3*(m k+3)))) atTop (𝓝 0))
    (hcharge : Tendsto (fun k =>
      (∑ e ∈ physicalCubeChargeWindow cell hp 0 (2*2^(3*(m k+3))), physicalCubeCharge u g cell e) /
        ((2:ℕ)^(m k+3) : ℝ)) atTop (𝓝 0)) :
    u = 0 := by
  let ℓ (k : ℕ) := 2^(m k+3)
  let N (k : ℕ) := 2^(2*m k+3)
  let R (k : ℕ) := 2^(3*(m k+3))
  let total (k : ℕ) :=
    ∑ e ∈ physicalCubeChargeWindow cell hp 0 (2*R k), physicalCubeCharge u g cell e
  have hR₁ (k : ℕ) : R k = 2*(4*ℓ k*N k) := by
    dsimp [R, ℓ, N]
    rw [show 3*(m k+3) = 1 + (2+(m k+3))+(2*m k+3) by omega,
      pow_add, pow_add, pow_add]
    norm_num
    ring
  have hR₂ (k : ℕ) : ℓ k ≤ 4*ℓ k*N k := by
    have hpos : 0 < N k := by dsimp [N]; positivity
    calc
      _ ≤ ℓ k * N k := Nat.le_mul_of_pos_right _ hpos
      _ ≤ _ := by nlinarith
  have hinside (k : ℕ) : ℓ k + 4*ℓ k*N k ≤ R k := by
    rw [hR₁]
    have := hR₂ k
    omega
  have hℓN (k : ℕ) : ℓ k ≤ N k := by
    dsimp [ℓ, N]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hℓ (k : ℕ) : 0 < ℓ k := by dsimp [ℓ]; positivity
  have htotal (k : ℕ) : 0 ≤ total k :=
    Finset.sum_nonneg fun e _ => physicalCubeCharge_nonneg u g cell e
  have hgrid (k : ℕ) : exclusionCubeEnergy g 0 (2*R k) ≤ total k := by
    rw [exclusionCubeEnergy_eq_sum]
    dsimp only [total]
    rw [physicalCubeChargeWindow, Finset.sum_disjSum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => physicalCubeCharge_nonneg u g cell (.inr v))
  have hwidthTop : Tendsto ℓ atTop atTop := by
    apply tendsto_atTop_mono _ hm
    intro k
    have hk : m k+3 < 2^(m k+3) := Nat.lt_two_pow_self
    exact le_trans (by omega : m k ≤ m k+3) hk.le
  have hbudget : Tendsto (fun k => total k / (N k : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcharge
      (Eventually.of_forall fun k => div_nonneg (htotal k) (by positivity)) ?_
    exact Eventually.of_forall fun k => div_le_div_of_nonneg_left (htotal k)
      (by exact_mod_cast hℓ k) (by exact_mod_cast hℓN k)
  have hratio : Tendsto (fun k => (d : ℝ)*exclusionCubeEnergy g 0 (2*R k)/(ℓ k : ℝ))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun k => (d:ℝ)*(total k/(ℓ k:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, total, R, ℓ, Nat.cast_pow, Nat.cast_ofNat] using
        (tendsto_const_nhds (x := (d:ℝ))).mul hcharge
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun k => by
        have hE : 0 ≤ exclusionCubeEnergy g 0 (2*R k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        positivity) ?_
    exact Eventually.of_forall fun k => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrid k) (by positivity)) (by positivity)
  have hsmall : Tendsto (fun k => ‖exclusionCubeMean g 0 (2*R k)‖ +
      5*(2:ℝ)^d*Real.sqrt ((d:ℝ)*exclusionCubeEnergy g 0 (2*R k)/(ℓ k:ℝ))) atTop (𝓝 0) := by
    have hsr := (Real.continuous_sqrt.tendsto 0).comp hratio
    simpa only [Real.sqrt_zero, norm_zero, mul_zero, zero_add, R, Function.comp_apply] using
      hmean.norm.add (tendsto_const_nhds.mul hsr)
  apply splitHarmonic_zero_of_physicalCubeBudgets G u g hd cell hp hbalance hreach hharm ℓ ℓ N
    (fun k => 2*R k) _ (Eventually.of_forall fun k => ⟨m k+3,rfl⟩) _ _ _ hbudget
  · intro v
    filter_upwards [(tendsto_atTop.1 hwidthTop) (exclusionCellRadius (cell v)+1)] with k hk
    exact ⟨by omega, hℓ k, (hℓ k).trans_le (hℓN k)⟩
  · exact Eventually.of_forall fun k => by have := hinside k; omega
  · filter_upwards [hjump] with k hk x y hxy hr
    exact hk x y hxy (hr.trans_le (hinside k))
  · intro a ha
    have hb : (0:ℝ) < a/2 := by positivity
    filter_upwards [hsmall.eventually (gt_mem_nhds hb)] with k hk q hq
    have hr : cellWithin (R k) q 0 := by
      intro i
      have hi : (q i).natAbs ≤ exclusionCellRadius q :=
        Finset.le_sup (f := fun j => (q j).natAbs) (Finset.mem_univ i)
      have hqi : (q i).natAbs ≤ R k := hi.trans (hq.le.trans (hinside k))
      simpa using (show ((q i).natAbs : ℤ) ≤ (R k : ℤ) by exact_mod_cast hqi)
    exact (exclusionCubeMean_local_norm_le hd g q (m k+3) hr).trans hk.le

end LorentzMirror.Homogenization

import LorentzMirror.Homogenization.ContinuumTerminalMass

open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization
noncomputable section
variable {d : ℕ}

/-- Subdivide a physical box into `m` equal intervals in each
coordinate, retaining its half-open boundary convention. -/
def terminalMassMeshCorner (l u : Space d) (m : ℕ) (j : Fin d → ℕ) : Space d :=
  WithLp.toLp 2 (fun i => l i + ((j i : ℝ) / m) * (u i - l i))

def terminalMassMeshBox (l u : Space d) (m : ℕ) (j : Fin d → Fin m) : Set (Space d) :=
  terminalMassBox (terminalMassMeshCorner l u m (fun i => (j i).val))
    (terminalMassMeshCorner l u m (fun i => (j i).val+1))

theorem terminalMassMeshBox_measurableSet (l u : Space d) (m : ℕ) (j : Fin d → Fin m) :
    MeasurableSet (terminalMassMeshBox l u m j) :=
  terminalMassBox_measurableSet _ _

theorem terminalMassMeshBox_ordered (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) (j : Fin d → Fin m) (i : Fin d) :
    terminalMassMeshCorner l u m (fun i => (j i).val) i <
      terminalMassMeshCorner l u m (fun i => (j i).val+1) i := by
  change l i + ((j i : ℕ) : ℝ) / m * (u i - l i) <
    l i + (((j i : ℕ)+1 : ℕ) : ℝ) / m * (u i - l i)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj : ((j i : ℕ) : ℝ) < (((j i : ℕ)+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (j i).val
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right hm').2 hj)
    (sub_pos.mpr (hlu i))) _

theorem terminalMassMeshBox_subset (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) (j : Fin d → Fin m) :
    terminalMassMeshBox l u m j ⊆ terminalMassBox l u := by
  intro x hx i
  obtain ⟨hl,hu⟩ := hx i
  change l i + ((j i : ℕ) : ℝ)/m*(u i-l i) ≤ x i at hl
  change x i < l i + (((j i : ℕ)+1 : ℕ) : ℝ)/m*(u i-l i) at hu
  have hdiv : (((j i : ℕ)+1 : ℕ) : ℝ)/m ≤ 1 :=
    (div_le_one (by exact_mod_cast hm)).2 (by exact_mod_cast Nat.succ_le_of_lt (j i).isLt)
  have hprod := mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr (hlu i).le)
  have h₀ : l i ≤ l i + ((j i : ℕ) : ℝ)/m*(u i-l i) :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (hlu i).le))
  exact ⟨h₀.trans hl,hu.trans_le (by linarith)⟩

theorem terminalMassMeshBox_mem_iff (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) (x : Space d) (j : Fin d → Fin m) :
    x ∈ terminalMassMeshBox l u m j ↔
    ∀ i, ⌊(x i - l i) * m / (u i - l i)⌋ = (j i : ℕ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold terminalMassMeshBox terminalMassBox
  change (∀ i, l i + ((j i : ℕ) : ℝ)/m*(u i-l i) ≤ x i ∧
    x i < l i + (((j i : ℕ)+1 : ℕ) : ℝ)/m*(u i-l i)) ↔ _
  apply forall_congr'
  intro i
  have hi : 0 < u i - l i := sub_pos.mpr (hlu i)
  rw [Int.floor_eq_iff, le_div_iff₀ hi, div_lt_iff₀ hi]
  push_cast
  have eqn (r : ℝ) : (l i + r/m*(u i-l i) - l i)*m = r*(u i-l i) := by
    field_simp [hm'.ne']
    ring
  rw [← eqn ((j i : ℕ) : ℝ), ← eqn ((j i : ℕ) + 1 : ℝ)]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨mul_le_mul_of_nonneg_right (sub_le_sub_right ha _) hm'.le,
      mul_lt_mul_of_pos_right (sub_lt_sub_right hb _) hm'⟩
  · rintro ⟨ha,hb⟩
    exact ⟨(sub_le_sub_iff_right _).1 (le_of_mul_le_mul_right ha hm'),
      (sub_lt_sub_iff_right _).1 (lt_of_mul_lt_mul_right hb hm'.le)⟩

theorem terminalMassMeshBox_cover (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) :
    (⋃ j : Fin d → Fin m, terminalMassMeshBox l u m j) = terminalMassBox l u := by
  ext x
  rw [mem_iUnion]
  refine ⟨fun ⟨j,hj⟩ => terminalMassMeshBox_subset l u m hm hlu j hj,fun hx => ?_⟩
  let q i : ℤ := ⌊(x i - l i) * m / (u i - l i)⌋
  have hq (i : Fin d) : 0 ≤ q i ∧ q i < (m : ℤ) := by
    have hi := hx i
    have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
    have h0 : 0 ≤ (x i-l i)*m/(u i-l i) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hi.1) hmR.le) (sub_nonneg.mpr (hlu i).le)
    refine ⟨Int.floor_nonneg.mpr h0,?_⟩
    unfold q
    rw [Int.floor_lt,div_lt_iff₀ (sub_pos.mpr (hlu i))]
    push_cast
    rw [mul_comm (m : ℝ)]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_right hi.2 _) hmR
  let j (i : Fin d) : Fin m :=
    ⟨(q i).toNat, by
      have hh : ((q i).toNat : ℤ) < (m : ℤ) := by
        rw [Int.toNat_of_nonneg (hq i).1]
        exact (hq i).2
      exact_mod_cast hh⟩
  exact ⟨j,(terminalMassMeshBox_mem_iff l u m hm hlu x j).2
    (fun i => (Int.toNat_of_nonneg (hq i).1).symm)⟩

theorem terminalMassMeshBox_disjoint (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) :
    Pairwise (fun j k : Fin d → Fin m =>
      Disjoint (terminalMassMeshBox l u m j) (terminalMassMeshBox l u m k)) := by
  intro j k hne
  refine Set.disjoint_left.mpr fun x hj hk => hne ?_
  have h₁ := (terminalMassMeshBox_mem_iff l u m hm hlu x j).1 hj
  have h₂ := (terminalMassMeshBox_mem_iff l u m hm hlu x k).1 hk
  funext i
  apply Fin.ext
  exact_mod_cast (h₁ i).symm.trans (h₂ i)

theorem terminalMassMeshBox_dist_corner (l u : Space d) (m : ℕ) (hm : 0 < m)
    (hlu : ∀ i, l i < u i) (j : Fin d → Fin m) (x : Space d)
    (hx : x ∈ terminalMassMeshBox l u m j) :
    dist x (terminalMassMeshCorner l u m (fun i => (j i).val)) ≤ ‖u-l‖ / m := by
  let y := terminalMassMeshCorner l u m (fun i => (j i).val)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hc (i : Fin d) : ‖x i - y i‖ ≤ ‖(u-l) i‖ / m := by
    obtain ⟨hl,hu⟩ := hx i
    have he : terminalMassMeshCorner l u m (fun i => (j i).val+1) i = y i + (u i - l i)/m := by
      change l i + (((j i : ℕ)+1 : ℕ) : ℝ)/m*(u i-l i) = l i + ((j i : ℕ) : ℝ)/m*(u i-l i) + _
      push_cast
      ring
    rw [he] at hu
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    change x i - y i ≤ |u i-l i|/m
    rw [abs_of_pos (sub_pos.mpr (hlu i))]
    linarith
  change dist x y ≤ _
  rw [dist_eq_norm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have hsum : (∑ i, ‖x i-y i‖^2) ≤ (∑ i, ‖(u-l) i‖^2) / (m:ℝ)^2 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
  have hh := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hm'.le] at hh
  exact hh

end
end LorentzMirror.Homogenization

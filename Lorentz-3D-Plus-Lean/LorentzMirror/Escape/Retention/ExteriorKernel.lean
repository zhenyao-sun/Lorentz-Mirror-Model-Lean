import LorentzMirror.Escape.Retention.ProbeMass
import LorentzMirror.Escape.Coefficient.MatchingWeights
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

namespace LorentzMirror.Retention

open scoped Classical BigOperators
open MeasureTheory

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Fresh scattering at a marked site, with incoming incidences indexed
by their outward-pointing half-port. The unmarked outcome is straight. -/
noncomputable def freshScatter (p : ℝ) (a b : Port d) : ℝ :=
  (if b = a.opposite then 1-p else 0) +
    (if b ≠ a then p / (Fintype.card (Port d) - 1) else 0)

theorem freshScatter_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : Port d) :
    0 ≤ freshScatter p a b := by
  have hn : (1 : ℝ) ≤ Fintype.card (Port d) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨a⟩ : 0 < Fintype.card (Port d))
  unfold freshScatter
  have hp0 := hp.1
  have hp1 := hp.2
  split_ifs <;> positivity

private theorem card_ports_gt_one (a : Port d) : 1 < Fintype.card (Port d) :=
  Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a,a.opposite,(Port.opposite_ne a).symm⟩⟩

theorem freshScatter_row_sum (p : ℝ) (a : Port d) : ∑ b, freshScatter p a b = 1 := by
  have hp : (Fintype.card (Port d) : ℝ) - 1 ≠ 0 := by
    have hc : (1 : ℝ) < Fintype.card (Port d) := by exact_mod_cast card_ports_gt_one a
    exact (sub_pos.mpr hc).ne'
  simp only [freshScatter,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.sum_erase_add (s := (Finset.univ : Finset (Port d)))
    (f := fun b => if b ≠ a then p / (Fintype.card (Port d) - 1) else 0)
    (Finset.mem_univ a)]
  simp only [ne_eq,not_true_eq_false,ite_false,add_zero]
  rw [Finset.sum_congr rfl (g := fun _ => p / (Fintype.card (Port d) - 1))
    (fun b hb => if_pos (Finset.ne_of_mem_erase hb)),Finset.sum_const,nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,
    Nat.cast_sub (by have := card_ports_gt_one a; omega),Nat.cast_one]
  field_simp
  ring

theorem freshScatter_symm (p : ℝ) (a b : Port d) :
    freshScatter p a b = freshScatter p b a := by
  have he : b = a.opposite ↔ a = b.opposite :=
    ⟨fun h => by rw [h,Port.opposite_opposite],fun h => by rw [h,Port.opposite_opposite]⟩
  have hne : b ≠ a ↔ a ≠ b := not_congr eq_comm
  unfold freshScatter
  congr 1
  · by_cases h : b = a.opposite
    · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    · rw [ite_eq_right h,ite_eq_right ((not_congr he).mp h)]
  · by_cases h : b = a
    · rw [ite_eq_right (not_not_intro h),ite_eq_right (not_not_intro h.symm)]
    · rw [ite_eq_left (show b ≠ a from h),ite_eq_left (show a ≠ b from Ne.symm h)]

theorem freshScatter_col_sum (p : ℝ) (b : Port d) : ∑ a, freshScatter p a b = 1 := by
  simpa only [freshScatter_symm p _ b] using freshScatter_row_sum p b


/-- The fresh scattering kernel is the exact one-site transition
probability of the frozen matching law at an untouched site. -/
theorem freshScatter_eq_siteLaw {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a b : Port d) :
    freshScatter p a b = (siteLaw d p {m | m a = b}).toReal := by
  by_cases hab : b = a
  · subst b
    have he : {m : Matching d | m a = a} = ∅ := by ext m; simp [m.apply_ne]
    have hn : a ≠ a.opposite := (Port.opposite_ne a).symm
    rw [he,measure_empty,ENNReal.toReal_zero,freshScatter,ite_eq_right hn,
      ite_eq_right (not_not_intro rfl),zero_add]
  · rw [LorentzMirror.Escape.Coefficient.siteLaw_real_pair hp hab]
    have hc : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
    unfold freshScatter
    rw [ite_eq_left (show b ≠ a from hab),hc,Nat.cast_mul,Nat.cast_ofNat]
    by_cases he : b = a.opposite
    · rw [ite_eq_left he,ite_eq_left he.symm,mul_one]
    · have hn : ¬a.opposite = b := fun h => he h.symm
      rw [ite_eq_right he,ite_eq_right hn,mul_zero]

/-- A fixed exterior gives a partial permutation from outgoing ports to
the next interior arrival. Unmatched outgoing ports are killing arms. -/
structure ExteriorLinks (ι : Type*) (d : ℕ) where
  move : ι × Port d → Option (ι × Port d)
  injective_on_live : ∀ {a b x}, move a = some x → move b = some x → a = b

namespace ExteriorLinks

variable (L : ExteriorLinks ι d)

noncomputable def kernel (p : ℝ) (a y : ι × Port d) : ℝ :=
  ∑ b : Port d, if L.move (a.1,b) = some y then freshScatter p a.2 b else 0

theorem kernel_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a y : ι × Port d) :
    0 ≤ L.kernel p a y := by
  unfold kernel
  exact Finset.sum_nonneg fun b _ => by split <;> first | exact freshScatter_nonneg hp _ _ | exact le_rfl

/-- A live target has one exterior predecessor, so its entire incoming
mass is one fresh scattering column. A target with no predecessor has
zero incoming mass. -/
theorem kernel_col_sum (p : ℝ) (y : ι × Port d) :
    (∑ a, L.kernel p a y) = if ∃ a, L.move a = some y then 1 else 0 := by
  classical
  by_cases hy : ∃ a, L.move a = some y
  · obtain ⟨z,hz⟩ := hy
    have hu (i : ι) (b : Port d) : L.move (i,b) = some y ↔ i = z.1 ∧ b = z.2 := by
      constructor
      · intro h
        have hz' := L.injective_on_live h hz
        exact ⟨congrArg Prod.fst hz',congrArg Prod.snd hz'⟩
      · rintro ⟨rfl,rfl⟩
        exact hz
    rw [if_pos ⟨z,hz⟩,Fintype.sum_prod_type]
    simp only [kernel,hu,ite_and,Finset.ite_sum_zero]
    -- Collapse first the site of the exterior predecessor, then its port.
    simp [freshScatter_col_sum]
  · rw [if_neg hy]
    have h (a : ι × Port d) (b : Port d) : L.move (a.1,b) ≠ some y := fun he => hy ⟨_,he⟩
    simp [kernel,h]

/-- Preserving the unnormalized maximal atom after the root seed remains
valid under an arbitrary fixed exterior satisfying the actual port
linking constraint. -/
theorem propagateMass_kernel_iterate {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (mass : ι × Port d → ℝ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ x, mass x ≤ C)
    (n : ℕ) (y : ι × Port d) :
    (propagateMass (L.kernel p))^[n] mass y ≤ C :=
  averaged_atom_le_iterate (L.kernel p) (L.kernel_nonneg hp) (fun y => by
    rw [L.kernel_col_sum]
    split <;> norm_num) mass C hC hm n y

end ExteriorLinks

end LorentzMirror.Retention

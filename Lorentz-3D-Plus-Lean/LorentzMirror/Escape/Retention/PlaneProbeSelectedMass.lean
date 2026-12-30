import LorentzMirror.Escape.Retention.PlaneProbeSelectedLaw

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] {d : ℕ}

theorem ExteriorLinks.wordPayoff_sum_targets [DecidableEq ι] (L : ExteriorLinks ι d) (p : ℝ)
    (w : List (Port d)) (x : ι × Port d) :
    (∑ y : ι × Port d, L.wordPayoff p (fun z => if z = y then 1 else 0) w x) =
      L.wordPayoff p (fun _ => 1) w x := by
  induction w generalizing x with
  | nil => simp [wordPayoff]
  | cons b w ih =>
      simp only [wordPayoff]
      cases hm : L.move (x.1,b) with
      | none => simp
      | some next =>
          simp only [Option.elim_some,← Finset.mul_sum]
          rw [ih]

theorem ExteriorLinks.wordPayoff_sum_le_one (L : ExteriorLinks ι d) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (R : ℕ) (x : ι × Port d) :
    (∑ w : ProbeWords d R, L.wordPayoff p (fun _ => 1) w.ports x) ≤ 1 := by
  induction R generalizing x with
  | zero =>
      change (∑ _ : Unit, (1 : ℝ)) ≤ 1
      simp
  | succ R ih =>
      change (∑ s : Port d × ProbeWords d R,
        L.wordPayoff p (fun _ => 1) (s.1 :: s.2.ports) x) ≤ 1
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum (g := fun b : Port d => freshScatter p x.2.opposite b)
        fun b _ => ?_).trans_eq (freshScatter_row_sum p x.2.opposite)
      simp only [wordPayoff]
      cases hm : L.move (x.1,b) with
      | none => simpa using freshScatter_nonneg hp x.2.opposite b
      | some next =>
          simp only [Option.elim_some,← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (ih (next.1,next.2.opposite))
            (freshScatter_nonneg hp _ _)).trans_eq (mul_one _)

namespace ClippedUnionExterior

variable {I : Type*} [Fintype I] {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}

theorem selectedArrivalMass_nonneg
    (report : ClippedUnionExterior (width := width) lower positive)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {k : ℕ} (desired : Fin (k+1) ↪ Fin d)
    (N R : ℕ) (x y : UnionVelocity width) :
    0 ≤ report.selectedArrivalMass p desired N R x y := by
  apply Finset.sum_nonneg
  intro w _
  split
  · apply report.exteriorLinks.wordPayoff_nonneg hp
    intro z
    split <;> norm_num
  · exact le_rfl

theorem selectedArrivalMass_sum_le_one
    (report : ClippedUnionExterior (width := width) lower positive)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {k : ℕ} (desired : Fin (k+1) ↪ Fin d)
    (N R : ℕ) (x : UnionVelocity width) :
    (∑ y, report.selectedArrivalMass p desired N R x y) ≤ 1 := by
  unfold selectedArrivalMass
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun w : ProbeWords d R => report.exteriorLinks.wordPayoff p (fun _ => 1) w.ports x)
    fun w _ => ?_).trans (report.exteriorLinks.wordPayoff_sum_le_one hp R x)
  by_cases hs : selectedProbeWord x.2 w.ports N desired
  · simp only [hs,ite_true]
    exact (report.exteriorLinks.wordPayoff_sum_targets p w.ports x).le
  · simp only [hs,ite_false,Finset.sum_const_zero]
    exact report.exteriorLinks.wordPayoff_nonneg hp (fun _ => 1) (fun _ => zero_le_one) w.ports x

/-- The actual mass after early killing and word selection when the
box and then the starting point in its plane are uniform. -/
noncomputable def selectedBoxMass
    (report : ClippedUnionExterior (width := width) lower positive)
    {k B : ℕ} (p : ℝ) (desired : Fin (k+1) ↪ Fin d) (N R : ℕ)
    (start : I → Fin B × Fin B → UnionVelocity width) (y : UnionVelocity width) : ℝ :=
  ∑ j, (1/(Fintype.card I : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
    report.selectedArrivalMass p desired N R (start j x) y

theorem selectedBoxMass_nonneg
    (report : ClippedUnionExterior (width := width) lower positive)
    {k B : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) (desired : Fin (k+1) ↪ Fin d) (N R : ℕ)
    (start : I → Fin B × Fin B → UnionVelocity width) (y : UnionVelocity width) :
    0 ≤ report.selectedBoxMass p desired N R start y := by
  unfold selectedBoxMass
  exact Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => mul_nonneg (by positivity)
      (report.selectedArrivalMass_nonneg hp desired N R (start j x) y))

theorem selectedBoxMass_sum_le_one
    (report : ClippedUnionExterior (width := width) lower positive)
    [Nonempty I] {k B : ℕ} (hB : 0 < B)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (desired : Fin (k+1) ↪ Fin d) (N R : ℕ)
    (start : I → Fin B × Fin B → UnionVelocity width) :
    (∑ y, report.selectedBoxMass p desired N R start y) ≤ 1 := by
  have hB' : 0 < (B : ℝ) := by exact_mod_cast hB
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinner (j : I) :
      (∑ y, ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
        report.selectedArrivalMass p desired N R (start j x) y) ≤ 1 := by
    rw [Finset.sum_comm]
    have hswap (x : Fin B × Fin B) :
        (∑ y, (1/(B : ℝ)^2) * report.selectedArrivalMass p desired N R (start j x) y) =
        (1/(B : ℝ)^2) * (∑ y, report.selectedArrivalMass p desired N R (start j x) y) :=
      (Finset.mul_sum ..).symm
    simp_rw [hswap]
    calc
      _ ≤ ∑ _ : Fin B × Fin B, (1/(B : ℝ)^2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hh := report.selectedArrivalMass_sum_le_one hp desired N R (start j x)
        exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ (1/(B : ℝ)^2) by positivity)).trans_eq
          (mul_one _)
      _ = 1 := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul]; field_simp
  unfold selectedBoxMass
  rw [Finset.sum_comm]
  have hswap (j : I) :
      (∑ y, (1/(Fintype.card I : ℝ)) * ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
        report.selectedArrivalMass p desired N R (start j x) y) =
        (1/(Fintype.card I : ℝ)) * (∑ y, ∑ x : Fin B × Fin B, (1/(B : ℝ)^2) *
          report.selectedArrivalMass p desired N R (start j x) y) := (Finset.mul_sum ..).symm
  simp_rw [hswap]
  calc
    _ ≤ ∑ _ : I, (1/(Fintype.card I : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa using mul_le_mul_of_nonneg_left (hinner j) (by positivity)
    _ = 1 := by simp [nsmul_eq_mul,hI.ne']

end ClippedUnionExterior

end LorentzMirror.Retention

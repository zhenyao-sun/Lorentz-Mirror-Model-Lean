import LorentzMirror.Escape.RootLate.FreshDissipation

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Retention

variable {ι : Type*} [Fintype ι] {d : ℕ}

def routePull (L : ExteriorLinks ι d) (f : ι × Port d → ℝ) (a : ι × Port d) : ℝ :=
  (L.move a).elim 0 f

noncomputable def freshPull (L : ExteriorLinks ι d) (p : ℝ) (f : ι × Port d → ℝ)
    (a : ι × Port d) : ℝ :=
  ∑ y, L.kernel p a y * f y

def latticeNormSq (f : ι × Port d → ℝ) : ℝ := ∑ a, f a ^ 2

noncomputable def directionalMean (f : Port d → ℝ) : ℝ := (∑ a, f a) / Fintype.card (Port d)

noncomputable def angularEnergy (f : ι × Port d → ℝ) : ℝ :=
  ∑ i, directionalNormSq (fun a => f (i,a) - directionalMean (fun b => f (i,b)))

theorem freshPull_factor (L : ExteriorLinks ι d) (p : ℝ) (f : ι × Port d → ℝ)
    (a : ι × Port d) :
    freshPull L p f a = scatterApply p (fun b => routePull L f (a.1,b)) a.2 := by
  unfold freshPull ExteriorLinks.kernel scatterApply
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  cases h : L.move (a.1,b) with
  | none => simp [routePull,h]
  | some y => simp [routePull,h]

theorem routePull_contract (L : ExteriorLinks ι d) (f : ι × Port d → ℝ) :
    latticeNormSq (routePull L f) ≤ latticeNormSq f := by
  classical
  have h (a : ι × Port d) : (routePull L f a)^2 =
      ∑ y, if L.move a = some y then f y ^ 2 else 0 := by
    cases h : L.move a <;> simp [routePull,h]
  unfold latticeNormSq
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : ∃ a, L.move a = some y
  · obtain ⟨a,ha⟩ := hy
    have he (b : ι × Port d) : L.move b = some y ↔ b = a :=
      ⟨fun h => L.injective_on_live h ha,fun h => h ▸ ha⟩
    simp [he]
  · simp [not_exists.mp hy,sq_nonneg]

theorem directionalMean_center (hd : 0 < d) (f : Port d → ℝ) :
    (∑ a, (f a - directionalMean f)) = 0 := by
  have h : (Fintype.card (Port d) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Port.first hd⟩).ne'
  unfold directionalMean
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  field_simp
  <;> ring

/-- Dissipation for the actual fresh fixed-exterior kernel, in its physical
factoring order of scattering followed by one interior bond or exterior
link. Only angular nonuniformity after pulling back the links enters this
one-step dissipation. -/
theorem killed_angular_dissipation (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ι × Port d → ℝ) :
    p/2 * angularEnergy (routePull L f) ≤ latticeNormSq f - latticeNormSq (freshPull L p f) := by
  have h (i : ι) : p/2 * directionalNormSq
      (fun a => routePull L f (i,a) - directionalMean (fun b => routePull L f (i,b))) ≤
      directionalNormSq (fun a => routePull L f (i,a)) -
        directionalNormSq (fun a => freshPull L p f (i,a)) := by
    simpa only [freshPull_factor] using scatterApply_dissipates hd hp
      (fun b => routePull L f (i,b)) _ (directionalMean_center (by omega : 0 < d) _)
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ => h i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at hs
  change p/2 * angularEnergy (routePull L f) ≤ _ at hs
  unfold directionalNormSq at hs
  calc
    _ ≤ latticeNormSq (routePull L f) - latticeNormSq (freshPull L p f) := by
      unfold latticeNormSq
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      exact hs
    _ ≤ _ := sub_le_sub_right (routePull_contract L f) _

/-- The no-turn part, including the straight identification between the
incoming half-port and its outgoing continuation. -/
def straightPull (L : ExteriorLinks ι d) (f : ι × Port d → ℝ) (a : ι × Port d) : ℝ :=
  routePull L f (a.1,a.2.opposite)

theorem killed_transport_error (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ι × Port d → ℝ) :
    latticeNormSq (fun a => freshPull L p f a - straightPull L f a) ≤
      4*p^2 * angularEnergy (routePull L f) := by
  have h (i : ι) : directionalNormSq
      (fun a => freshPull L p f (i,a) - straightPull L f (i,a)) ≤
      4*p^2*directionalNormSq (fun a => routePull L f (i,a) -
        directionalMean (fun b => routePull L f (i,b))) := by
    simpa only [freshPull_factor, straightPull] using scatterApply_straight_error hd hp
      (fun b => routePull L f (i,b)) _ (directionalMean_center (by omega : 0 < d) _)
  unfold latticeNormSq angularEnergy
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

theorem latticeNormSq_add_le (f g : ι × Port d → ℝ) :
    latticeNormSq (fun a => f a + g a) ≤ 2*(latticeNormSq f + latticeNormSq g) := by
  unfold latticeNormSq
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by nlinarith only [sq_nonneg (f a-g a)]

private theorem centered_minimizes (hd : 0 < d) (f : Port d → ℝ) (c : ℝ) :
    directionalNormSq (fun a => f a - directionalMean f) ≤ directionalNormSq (fun a => f a-c) := by
  let t := directionalMean f
  have he (a : Port d) : (f a-c)^2 = (f a-t)^2 + 2*(t-c)*(f a-t) + (t-c)^2 := by ring
  have ht : (∑ a, (f a-t)) = 0 := directionalMean_center hd f
  calc
    _ ≤ directionalNormSq (fun a => f a-t) + (Fintype.card (Port d):ℝ)*(t-c)^2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = _ := by
      unfold directionalNormSq
      simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,ht,mul_zero,add_zero,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem angularEnergy_le_distance (hd : 0 < d) (f : ι × Port d → ℝ) (c : ι → ℝ) :
    angularEnergy f ≤ latticeNormSq (fun a => f a - c a.1) := by
  unfold angularEnergy latticeNormSq
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => centered_minimizes hd _ (c i)

/-- Control angular fluctuations of the input and its straight transport
error by the actual fresh residual and the angular fluctuations of the
transported input. This gives both contributions used in the kinetic
coercivity estimate. -/
theorem killed_residual_energy (L : ExteriorLinks ι d) (hd : 2 ≤ d)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ι × Port d → ℝ) :
    angularEnergy f ≤ 2*(latticeNormSq (fun a => f a - freshPull L p f a) +
      angularEnergy (routePull L f)) ∧
    latticeNormSq (fun a => f a - straightPull L f a) ≤
      2*(latticeNormSq (fun a => f a - freshPull L p f a) +
         4*p^2*angularEnergy (routePull L f)) := by
  let g := routePull L f
  let c := fun i => directionalMean (fun a => g (i,a))
  let h := fun a => freshPull L p f a - c a.1
  let r := fun a => f a - freshPull L p f a
  have hcenter (i : ι) : (∑ a : Port d, (g (i,a) - c i)) = 0 :=
    directionalMean_center (by omega : 0 < d) _
  have hfluc : latticeNormSq h ≤ angularEnergy g := by
    have hh (i : ι) : directionalNormSq (fun a => h (i,a)) ≤
        directionalNormSq (fun a => g (i,a) - c i) := by
      have h' := scatterApply_meanZero_contract hd hp _ (hcenter i)
      have hh : scatterApply p (fun a => g (i,a) - c i) = fun a => h (i,a) := by
        funext a
        change scatterApply p (fun a => g (i,a) - c i) a = freshPull L p f (i,a) - c i
        rw [scatterApply_center,freshPull_factor]
      rw [hh] at h'
      exact h'.trans (mul_le_of_le_one_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [hp.1]))
    unfold latticeNormSq angularEnergy
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun i _ => hh i
  have hsum : (fun a => f a - c a.1) = fun a => r a + h a := by
    funext a
    dsimp [r,h]
    ring
  have htrans : (fun a => f a - straightPull L f a) =
      fun a => r a + (freshPull L p f a - straightPull L f a) := by
    funext a
    dsimp [r]
    ring
  constructor
  · have ha := angularEnergy_le_distance (by omega : 0 < d) f c
    rw [hsum] at ha
    exact ha.trans ((latticeNormSq_add_le r h).trans (by linarith))
  · rw [htrans]
    exact (latticeNormSq_add_le r _).trans (by linarith [killed_transport_error L hd hp f])

end LorentzMirror.Escape.RootLate

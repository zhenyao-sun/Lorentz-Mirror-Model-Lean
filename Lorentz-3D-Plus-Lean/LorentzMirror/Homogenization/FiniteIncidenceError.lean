import LorentzMirror.Homogenization.FairReportCurrentError
import LorentzMirror.Homogenization.RootedCurrentSamplingBudget

open scoped Classical BigOperators Matrix

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments DirectedNetwork

theorem clipIncidenceCurrent_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    clipIncidenceCurrent M (-x) = -clipIncidenceCurrent M x := by
  unfold clipIncidenceCurrent
  by_cases hx₁ : x ≤ -M
  · have hx₂ : M ≤ -x := by linarith
    rw [min_eq_left hx₂,max_eq_right (by linarith),min_eq_right (by linarith : x ≤ M),
      max_eq_left hx₁,neg_neg]
  · by_cases hx₂ : M ≤ x
    · rw [min_eq_right (by linarith : -x ≤ M),max_eq_left (by linarith : -x ≤ -M),
        min_eq_left hx₂,max_eq_right (by linarith : -M ≤ M)]
    · rw [min_eq_right (by linarith : -x ≤ M),max_eq_right (by linarith : -M ≤ -x),
        min_eq_right (le_of_not_ge hx₂),max_eq_right (le_of_not_ge hx₁)]

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (K : Finset (Site d))
    (s : V.PathSigns ω)

local notation "O" => V.orientationFromSigns ω K s
local notation "G" => V.directed ω K O

/-- Read both approximants outward at the same named incidence of the
physical network. Absent ports contribute zero to the error. -/
noncomputable def finiteIncidenceCurrentError (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) : ℝ :=
  if a.2 ∈ finiteCurrentPorts V ω s K a.1 then
    (finiteNamedIncidenceCurrent V ω K (finitePhysicalCoordinatePotential V ω K s i) a -
      clipIncidenceCurrent M ((finiteNamedPolynomialCurrent V ω s K i N coeff (.inl a)).getD 0))^2
  else 0

theorem finiteIncidenceCurrentError_nonneg (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (M : ℝ) :
    0 ≤ finiteIncidenceCurrentError V ω K s a i N coeff M := by
  unfold finiteIncidenceCurrentError
  split <;> positivity

/-- The total outward-incidence error is at most twice the oriented
arrow error, with the same physical clip on either end of an arrow. -/
theorem sum_finiteIncidenceCurrentError_le (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    (∑ x ∈ V.sites, ∑ p : Port d, finiteIncidenceCurrentError V ω K s (x,p) i N coeff M) ≤
      2 * ∑ e, physicalArrowCurrentError V ω K O i N coeff M e := by
  let u := finitePhysicalCoordinatePotential V ω K s i
  let v := finiteNamedPolynomialPotential V ω s K i N coeff
  let φ (a b : ℝ) := (a - clipIncidenceCurrent M b)^2
  have hb (x : Site d) (p : Port d) :
      (finiteNamedPolynomialCurrent V ω s K i N coeff (.inl (x,p))).getD 0 =
        finiteNamedIncidenceCurrent V ω K v (x,p) := rfl
  have hs (x : Site d) :
      (∑ p : Port d, finiteIncidenceCurrentError V ω K s (x,p) i N coeff M) =
        ∑ p ∈ finiteCurrentPorts V ω s K x,
          φ (finiteNamedIncidenceCurrent V ω K u (x,p)) (finiteNamedIncidenceCurrent V ω K v (x,p)) := by
    simp only [finiteIncidenceCurrentError,hb,φ,u]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp_rw [hs]
  have hflip (a b : ℝ) : φ (-a) (-b) = φ a b := by
    unfold φ
    rw [clipIncidenceCurrent_neg hM]
    ring
  refine (finiteNamedIncidenceCurrent_cost_site_mass_le V ω K s u v φ hflip
    (fun a b => sq_nonneg _)).trans_eq ?_
  have hf : coordinateCurrentForce G (V.coordinate ω K i) = (G).incidence (V.displacement ω K O i) := by
    funext x
    exact add_comm _ _
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  unfold physicalArrowCurrentError φ
  have hu : (fun y : V.Interior ω K => u y.val.val) =
      (G).heatTailPotential (coordinateCurrentForce G (V.coordinate ω K i)) 0 :=
    funext (finitePhysicalCoordinatePotential_on_interior V ω K s i)
  have hv : (fun y : V.Interior ω K => v y.val.val) =
      ((∑ k ∈ Finset.range N, coeff k • (G).groundedMatrix ^ k) *ᵥ
        coordinateCurrentForce G (V.coordinate ω K i)) :=
    funext (finiteNamedPolynomialPotential_eq_matrix V ω K s i N coeff)
  simp only
  rw [hu,hv,hf]
  unfold groundedPolynomialCurrent
  have hP : (∑ k ∈ Finset.range N, coeff k • (G).groundedMatrix ^ k) *ᵥ
      ((G).incidence (V.displacement ω K O i)) =
      fun x => ∑ k ∈ Finset.range N, coeff k *
        ((G).groundedMatrix ^ k *ᵥ (G).incidence (V.displacement ω K O i)) x := by
    rw [Matrix.sum_mulVec]
    funext x
    simp only [Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  rw [hP]

/-- One fixed-offset port sampled from a uniform original cell costs
at most twice the cell volume times the normalized arrow error. -/
theorem ambientFixedPortCurrentError_le {B m : ℕ} (hB : 0 < B) (hm : 0 < m)
    (hV : V.sites = cube d (B*m)) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) :
    ((∑ c : AmbientCell d m,
      finiteIncidenceCurrentError V ω K s (ambientCellCorner B c + a.1,a.2) i N coeff M) /
      Fintype.card (AmbientCell d m)) ≤
      (2*(B : ℝ)^d) *
        ((∑ e, physicalArrowCurrentError V ω K O i N coeff M e) / V.sites.card) := by
  let cost (x : Site d) := ∑ p : Port d, finiteIncidenceCurrentError V ω K s (x,p) i N coeff M
  have hn (x : Site d) : 0 ≤ cost x :=
    Finset.sum_nonneg (fun p _ => finiteIncidenceCurrentError_nonneg V ω K s (x,p) i N coeff M)
  have hp (x : Site d) :
      finiteIncidenceCurrentError V ω K s (x,a.2) i N coeff M ≤
        if x ∈ V.sites then cost x else 0 := by
    by_cases hx : x ∈ V.sites
    · rw [ite_eq_left hx]
      exact Finset.single_le_sum (fun p _ => finiteIncidenceCurrentError_nonneg V ω K s
        (x,p) i N coeff M) (Finset.mem_univ a.2)
    · rw [ite_eq_right hx]
      unfold finiteIncidenceCurrentError
      split
      · rename_i h
        exact False.elim (hx ((Finset.mem_filter.mp h).2.2.1))
      · rfl
  calc
    _ ≤ (∑ c : AmbientCell d m, if ambientCellCorner B c + a.1 ∈ V.sites then
        cost (ambientCellCorner B c + a.1) else 0) / Fintype.card (AmbientCell d m) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => hp _) (Nat.cast_nonneg _)
    _ ≤ (B : ℝ)^d * ((∑ x ∈ V.sites, cost x) / V.sites.card) := by
      rw [hV]
      exact ambientCell_fixedOffset_cost_le hB hm a.1 cost hn
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sum_finiteIncidenceCurrentError_le V ω K s i N coeff hM) (Nat.cast_nonneg V.sites.card))
        (show 0 ≤ (B : ℝ)^d by positivity)
      exact h.trans_eq (by ring)

end LorentzMirror.Homogenization

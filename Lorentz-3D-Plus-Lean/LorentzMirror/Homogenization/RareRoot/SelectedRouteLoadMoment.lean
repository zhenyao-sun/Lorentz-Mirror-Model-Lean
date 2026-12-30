import LorentzMirror.Homogenization.RareRoot.SelectedRouteLoad
import LorentzMirror.Escape.Retention.ClippedTripleGeometry
import Mathlib.Analysis.SpecificLimits.Normed

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open MeasureTheory Filter Set
open scoped Classical ENNReal Topology BigOperators unitInterval

namespace LorentzMirror.Homogenization

variable {d B b : ℕ} [NeZero B] [NeZero b]

theorem summable_geometric_times_double_exp {D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s)
    (hs₁ : s < 1) : Summable fun j : ℕ => D^j * s^(2^j : ℕ) := by
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2 : ℝ) < 1)
  have hsmall := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs₁).const_mul D)
  have he : ∀ᶠ j : ℕ in atTop, D * s^j < 1/2 := by
    exact (by simpa only [mul_zero] using hsmall :
      Tendsto (fun j : ℕ => D * s^j) atTop (𝓝 0)).eventually_lt_const (by norm_num)
  filter_upwards [he] with j hj
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  have hl : D * s^(2^j : ℕ) ≤ 1/2 :=
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs₁.le Nat.lt_two_pow_self.le) hD)).trans hj.le
  rw [pow_succ D,pow_succ 2,Nat.mul_two,pow_add]
  calc
    _ = (D^j * s^(2^j : ℕ)) * (D * s^(2^j : ℕ)) := by ring
    _ ≤ _ := by
      rw [mul_comm (1/2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hl (by positivity)

private theorem summable_sqrt_double_exp {D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (hs₁ : s < 1) :
    Summable fun j : ℕ => D^j * Real.sqrt (s^(2^j : ℕ)) := by
  have hp : Real.sqrt s < 1 := by simpa using Real.sqrt_lt_sqrt hs hs₁
  have he (n : ℕ) : Real.sqrt (s^n) = (Real.sqrt s)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hs _),ih,pow_succ]
  simpa only [he] using summable_geometric_times_double_exp hD (Real.sqrt_nonneg _) hp

/-- A physical cell ball contains at most the side-length power
number of lattice cells. -/
private def physicalCellBall (q : Site d) (R : ℕ) : Finset (Site d) :=
  cellSites (fun i => q i - R) (2*R+1)

private theorem mem_physicalCellBall (q x : Site d) (R : ℕ) :
    x ∈ physicalCellBall q R ↔ cellWithin R x q := by
  rw [physicalCellBall,mem_cellSites_iff_coordinates]
  constructor
  · intro h k
    have hk := h k
    change q k - (R : ℤ) ≤ x k ∧ x k < q k - (R : ℤ) + ((2*R+1 : ℕ) : ℤ) at hk
    change |x k - q k| ≤ (R : ℤ)
    rw [abs_le]
    push_cast at hk
    omega
  · intro h k
    have hk := abs_le.mp (h k)
    change q k - (R : ℤ) ≤ x k ∧ x k < q k - (R : ℤ) + ((2*R+1 : ℕ) : ℤ)
    push_cast
    omega

private theorem physicalCellBall_card_le (q : Site d) (R : ℕ) :
    (physicalCellBall q R).card ≤ (2*R+1)^d := by
  unfold physicalCellBall cellSites
  exact Finset.card_image_le.trans (by simp)

private theorem eventually_cellWithin_anchorScale (hb : 1 < b) (q x : Site d) :
    ∃ j, cellWithin (2*b^j) x q := by
  let m := (Finset.univ : Finset (Fin d)).sup (fun i => (x i - q i).natAbs)
  refine ⟨m,fun i => ?_⟩
  have hm : (x i - q i).natAbs ≤ m := Finset.le_sup (f := fun j => (x j - q j).natAbs) (Finset.mem_univ i)
  have hb' : 2^m ≤ b^m := Nat.pow_le_pow_left (by omega) _
  have hh : (x i - q i).natAbs ≤ 2*b^m := by
    have h₀ := Nat.lt_two_pow_self (n := m)
    omega
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh

private theorem anchorShell_card_le (q : Site d) (R : ℕ) (S : Finset (Site d × Fin d)) :
    (S.filter fun link => cellWithin R link.1 q).card ≤ d * (2*R+1)^d := by
  have hsub : S.filter (fun link => cellWithin R link.1 q) ⊆
      (physicalCellBall q R).product (Finset.univ : Finset (Fin d)) := by
    intro link hl
    exact Finset.mem_product.mpr ⟨(mem_physicalCellBall _ _ _).mpr (Finset.mem_filter.mp hl).2,
      Finset.mem_univ _⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [show ((physicalCellBall q R).product (Finset.univ : Finset (Fin d))).card =
      (physicalCellBall q R).card * (Finset.univ : Finset (Fin d)).card from Finset.card_product _ _,
    Finset.card_univ,Fintype.card_fin,mul_comm d]
  exact Nat.mul_le_mul_right _ (physicalCellBall_card_le q R)

private theorem anchorScale_card_bound (hb : 1 ≤ b) (j : ℕ) :
    (2*(2*b^j)+1)^d ≤ 5^d * (b^d)^j := by
  have hp : 1 ≤ b^j := Nat.one_le_pow _ _ hb
  have h : 2*(2*b^j)+1 ≤ 5*b^j := by omega
  calc
    _ ≤ (5*b^j)^d := Nat.pow_le_pow_left h _
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j d]

/-- Uniform original-interval use-count second moment under the
true escaping-double-source geometry marginal. The sum is over all
start links in any finite window, with no independence assumption
between the routes. -/
theorem selectedOriginalPortUse_secondMoment_uniform
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (root : State d) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : State d) (S : Finset (Site d × Fin d)),
      (∫ z, (routeUseCount S (selectedOriginalPortUse (B := B) L M K h s) z)^2
        ∂originalRoutePalm (b := b) p root) ≤ C := by
  classical
  let μ := originalRoutePalm (b := b) p root
  let _ : IsProbabilityMeasure μ := originalRoutePalm_probability p root hθ
  let θ := environmentLaw d p {ω | Nonreturning ω root}
  let A : ℝ := (θ⁻¹ * 8).toReal
  let t : ℝ := r.toReal
  let D : ℝ := (b^d : ℕ)
  let c : ℝ := (d * 5^d : ℕ)
  have ht₀ : 0 ≤ t := ENNReal.toReal_nonneg
  have ht₁ : t < 1 := by
    have hh : t ≤ (1/2 : ℝ) := by
      have he := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top (by norm_num) hr) (by norm_num)).mpr hr
      norm_num at he
      exact he
    linarith
  let budget (j : ℕ) : ℝ :=
    match j with
    | 0 => c
    | j+1 => c * D^(j+1) * (Real.sqrt A * Real.sqrt (t^(2^j : ℕ)))
  have hbudget (j : ℕ) : 0 ≤ budget j := by cases j <;> dsimp [budget,c,D,A] <;> positivity
  have hsum : Summable budget := by
    rw [← summable_nat_add_iff 1]
    have hz := (summable_sqrt_double_exp (show 0 ≤ D by positivity) ht₀ ht₁).mul_left
      (c * D * Real.sqrt A)
    convert hz using 1
    funext j
    simp [budget,pow_succ]
    ring
  refine ⟨(∑' j, budget j)^2, sq_nonneg _, fun s S => ?_⟩
  let q := gridCellIndex B s.1
  let level (x : Site d) := Nat.find (eventually_cellWithin_anchorScale hb q x)
  let uses := selectedOriginalPortUse (B := B) (b := b) L M K h s
  have hspec (x : Site d) : cellWithin (2*b^level x) x q :=
    Nat.find_spec (eventually_cellWithin_anchorScale hb q x)
  let shell (j : ℕ) := S.filter fun link => level link.1 = j
  have hcard (j : ℕ) : ((shell j).card : ℝ) ≤ c*D^j := by
    have hsub : shell j ⊆ S.filter (fun link => cellWithin (2*b^j) link.1 q) := by
      intro link hl
      obtain ⟨hS,hL⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hS,hL ▸ hspec link.1⟩
    have hh := ((Finset.card_le_card hsub).trans (anchorShell_card_le q (2*b^j) S)).trans
      (Nat.mul_le_mul_left d (anchorScale_card_bound (d := d) (b := b) hb.le j))
    dsimp [c,D]
    exact_mod_cast (by simpa [Nat.mul_assoc] using hh)
  have hbase (link : Site d × Fin d) : Real.sqrt (μ.real (uses link)) ≤ 1 := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mpr prob_le_one
  have hlevel (j : ℕ) (link : Site d × Fin d) (hl : link ∈ shell (j+1)) :
      Real.sqrt (μ.real (uses link)) ≤ Real.sqrt A * Real.sqrt (t^(2^j : ℕ)) := by
    have hkey := (Finset.mem_filter.mp hl).2
    have hf : ¬ cellWithin (2*b^j) q link.1 := by
      intro hh
      have he := Nat.find_min' (eventually_cellWithin_anchorScale hb q link.1) (cellWithin_comm.mp hh)
      change level link.1 ≤ j at he
      omega
    have hcut := originalRoutePalm_portUse_le hb L K M h p s root hθ link j r hr w hf
    have ht : θ⁻¹ * (8 * r^(2^j : ℕ)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hθ)
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (ne_top_of_le_ne_top (by norm_num) hr)))
    have hh := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ht).mpr hcut
    rw [← Real.sqrt_mul (by dsimp [A]; positivity)]
    apply Real.sqrt_le_sqrt
    simpa only [A,t,Measure.real,mul_assoc,ENNReal.toReal_mul,ENNReal.toReal_pow] using hh
  have hbudget' (j : ℕ) :
      (∑ link ∈ shell j, Real.sqrt (μ.real (uses link))) ≤ budget j := by
    cases j with
    | zero =>
      refine (Finset.sum_le_sum fun link _ => hbase link).trans ?_
      have hh := hcard 0
      simpa [budget,nsmul_eq_mul] using hh
    | succ j =>
      refine (Finset.sum_le_sum fun link hl => hlevel j link hl).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard _) (by positivity)
  have hgroup :
      (∑ link ∈ S, Real.sqrt (μ.real (uses link))) =
      ∑ j ∈ S.image (fun link => level link.1), ∑ link ∈ shell j, Real.sqrt (μ.real (uses link)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun link hl => Finset.mem_image_of_mem _ hl) _
  have hbSum : (∑ link ∈ S, Real.sqrt (μ.real (uses link))) ≤ ∑' j, budget j := by
    rw [hgroup]
    exact (Finset.sum_le_sum fun j _ => hbudget' j).trans (hsum.sum_le_tsum _ (fun j _ => hbudget j))
  refine (routeUseCount_second_moment μ S uses (fun link _ => ?_)).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hbSum 2)
  exact measurableSet_selectedOriginalPortUse (Nat.zero_lt_of_lt hb) L M K h s link

/-- The deterministic cube of possible physical increasing endpoint ports. -/
def originalPortWindow (corner : Site d) (W : ℕ) : Finset (Site d × Fin d) :=
  (cellSites corner W).product Finset.univ

theorem originalPortWindow_card (corner : Site d) (W : ℕ) :
    (originalPortWindow corner W).card ≤ d * W^d := by
  unfold originalPortWindow
  rw [show ((cellSites corner W).product (Finset.univ : Finset (Fin d))).card =
      (cellSites corner W).card * (Finset.univ : Finset (Fin d)).card from Finset.card_product _ _,
    Finset.card_univ,Fintype.card_fin,mul_comm d]
  apply Nat.mul_le_mul_right
  unfold cellSites
  exact (Finset.card_image_le).trans (by simp)

theorem measurable_selectedOriginalPortUse_sq (hb : 0 < b) (L M K h : ℝ)
    (S : Finset (Site d × Fin d)) (v : State d) :
    Measurable (fun z : AnchorGeometrySample b d =>
      (routeUseCount S (selectedOriginalPortUse (B := B) L M K h v) z)^2) := by
  let uses := selectedOriginalPortUse (B := B) (b := b) L M K h v
  have hm : Measurable (routeUseCount S uses) := Finset.measurable_sum _ fun j _ =>
    measurable_const.indicator (measurableSet_selectedOriginalPortUse hb L M K h v j)
  exact hm.pow_const 2

theorem integrable_selectedOriginalPortUse_sq (μ : Measure (AnchorGeometrySample b d))
    [IsFiniteMeasure μ] (hb : 0 < b) (L M K h : ℝ) (S : Finset (Site d × Fin d)) (v : State d) :
    Integrable (fun z =>
      (routeUseCount S (selectedOriginalPortUse (B := B) L M K h v) z)^2) μ := by
  let uses := selectedOriginalPortUse (B := B) (b := b) L M K h v
  have hm := measurable_selectedOriginalPortUse_sq (B := B)
    hb L M K h S v
  refine (integrable_const ((S.card : ℝ)^2)).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    change ‖(routeUseCount S uses z)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀
    · apply Finset.sum_nonneg
      intro j _
      by_cases hj : z ∈ uses j <;> simp [Set.indicator_apply,hj]
    · unfold routeUseCount
      calc
        _ ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          by_cases hj : z ∈ uses j <;> simp [Set.indicator_apply,hj]
        _ = _ := by simp

/-- The physical load envelope in a cube has expected squared mass
bounded by its volume, uniformly over the finite set of start links. -/
theorem selectedOriginalPortUse_secondMoment_window
    (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (root : State d) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (corner : Site d) (W : ℕ) (S : Finset (Site d × Fin d)),
      (∫ z, ∑ v ∈ originalPortWindow corner W,
        (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2
        ∂originalRoutePalm (b := b) p root) ≤ C * (W : ℝ)^d := by
  classical
  let μ := originalRoutePalm (b := b) p root
  let _ : IsProbabilityMeasure μ := originalRoutePalm_probability p root hθ
  obtain ⟨C,hC,hC'⟩ := selectedOriginalPortUse_secondMoment_uniform hb L K M h p root hθ r hr w
  refine ⟨(d : ℝ)*C, by positivity, fun corner W S => ?_⟩
  let f (v : Site d × Fin d) (z : AnchorGeometrySample b d) :=
    (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2
  change (∫ z, ∑ v ∈ originalPortWindow corner W, f v z ∂μ) ≤ _
  rw [integral_finsetSum _ (fun v _ => integrable_selectedOriginalPortUse_sq μ (Nat.zero_lt_of_lt hb) L M K h S (v.1,v.2,true))]
  calc
    _ ≤ ∑ _v ∈ originalPortWindow corner W, C := Finset.sum_le_sum fun v _ => hC' (v.1,v.2,true) S
    _ = ((originalPortWindow corner W).card : ℝ) * C := by simp [nsmul_eq_mul]
    _ ≤ ((d : ℝ)*(W : ℝ)^d) * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast originalPortWindow_card corner W
    _ = _ := by ring

end LorentzMirror.Homogenization

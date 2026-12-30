import LorentzMirror.Homogenization.ZeroObservedStationarity

open Filter MeasureTheory
open scoped Classical BigOperators Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive elementary cell direction. -/
def anchorCellUnit (i : Fin d) : Site d := Pi.single i 1

/-- Radius-R cell window used for the anchored oscillation. The
coordinates are measured in elementary cell units. -/
def anchorCubeCell (R : ℕ) (q : AmbientCell d (2*R+1)) : Site d :=
  fun i => ((q i).val : ℤ) - (R : ℤ)

private theorem anchorCubeCell_abs (R : ℕ) (q : AmbientCell d (2*R+1)) (i : Fin d) :
    |(anchorCubeCell R q i : ℝ)| ≤ R := by
  have ht := (q i).isLt
  have hup : (q i).val ≤ 2*R := by omega
  simp only [anchorCubeCell,Int.cast_sub,Int.cast_natCast,abs_le]
  constructor <;> have h₁ : 0 ≤ ((q i).val : ℝ) := by positivity
  · linarith
  · have h₂ : ((q i).val : ℝ) ≤ 2*(R : ℝ) := by exact_mod_cast hup
    linarith

noncomputable def anchorVectorAverage {ι : Type*} (W : Finset ι) (f : ι → E) : E :=
  (W.card : ℝ)⁻¹ • ∑ x ∈ W, f x

private theorem anchorVectorAverage_add {ι : Type*} (W : Finset ι) (f g : ι → E) :
    anchorVectorAverage W (f+g) = anchorVectorAverage W f + anchorVectorAverage W g := by
  simp [anchorVectorAverage,Pi.add_apply,Finset.sum_add_distrib,smul_add]

private theorem anchorVectorAverage_sub {ι : Type*} (W : Finset ι) (f g : ι → E) :
    anchorVectorAverage W (f-g) = anchorVectorAverage W f - anchorVectorAverage W g := by
  simp [anchorVectorAverage,Pi.sub_apply,Finset.sum_sub_distrib,smul_sub]

private theorem anchorVectorAverage_const {ι : Type*} (W : Finset ι) (hW : W.Nonempty) (e : E) :
    anchorVectorAverage W (fun _ => e) = e := by
  have hn : (W.card : ℝ) ≠ 0 := by exact_mod_cast hW.card_pos.ne'
  simp [anchorVectorAverage,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hn]

private theorem anchorVectorAverage_isometry {ι : Type*} (W : Finset ι) (U : E →ₗᵢ[ℝ] E)
    (f : ι → E) : anchorVectorAverage W (fun x => U (f x)) = U (anchorVectorAverage W f) := by
  simp [anchorVectorAverage,map_sum]

private theorem norm_anchorVectorAverage_le {ι : Type*} (W : Finset ι) (hW : W.Nonempty)
    (f : ι → E) (K : ℝ) (hf : ∀ x ∈ W, ‖f x‖ ≤ K) : ‖anchorVectorAverage W f‖ ≤ K := by
  have hc : 0 < (W.card : ℝ) := by exact_mod_cast hW.card_pos
  rw [anchorVectorAverage,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  calc
    _ ≤ (W.card : ℝ)⁻¹ * ∑ x ∈ W, ‖f x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (W.card : ℝ)⁻¹ * ∑ _ ∈ W, K :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hf) (by positivity)
    _ = K := by simp [Finset.sum_const,nsmul_eq_mul,hc.ne']

/-- A stationary cocycle is bounded in norm by the coordinate path length.
This argument does not use mixing or a route estimate on the random graph. -/
theorem anchorCocycle_coordinate_bound (U : Site d → E →ₗᵢ[ℝ] E)
    (G : Site d → E) (h0 : G 0 = 0)
    (hG : ∀ x y, G (x+y) = G x + U x (G y)) (q : Site d) :
    ‖G q‖ ≤ ∑ i, |(q i : ℝ)| * ‖G (anchorCellUnit i)‖ := by
  have hadd x y : ‖G (x+y)‖ ≤ ‖G x‖ + ‖G y‖ := by
    rw [hG]
    simpa using (norm_add_le (G x) (U x (G y)))
  have hneg (x : Site d) : ‖G (-x)‖ = ‖G x‖ := by
    have h : G (-x) + U (-x) (G x) = 0 := by rw [← hG,neg_add_cancel,h0]
    rw [eq_neg_of_add_eq_zero_left h,norm_neg]
    exact (U (-x)).norm_map _
  have hnat (x : Site d) (n : ℕ) : ‖G (n • x)‖ ≤ (n : ℝ) * ‖G x‖ := by
    induction n with
    | zero => simp [h0]
    | succ n hin =>
      rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
      exact (hadd _ _).trans (add_le_add hin le_rfl)
  have hint (x : Site d) (n : ℤ) : ‖G (n • x)‖ ≤ |(n : ℝ)| * ‖G x‖ := by
    cases n with
    | ofNat k => simpa using hnat x k
    | negSucc k =>
      have hi : |((Int.negSucc k : ℤ) : ℝ)| = ((k+1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc,abs_neg,abs_of_nonneg (by positivity)]
      rw [negSucc_zsmul,hneg,hi]
      exact hnat x (k+1)
  have hsum : q = ∑ i, q i • anchorCellUnit i := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [anchorCellUnit]
    · intro i _ hij
      simp [anchorCellUnit,Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  have hnorm (W : Finset (Fin d)) :
      ‖G (∑ i ∈ W, q i • anchorCellUnit i)‖ ≤ ∑ i ∈ W, ‖G (q i • anchorCellUnit i)‖ := by
    induction W using Finset.induction_on with
    | empty => simp [h0]
    | insert i W hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (hadd _ _).trans (add_le_add le_rfl ih)
  calc
    _ ≤ ∑ i, ‖G (q i • anchorCellUnit i)‖ := by simpa only [← hsum] using hnorm Finset.univ
    _ ≤ _ := Finset.sum_le_sum fun i _ => hint _ _

/-- Smoothed anchored differences remain a cocycle. The original
potential and its smoothed version differ in norm by the same
constant at each cell, by stationarity. -/
theorem anchorCocycle_smooth (U : Site d → E →ₗᵢ[ℝ] E) (G : Site d → E)
    (hG : ∀ x y, G (x+y) = G x + U x (G y))
    (W : Finset (Site d)) (hW : W.Nonempty) :
    let S x := anchorVectorAverage W (fun y => G (x+y))
    let A x := S x - S 0
    (∀ x y, A (x+y) = A x + U x (A y)) ∧
      ∀ x, ‖S x - G x‖ = ‖S 0‖ := by
  dsimp only
  let S x := anchorVectorAverage W (fun y => G (x+y))
  have hS (x y : Site d) : S (x+y) = G x + U x (S y) := by
    unfold S
    simp only [add_assoc,hG x (y+_)]
    exact (anchorVectorAverage_add W (fun _ => G x) (fun t => U x (G (y+t)))).trans
      (congrArg₂ (· + ·) (anchorVectorAverage_const W hW _) (anchorVectorAverage_isometry W (U x) _))
  constructor
  · intro x y
    change S (x+y) - S 0 = S x - S 0 + U x (S y - S 0)
    rw [hS x y,show S x = G x + U x (S 0) by simpa using hS x 0,map_sub]
    abel
  · intro x
    change ‖S x - G x‖ = ‖S 0‖
    rw [show S x = G x + U x (S 0) by simpa using hS x 0,add_sub_cancel_left]
    exact (U x).norm_map _

noncomputable def anchorCocycleOscillation (G : Site d → E) (R : ℕ) : ℝ :=
  let D := (Finset.univ : Finset (AmbientCell d (2*R+1)))
  let center := anchorVectorAverage D (fun q => G (anchorCubeCell R q))
  (∑ q ∈ D, ‖G (anchorCubeCell R q) - center‖) / ((D.card : ℝ) * R)

theorem anchorCocycleOscillation_nonneg (G : Site d → E) (R : ℕ) :
    0 ≤ anchorCocycleOscillation G R := by
  unfold anchorCocycleOscillation
  positivity

/-- Quantitative grid smoothing and Poincaré bound, in a form which
applies directly to the anchored L¹ potential cocycle. -/
theorem anchorCocycleOscillation_le (U : Site d → E →ₗᵢ[ℝ] E) (G : Site d → E)
    (hG : ∀ x y, G (x+y) = G x + U x (G y))
    (W : Finset (Site d)) (hW : W.Nonempty) (R : ℕ) (hR : 0 < R) :
    let S x := anchorVectorAverage W (fun y => G (x+y))
    anchorCocycleOscillation G R ≤ 2 * ‖S 0‖ / (R : ℝ) +
      2 * ∑ i, ‖anchorVectorAverage W (fun q => U q (G (anchorCellUnit i)))‖ := by
  let S x := anchorVectorAverage W (fun y => G (x+y))
  let A x := S x - S 0
  let D := (Finset.univ : Finset (AmbientCell d (2*R+1)))
  let center := anchorVectorAverage D (fun q => G (anchorCubeCell R q))
  have hD : D.Nonempty := ⟨(fun _ => 0),Finset.mem_univ _⟩
  have hc : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨hA,happrox⟩ := anchorCocycle_smooth U G hG W hW
  change (∀ x y, A (x+y) = A x + U x (A y)) at hA
  change ∀ x, ‖S x - G x‖ = ‖S 0‖ at happrox
  have hA₀ : A 0 = 0 := sub_self _
  have hinc (i : Fin d) : A (anchorCellUnit i) =
      anchorVectorAverage W (fun q => U q (G (anchorCellUnit i))) := by
    change S (anchorCellUnit i) - S 0 = _
    rw [show S (anchorCellUnit i) = anchorVectorAverage W (fun q => G (q+anchorCellUnit i)) from
        congrArg (anchorVectorAverage W) (funext fun q => by rw [add_comm]),
      show S 0 = anchorVectorAverage W G by simp [S]]
    rw [← anchorVectorAverage_sub]
    congr 1
    funext q
    simp [hG]
  let K := ∑ i, ‖A (anchorCellUnit i)‖
  have hpair (q t : AmbientCell d (2*R+1)) :
      ‖G (anchorCubeCell R q) - G (anchorCubeCell R t)‖ ≤ 2*‖S 0‖ + 2*(R : ℝ)*K := by
    let x := anchorCubeCell R q
    let y := anchorCubeCell R t
    have hd : A x - A y = U y (A (x-y)) := by
      have h := hA y (x-y)
      rw [show y + (x-y) = x by abel] at h
      exact sub_eq_iff_eq_add.mpr (by rwa [add_comm])
    have hAxy : ‖S x - S y‖ ≤ 2*(R : ℝ)*K := by
      rw [show S x - S y = A x - A y by dsimp [A]; abel,hd,(U y).norm_map]
      have hv (i : Fin d) : |((x-y) i : ℝ)| ≤ 2*(R : ℝ) := by
        rw [Pi.sub_apply,Int.cast_sub]
        calc
          _ ≤ |(x i : ℝ)| + |(y i : ℝ)| := abs_sub _ _
          _ ≤ _ := by linarith [anchorCubeCell_abs R q i,anchorCubeCell_abs R t i]
      calc
        _ ≤ ∑ i, |((x-y) i : ℝ)| * ‖A (anchorCellUnit i)‖ := anchorCocycle_coordinate_bound U A hA₀ hA _
        _ ≤ _ := by
          unfold K
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _))
    rw [show G x - G y = (G x - S x) + (S x - S y) + (S y - G y) by abel]
    have hbound := (norm_add_le ((G x - S x) + (S x - S y)) (S y - G y)).trans
      (add_le_add (norm_add_le (G x - S x) (S x - S y)) le_rfl)
    rw [norm_sub_rev (G x) (S x),happrox x,happrox y] at hbound
    linarith
  have hcenter q : ‖G (anchorCubeCell R q) - center‖ ≤ 2*‖S 0‖ + 2*(R : ℝ)*K := by
    unfold center
    rw [← anchorVectorAverage_const D hD (G (anchorCubeCell R q)),← anchorVectorAverage_sub]
    exact norm_anchorVectorAverage_le D hD _ _ (fun t _ => hpair q t)
  change (∑ q ∈ D, ‖G (anchorCubeCell R q) - center‖) / ((D.card : ℝ)*R) ≤ _
  simp_rw [← hinc]
  change _ ≤ 2*‖S 0‖ / (R : ℝ) + 2*K
  calc
    _ ≤ (∑ _ ∈ D, (2*‖S 0‖ + 2*(R : ℝ)*K)) / ((D.card : ℝ)*R) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun q _ => hcenter q)) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; field_simp

/-- Vanishing block averages of the stationary coordinate increments
force sublinear centered anchor oscillation. The hypothesis is the
specific mean-ergodic input for this cocycle. -/
theorem anchorCocycleOscillation_tendsto_zero (U : Site d → E →ₗᵢ[ℝ] E) (G : Site d → E)
    (hG : ∀ x y, G (x+y) = G x + U x (G y))
    (W : ℕ → Finset (Site d)) (hW : ∀ l, (W l).Nonempty)
    (hmean : ∀ i, Tendsto (fun l => anchorVectorAverage (W l) (fun q => U q (G (anchorCellUnit i))))
      atTop (𝓝 0)) :
    Tendsto (anchorCocycleOscillation G) atTop (𝓝 0) := by
  have ht : Tendsto (fun l => 2 * ∑ i, ‖anchorVectorAverage (W l)
      (fun q => U q (G (anchorCellUnit i)))‖) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ => (hmean i).norm)
    simpa using hs.const_mul (2 : ℝ)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun R => ha.trans_le (anchorCocycleOscillation_nonneg G R),?_⟩
  intro a ha
  obtain ⟨l,hl⟩ := ((tendsto_order.mp ht).2 (a/2) (by linarith)).exists
  let S := anchorVectorAverage (W l) G
  have hv : Tendsto (fun R : ℕ => 2*‖S‖ / (R : ℝ)) atTop (𝓝 0) := by
    have hv₀ : Tendsto (fun R : ℕ => ((R : ℝ)⁻¹)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
    simpa only [div_eq_mul_inv,mul_zero] using hv₀.const_mul (2*‖S‖)
  filter_upwards [(tendsto_order.mp hv).2 (a/2) (by linarith),eventually_gt_atTop 0] with R hr hp
  have h := anchorCocycleOscillation_le U G hG (W l) (hW l) R hp
  simp only [zero_add] at h
  exact h.trans_lt (by dsimp [S] at hr; linarith)

noncomputable def zeroObservedL1Shift {b B : ℕ} [NeZero b] [NeZero B]
    (p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (q : Site d) :
    Lp ℝ 1 (zeroObservedLaw b d p rank) →ₗᵢ[ℝ] Lp ℝ 1 (zeroObservedLaw b d p rank) :=
  Lp.compMeasurePreservingₗᵢ ℝ (shiftZeroObserved (B := B) q)
    (shiftZeroObserved_preserves p q rank hr)

end LorentzMirror.Homogenization

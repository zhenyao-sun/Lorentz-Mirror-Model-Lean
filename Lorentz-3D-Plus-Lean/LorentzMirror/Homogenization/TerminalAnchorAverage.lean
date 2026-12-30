import LorentzMirror.Homogenization.TerminalMassRandomTest
import Mathlib.Algebra.Order.Ring.Abs

open MeasureTheory Set Filter
open scoped Classical BigOperators unitInterval Topology NNReal

namespace LorentzMirror.Homogenization
open Moments Retention
noncomputable section
variable {d : ℕ}

/-- The literal integer cube `q + [-N,N]^d` in the original cell chart. -/
def terminalAnchorWindow (N : ℕ) (q : Site d) : Finset (Site d) :=
  terminalMassSites 1
    (WithLp.toLp 2 (fun i => ((q i : ℝ) - N)))
    (WithLp.toLp 2 (fun i => ((q i : ℝ) + N + 1)))

theorem mem_terminalAnchorWindow (N : ℕ) (q x : Site d) :
    x ∈ terminalAnchorWindow N q ↔ ∀ i, |x i - q i| ≤ (N : ℤ) := by
  rw [terminalAnchorWindow,mem_terminalMassSites one_pos]
  refine forall_congr' fun i => ?_
  change ((q i : ℝ) - N ≤ 1 * (x i : ℝ) ∧ 1*(x i : ℝ) < (q i : ℝ)+N+1) ↔ _
  simp only [one_mul]
  rw [abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    have h₁ : q i - (N : ℤ) ≤ x i := by exact_mod_cast hl
    have h₂ : x i < q i + (N : ℤ) + 1 := by exact_mod_cast hu
    exact ⟨by omega,by omega⟩
  · rintro ⟨hl,hu⟩
    have h₁ : q i - (N : ℤ) ≤ x i := by omega
    have h₂ : x i < q i + (N : ℤ) + 1 := by omega
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem terminalAnchorWindow_card (N : ℕ) (q : Site d) :
    (terminalAnchorWindow N q).card = (2*N+1)^d := by
  rw [terminalAnchorWindow,terminalMassSites_card]
  have hc (i : Fin d) :
      (Finset.Ico ⌈((q i : ℝ)-N)/1⌉ ⌈((q i : ℝ)+N+1)/1⌉).card = 2*N+1 := by
    simp only [div_one]
    rw [show (q i : ℝ) - N = ((q i-(N:ℤ) : ℤ):ℝ) by push_cast; rfl,
      show (q i : ℝ) + N + 1 = ((q i+(N:ℤ)+1 : ℤ):ℝ) by push_cast; rfl]
    rw [Int.ceil_intCast,Int.ceil_intCast,Int.card_Ico]
    omega
  change (∏ i, (Finset.Ico ⌈((q i : ℝ)-N)/1⌉ ⌈((q i : ℝ)+N+1)/1⌉).card) = _
  simp_rw [hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- The source average of the actual anchor values on the retained chart. -/
def terminalAnchorAverage (U : Site d → ℂ) (N : ℕ) (q : Site d) : ℂ :=
  ((2*(N:ℝ)+1)^d)⁻¹ • ∑ x ∈ terminalAnchorWindow N q, U x

theorem norm_terminalAnchorAverage_le (U : Site d → ℂ) (hU : ∀ x, ‖U x‖ ≤ 1)
    (N : ℕ) (q : Site d) : ‖terminalAnchorAverage U N q‖ ≤ 1 := by
  have hN : 0 < (2*(N:ℝ)+1)^d := by positivity
  rw [terminalAnchorAverage,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN)]
  have hsum : ‖∑ x ∈ terminalAnchorWindow N q, U x‖ ≤ ((2*(N:ℝ)+1)^d) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hU x).trans_eq ?_)
    simp [terminalAnchorWindow_card]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel₀ hN.ne')

/-- Common inner cells cancel in the difference of two actual lattice
cube averages. The error is proportional to the displacement divided
by the side length. -/
theorem norm_terminalAnchorAverage_sub_le (U : Site d → ℂ) (hU : ∀ x, ‖U x‖ ≤ 1)
    (N R : ℕ) (q r : Site d) (hR : ∀ i, |q i-r i| ≤ (R : ℤ)) (hd : 0 < d) :
    ‖terminalAnchorAverage U N q - terminalAnchorAverage U N r‖ ≤
      4*(d:ℝ)*R/(2*(N:ℝ)+1) := by
  by_cases hRN : R ≤ N
  · let A := terminalAnchorWindow N q
    let B := terminalAnchorWindow N r
    let C := terminalAnchorWindow (N-R) q
    let w := (2*(N:ℝ)+1)
    let c := (2*((N-R : ℕ):ℝ)+1)
    have hw : 0 < w := by dsimp [w]; positivity
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hcw : c ≤ w := by
      have h : ((N-R : ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N R
      dsimp [c,w]
      linarith
    have hCa : C ⊆ A := by
      intro x hx
      exact (mem_terminalAnchorWindow N q x).2 fun i =>
        ((mem_terminalAnchorWindow (N-R) q x).1 hx i).trans (by exact_mod_cast Nat.sub_le N R)
    have hCb : C ⊆ B := by
      intro x hx
      apply (mem_terminalAnchorWindow N r x).2
      intro i
      calc
        |x i - r i| ≤ |x i-q i|+|q i-r i| := by
          rw [show x i-r i = (x i-q i)+(q i-r i) by ring]
          exact abs_add_le _ _
        _ ≤ ((N-R : ℕ):ℤ)+R := add_le_add ((mem_terminalAnchorWindow (N-R) q x).1 hx i) (hR i)
        _ = N := by exact_mod_cast Nat.sub_add_cancel hRN
    have ha : (A.card : ℝ) = w^d := by simp [A,terminalAnchorWindow_card,w]
    have hb : (B.card : ℝ) = w^d := by simp [B,terminalAnchorWindow_card,w]
    have hC : (C.card : ℝ) = c^d := by simp [C,terminalAnchorWindow_card,c]
    have hnorm (S : Finset (Site d)) : ‖∑ x ∈ S, U x‖ ≤ (S.card : ℝ) :=
      (norm_sum_le _ _).trans (by simpa using (Finset.sum_le_sum (fun x _ => hU x) :
        (∑ x ∈ S, ‖U x‖) ≤ ∑ _x ∈ S, (1:ℝ)))
    have hsum : ‖(∑ x ∈ A,U x) - ∑ x ∈ B,U x‖ ≤ 2*(w^d-c^d) := by
      rw [← Finset.sum_sdiff hCa, ← Finset.sum_sdiff hCb]
      have he : (∑ x ∈ A \ C,U x) + (∑ x ∈ C,U x) -
          ((∑ x ∈ B \ C,U x) + (∑ x ∈ C,U x)) =
          (∑ x ∈ A \ C,U x) - ∑ x ∈ B \ C,U x := by abel
      rw [he]
      refine (norm_sub_le _ _).trans ((add_le_add (hnorm _) (hnorm _)).trans_eq ?_)
      rw [Finset.card_sdiff_of_subset hCa, Finset.card_sdiff_of_subset hCb,
        Nat.cast_sub (Finset.card_le_card hCa), Nat.cast_sub (Finset.card_le_card hCb),ha,hb,hC]
      ring
    have hpow := abs_pow_sub_pow_le w c d
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hc hcw d)),
      abs_of_nonneg (sub_nonneg.mpr hcw),abs_of_pos hw,abs_of_nonneg hc,max_eq_left hcw] at hpow
    have hwc : w-c = 2*R := by
      dsimp [w,c]
      rw [Nat.cast_sub hRN]
      ring
    rw [hwc] at hpow
    change ‖(w^d)⁻¹ • (∑ x ∈ A,U x) - (w^d)⁻¹ • (∑ x ∈ B,U x)‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hw.le _))]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)).trans_eq ?_
    have hn : d = (d-1)+1 := by omega
    conv_lhs => enter [1,1]; rw [hn,pow_succ]
    change (w^(d-1)*w)⁻¹ * (2 * (2*R*(d:ℝ)*w^(d-1))) = 4*(d:ℝ)*R/w
    field_simp [hw.ne',pow_ne_zero _ hw.ne']
    <;> ring
  · refine (norm_sub_le _ _).trans ((add_le_add
      (norm_terminalAnchorAverage_le U hU N q) (norm_terminalAnchorAverage_le U hU N r)).trans ?_)
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hr : (N:ℝ)+1 ≤ R := by exact_mod_cast (show N+1 ≤ R by omega)
    apply (le_div_iff₀ (by positivity : 0 < 2*(N:ℝ)+1)).2
    nlinarith only [hr,mul_le_mul_of_nonneg_right hd' (show 0 ≤ (R:ℝ) by positivity)]

/-- The physical cell chart is the same floor chart as the weak
anchor-field pairing. -/
def terminalAnchorIndex (mesh : ℝ) (x : Space d) : Site d :=
  fun i => ⌊x i / mesh⌋

theorem measurable_terminalAnchorIndex (mesh : ℝ) :
    Measurable (terminalAnchorIndex (d := d) mesh) :=
  measurable_pi_iff.mpr fun i => Int.measurable_floor.comp
    (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin d → ℝ))).div_const mesh)

/-- The exact discrete source average on the physical chart, at radius
`floor (δ/mesh)` with `mesh = ε B`. -/
def terminalAnchorAverageField (U : Site d → ℂ) (mesh δ : ℝ) (x : Space d) : ℂ :=
  terminalAnchorAverage U ⌊δ/mesh⌋₊ (terminalAnchorIndex mesh x)

theorem measurable_terminalAnchorAverageField (U : Site d → ℂ) (mesh δ : ℝ) :
    Measurable (terminalAnchorAverageField U mesh δ) :=
  (measurable_of_countable (terminalAnchorAverage U ⌊δ/mesh⌋₊)).comp (measurable_terminalAnchorIndex mesh)

private theorem terminalAnchorIndex_gap_le {mesh : ℝ} (hmesh : 0 < mesh) (x y : Space d) (i : Fin d) :
    |(terminalAnchorIndex mesh x i : ℝ) - (terminalAnchorIndex mesh y i : ℝ)| ≤ dist x y / mesh + 1 := by
  have hcoord : |x i-y i| ≤ dist x y := by
    rw [dist_eq_norm]
    have h := PiLp.norm_apply_le (x-y : Space d) i
    change ‖x i-y i‖ ≤ ‖x-y‖ at h
    simpa only [Real.norm_eq_abs] using h
  have h1 : x i-y i ≤ dist x y := (le_abs_self _).trans hcoord
  have h2 : -(dist x y) ≤ x i-y i := (neg_le_neg hcoord).trans (neg_abs_le _)
  have h3 := div_le_div_of_nonneg_right h1 hmesh.le
  have h4 := div_le_div_of_nonneg_right h2 hmesh.le
  rw [sub_div] at h3 h4
  have hx := Int.floor_le (x i/mesh)
  have hy := Int.floor_le (y i/mesh)
  have hx' := Int.lt_floor_add_one (x i/mesh)
  have hy' := Int.lt_floor_add_one (y i/mesh)
  change |(⌊x i/mesh⌋ : ℤ) - ((⌊y i/mesh⌋ : ℤ) : ℝ)| ≤ _
  rw [abs_le, neg_div] at *
  constructor <;> linarith

/-- The actual step field is bounded and its oscillation has the
vanishing physical mesh remainder required in the random mass test. -/
theorem norm_terminalAnchorAverageField_sub_le (U : Site d → ℂ) (hU : ∀ q, ‖U q‖ ≤ 1)
    {mesh δ : ℝ} (hmesh : 0 < mesh) (hδ : 0 < δ) (hd : 0 < d) (x y : Space d) :
    ‖terminalAnchorAverageField U mesh δ x - terminalAnchorAverageField U mesh δ y‖ ≤
      (4*(d:ℝ)/δ) * (dist x y + 2*mesh) := by
  let R := ⌈dist x y / mesh + 1⌉₊
  let N := ⌊δ/mesh⌋₊
  have hR (i : Fin d) : |terminalAnchorIndex mesh x i-terminalAnchorIndex mesh y i| ≤ (R:ℤ) := by
    exact_mod_cast (terminalAnchorIndex_gap_le hmesh x y i).trans (Nat.le_ceil _)
  have hR' : (R:ℝ) ≤ dist x y/mesh+2 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ dist x y/mesh+1 by positivity)
    change (R:ℝ) < dist x y/mesh+1+1 at hh
    linarith
  have hw : δ/mesh ≤ 2*(N:ℝ)+1 := by
    have hh := Nat.lt_floor_add_one (δ/mesh)
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
    change δ/mesh < N+1 at hh
    linarith
  refine (norm_terminalAnchorAverage_sub_le U hU N R _ _ hR hd).trans ?_
  calc
    _ ≤ 4*(d:ℝ)*(dist x y/mesh+2)/(δ/mesh) := by
      exact div_le_div₀ (by positivity) (by gcongr) (div_pos hδ hmesh) hw
    _ = _ := by field_simp [hmesh.ne',hδ.ne'] <;> ring

/-- The random test replacement used in (33), with the literal
discrete radius-`floor (δ/mesh)` anchor average and any bounded
Lipschitz plane-phase test. No relation of independence between the
anchor values and the double-source measure is needed. -/
theorem rootedTerminalMass_anchorAverage_test {b : ℕ} [NeZero b] (hd : 2 < d)
    (p : ℝ) (v : Port d) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hle : ∀ k, ε k ≤ 1)
    (hlim : Tendsto ε atTop (𝓝 0)) (mesh : ℕ → ℝ) (hmesh : ∀ k, 0 < mesh k)
    (hmeshlim : Tendsto mesh atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (l u : Space d) (hlu : ∀ j, l j < u j) (rank : State d → ℕ)
    (U : ℕ → RootedSignedSample b d → Site d → ℂ) (hU : ∀ k s q, ‖U k s q‖ ≤ 1)
    (φ f : Space d → ℂ) {Cφ Cf : ℝ≥0} (hφ : LipschitzWith Cφ φ) (hf : LipschitzWith Cf f)
    (hφ1 : ∀ x, ‖φ x‖ ≤ 1) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    let rate k := quadraticTerminalCutRate (ε k) (hε k) (hle k)
    let g k s x := φ x * (f x-terminalAnchorAverageField (U k s) (mesh k) δ x)
    Tendsto (fun k => ∫ z : RootedSignedSample b d,
      ‖terminalMassPairing (ε k) l u rank (rootedDoubleSourceProjection z) (g k z) -
        ((d : ℝ)*terminalEscapeDensity p v) • (∫ x in terminalMassBox l u, g k z x)‖
        ∂rootedSignedLaw b d p (rate k)) atTop (𝓝 0) := by
  intro rate g
  let K := 4*(d:ℝ)/δ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA (k : ℕ) (s : RootedSignedSample b d) (x : Space d) :
      ‖terminalAnchorAverageField (U k s) (mesh k) δ x‖ ≤ 1 :=
    norm_terminalAnchorAverage_le _ (hU k s) _ _
  have hF (k : ℕ) (s : RootedSignedSample b d) (x : Space d) :
      ‖f x-terminalAnchorAverageField (U k s) (mesh k) δ x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [hf1 x,hA k s x])
  apply rootedTerminalMassPairing_L1_tendsto hd p v ε hε hle hlim l u hlu rank g
    (fun k s => hφ.continuous.measurable.mul (hf.continuous.measurable.sub
      (measurable_terminalAnchorAverageField _ _ _)))
    2 (2*(Cφ:ℝ)+(Cf:ℝ)+K) (by norm_num) (by positivity) (fun k => 2*K*mesh k)
  · simpa only [mul_zero] using hmeshlim.const_mul (2*K)
  · intro k s x _
    unfold g
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hφ1 x)).trans (hF k s x))
  · intro k s x y _ _
    let A := terminalAnchorAverageField (U k s) (mesh k) δ
    let V (x : Space d) := f x - A x
    change ‖φ x * V x - φ y * V y‖ ≤ _
    rw [show φ x*V x-φ y*V y = (φ x-φ y)*V x+φ y*(V x-V y) by ring]
    have hφxy : ‖φ x-φ y‖ ≤ (Cφ:ℝ)*dist x y := by simpa only [dist_eq_norm] using hφ.dist_le_mul x y
    have hfxy : ‖f x-f y‖ ≤ (Cf:ℝ)*dist x y := by simpa only [dist_eq_norm] using hf.dist_le_mul x y
    have hAxy := norm_terminalAnchorAverageField_sub_le (U k s) (hU k s) (hmesh k) hδ (by omega) x y
    have hVxy : ‖V x-V y‖ ≤ (Cf:ℝ)*dist x y+K*(dist x y+2*mesh k) := by
      rw [show V x-V y = (f x-f y)-(A x-A y) by dsimp [V]; ring]
      exact (norm_sub_le _ _).trans (add_le_add hfxy hAxy)
    rw [show (2*(Cφ:ℝ)+(Cf:ℝ)+K)*dist x y+2*K*mesh k =
      ((Cφ:ℝ)*dist x y)*2 + ((Cf:ℝ)*dist x y+K*(dist x y+2*mesh k)) by ring]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hφxy (hF k s x) (norm_nonneg _) (by positivity))
        ((mul_le_of_le_one_left (norm_nonneg _) (hφ1 y)).trans hVxy))

end
end LorentzMirror.Homogenization

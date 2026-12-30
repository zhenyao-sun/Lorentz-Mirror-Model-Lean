import LorentzMirror.Affine.ProjectedTraceScale

namespace LorentzMirror.Affine.Raw

/-- The physical projected route coefficient times the square of the
face normalization, divided by the original per-cell (p B^d),
is bounded independently of the dilute density. -/
theorem sourceRoute_normalizedPrefactor_le (n : ℕ) (s : ℝ) (hs : 0 < s) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (B L slice : ℕ) (p : ℝ),
      0 < p → 1 ≤ p*(B : ℝ) → (L : ℝ) ≤ 2*p*(B : ℝ) → 4*slice ≤ B →
      let face := B^(n+2) - 2*(slice*B^(n+1))
      let Q := (projectedCellCosts (n+3) L (s*p*(B : ℝ))).2
      (16*(n+3 : ℝ)*((10*Q+20)/face))*((B : ℝ)^(n+2))^2 / (p*(B : ℝ)^(n+3)) ≤ R := by
  let D : ℝ := (n+3 : ℕ)
  let A₀ := 16+128*D^2*2*3^2/s^2
  have hD : 0 ≤ D := by positivity
  refine ⟨32*D*(10*A₀+20),by dsimp [A₀]; positivity,?_⟩
  intro B L slice p hp hm hL hSlice face Q
  let m := p*(B : ℝ)
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hB : (0 : ℝ) < B := (mul_pos_iff_of_pos_left hp).mp hm₀
  have hBpow : (0 : ℝ) < (B : ℝ)^(n+2) := pow_pos hB _
  have hL' : (L : ℝ)+1 ≤ 3*m := by linarith
  have hQ : Q ≤ A₀*m := by
    have ha : Q ≤ 8*(2*m)+128*D^2*(2*m)*(3*m)^2/(s*m)^2 := by
      dsimp [Q,projectedCellCosts,D]
      rw [mul_assoc s p]
      gcongr <;> first | exact hL' | simpa only [m,mul_assoc] using hL
    exact ha.trans_eq (by dsimp [A₀]; field_simp [hs.ne',hm₀.ne']; ring)
  have hface : (B : ℝ)^(n+2)/2 ≤ face := by
    have he : B^(n+2) = B*B^(n+1) := by rw [show n+2 = n+1+1 by omega,pow_succ']
    have hle : 2*(slice*B^(n+1)) ≤ B^(n+2) := by
      rw [he,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hSlice' : 4*(slice : ℝ) ≤ B := by exact_mod_cast hSlice
    dsimp only [face]
    rw [Nat.cast_sub hle,he,show n+2 = n+1+1 by omega,pow_succ']
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (B : ℝ)/2-2*slice by linarith)
      (show 0 ≤ (B : ℝ)^(n+1) by positivity)]
  have hQ' : 10*Q+20 ≤ (10*A₀+20)*m := by linarith only [hQ,hm]
  have hr : (10*Q+20)/face ≤ (10*A₀+20)*m/((B : ℝ)^(n+2)/2) :=
    div_le_div₀ (by dsimp [A₀]; positivity) hQ' (by positivity) hface
  calc
    _ ≤ (16*(n+3 : ℝ)*((10*A₀+20)*m/((B : ℝ)^(n+2)/2))) *
        ((B : ℝ)^(n+2))^2 / (p*(B : ℝ)^(n+3)) := by
      gcongr
    _ = _ := by
      rw [show n+3 = n+2+1 by omega,pow_succ]
      dsimp only [D,m]
      field_simp [hB.ne',hp.ne']
      push_cast
      ring

end LorentzMirror.Affine.Raw

import LorentzMirror.Escape.RootLate.FixedExteriorLateRoot

open scoped Classical ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

noncomputable def rootLateShortBlocks (d : ℕ) (p : ℝ) : ℕ :=
  ⌊Real.log (1/p)^2/(4*((2*d+4:ℕ):ℝ))⌋₊

noncomputable def rootLateLongBlocks (p : ℝ) : ℕ := ⌊(-Real.log p)^2/8⌋₊

noncomputable def rootLateOpportunities (d B : ℕ) (p : ℝ) : ℕ :=
  rootOpeningRows d B p*(d*rootLateMarkCap p+1)*Fintype.card (Port d)+1

noncomputable def rootLateFourErrors (d B : ℕ) (p : ℝ) : ℝ≥0∞ :=
  (1+ENNReal.ofReal p)^rootLateHorizon p / 2^(rootLateMarkCap p+1) +
  (ENNReal.ofReal (1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2))))^rootLateLongBlocks p +
  (rootLateHorizon p : ℝ≥0∞)*
    (ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^rootLateShortBlocks d p +
  (rootLateOpportunities d B p : ℝ≥0∞)^2*(ENNReal.ofReal p)^2

/-- The four-error fixed-exterior bound at the exact logarithmic
schedules and the actual all-time row cap. -/
theorem fixedExteriorLateRoot_exact_le (Q : LongRootBox d B) (hd : 3 ≤ d)
    (hroot : Q.root = root (by omega : 0 < d)) {p : ℝ} (P : LongRootScale Q p)
    (hradius : ∀ x : Site d, (∀ i, |x i| ≤ (cutoff p : ℤ)) → x ∈ gridRegion Q.low Q.sign B)
    (hH : 8*((2*d+4:ℕ):ℝ) ≤ Real.log (1/p)^2) (hH' : 4 ≤ -Real.log p)
    (hfit : (2*d+3)*seedScale p ≤ LongRootScale.clock p)
    (hRows : 2*(rootOpeningRows d B p+rootLateMarkCap p+2) ≤ seedScale p)
    (hE : 2*rootOpeningBad d B p ≤ seedScale p)
    (hSeedRows : rootInitialSeedRows d B p ≤ P.rowsCap) :
    Coefficient.markedEnvironmentLaw d p (fixedExteriorLateRoot Q p) ≤ rootLateFourErrors d B p := by
  let M := rootLateHorizon p
  let V := rootLateMarkCap p
  let U := rootOpeningRows d B p
  let E := rootOpeningBad d B p
  let S := rootLateShortBlocks d p
  let J := rootLateLongBlocks p
  let W := (2*d+4)*seedScale p
  let W' := 2*LongRootScale.clock p
  have hclock : J*W' < M := longRoot_exact_blocks ⟨P.hp.1,by linarith [P.hp.2]⟩ hH'
  have hcaps (t : ℕ) (ht : t ≤ M) :
      let u := t/B+5*d*V+3
      2*(u+V+2) ≤ seedScale p ∧
      u+(V+d+1)*d ≤ P.rowsCap ∧
      (V+1+u*(u+(V+1)*d))*Fintype.card (Port d) ≤ E := by
    intro u
    have hu : u ≤ U := Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.div_le_div_right ht) _) _
    exact ⟨(by gcongr : 2*(u+V+2) ≤ 2*(U+V+2)) |>.trans hRows,
      (Nat.add_le_add_right hu _).trans hSeedRows,by
        change _ ≤ (V+1+U*(U+(V+1)*d))*Fintype.card (Port d)
        gcongr⟩
  apply fixedExteriorLateRoot_le Q hd hroot P M V E J hradius hH hclock.le hfit hE
  · intro a _ ha j hj
    change j < S at hj
    have hw := (shortRoot_exact_blocks d a P.hp hH).2
    change (a/W+1+S)*W < a+cutoff p at hw
    have ht : (a/W+1+j)*W+W ≤ M := by
      rw [← Nat.succ_mul]
      exact ((Nat.mul_le_mul_right _ (by omega : a/W+1+j+1 ≤ a/W+1+S)).trans hw.le).trans ha
    exact ⟨(hcaps _ ht).1,(hcaps _ ht).2.2⟩
  · intro j hj
    have ht : j*W'+W' ≤ M := by
      rw [← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ hj).trans hclock.le
    exact hcaps _ ht

end LorentzMirror.Escape.RootLate

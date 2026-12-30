import LorentzMirror.Escape.Coefficient.SignedWords

namespace LorentzMirror.Escape.Coefficient

noncomputable section

theorem closedWord_mass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) :
    (∑' v : {v : Fin (k+1) → ℤ // wordTotal v = 0}, wordMass t v.val) ≤ t / 2 := by
  change wordTotalMass t (k+1) 0 ≤ _
  rw [wordTotalMass_eq_signedSum ht ht1]
  exact signedSum_le ht ht1 k 0

theorem closedWord_offsetMass_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k : ℕ) :
    (∑' v : {v : Fin (k+2) → ℤ // wordTotal v = 0},
      ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val) ≤ 1 / 4 := by
  rw [closedWord_rootOffsets_eq_half_bridgeMoment ht ht1]
  have h := bridgeMoment_le ht ht1 k
  linarith

/-- For independent closing words, the run offset costs a bounded first
moment on one axis; the other axis contributes an atom of order t. -/
theorem rootedBridgePair_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k l : ℕ) :
    ((∑' v : {v : Fin (k+2) → ℤ // wordTotal v = 0},
      ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val) *
    (∑' w : {w : Fin (l+1) → ℤ // wordTotal w = 0}, wordMass t w.val)) ≤ t / 8 := by
  have h₀ : 0 ≤ ∑' w : {w : Fin (l+1) → ℤ // wordTotal w = 0}, wordMass t w.val :=
    tsum_nonneg fun _ => wordMass_nonneg ht.le ht1 _
  have h := mul_le_mul (closedWord_offsetMass_le ht ht1 k) (closedWord_mass_le ht ht1 l)
    h₀ (by norm_num : 0 ≤ (1 / 4 : ℝ))
  linarith

/-- Two complementary nonempty closed subwords have two atom factors. The
third factor is the root-offset weight on the other axis. -/
theorem splitBridge_otherAxis_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (k l m : ℕ) :
    ((∑' v : {v : Fin (k+2) → ℤ // wordTotal v = 0},
      ∑ _ : Fin (if 0 < v.val 0 then (v.val 0).natAbs else 0), wordMass t v.val) *
    (∑' w : {w : Fin (l+1) → ℤ // wordTotal w = 0}, wordMass t w.val)) *
    (∑' w : {w : Fin (m+1) → ℤ // wordTotal w = 0}, wordMass t w.val) ≤ t^2 / 16 := by
  have h₀ : 0 ≤ ∑' w : {w : Fin (m+1) → ℤ // wordTotal w = 0}, wordMass t w.val :=
    tsum_nonneg fun _ => wordMass_nonneg ht.le ht1 _
  have h := mul_le_mul (rootedBridgePair_le ht ht1 k l) (closedWord_mass_le ht ht1 m)
    h₀ (by positivity : 0 ≤ t / 8)
  nlinarith

end

end LorentzMirror.Escape.Coefficient

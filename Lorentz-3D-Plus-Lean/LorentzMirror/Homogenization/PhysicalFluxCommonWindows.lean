import LorentzMirror.Homogenization.PhysicalFluxCellReindex
import LorentzMirror.Homogenization.PhysicalFluxHeadFreezing

open MeasureTheory Filter Set
open scoped Classical BigOperators ENNReal NNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B : ℕ} [NeZero B]

/-- One deterministic compact window and its exact cell image serve
the unscaled physical labels and all corner-frozen tests at once. -/
theorem exists_physicalFluxCommonWindow (hd : 0 < d)
    {ε R : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hR : 0 ≤ R) :
    ∃ W S : Finset (Site d),
      S = W.image (walkCellIndex B) ∧
      (∀ v : NamedCurrentVertex d, ‖ε • RootedFluxPairing.vertexPosition v‖ ≤ R →
        v ∈ fluxVertexWindow W) ∧
      (∀ q : Site d, ‖ε • realSite (cellOffset B q)‖ ≤ R → q ∈ S) ∧
      (∀ a : State d, ‖ε • rootedDartPosition (.inl a)‖ ≤ R → walkCellIndex B a.1 ∈ S) ∧
      ((fluxDartWindow W).card : ℝ) * ε^d ≤ 2 * Fintype.card (Port d) * (2*R+5)^d ∧
      ε^d * ((W ×ˢ (Finset.univ : Finset (Port d))).card : ℝ) ≤ 2 * Fintype.card (Port d) * (2*R+5)^d ∧
      ε^d * S.card ≤ 2 * Fintype.card (Port d) * (2*R+5)^d := by
  obtain ⟨W,hW,hC⟩ := exists_fluxCompactWindow (d := d) hε hε' hR
  let S := W.image (walkCellIndex B)
  refine ⟨W,S,rfl,hW,?_,?_,hC,?_,?_⟩
  · intro q hq
    have hx : Sum.inl (cellOffset B q) ∈ fluxVertexWindow W := hW (.inl _) hq
    have hx' : cellOffset B q ∈ W := by simpa only [fluxVertexWindow,Finset.inl_mem_disjSum] using hx
    have hid : walkCellIndex B (cellOffset B q) = q := by
      have hh := walkCellIndex_translate (B := B) q (0 : Site d)
      have hz : walkCellIndex B (0 : Site d) = 0 := by ext i; simp [walkCellIndex]
      simpa only [add_zero,hz] using hh
    exact Finset.mem_image.mpr ⟨_, hx', hid⟩
  · intro a ha
    have hx := hW (.inl a.1) ha
    have hx' : a.1 ∈ W := by simpa only [fluxVertexWindow,Finset.inl_mem_disjSum] using hx
    exact Finset.mem_image_of_mem _ hx'
  · have hm : (W ×ˢ (Finset.univ : Finset (Port d))).card ≤ (fluxDartWindow W).card := by
      simp only [fluxDartWindow,Finset.card_disjSum,Nat.le_add_right]
    calc
      _ ≤ ε^d * ((fluxDartWindow W).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (pow_nonneg hε.le _)
      _ ≤ _ := by simpa only [mul_comm] using hC
  · have hport : Nonempty (Port d) := ⟨(⟨0,hd⟩,true)⟩
    letI := hport
    have hS : S.card ≤ (fluxDartWindow W).card := by
      refine Finset.card_image_le.trans ?_
      rw [card_fluxDartWindow]
      have hm : 1 ≤ Fintype.card (Port d) := Fintype.card_pos
      calc
        W.card = 1*W.card := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ ε^d * ((fluxDartWindow W).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (pow_nonneg hε.le _)
      _ ≤ _ := by simpa only [mul_comm] using hC

theorem norm_physicalFluxCornerWeight_shift_le
    (ε : ℝ) (hε : 0 ≤ ε) (v q : Site d) (ψ : Space d → ℂ) {C : ℝ≥0}
    (hψ : LipschitzWith C ψ) :
    ‖ψ (ε • realSite (cellOffset B (q-v))) - ψ (ε • realSite (cellOffset B q))‖ ≤
      ((C : ℝ) * ‖realSite (cellOffset B v)‖) * ε := by
  have he : cellOffset B (q-v) + cellOffset B v = cellOffset B q := by
    rw [← cellOffset_add,sub_add_cancel]
  have hv : realSite (cellOffset B (q-v)) + realSite (cellOffset B v) = realSite (cellOffset B q) := by
    rw [← realSite_add,he]
  have h := hψ.dist_le_mul (ε • realSite (cellOffset B (q-v))) (ε • realSite (cellOffset B q))
  rw [dist_eq_norm,dist_eq_norm,← hv,smul_add,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg hε] at h
  rw [← hv,smul_add]
  exact h.trans_eq (by ring)

end LorentzMirror.Homogenization

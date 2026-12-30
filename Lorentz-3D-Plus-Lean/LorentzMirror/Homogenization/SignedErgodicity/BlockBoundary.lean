import LorentzMirror.Escape.Retention.ClippedTripleGeometry
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Classical BigOperators Topology

namespace LorentzMirror.Homogenization

open Moments.CutVolume Retention

variable {d : ℕ}

theorem latticeBlock_card (x : Site d) (R : ℕ) : (cellSites x R).card = R^d := by
  rw [cellSites,Finset.card_image_of_injective]
  · simp
  · intro u v h
    funext i
    apply Fin.ext
    exact_mod_cast add_left_cancel (congrFun h i)

theorem latticeBlock_image_add (x q : Site d) (R : ℕ) :
    (cellSites x R).image (fun s => q+s) = cellSites (q+x) R := by
  unfold cellSites
  rw [Finset.image_image]
  congr 1
  funext u i
  simp [Pi.add_apply,add_assoc]

/-- Common interior of a box and any fixed translate, uniform in its
location. The loss comes from a collar of fixed lattice width. -/
theorem latticeBlock_sdiff_card_le (x q : Site d) (R M : ℕ) (hq : ∀ i, |q i| ≤ (M : ℤ)) :
    ((cellSites x R) \ (cellSites (q+x) R)).card +
      ((cellSites (q+x) R) \ (cellSites x R)).card ≤ 2*(R^d-(R-2*M)^d) := by
  let z (i : Fin d) := x i+M
  let inner := cellSites z (R-2*M)
  have h (y : Site d) (hy : ∀ i, x i-M ≤ y i ∧ y i ≤ x i+M) :
      inner ⊆ cellSites y R := by
    intro a ha
    apply mem_cellSites_iff_coordinates.mpr
    intro i
    have hi := mem_cellSites_iff_coordinates.mp ha i
    have hyi := hy i
    change x i+(M : ℤ) ≤ a i ∧ a i < x i+(M : ℤ)+((R-2*M : ℕ) : ℤ) at hi
    omega
  have h₁ : inner ⊆ cellSites x R := h x (fun i => by omega)
  have h₂ : inner ⊆ cellSites (q+x) R := h (q+x) (fun i => by
    have hi := abs_le.mp (hq i)
    change x i-(M : ℤ) ≤ q i+x i ∧ q i+x i ≤ x i+M
    omega)
  have f (A C : Finset (Site d)) (ha : inner ⊆ A) (hc : inner ⊆ C)
      (hcard : A.card = R^d) : (A \ C).card ≤ R^d-(R-2*M)^d := by
    have hsub : A \ C ⊆ A \ inner := fun a ha => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp ha).1,fun hin => (Finset.mem_sdiff.mp ha).2 (hc hin)⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sdiff_of_subset ha,hcard]
    exact le_of_eq (by rw [latticeBlock_card])
  rw [two_mul]
  exact Nat.add_le_add (f _ _ h₁ h₂ (latticeBlock_card _ _)) (f _ _ h₂ h₁ (latticeBlock_card _ _))

/-- The width-normalized boundary count tends to zero for any
fixed translation and any sequence of box corners. -/
theorem tendsto_latticeBlock_sdiff_ratio (q : Site d) (x : ℕ → Site d) :
    Tendsto (fun R : ℕ =>
      ((((cellSites (x R) R) \ (cellSites (q+x R) R)).card +
        ((cellSites (q+x R) R) \ (cellSites (x R) R)).card : ℕ) : ℝ)/(R : ℝ)^d)
      atTop (𝓝 0) := by
  let M := ∑ i : Fin d, (q i).natAbs
  have hq (i : Fin d) : |q i| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun i => (q i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hrec : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmain := (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul hrec (f := fun _ : ℕ => 2*(M : ℝ)))
    (f := fun _ : ℕ => (1 : ℝ))).pow d
  have hlim := tendsto_const_nhds.mul (tendsto_const_nhds.sub hmain
    (f := fun _ : ℕ => (1 : ℝ))) (f := fun _ : ℕ => (2 : ℝ))
  simp only [mul_zero,sub_zero,one_pow,sub_self] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_ hlim
  filter_upwards [eventually_ge_atTop (2*M),eventually_ge_atTop 1] with R hR hR₁
  have hp : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hs := latticeBlock_sdiff_card_le (x R) q R M hq
  have hcast : ((2*(R^d-(R-2*M)^d) : ℕ) : ℝ) =
      2*((R : ℝ)^d-((R : ℝ)-2*M)^d) := by
    have hpw : (R-2*M)^d ≤ R^d := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    rw [Nat.cast_mul,Nat.cast_sub hpw]
    push_cast [Nat.cast_sub hR]
    rfl
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity : 0 ≤ (R : ℝ)^d)).trans ?_
  rw [hcast]
  have he : (1-2*(M : ℝ)*(R : ℝ)⁻¹)^d =
      ((R : ℝ)-2*M)^d/(R : ℝ)^d := by
    rw [← div_pow]
    congr 1
    field_simp [hp.ne']
  rw [he]
  field_simp [hp.ne'] <;> linarith

end LorentzMirror.Homogenization

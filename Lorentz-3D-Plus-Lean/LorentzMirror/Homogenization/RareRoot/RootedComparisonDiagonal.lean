import LorentzMirror.Homogenization.RareRoot.RootedComparisonSequence
import Mathlib.Topology.Order.LeftRightNhds

open Filter Set
open scoped ENNReal Topology

namespace LorentzMirror.Homogenization

/-- The sequential centered estimate implies the ordered small-radius,
small-frequency limit at the exact physical integer centering scale. -/
theorem rareRoot_eventually_of_diagonal
    (B : ℕ) (hB : 0 < B) (error : ℝ → ℕ → ℝ≥0∞)
    (hlim : ∀ (eps : ℕ → ℝ) (radii : ℕ → ℕ),
      (∀ j, eps j ∈ Ioo 0 1) → Tendsto eps atTop (𝓝 0) →
      Tendsto radii atTop atTop →
      Tendsto (fun j => eps j*(radii j:ℝ)) atTop (𝓝 0) →
      Tendsto (fun j => error (eps j) (radii j)) atTop (𝓝 0)) :
    ∀ η > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      error ε ⌊δ/(ε*(B:ℝ))⌋₊ < η := by
  intro η hη
  by_contra hn
  have hbad : ∃ᶠ δ : ℝ in 𝓝[>] 0, ¬ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      error ε ⌊δ/(ε*(B:ℝ))⌋₊ < η := by
    simpa only [Filter.Frequently,not_not] using hn
  let a (j : ℕ) : ℝ := 1/(j+1:ℝ)
  have ha (j : ℕ) : 0 < a j := by dsimp [a]; positivity
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hx : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert hx.inv_tendsto_atTop using 1
    funext j
    change 1/((j:ℝ)+1) = ((j:ℝ)+1)⁻¹
    exact one_div _
  have hex (j : ℕ) : ∃ δ ∈ Ioo 0 (a j), ∃ ε ∈ Ioo 0 (min (a j) (δ/((B:ℝ)*(j+1)))),
      η ≤ error ε ⌊δ/(ε*(B:ℝ))⌋₊ := by
    obtain ⟨δ,hδ,hbadδ⟩ := (hbad.and_eventually (Ioo_mem_nhdsGT (ha j))).exists
    have hf : ∃ᶠ ε : ℝ in 𝓝[>] 0, η ≤ error ε ⌊δ/(ε*(B:ℝ))⌋₊ := by
      simpa only [Filter.Frequently,not_le] using hδ
    have hcut : 0 < min (a j) (δ/((B:ℝ)*(j+1))) :=
      lt_min (ha j) (div_pos hbadδ.1 (by positivity))
    obtain ⟨ε,hε,hi⟩ := (hf.and_eventually (Ioo_mem_nhdsGT hcut)).exists
    exact ⟨δ,hbadδ,ε,hi,hε⟩
  choose δ hδ ε hε he using hex
  let R (j : ℕ) := ⌊δ j/(ε j*(B:ℝ))⌋₊
  have hε₁ (j : ℕ) : ε j < a j := (hε j).2.trans_le (min_le_left _ _)
  have hav (j : ℕ) : a j ≤ 1 := (div_le_one (by positivity : (0:ℝ) < (j:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha0
      (Eventually.of_forall fun j => (hε j).1.le) (Eventually.of_forall fun j => (hε₁ j).le)
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    change j ≤ R j
    have hpos : 0 < ε j*(B:ℝ) := by positivity [(hε j).1]
    have hlt := ((hε j).2.trans_le (min_le_right _ _))
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < (B:ℝ)*(j+1))).mp hlt
    apply (Nat.le_floor_iff (div_nonneg (hδ j).1.le hpos.le)).mpr
    apply (le_div_iff₀ hpos).mpr
    calc
      (j:ℝ)*(ε j*(B:ℝ)) ≤ ((j:ℝ)+1)*(ε j*(B:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos.le
      _ = ε j*((B:ℝ)*((j:ℝ)+1)) := by ring
      _ ≤ δ j := hh.le
  have hmul : Tendsto (fun j => ε j*(R j:ℝ)) atTop (𝓝 0) := by
    have hbound (j : ℕ) : ε j*(R j:ℝ) ≤ a j := by
      have hpos : 0 < ε j := (hε j).1
      have hden : 0 < ε j*(B:ℝ) := by positivity
      have hf := Nat.floor_le (div_nonneg (hδ j).1.le hden.le)
      have hm := (le_div_iff₀ hden).mp hf
      have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
      have hm' := mul_le_mul_of_nonneg_left hB'
        (mul_nonneg (Nat.cast_nonneg (R j)) hpos.le)
      have hlt : δ j < a j := (hδ j).2
      dsimp [R] at *
      nlinarith only [hm,hm',hlt]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha0
      (Eventually.of_forall fun j => mul_nonneg (hε j).1.le (Nat.cast_nonneg _))
      (Eventually.of_forall hbound)
  have hh := hlim ε R (fun j => ⟨(hε j).1,(hε₁ j).trans_le (hav j)⟩) hε0 hR hmul
  obtain ⟨j,hj⟩ := (hh.eventually_lt_const hη).exists
  exact (not_lt_of_ge (he j)) hj

end LorentzMirror.Homogenization

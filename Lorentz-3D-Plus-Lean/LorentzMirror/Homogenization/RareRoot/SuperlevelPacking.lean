import LorentzMirror.Homogenization.SplitMaximum
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Finite

open scoped BigOperators

namespace LorentzMirror.Homogenization
namespace LocallyFiniteArrows

variable {V E : Type*} (G : LocallyFiniteArrows V E)

/-- Before an undirected high path crosses radius `r`, its last jump starts
strictly within that radius. A bound on jumps only within the window suffices. -/
theorem highComponent_firstCross (u : V → ℝ) (a : ℝ) {v w : V}
    (hw : w ∈ G.highComponent u a v)
    (radius : V → ℕ) (r J : ℕ)
    (hv : radius v < r) (hwr : r ≤ radius w)
    (hjump : ∀ x y, G.Undirected x y → radius x < r → radius y ≤ radius x + J) :
    ∃ z ∈ G.highComponent u a v, r ≤ radius z ∧ radius z < r + J := by
  obtain ⟨_, hp⟩ := hw
  induction hp with
  | refl => omega
  | @tail x y _ h ih =>
      by_cases hx : r ≤ radius x
      · exact ih hx h.2.1
      · exact ⟨y, ⟨h.2.2, .tail ‹_› h⟩, hwr, by
          have hbound := hjump x y h.1 (by omega)
          omega⟩

/-- Pack any specified number of annular crossings. The witnesses are
pairwise separated by more than twice the radius of their local cubes. -/
theorem highComponent_annularPacking (u : V → ℝ) (a : ℝ) (v : V)
    (radius : V → ℕ) (base ℓ N : ℕ) (hℓ : 0 < ℓ) (hv : radius v < base)
    (hfar : ∃ w ∈ G.highComponent u a v, base + 4 * ℓ * N ≤ radius w)
    (hjump : ∀ x y, G.Undirected x y → radius x < base + 4 * ℓ * N →
      radius y ≤ radius x + ℓ) :
    ∃ cross : Fin N → V,
      (∀ i, cross i ∈ G.highComponent u a v) ∧
      (∀ i, base + 4 * ℓ * i.val ≤ radius (cross i) ∧
        radius (cross i) < base + 4 * ℓ * i.val + ℓ) ∧
      (∀ i j : Fin N, i < j → radius (cross i) + 2 * ℓ < radius (cross j)) := by
  classical
  obtain ⟨w, hw, hwr⟩ := hfar
  have hcross (i : Fin N) : ∃ z ∈ G.highComponent u a v,
      base + 4 * ℓ * i.val ≤ radius z ∧ radius z < base + 4 * ℓ * i.val + ℓ := by
    have hil : 4 * ℓ * i.val ≤ 4 * ℓ * N := Nat.mul_le_mul_left _ i.isLt.le
    exact G.highComponent_firstCross u a hw radius _ ℓ (hv.trans_le (by omega))
      (by omega) fun x y hxy hx => hjump x y hxy (by omega)
  choose cross hc hbounds using hcross
  refine ⟨cross, hc, hbounds, ?_⟩
  intro i j hij
  have hscale : 4 * ℓ * (i.val + 1) ≤ 4 * ℓ * j.val := Nat.mul_le_mul_left _ hij
  rw [Nat.mul_succ] at hscale
  have hi := (hbounds i).2
  have hj := (hbounds j).1
  omega

/-- Disjoint local windows each charging the same positive amount force
that amount times the number of crossings in the ambient energy. -/
theorem packedCharge_le {A : Type*} {N : ℕ}
    (window : Fin N → Finset A) (ambient : Finset A) (charge : A → ℝ)
    (hdisj : Pairwise fun i j => Disjoint (window i) (window j))
    (hsub : ∀ i, window i ⊆ ambient) (hnonneg : ∀ e ∈ ambient, 0 ≤ charge e)
    (threshold : ℝ) (hloc : ∀ i, threshold ≤ ∑ e ∈ window i, charge e) :
    (N : ℝ) * threshold ≤ ∑ e ∈ ambient, charge e := by
  classical
  have hUnion : Finset.univ.biUnion window ⊆ ambient :=
    fun _ he => by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact hsub i hi
  calc
    _ = ∑ _ : Fin N, threshold := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : Fin N, ∑ e ∈ window i, charge e := Finset.sum_le_sum fun i _ => hloc i
    _ = ∑ e ∈ Finset.univ.biUnion window, charge e := by
      rw [Finset.sum_biUnion (fun i _ j _ hij => hdisj hij)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUnion fun e he _ => hnonneg e he

/-- The annular packing contradicts a vanishing charge per available crossing.
This uses only a subsequence of windows and does not require a preselected infinite ray. -/
theorem finite_highComponent_of_annularCharge {A : Type*}
    (u : V → ℝ) (a : ℝ) (v : V) (radius : V → ℕ)
    (hproper : ∀ r, {x | radius x < r}.Finite)
    (base ℓ N : ℕ → ℕ) (ambient : ℕ → Finset A)
    (window : ℕ → V → Finset A) (charge : A → ℝ)
    (threshold : ℝ) (hthreshold : 0 < threshold)
    (hscale : ∀ᶠ k in Filter.atTop, radius v < base k ∧ 0 < ℓ k ∧ 0 < N k)
    (hjump : ∀ᶠ k in Filter.atTop, ∀ x y, G.Undirected x y →
      radius x < base k + 4 * ℓ k * N k → radius y ≤ radius x + ℓ k)
    (hwindow : ∀ᶠ k in Filter.atTop, ∀ x, x ∈ G.highComponent u a v →
      base k ≤ radius x → radius x < base k + 4 * ℓ k * N k →
      window k x ⊆ ambient k ∧ threshold ≤ ∑ e ∈ window k x, charge e)
    (hdisj : ∀ᶠ k in Filter.atTop, ∀ x y,
      radius x + 2 * ℓ k < radius y → Disjoint (window k x) (window k y))
    (hnonneg : ∀ e, 0 ≤ charge e)
    (hbudget : Filter.Tendsto (fun k => (∑ e ∈ ambient k, charge e) / (N k : ℝ))
      Filter.atTop (nhds 0)) :
    (G.highComponent u a v).Finite := by
  by_contra hinf
  have hsmall := hbudget.eventually (gt_mem_nhds hthreshold)
  have hall : ∀ᶠ k in Filter.atTop, _ := hscale.and (hjump.and (hwindow.and (hdisj.and hsmall)))
  obtain ⟨k, ⟨hv, hl, hN⟩, hj, hw, hd, hb⟩ := hall.exists
  have hfar : ∃ w ∈ G.highComponent u a v, base k + 4 * ℓ k * N k ≤ radius w := by
    by_contra! hh
    exact hinf ((hproper _).subset fun x hx => hh x hx)
  obtain ⟨cross, hcross, hlevels, hsep⟩ :=
    G.highComponent_annularPacking u a v radius _ _ _ hl hv hfar hj
  have hlocal (i : Fin (N k)) :
      window k (cross i) ⊆ ambient k ∧ threshold ≤ ∑ e ∈ window k (cross i), charge e := by
    obtain ⟨hlo, hhi⟩ := hlevels i
    have hi : 4 * ℓ k * (i.val + 1) ≤ 4 * ℓ k * N k :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hi
    exact hw _ (hcross i) (by omega) (by omega)
  have hD : Pairwise fun i j : Fin (N k) => Disjoint (window k (cross i)) (window k (cross j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd _ _ (hsep i j h)
    · exact (hd _ _ (hsep j i h)).symm
  have hc := packedCharge_le (fun i => window k (cross i)) (ambient k) charge hD
    (fun i => (hlocal i).1) (fun e _ => hnonneg e) threshold (fun i => (hlocal i).2)
  have hk : (0 : ℝ) < N k := by exact_mod_cast hN
  have hcontra : threshold ≤ (∑ e ∈ ambient k, charge e) / (N k : ℝ) :=
    (le_div_iff₀ hk).mpr (by simpa [mul_comm] using hc)
  exact (not_lt_of_ge hcontra) hb

end LocallyFiniteArrows
end LorentzMirror.Homogenization

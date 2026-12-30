module

public import Lorentz.LowerUFromCrossbar

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.ArmCollisionSums Lorentz.LocalCounts
open scoped BigOperators

/-- The fixed return count reads only its supporting cut. -/
theorem lowerReturnStarts_congr {inside : Finset Vertex} {ω Ω : Config}
    (near : Vertex) (s : ℕ) (h : ∀ x ∈ inside, ω x = Ω x) :
    lowerReturnStarts inside near s ω = lowerReturnStarts inside near s Ω := by
  classical
  unfold lowerReturnStarts
  exact Finset.filter_congr fun a _ ↦ by rw [a.trace_eq_of_agree h]

/-- All physical extremal vertices in the same rounded cell use the same
route event, including the same endpoint windows and tube. -/
theorem lowerReturnStarts_eq_of_grid_indices (inside : Finset Vertex) (s : ℕ) (a b : Vertex)
    (hRow : externalLineIndex (-a.2) s = externalLineIndex (-b.2) s)
    (hTan : supportingTangentIndex a.1 s = supportingTangentIndex b.1 s) (ω : Config) :
    lowerReturnStarts inside a s ω = lowerReturnStarts inside b s ω := by
  classical
  have hL : lowerSupportRow a.2 s = lowerSupportRow b.2 s := by
    simp only [lowerSupportRow,hRow]
  have hC : tangentCenter a.1 s = tangentCenter b.1 s := by
    simp only [tangentCenter,hTan]
  have hO : lowerSupportOrigin a s = lowerSupportOrigin b s := Prod.ext hC (congrArg (fun t : ℤ ↦ (t : ℝ)) hL)
  unfold lowerReturnStarts
  exact Finset.filter_congr fun stub _ ↦ by simp only [lowerReturnTest,hL,hC,hO]

/-- Any propositional test on a finite family of supporting return counts
is a measurable cylinder if the sampling sites include its supporting cuts. -/
theorem measurableSet_returnCounts {I : Type*} (catalog : Finset I)
    (sites : Finset Vertex) (cut : I → Finset Vertex) (near : I → Vertex) (s : I → ℕ)
    (hSites : ∀ i ∈ catalog, cut i ⊆ sites) (P : (catalog → ℕ) → Prop) :
    MeasurableSet {ω : Config | P (fun i : catalog ↦ (lowerReturnStarts (cut i.val)
      (near i.val) (s i.val) ω).card)} := by
  classical
  let read : Config → (sites → Pairing) := sites.restrict
  let F := (Finset.univ : Finset (sites → Pairing)).filter fun f ↦
    P (fun i : catalog ↦ (lowerReturnStarts (cut i.val) (near i.val) (s i.val)
      (Lorentz.Adaptive.extendFilling sites f)).card)
  have hSet : {ω : Config | P (fun i : catalog ↦ (lowerReturnStarts (cut i.val)
      (near i.val) (s i.val) ω).card)} = read ⁻¹' (F : Set (sites → Pairing)) := by
    ext ω
    have h (i : catalog) : lowerReturnStarts (cut i.val) (near i.val) (s i.val) ω =
        lowerReturnStarts (cut i.val) (near i.val) (s i.val)
          (Lorentz.Adaptive.extendFilling sites (read ω)) :=
      lowerReturnStarts_congr _ _ (fun v hv ↦
        (Lorentz.Adaptive.extendFilling_apply (read ω) ⟨v,hSites i.val i.property hv⟩).symm)
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,Finset.mem_coe,F,Finset.mem_filter,
      Finset.mem_univ,true_and,h]
  rw [hSet]
  exact F.finite_toSet.measurableSet.preimage (Finset.measurable_restrict sites)

/-- Uniform return fraction for a family of rounded templates whose
mesh scales are within a bounded dyadic gap of the target packing scale. -/
noncomputable def meshReturnFraction (q c B : ℝ) (gap : ℕ) : ℝ :=
  let D := (Fintype.card (ForwardPacking.DyadicGrid 64) : ℝ) * B * (2 : ℝ)^gap
  c^3 / (512 * (finiteEnergy q).toReal^2 * (4*D+16)^2)

theorem meshReturnFraction_pos (q c B : ℝ) (hq : 0 < q ∧ q < 1)
    (hc : 0 < c) (hB : 0 ≤ B) (gap : ℕ) :
    0 < meshReturnFraction q c B gap := by
  have hη : 0 < (finiteEnergy q).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
  unfold meshReturnFraction
  positivity

/-- Take one integral contact threshold across a finite collection of
physical U templates. The failure event is measured in the physical
iid field before any nominations are sampled. -/
theorem lowerU_catalog_return_tails {I : Type*} (catalog : Finset I)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (B : ℝ) (hB : 0 ≤ B) (hBack : BackwardPackingBound q hq B)
    (k gap : ℕ) (w : I → ℕ) (near : I → Vertex) (cut : I → Finset Vertex)
    (c : ℝ) (hc : 0 < c) (hK : 3072 ≤ κ q hq k) (hcK : 65536 ≤ c*κ q hq k)
    (hζK : 4 ≤ meshReturnFraction q c B gap * κ q hq k)
    (hMesh : ∀ i ∈ catalog, w i ≤ k ∧ k-w i ≤ gap)
    (hCut : ∀ i ∈ catalog,
      let m : ℕ := 4*2^(w i)
      lowerUCut (supportingTangentIndex (near i).1 (16*m) * (16*m : ℕ))
        (lowerSupportRow (near i).2 (16*m)) m ⊆ cut i)
    (hLine : ∀ i ∈ catalog, ∀ z ∈ cut i, lowerSupportRow (near i).2 (16*(4*2^(w i))) < z.2)
    (hMeans : ∀ i ∈ catalog,
      let m : ℕ := 4*2^(w i)
      c * κ q hq k ≤ ∫ ω, (orientedWindowCount (lowerUCenter 0 0 m)
        (lowerUCenterTest 0 0 m) ω : ℝ) ∂iidLaw q hq) :
    ∃ m₀ : ℕ, (meshReturnFraction q c B gap / 4) * κ q hq k ≤ m₀ ∧
      (iidLaw q hq).real {ω | ∃ i ∈ catalog, (lowerReturnStarts (cut i) (near i) (16*(4*2^(w i))) ω).card < m₀} ≤
        (catalog.card : ℝ) * Real.exp (-(meshReturnFraction q c B gap * κ q hq k)/1536) := by
  let K := κ q hq k
  let ζ := meshReturnFraction q c B gap
  have hζ : 0 < ζ := meshReturnFraction_pos q c B hq hc hB gap
  have hK₀ : 0 ≤ K := zero_le_one.trans (one_le_κ q hq k)
  let m₀ := ⌊ζ*K/2⌋₊
  have hm₀ : (ζ/4)*K ≤ (m₀:ℝ) := by
    linarith [Nat.lt_floor_add_one (ζ*K/2)]
  have hFloor : (m₀:ℝ) ≤ ζ*K/2 := Nat.floor_le (by positivity)
  let E (i : I) := {ω | (lowerReturnStarts (cut i) (near i) (16*(4*2^(w i))) ω).card < m₀}
  have hTail (i : I) (hi : i ∈ catalog) :
      (iidLaw q hq).real (E i) ≤ Real.exp (-(ζ*K)/1536) := by
    let m : ℕ := 4 * 2^(w i)
    let C : ℝ := Fintype.card (ForwardPacking.DyadicGrid 64)
    let D : ℝ := C * B * (2 : ℝ)^(k-w i)
    let D₀ : ℝ := C * B * (2 : ℝ)^gap
    let zi := c^3 / (512 * (finiteEnergy q).toReal^2 * (4*D+16)^2)
    have hD : D ≤ D₀ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (hMesh i hi).2) (by positivity)
    have hD₀ : 0 ≤ D := by positivity
    have hη : 0 < (finiteEnergy q).toReal :=
      ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (finiteEnergy_ne_top q hq)
    have hzi : ζ ≤ zi := by
      change c^3 / (512*(finiteEnergy q).toReal^2*(4*D₀+16)^2) ≤ _
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    have hSet : E i ⊆
        {ω | ((lowerReturnStarts (cut i) (near i) (16*m) ω).card : ℝ) ≤ zi*K/2} := by
      intro ω hw
      refine (Nat.cast_le.mpr (Nat.le_of_lt hw)).trans (hFloor.trans ?_)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hzi hK₀) zero_le_two
    have ht := lowerU_mesh_return_bound_of_crossbar q hq B hB hBack (hMesh i hi).1
      (near i) (cut i) c hc hK hcK (hCut i hi) (hLine i hi) (hMeans i hi)
    refine ((measureReal_mono (μ := iidLaw q hq) hSet (measure_ne_top _ _)).trans ht).trans ?_
    apply Real.exp_le_exp.mpr
    change -(zi*K)/1536 ≤ -(ζ*K)/1536
    linarith [mul_le_mul_of_nonneg_right hzi hK₀]
  refine ⟨m₀,hm₀,?_⟩
  have he : {ω | ∃ i ∈ catalog, (lowerReturnStarts (cut i) (near i) (16*(4*2^(w i))) ω).card < m₀} =
      ⋃ i ∈ catalog, E i := by ext ω; simp [E]
  rw [he]
  calc
    _ ≤ ∑ i ∈ catalog, (iidLaw q hq).real (E i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ catalog, Real.exp (-(ζ*K)/1536) := Finset.sum_le_sum hTail
    _ = _ := by simp [nsmul_eq_mul,ζ,K]

end Lorentz.Geometry

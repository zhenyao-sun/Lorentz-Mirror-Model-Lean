module

public import Lorentz.SeedDiameter

@[expose] public section

namespace Lorentz.Geometry

open Function Lorentz.Surgery

/-- A Euclidean ball containing the endpoints of a bond contains its entire
linear embedding. The squared-distance interpolation identity supplies the
convexity bound. -/
theorem euclideanDistance_dart_point_le (z : Point) (a : Dart) (t R : ℝ)
    (ht : t ∈ Set.Icc 0 1) (hR : 0 ≤ R)
    (ha : euclideanDistance z (Vertex.toPoint a.tail) ≤ R)
    (hb : euclideanDistance z (Vertex.toPoint a.head) ≤ R) :
    euclideanDistance z (a.point t) ≤ R := by
  let A := Vertex.toPoint a.tail
  let B := Vertex.toPoint a.head
  have ha₂ : euclideanDistance z A ^ 2 ≤ R ^ 2 := by
    gcongr
    exact Real.sqrt_nonneg _
  have hb₂ : euclideanDistance z B ^ 2 ≤ R ^ 2 := by
    gcongr
    exact Real.sqrt_nonneg _
  have hblend : euclideanDistance z (a.point t) ^ 2 =
      (1-t) * euclideanDistance z A ^ 2 + t * euclideanDistance z B ^ 2 -
      ((1-t)*t) * euclideanDistance A B ^ 2 := by
    simp only [euclideanDistance_sq, Dart.point, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, A, B]
    ring
  apply nonneg_le_nonneg_of_sq_le_sq hR
  simp only [← pow_two]
  rw [hblend]
  nlinarith only [mul_le_mul_of_nonneg_left ha₂ (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hb₂ ht.1,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1)
      (sq_nonneg (euclideanDistance A B))]

/-- The diameter of a followed embedded path is attained at a chronological
pair of vertex indices. Its Euclidean diameter dominates any admissible
(possibly trimmed) span of the same list. -/
theorem exists_trace_diameter_indices (ω : Config) (e : Dart) (l : List Dart)
    (hhead : l.head? = some e) (hf : TraceSegment.follows ω l)
    (region : Set Point) (r : ℝ) (hr : 0 < r)
    (hadm : TraceSegment.admissible ω region r l) :
    ∃ i j, i < j ∧ j ≤ l.length ∧
      let X (k : ℕ) := Vertex.toPoint ((successor ω)^[k] e).tail
      let D := euclideanDistance (X i) (X j)
      r ≤ D ∧ ∀ k n, k ≤ l.length → n ≤ l.length → euclideanDistance (X k) (X n) ≤ D := by
  classical
  let X (k : ℕ) := Vertex.toPoint ((successor ω)^[k] e).tail
  let S := (Finset.range (l.length + 1)) ×ˢ (Finset.range (l.length + 1))
  let sep (p : ℕ × ℕ) := euclideanDistance (X p.1) (X p.2)
  have hS : S.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := S.exists_max_image sep hS
  let D := euclideanDistance (X a) (X b)
  have ha : a ≤ l.length := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hab).1)
  have hb : b ≤ l.length := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hab).2)
  have hbnd (k n : ℕ) (hk : k ≤ l.length) (hn : n ≤ l.length) :
      euclideanDistance (X k) (X n) ≤ D :=
    hmax (k,n) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)
  have hnd : 0 ≤ D := Real.sqrt_nonneg _
  obtain ⟨s, t, hs, ht, _, _, u, hu, v, hv, hspan⟩ := hadm.2.2.2
  have ht_param {i : Fin l.length} {z : ℝ}
      (hz : z ∈ Set.Icc (TraceSegment.lower s i) (TraceSegment.upper t l.length i)) :
      z ∈ Set.Icc (0 : ℝ) 1 := by
    have h₁ : 0 ≤ TraceSegment.lower s i := by
      unfold TraceSegment.lower
      split <;> linarith [hs.1]
    have h₂ : TraceSegment.upper t l.length i ≤ 1 := by
      unfold TraceSegment.upper
      split <;> linarith [ht.2]
    exact ⟨h₁.trans hz.1, hz.2.trans h₂⟩
  have hread (i : Fin l.length) : l.get i = (successor ω)^[i.val] e :=
    follows_getElem_iterate ω e l hhead hf i.val i.isLt
  have htail (i : Fin l.length) : (l.get i).tail.toPoint = X i.val :=
    congrArg (Vertex.toPoint ∘ Dart.tail) (hread i)
  have hhead' (i : Fin l.length) : (l.get i).head.toPoint = X (i.val + 1) := by
    simp only [hread, X, iterate_succ_apply', successor_tail]
  obtain ⟨i, α, hα, rfl⟩ := hu
  obtain ⟨j, β, hβ, rfl⟩ := hv
  have hmix (k : ℕ) (hk : k ≤ l.length) :
      euclideanDistance ((l.get i).point α) (X k) ≤ D := by
    rw [euclideanDistance_comm]
    apply euclideanDistance_dart_point_le _ _ _ _ (ht_param hα) hnd
    · rw [htail]; exact hbnd _ _ hk i.isLt.le
    · rw [hhead']; exact hbnd _ _ hk i.isLt
  have hD : r ≤ D := hspan.trans (euclideanDistance_dart_point_le _ _ _ _ (ht_param hβ)
    hnd (by rw [htail]; exact hmix _ j.isLt.le) (by rw [hhead']; exact hmix _ j.isLt))
  have hne : a ≠ b := by
    intro he
    unfold D at hD
    rw [he] at hD
    simp [euclideanDistance] at hD
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨a, b, hlt, hb, hD, hbnd⟩
  · refine ⟨b, a, hlt, ha, ?_, ?_⟩
    · rw [euclideanDistance_comm]
      exact hD
    · intro k n hk hn
      rw [euclideanDistance_comm (X b) (X a)]
      exact hbnd k n hk hn

end Lorentz.Geometry

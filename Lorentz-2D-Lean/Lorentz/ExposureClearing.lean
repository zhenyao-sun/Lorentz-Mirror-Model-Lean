module

public import Lorentz.ExposureGapParity

@[expose] public section

namespace Lorentz.Exposure

noncomputable def inspectionDistances {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (i : ι) : Finset ℝ :=
  open Classical in insert (D.threshold D.time)
    ((Finset.univ.filter fun j ↦ j ≠ i ∧ Potential (fun j ↦ clocks (.inl j)) D.time j).image (D.distance i))

theorem inspectionDistances_nonempty {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (i : ι) : (inspectionDistances D clocks i).Nonempty := by
  classical
  exact ⟨D.threshold D.time, Finset.mem_insert_self _ _⟩

/-- The nearest potential center distance, capped at the current radius.
The cap supplies the value when no other potential center is present. -/
noncomputable def entranceInspectionLimit {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (i : ι) : ℝ :=
  (inspectionDistances D clocks i).inf' (inspectionDistances_nonempty D clocks i) id

private theorem inspectionLimit_le_threshold {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (i : ι) : entranceInspectionLimit D clocks i ≤ D.threshold D.time := by
  classical
  have hm : D.threshold D.time ∈ inspectionDistances D clocks i := Finset.mem_insert_self _ _
  exact Finset.inf'_le id hm

private theorem inspectionLimit_le_peer {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) {i j : ι} (hne : j ≠ i)
    (hj : Potential (fun j ↦ clocks (.inl j)) D.time j) : entranceInspectionLimit D clocks i ≤ D.distance i j := by
  classical
  have hm : D.distance i j ∈ inspectionDistances D clocks i :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hj⟩, rfl⟩)
  exact Finset.inf'_le id hm

theorem inspectionLimit_nonneg {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (i : ι)
    (hg : 0 ≤ D.threshold D.time) (hdist : ∀ i j, D.distance i j = dist (centers i) (centers j)) :
    0 ≤ entranceInspectionLimit D clocks i := by
  classical
  unfold entranceInspectionLimit
  apply Finset.le_inf'
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hg
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simpa only [id_eq, hdist] using (dist_nonneg : 0 ≤ dist (centers i) (centers j))

/-- The clock-defined eligibility set used to retain nomination factors
at a deterministic observation time. -/
noncomputable def entranceEligibleCenters {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (clocks : ι ⊕ ι → ℝ) : Finset ι :=
  open Classical in Finset.univ.filter fun i ↦
    Eligible (fun j ↦ clocks (.inl j)) D.distance D.threshold (fun j ↦ clocks (.inr j)) D.start D.time i

theorem entranceClearedCenters_subset_eligible {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ) (changes : Finset Vertex) :
    entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changes ⊆
      entranceEligibleCenters D clocks := by
  classical
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩

private theorem eligible_inspection_le_limit {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (i : ι)
    (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time) (hz : 0 ≤ clocks (.inr i))
    (he : Eligible (fun j ↦ clocks (.inl j)) D.distance D.threshold (fun j ↦ clocks (.inr j)) D.start D.time i) :
    D.threshold D.time * Real.exp (-clocks (.inr i)) ≤ entranceInspectionLimit D clocks i := by
  classical
  unfold entranceInspectionLimit
  apply Finset.le_inf'
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) hg).trans_eq (mul_one _)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne, hj⟩ := (Finset.mem_filter.mp hj).2
    exact (he.2 D.time ⟨hTime, le_rfl⟩ j hne hj).le

/-- The finite clearing rule charges at most one eligible center to each
changed pairing, with the actual clock-defined nearest-center limit. -/
theorem entranceClearedCenters_card_le_changes {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (changes : Finset Vertex)
    (d : ℝ) (hd : 1 ≤ d) (hg : 0 ≤ D.threshold D.time) (hα : D.alpha ≤ 1 / 4)
    (hdist : ∀ i j, D.distance i j = dist (centers i) (centers j))
    (hspace : ∀ i j, i ≠ j → 20 * d ≤ dist (centers i) (centers j)) :
    (entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changes).card ≤
      changes.card := by
  classical
  let E (i : ι) := Eligible (fun j ↦ clocks (.inl j)) D.distance D.threshold
    (fun j ↦ clocks (.inr j)) D.start D.time i
  let near (y : Vertex) := Finset.univ.filter fun i ↦ E i ∧
    dist (centers i) y.toPoint ≤ 2*d + 2 + D.alpha * entranceInspectionLimit D clocks i
  have heq : entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changes =
      changes.biUnion near := by
    ext i
    simp only [entranceClearedCenters, Finset.mem_filter, Finset.mem_univ, true_and,
      min_eq_right (inspectionLimit_le_threshold D clocks i), Finset.mem_biUnion, near, E]
    aesop
  have hcard (y : Vertex) : (near y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    obtain ⟨hi, hiy⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hj, hjy⟩ := (Finset.mem_filter.mp hj).2
    have hri := (inspectionLimit_le_peer D clocks (Ne.symm hne) hj.1).trans_eq (hdist i j)
    have hrj := (inspectionLimit_le_peer D clocks hne hi.1).trans_eq ((hdist j i).trans (dist_comm _ _))
    exact one_center_cleared_per_switch hd hα (inspectionLimit_nonneg D clocks centers i hg hdist)
      (inspectionLimit_nonneg D clocks centers j hg hdist) (hspace i j hne) hri hrj hiy hjy
  rw [heq]
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun y _ ↦ hcard y).trans (by simp))

/-- The complete activity update under the actual clearing rule is
exactly deletion of the cleared nominees. Every retained return search
misses all changed sites. -/
theorem entrance_active_after_clearing_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ)
    (changes : Finset Vertex) (output : Config) (i : ι) (hd : 0 ≤ d)
    (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hz : 0 ≤ clocks (.inr i))
    (hnom : ∀ x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hfield : ∀ y ∉ changes, output y = D.field y) :
    let cleared := entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changes
    let nomination := fun j ↦ if j ∈ cleared then none else D.nomination j
    activeAnchorMask ({D with field := output, nomination := nomination} : ClockTest ι) clocks i = true ↔
      i ∉ cleared ∧ activeAnchorMask D clocks i = true := by
  classical
  simp only [activeAnchorMask_eq_true, ClockTest.active]
  apply sampledActive_clear_iff _ _ _ _ _ _ _ _ _ _ _ changes _ _ (fun y hy ↦ (hfield y hy).symm)
  intro hkeep he x _ hx y _ _ hball hy
  apply hkeep
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, he, y, hy, ?_⟩
  rw [min_eq_right (inspectionLimit_le_threshold D clocks i)]
  have hLim := mul_le_mul_of_nonneg_left (eligible_inspection_le_limit D clocks i hTime hg hz he) hα
  exact (dist_triangle _ x.toPoint _).trans (by linarith [hnom x hx])

/-- The physical active vertices after excluding a prescribed set of
nomination centers from a sample. -/
noncomputable def entranceActiveVertices {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (clocks : ι ⊕ ι → ℝ) (excluded : Finset ι) : Finset Vertex :=
  open Classical in (Finset.univ.filter (fun i ↦ i ∉ excluded ∧ activeAnchorMask D clocks i = true)).biUnion
    (fun i ↦ (D.nomination i).toFinset)

theorem mem_entranceActiveVertices {ι : Type*} [Fintype ι] (D : ClockTest ι)
    (clocks : ι ⊕ ι → ℝ) (excluded : Finset ι) (x : Vertex) :
    x ∈ entranceActiveVertices D clocks excluded ↔
      ∃ i, i ∉ excluded ∧ activeAnchorMask D clocks i = true ∧ D.nomination i = some x := by
  classical
  simp [entranceActiveVertices, Option.mem_def, and_assoc]

/-- The actual output's active vertices can be read from the original
sample by dropping the cleared centers. This identification works for
any field with the prescribed set of changed pairing sites. -/
theorem entranceActiveVertices_after_clearing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ClockTest ι) (clocks : ι ⊕ ι → ℝ) (centers : ι → Point) (d : ℝ)
    (changes : Finset Vertex) (output : Config) (hd : 0 ≤ d)
    (hTime : D.start ≤ D.time) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (hz : ∀ i, 0 ≤ clocks (.inr i))
    (hnom : ∀ i x, D.nomination i = some x → dist (centers i) x.toPoint ≤ d)
    (hfield : ∀ y ∉ changes, output y = D.field y) :
    let cleared := entranceClearedCenters D clocks centers (entranceInspectionLimit D clocks) d changes
    let nomination := fun j ↦ if j ∈ cleared then none else D.nomination j
    entranceActiveVertices ({D with field := output, nomination := nomination} : ClockTest ι) clocks ∅ =
      entranceActiveVertices D clocks cleared := by
  classical
  intro cleared nomination
  ext x
  simp only [mem_entranceActiveVertices, Finset.notMem_empty, not_false_eq_true, true_and]
  apply exists_congr
  intro i
  have he := entrance_active_after_clearing_iff D clocks centers d changes output i hd hTime hg hα
    (hz i) (hnom i) hfield
  change activeAnchorMask ({D with field := output, nomination := nomination} : ClockTest ι) clocks i = true ↔
      i ∉ cleared ∧ activeAnchorMask D clocks i = true at he
  rw [he]
  change (i ∉ cleared ∧ activeAnchorMask D clocks i = true) ∧
      (if i ∈ cleared then none else D.nomination i) = some x ↔ _
  by_cases hc : i ∈ cleared <;> simp [hc]

end Lorentz.Exposure

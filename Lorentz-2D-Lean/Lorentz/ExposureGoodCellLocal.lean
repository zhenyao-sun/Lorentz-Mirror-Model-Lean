module

public import Lorentz.ExposureGoodCellProbability

@[expose] public section

namespace Lorentz.Exposure

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal

private def goodCellPhysical (sites : Finset Vertex) (center : Vertex) (step : ℕ) : Finset sites :=
  Finset.univ.filter fun v ↦ (v : Vertex) ∈ square center (10 * step)

private def goodCellAuxCenter {ι : Type*} (center : ι → Point) : ι ⊕ (ι ⊕ ι) → Point
  | .inl i | .inr (.inl i) | .inr (.inr i) => center i

private noncomputable def goodCellAux {ι : Type*} [Fintype ι] (centers : ι → Point)
    (center : Vertex) (step : ℕ) : Finset (ι ⊕ (ι ⊕ ι)) :=
  Finset.univ.filter fun i ↦ dist center.toPoint (goodCellAuxCenter centers i) ≤ 4 * (step : ℝ)

private noncomputable def readGoodCellAux {ι : Type*} (aux : Finset (ι ⊕ (ι ⊕ ι)))
    (data : ∀ i : aux, ExposureAuxType ι i) (i : ι ⊕ (ι ⊕ ι)) (fallback : ExposureAuxType ι i) :
    ExposureAuxType ι i :=
  if hi : i ∈ aux then data ⟨i, hi⟩ else fallback

private theorem measurable_readGoodCellAux {ι : Type*} (aux : Finset (ι ⊕ (ι ⊕ ι)))
    (i : ι ⊕ (ι ⊕ ι)) (fallback : ExposureAuxType ι i) :
    Measurable (fun data : ∀ j : aux, ExposureAuxType ι j ↦ readGoodCellAux aux data i fallback) := by
  by_cases h : i ∈ aux
  · simpa only [readGoodCellAux, dite_eq_left h] using measurable_pi_apply (⟨i, h⟩ : aux)
  · simp only [readGoodCellAux, dite_eq_right h, measurable_const]

private theorem measurableSet_goodCell_nomination_clock_sections {ι : Type*} [Fintype ι]
    (D : ClockTest ι) (center : Vertex) (step cap anchors routes : ℕ)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) :
    MeasurableSet {x : (ι → Option Vertex) × (ι ⊕ ι → ℝ) |
      ¬ goodEntranceCell center step cap anchors routes ({D with nomination := x.1} : ClockTest ι) x.2} := by
  have he : {x : (ι → Option Vertex) × (ι ⊕ ι → ℝ) |
      ¬ goodEntranceCell center step cap anchors routes ({D with nomination := x.1} : ClockTest ι) x.2} =
      ⋃ n : ι → Option Vertex, {n} ×ˢ {v | ¬ goodEntranceCell center step cap anchors routes
        ({D with nomination := n} : ClockTest ι) v} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_singleton n).prod
    (measurableSet_goodEntranceCell center step cap anchors routes
      {D with nomination := n} hTime hmono hg hα).compl

private noncomputable def readGoodCellField (sites : Finset Vertex) (exterior : Config)
    (center : Vertex) (step : ℕ) (x : goodCellPhysical sites center step → Pairing) : Config :=
  fill sites exterior (fun v ↦ if hv : v ∈ goodCellPhysical sites center step then x ⟨v,hv⟩ else Pairing.straight)

private noncomputable def goodCellLocalTest {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (exterior : Config) (D : ClockTest ι) (centers : ι → Point) (center : Vertex)
    (step cap anchors routes : ℕ) (x : goodCellPhysical sites center step → Pairing) :
    Set (∀ i : goodCellAux centers center step, ExposureAuxType ι i) :=
  let localD := ({D with field := readGoodCellField sites exterior center step x} : ClockTest ι)
  {y | ¬ goodEntranceCell center step cap anchors routes
    ({localD with nomination := (fun i ↦ readGoodCellAux (goodCellAux centers center step) y (.inl i) none)} :
      ClockTest ι)
    (fun k ↦ readGoodCellAux (goodCellAux centers center step) y (.inr k) 0)}

private theorem measurableSet_goodCellLocalTest {ι : Type*} [Fintype ι] (sites : Finset Vertex)
    (exterior : Config) (D : ClockTest ι) (centers : ι → Point) (center : Vertex)
    (step cap anchors routes : ℕ) (x : goodCellPhysical sites center step → Pairing)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time)
    (hα : 0 ≤ D.alpha) :
    MeasurableSet (goodCellLocalTest sites exterior D centers center step cap anchors routes x) := by
  let read (y : ∀ i : goodCellAux centers center step, ExposureAuxType ι i) :=
    ((fun i : ι ↦ readGoodCellAux (goodCellAux centers center step) y (.inl i) none),
      (fun k : ι ⊕ ι ↦ readGoodCellAux (goodCellAux centers center step) y (.inr k) 0))
  have hread : Measurable read :=
    (Measurable.of_eval fun _ ↦ measurable_readGoodCellAux _ _ _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_readGoodCellAux _ _ _)
  exact hread (measurableSet_goodCell_nomination_clock_sections
    {D with field := readGoodCellField sites exterior center step x} center step cap anchors routes
    hTime hmono hg hα)

/-- Under the physical support and nonnegative-clock conditions, the
true good-cell test can be read from its radius-ten field block and
only the clocks and nominations of centers within four cell widths. -/
private theorem goodCellLocalTest_iff {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (D : ClockTest ι) (exterior : Config) (centers : ι → Point) (center : Vertex)
    (step cap anchors routes : ℕ) {d : ℝ}
    (hsite : square center (10 * step) ⊆ sites)
    (hdist : D.distance = fun i j ↦ dist (centers i) (centers j))
    (hd : d ≤ step) (hgsmall : D.threshold D.time ≤ step) (hαsmall : D.alpha ≤ 1)
    (hmono : Monotone D.threshold) (hg : 0 ≤ D.threshold D.time) (hα : 0 ≤ D.alpha)
    (a : ExposureOutcome ι sites)
    (hmark : ∀ i, 0 ≤ a.2.2 (.inr i))
    (hnom : ∀ i x, a.2.1 i = some x → dist (centers i) x.toPoint ≤ d) :
    a ∈ localExposureEvent (goodCellPhysical sites center step) (goodCellAux centers center step)
      (goodCellLocalTest sites exterior D centers center step cap anchors routes) ↔
      ¬ goodEntranceCell center step cap anchors routes (entranceSampleTest D exterior a) a.2.2 := by
  let D' := entranceSampleTest D exterior a
  let physical := goodCellPhysical sites center step
  let aux := goodCellAux centers center step
  let samples : ∀ i : aux, ExposureAuxType ι i :=
    fun i ↦ (MeasurableEquiv.sumPiEquivProdPi (ExposureAuxType ι)).symm a.2 i
  let ω' := readGoodCellField sites exterior center step (fun v : physical ↦ a.1 v)
  let nom' (i : ι) := readGoodCellAux aux samples (.inl i) none
  let clock' (k : ι ⊕ ι) := readGoodCellAux aux samples (.inr k) 0
  have hnomRead (i : ι) (hi : dist center.toPoint (centers i) ≤ 4 * (step : ℝ)) :
      nom' i = a.2.1 i := by
    have hmem : Sum.inl i ∈ aux := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [show nom' i = readGoodCellAux aux samples (.inl i) none from rfl, readGoodCellAux, dite_eq_left hmem]
    rfl
  have hnomNear (i : ι) (x : Vertex) (hi : nom' i = some x) : dist (centers i) x.toPoint ≤ d := by
    by_cases h : dist center.toPoint (centers i) ≤ 4 * (step : ℝ)
    · rw [hnomRead i h] at hi
      exact hnom i x hi
    · have hmem : Sum.inl i ∉ aux := fun hm ↦ h (Finset.mem_filter.mp hm).2
      simp [nom', readGoodCellAux, hmem] at hi
  have hclockRead (i : ι) (hi : dist center.toPoint (centers i) ≤ 4 * (step : ℝ)) :
      a.2.2 (.inl i) = clock' (.inl i) ∧ a.2.2 (.inr i) = clock' (.inr i) := by
    have hl : Sum.inr (.inl i) ∈ aux := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hr : Sum.inr (.inr i) ∈ aux := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    constructor
    · rw [show clock' (.inl i) = readGoodCellAux aux samples (.inr (.inl i)) 0 from rfl,
        readGoodCellAux, dite_eq_left hl]
      rfl
    · rw [show clock' (.inr i) = readGoodCellAux aux samples (.inr (.inr i)) 0 from rfl,
        readGoodCellAux, dite_eq_left hr]
      rfl
  have hfield (v : Vertex) (hv : v ∈ square center (10 * step)) : D'.field v = ω' v := by
    have hin : (⟨v, hsite hv⟩ : sites) ∈ goodCellPhysical sites center step :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    simp only [D', entranceSampleTest, ω', readGoodCellField, fill, dite_eq_left (hsite hv), dite_eq_left hin]
  change (¬ goodEntranceCell center step cap anchors routes
    ({D' with field := ω', nomination := nom'} : ClockTest ι) clock') ↔ _
  exact (goodEntranceCell_congr_local D' centers center step cap anchors routes hdist hd hgsmall hαsmall
    hmono hg hα a.2.2 clock' (fun i _ ↦ hmark i) nom' ω' hnom hnomNear
    (fun i hi ↦ (hnomRead i hi).symm) hclockRead hfield).symm.not

private noncomputable def goodCellRound (p : Point) : Vertex := (⌊p.1⌋, ⌊p.2⌋)

private theorem goodCellRound_dist (p : Point) : dist p (goodCellRound p).toPoint ≤ 1 := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  simp only [goodCellRound, Vertex.toPoint]
  have lo (x : ℝ) : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hi (x : ℝ) : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  exact ⟨⟨by linarith [lo p.1], by linarith [hi p.1]⟩, ⟨by linarith [lo p.2], by linarith [hi p.2]⟩⟩

private theorem mem_square_of_dist_toPoint_le {center v : Vertex} {r : ℕ}
    (h : dist center.toPoint v.toPoint ≤ r) : v ∈ square center r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le] at h
  simp only [Vertex.toPoint] at h
  rw [mem_square]
  have h₁ : (center.1 : ℝ) - (r : ℝ) ≤ v.1 := by linarith [h.1.2]
  have h₂ : (v.1 : ℝ) ≤ center.1 + (r : ℝ) := by linarith [h.1.1]
  have h₃ : (center.2 : ℝ) - (r : ℝ) ≤ v.2 := by linarith [h.2.2]
  have h₄ : (v.2 : ℝ) ≤ center.2 + (r : ℝ) := by linarith [h.2.1]
  exact ⟨Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₁),
    Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₂),
    Int.cast_le.mp (by simpa only [Int.cast_sub, Int.cast_natCast] using h₃),
    Int.cast_le.mp (by simpa only [Int.cast_add, Int.cast_natCast] using h₄)⟩

/-- The actual connected bad-cell exception under the evolving law.
Same-color cells use disjoint physical and auxiliary blocks. This
uses only a one-cell failure bound on the actual good-cell tests. -/
theorem finiteExposureLaw_entranceSampleBadCell_tail {ι : Type*} [Fintype ι]
    (sites : Finset Vertex) (exterior : Config) (Q : ι → NominationSquare) (capNom : ι → ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : sites → Pairing) i, (∑ y ∈ ((Q i).nominationTile (capNom i)).sites,
      ((Q i).nominationTile (capNom i)).siteMass q c (fill sites exterior x) y) ≤ 1)
    (D : ClockTest ι) (origin : Vertex) (step cap anchors routes m : ℕ) (domain : Finset Vertex)
    (hstep : 0 < step)
    (hsite : ∀ cell ∈ domain, square (entranceCellCenter origin step cell) (10 * step) ⊆ sites)
    (htiles : ∀ i, (Q i).rectangle.vertices ⊆ sites)
    (hdist : D.distance = fun i j ↦ dist (Q i).center (Q j).center)
    (hwidth : ∀ i, (Q i).size / 2 ≤ step)
    (hTime : D.start ≤ D.time) (hmono : Monotone D.threshold)
    (hg : 0 ≤ D.threshold D.time) (hgsmall : D.threshold D.time ≤ step)
    (hα : 0 ≤ D.alpha) (hαsmall : D.alpha ≤ 1)
    (hfail : ∀ cell ∈ domain,
      finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (capNom i)) q hq c hcap
        (entranceSampleBadCell D exterior origin step cap anchors routes cell) ≤ ((324 : ℝ≥0∞)⁻¹)^882) :
    finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (capNom i)) q hq c hcap
      (⋃ n : ℕ, badConnectedCellEvent
        (entranceSampleBadCell D exterior origin step cap anchors routes) domain (882 + m + n)) ≤
      (domain.card : ℝ≥0∞) * 162^882 * (2 : ℝ≥0∞)⁻¹^m * 2 := by
  classical
  let μ := finiteExposureLaw sites exterior (fun i ↦ (Q i).nominationTile (capNom i)) q hq c hcap
  let centers (i : ι) := (Q i).center
  let center (cell : Vertex) := entranceCellCenter origin step cell
  let physical (cell : Vertex) := goodCellPhysical sites (center cell) step
  let aux (cell : Vertex) := goodCellAux centers (center cell) step
  let test (cell : Vertex) := goodCellLocalTest sites exterior D centers (center cell) step cap anchors routes
  let bad := entranceSampleBadCell (sites := sites) D exterior origin step cap anchors routes
  let badLocal (cell : Vertex) := localExposureEvent (physical cell) (aux cell) (test cell)
  have haux (cell : Vertex) (i : ι ⊕ (ι ⊕ ι)) (hi : i ∈ aux cell) :
      exposureAuxCenter (fun j ↦ goodCellRound (centers j)) i ∈ square (center cell) (10 * step) := by
    have hc : dist (center cell).toPoint (goodCellAuxCenter centers i) ≤ 4 * (step : ℝ) :=
      (Finset.mem_filter.mp hi).2
    have he : exposureAuxCenter (fun j ↦ goodCellRound (centers j)) i =
        goodCellRound (goodCellAuxCenter centers i) := by rcases i with i | i <;> first | rfl | cases i <;> rfl
    rw [he]
    apply mem_square_of_dist_toPoint_le
    have h := dist_triangle (center cell).toPoint (goodCellAuxCenter centers i)
      (goodCellRound (goodCellAuxCenter centers i)).toPoint
    push_cast
    have ht : (1 : ℝ) ≤ step := by exact_mod_cast hstep
    linarith only [h, hc, goodCellRound_dist (goodCellAuxCenter centers i), ht]
  have htilesContain (cell : Vertex) (i : ι) (hi : Sum.inl i ∈ aux cell) (v : Vertex)
      (hv : v ∈ ((Q i).nominationTile (capNom i)).sites) :
      ∃ x ∈ physical cell, (x : Vertex) = v := by
    have hx : v ∈ sites := htiles i hv
    have hc : dist (center cell).toPoint (centers i) ≤ 4 * (step : ℝ) := (Finset.mem_filter.mp hi).2
    refine ⟨⟨v, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply mem_square_of_dist_toPoint_le
    have ht := dist_triangle (center cell).toPoint (centers i) v.toPoint
    have hv' := (Q i).dist_center_to_nominationTile_site (capNom i) hv
    change dist (centers i) v.toPoint ≤ _ at hv'
    push_cast
    linarith only [ht, hc, hv', hwidth i, Nat.cast_nonneg (α := ℝ) step]
  have hnom := finiteExposureLaw_ae_nomination_in_tile sites exterior Q capNom q hq c hcap
  have hclock : ∀ᵐ a ∂μ, ∀ i, 0 ≤ a.2.2 (.inr i) := by
    have hm : Measurable (fun a : ExposureOutcome ι sites ↦ a.2.2) := measurable_snd.comp measurable_snd
    have ha : ∀ᵐ a ∂μ.map (fun a : ExposureOutcome ι sites ↦ a.2.2), ∀ k, 0 ≤ a k := by
      rw [finiteExposureLaw_clock_marginal]
      exact clockLaw_ae_nonnegative
    filter_upwards [ae_of_ae_map hm.aemeasurable ha] with a ha i
    exact ha (.inr i)
  have hlocal : ∀ᵐ a ∂μ, ∀ cell ∈ domain, a ∈ badLocal cell ↔ a ∈ bad cell := by
    filter_upwards [hnom, hclock] with a hnomA hclockA cell hc
    exact goodCellLocalTest_iff D exterior centers (center cell) step cap anchors routes (d := step)
      (hsite cell hc) hdist le_rfl hgsmall hαsmall hmono hg hα a hclockA
      (fun i x hx ↦ ((Q i).dist_center_to_nominationTile_site (capNom i) (hnomA i x hx)).trans (hwidth i))
  have hfailLocal (cell : Vertex) (hc : cell ∈ domain) :
      μ (badLocal cell) ≤ ((324 : ℝ≥0∞)⁻¹)^882 := by
    refine (measure_congr ?_).trans_le (hfail cell hc)
    filter_upwards [hlocal] with a ha
    exact propext (ha cell hc)
  have hevents :
      (⋃ n : ℕ, badConnectedCellEvent bad domain (882 + m + n)) =ᵐ[μ]
        ⋃ n : ℕ, badConnectedCellEvent badLocal domain (882 + m + n) := by
    filter_upwards [hlocal] with a ha
    apply propext
    simp only [badConnectedCellEvent, Set.mem_iUnion, Set.mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, s, hs, b, hb, hbadb⟩
      refine ⟨n, s, hs, b, hb, ?_⟩
      intro cell hc
      have hbs := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
      exact (ha cell ((mem_connectedEntranceCells.mp hs).1 (hbs hc))).mpr (hbadb cell hc)
    · rintro ⟨n, s, hs, b, hb, hbadb⟩
      refine ⟨n, s, hs, b, hb, ?_⟩
      intro cell hc
      have hbs := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
      exact (ha cell ((mem_connectedEntranceCells.mp hs).1 (hbs hc))).mp (hbadb cell hc)
  change μ (⋃ n : ℕ, badConnectedCellEvent bad domain (882 + m + n)) ≤ _
  rw [measure_congr hevents]
  exact finiteExposureLaw_badConnectedCellEvent_tail sites exterior (fun i ↦ (Q i).nominationTile (capNom i))
    q hq c hcap (fun i ↦ goodCellRound (centers i)) origin hstep physical aux
    (fun _ _ hv ↦ (Finset.mem_filter.mp hv).2) haux htilesContain test
    (fun cell p ↦ measurableSet_goodCellLocalTest sites exterior D centers (center cell) step cap anchors routes p
      hTime hmono hg hα) domain m hfailLocal

end Lorentz.Exposure

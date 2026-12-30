module

public import Lorentz.ExposureWireCover
public import Lorentz.CenteredMean
public import Lorentz.SpanPiece

@[expose] public section

namespace Lorentz.Exposure

open Function MeasureTheory

/-- Oriented square entrances that reach the selected depth before any
activity or exit. -/
noncomputable def depthEntranceCount (origin : Vertex) (R depth : ℕ)
    (ω : Config) (active : Set Vertex) : ℕ :=
  (coreEntranceStarts (square origin R) ω (square origin (R - depth)) active).card

theorem depthEntranceCount_antitone (origin : Vertex) (R : ℕ) (ω : Config) (active : Set Vertex) :
    Antitone (fun depth ↦ depthEntranceCount origin R depth ω active) := by
  classical
  intro s t hst
  apply Finset.card_le_card
  intro a ha
  obtain ⟨i, hin, hprefix⟩ := (Finset.mem_filter.mp ha).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, i,
    square_mono origin (Nat.sub_le_sub_left hst R) hin, hprefix⟩

private theorem distance_between_outside_and_deep {origin x y : Vertex} {R depth : ℕ}
    (hd : depth ≤ R) (hx : x ∉ square origin R) (hy : y ∈ square origin (R - depth)) :
    (depth : ℝ) ≤ euclideanDistance x.toPoint y.toPoint := by
  have hcoord (a b : ℝ) : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  by_contra! h
  have h1 := (hcoord (x.toPoint.1 - y.toPoint.1) (x.toPoint.2 - y.toPoint.2)).trans_lt h
  have h2 : |x.toPoint.2 - y.toPoint.2| < (depth : ℝ) := by
    refine (hcoord (x.toPoint.2 - y.toPoint.2) (x.toPoint.1 - y.toPoint.1)).trans_lt ?_
    simpa only [euclideanDistance, add_comm] using h
  obtain ⟨hxl, hxu⟩ := abs_lt.mp h1
  obtain ⟨hyl, hyu⟩ := abs_lt.mp h2
  simp only [Vertex.toPoint] at hxl hxu hyl hyu
  have hd' : ((R - depth : ℕ) : ℝ) = (R : ℝ) - depth := Nat.cast_sub hd
  have hcore : ((origin.1 : ℝ) - (R - depth : ℕ) ≤ y.1) ∧
      ((y.1 : ℝ) ≤ origin.1 + (R - depth : ℕ)) ∧
      ((origin.2 : ℝ) - (R - depth : ℕ) ≤ y.2) ∧
      ((y.2 : ℝ) ≤ origin.2 + (R - depth : ℕ)) := by
    exact_mod_cast (mem_square _ _ _).mp hy
  rw [hd'] at hcore
  apply hx
  rw [mem_square]
  have hlarge : ((origin.1 : ℝ) - R ≤ x.1) ∧ ((x.1 : ℝ) ≤ origin.1 + R) ∧
      ((origin.2 : ℝ) - R ≤ x.2) ∧ ((x.2 : ℝ) ≤ origin.2 + R) :=
    ⟨by linarith [hcore.1], by linarith [hcore.2.1],
      by linarith [hcore.2.2.1], by linarith [hcore.2.2.2]⟩
  exact_mod_cast hlarge

theorem reachesCore_terminal_span {origin : Vertex} {R depth : ℕ}
    (hd : depth ≤ R) (a : CutStub (square origin R)) (ω : Config) (active : Set Vertex)
    (h : reachesCore a ω (square origin (R - depth)) active) :
    ∃ p ∈ TraceSegment.trimmedPoints (a.trace ω) 0 1,
      ∃ q ∈ TraceSegment.trimmedPoints (a.trace ω) 0 1,
        (depth : ℝ) ≤ euclideanDistance p q := by
  obtain ⟨i, hin, hstay⟩ := h
  have hi : i < a.exitIndex ω := lt_of_not_ge fun hle ↦
    a.head_exitIndex ω (hstay _ hle).1
  have hn : i < (a.trace ω).length := by simp; omega
  have h0 : 0 < (a.trace ω).length := by simp
  refine ⟨a.dart.tail.toPoint, ⟨⟨0, h0⟩, 0, ?_, ?_⟩,
    ((successor ω)^[i] a.dart).head.toPoint, ⟨⟨i, hn⟩, 1, ?_, ?_⟩, ?_⟩
  · simp [TraceSegment.lower, TraceSegment.upper]
  · rw [List.get_eq_getElem, CutStub.trace_getElem]
    simp [Dart.point]
  · simp [TraceSegment.lower, TraceSegment.upper]
  · rw [List.get_eq_getElem, CutStub.trace_getElem]
    simp [Dart.point]
  · exact distance_between_outside_and_deep hd a.tail_outside hin

/-- The entrance count is bounded pathwise by a sum of local packing
numbers. Opposite inward orientations account for the factor of two. -/
theorem depthEntranceCount_le_packingCover {origin : Vertex} {R depth p shift : ℕ}
    (hd : depth ≤ R) (hs : 4 * p ≤ depth) (hp : 0 < p)
    (ω : Config) (active : Set Vertex) (windows : Finset Vertex)
    (home : CutStub (square origin R) → Vertex)
    (hhome : ∀ a, home a ∈ windows) (hnear : ∀ a, a.dart.tail ∈ square (home a) shift) :
    depthEntranceCount origin R depth ω active ≤ 2 * ∑ j ∈ windows,
      packingNumber ω (square j (p + shift + 1)) (squarePoints j (p + shift)) p := by
  classical
  apply Geometry.longTerminalCount_le_packingCover ω _ windows home id p shift hp
    (fun a _ ↦ hhome a) (fun a _ ↦ hnear a)
  intro a ha
  obtain ⟨x, hx, y, hy, hspan⟩ := reachesCore_terminal_span hd a ω active (Finset.mem_filter.mp ha).2
  have hs' : (4 : ℝ) * p ≤ depth := by exact_mod_cast hs
  exact ⟨0, 1, by simp, by simp, x, hx, y, hy, hs'.trans hspan⟩

set_option maxHeartbeats 350000 in
/-- A square entrance of depth at least four dyadic units is controlled by
a sum of translated packing counts at that dyadic scale. -/
theorem depthEntranceCount_le_translatedScalePacking {origin : Vertex}
    {R depth : ℕ} (hd : depth ≤ R) (u : ℕ) (hu : 4 * 2 ^ u ≤ depth)
    (ω : Config) (active : Set Vertex) :
    depthEntranceCount origin R depth ω active ≤
      2 * ∑ j ∈ wireCoverCenters origin R (8 * (2 ^ u - 1)),
        scalePacking (translateConfig j ω) u := by
  classical
  let p : ℕ := 2 ^ u
  have hp : 0 < p := by dsimp [p]; positivity
  let cover := wireCoverCenters origin R (8 * (p - 1))
  have hrad : 8 * (p - 1) / 8 + 1 = p := by omega
  have hnear (a : CutStub (square origin R)) : ∃ j ∈ cover, a.dart.tail ∈ square j p := by
    simpa only [hrad] using
      (mem_wireCoverCenters_cover (r := 8 * (p - 1)) (CutStub.tail_mem_enlarged_square a))
  choose home hmem htail using hnear
  have hrad' : p + p ≤ 8 * p := by omega
  have hpack (j : Vertex) :
      packingNumber ω (square j (p + p + 1)) (squarePoints j (p + p)) p ≤
        scalePacking (translateConfig j ω) u := by
    let Q := packingNumber ω (square j (8 * p + 1)) (squarePoints j (8 * p)) p
    have he : Q = scalePacking (translateConfig j ω) u := by
      have hpcast : (p : ℝ) = (2 : ℝ) ^ u := by
        dsimp [p]
        norm_cast
      change Q = packingNumber (translateConfig j ω) (square 0 (8 * p + 1))
        (squarePoints 0 (8 * p)) ((2 : ℝ) ^ u)
      rw [← hpcast]
      have htranslate := CenteredMean.packingNumber_translate_square j 0 ω (8 * p) (p : ℝ)
      rw [zero_add] at htranslate
      exact htranslate
    rw [← he]
    change _ ≤ packingNumber ω (square j (8 * p + 1)) (squarePoints j (8 * p)) p
    refine Geometry.packingNumber_mono ω (square_mono j (Nat.succ_le_succ hrad')) ?_ le_rfl
    intro x hx
    simp only [squarePoints] at hx ⊢
    have hp' : (0 : ℝ) ≤ p := by positivity
    push_cast at hx ⊢
    rcases hx with ⟨hx₁, hx₂, hx₃, hx₄⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hcount : depthEntranceCount origin R depth ω active ≤ 2 * ∑ j ∈ cover,
      packingNumber ω (square j (p + p + 1)) (squarePoints j (p + p)) p :=
    depthEntranceCount_le_packingCover (origin := origin) (p := p) (shift := p) hd hu hp
      ω active cover home hmem htail
  exact hcount.trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j _ ↦ hpack j))

set_option maxHeartbeats 650000 in
/-- Packing at the matched scale supplies the entrance second moment
uniformly over the dependent activity set. The input law may include all
exposure data, provided its physical field has the iid marginal. -/
theorem depthEntranceCount_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (field : Ω → Config) (hfield : Measurable field)
    (active : Ω → Set Vertex) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (hμ : μ.map field = iidLaw q hq) (origin : Vertex) {R depth : ℕ}
    (hd : depth ≤ R) (u : ℕ) (hu : 4 * 2 ^ u ≤ depth) (a : ℝ)
    (hreg : LocalCounts.RegularAt q hq a u) :
    (∫ σ, (depthEntranceCount origin R depth (field σ) (active σ) : ℝ) ^ 2 ∂μ) ≤
      4 * ((wireCoverCenters origin R (8 * (2 ^ u - 1))).card : ℝ) ^ 2 *
        PackingExits.secondMomentConstant (CenteredMean.centeredMeanConstant (2 ^ (a * 6))) *
        (κ q hq u) ^ 2 := by
  classical
  let cover := wireCoverCenters origin R (8 * (2 ^ u - 1))
  let X (j : cover) (σ : Ω) := (scalePacking (translateConfig j.val (field σ)) u : ℝ)
  let Z : Config → ℝ := fun ω ↦ (scalePacking ω u : ℝ) ^ 2
  have hZ : Measurable Z := ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_packingNumber _ _ _)).pow_const 2
  have hX (j : cover) : Measurable (fun σ ↦ (X j σ) ^ 2) :=
    hZ.comp ((Measurable.of_eval fun v ↦ measurable_pi_apply (v + j.val)).comp hfield)
  let cap := (((windowDarts (square 0 (8 * 2 ^ u + 1))).image Dart.bond).powerset.powerset).sup
    Finset.card
  have hXint (j : cover) : Integrable (fun σ ↦ (X j σ) ^ 2) μ := by
    apply Integrable.of_bound (hX j).aestronglyMeasurable ((cap : ℝ) ^ 2)
    filter_upwards with σ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by
      dsimp only [X, cap, scalePacking]
      exact_mod_cast packingNumber_le_candidates (translateConfig j.val (field σ))
        (square 0 (8 * 2 ^ u + 1)) (squarePoints 0 (8 * 2 ^ u)) (2 ^ u : ℕ)) 2
  have hid (j : cover) : (∫ σ, (X j σ) ^ 2 ∂μ) = ∫ ω, Z ω ∂iidLaw q hq := by
    have ht : Measurable (translateConfig j.val) :=
      .of_eval fun v ↦ measurable_pi_apply (v + j.val)
    let g := translateConfig j.val ∘ field
    have hg : μ.map g = iidLaw q hq := by
      rw [show g = translateConfig j.val ∘ field by rfl, ← Measure.map_map ht hfield,
        hμ, iidLaw_translate]
    have hm := hZ.aestronglyMeasurable (μ := μ.map g)
    exact ((integral_map (ht.comp hfield).aemeasurable hm).symm.trans
      (by rw [hg]))
  let B := PackingExits.secondMomentConstant (CenteredMean.centeredMeanConstant (2 ^ (a * 6))) *
    (κ q hq u) ^ 2
  have hbound (j : cover) : (∫ σ, (X j σ) ^ 2 ∂μ) ≤ B := by
    rw [hid j]
    exact CenteredMean.scalePacking_second_moment_of_regularAt q hq a u hreg
  have hdom (σ : Ω) : (depthEntranceCount origin R depth (field σ) (active σ) : ℝ) ≤
      2 * ∑ j, X j σ := by
    have h := depthEntranceCount_le_translatedScalePacking (origin := origin) hd u hu
      (field σ) (active σ)
    have hsum : (∑ j, X j σ) = ∑ j ∈ cover, (scalePacking (translateConfig j (field σ)) u : ℝ) :=
      Finset.sum_coe_sort cover (fun j ↦ (scalePacking (translateConfig j (field σ)) u : ℝ))
    rw [hsum]
    exact_mod_cast h
  refine (LocalCounts.second_moment_le_of_cover μ _ X 2
    (fun σ ↦ Nat.cast_nonneg _) hXint hdom).trans ?_
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
  calc
    _ ≤ 4 * (Fintype.card cover : ℝ) * ∑ _j : cover, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hbound j) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      change 4 * (cover.card : ℝ) * ((cover.card : ℝ) * B) = _
      unfold B
      ring

/-- A recurrence valid only within the square can still be iterated to
the target half-depth. The final incomplete block uses monotonicity of
the entrance means. -/
theorem entrance_iteration_to_half (A : ℕ → ℝ) (ratio error : ℝ) (N w : ℕ)
    (hN : 10 ≤ N / 2) (hmono : Antitone A) (hnonneg : ∀ l, 0 ≤ A l)
    (hratio : 0 ≤ ratio) (hcontract : ratio ≤ 1 / 2) (herror : 0 ≤ error)
    (hstep : ∀ l, 10 ≤ l → l + w ≤ N / 2 → A (l + w) ≤ ratio * A l + error) :
    A (N / 2) ≤ ratio ^ ((N / 2 - 10) / w) * A 10 + 2 * error := by
  let J := (N / 2 - 10) / w
  let trunc (j : ℕ) := if j ≤ J then A (10 + j * w) else 0
  have hj : J * w ≤ N / 2 - 10 := Nat.div_mul_le_self _ _
  have htrunc (j : ℕ) : trunc (j + 1) ≤ ratio * trunc j + error := by
    by_cases h : j + 1 ≤ J
    · have hprev : j ≤ J := by omega
      have hm := (Nat.mul_le_mul_right w h).trans hj
      simpa only [trunc, ite_eq_left h, ite_eq_left hprev, Nat.add_mul, one_mul, ← Nat.add_assoc] using
        hstep (10 + j * w) (by omega) (by rw [Nat.add_mul, one_mul] at hm; omega)
    · simp only [trunc, ite_eq_right h]
      refine add_nonneg (mul_nonneg hratio ?_) herror
      by_cases hprev : j ≤ J
      · simpa [trunc, hprev] using hnonneg (10 + j * w)
      · simp [hprev]
  have ht := entrance_iteration trunc ratio error hratio hcontract herror htrunc J
  have hl : A (N / 2) ≤ trunc J := by
    change _ ≤ if J ≤ J then A (10 + J * w) else _
    rw [ite_eq_left le_rfl]
    exact hmono (by omega)
  exact hl.trans (by simpa [trunc, J] using ht)

end Lorentz.Exposure

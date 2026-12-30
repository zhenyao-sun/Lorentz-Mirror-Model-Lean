module

public import Lorentz.ExposureGoodCell
public import Lorentz.ExposureWireCover
public import Lorentz.CenteredMean

@[expose] public section

namespace Lorentz.Exposure

open MeasureTheory LocalCounts

private theorem longCount_mono_span (inside : Finset Vertex) (region : Set Point)
    (ω : Config) {s t : ℝ} (h : s ≤ t) :
    longCount inside region t ω ≤ longCount inside region s ω := by
  classical
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hm, ⟨x, hx, y, hy, hspan⟩, hsmall⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hm, ⟨x, hx, y, hy, h.trans hspan⟩, hsmall⟩

set_option maxHeartbeats 700000 in
/-- Clipped long counts whose entering stubs lie in a bounded square
are charged to translated packing boxes of a fixed finer scale. -/
theorem boundedWindow_longCount_mean_le (q : ℝ) (hq : 0 < q ∧ q < 1)
    (center : Vertex) (u : ℕ) (I : Finset Vertex) (region : Set Point) (span : ℝ)
    (hspan : 4 * (2 : ℝ)^u ≤ span)
    (htail : ∀ a : CutStub I, a.dart.tail ∈ square center (512 * 2^u + 1)) :
    (∫ ω, (longCount I region span ω : ℝ) ∂iidLaw q hq) ≤
        (1029 : ℝ) ^ 2 * κ q hq u := by
  classical
  let p : ℕ := 2 ^ u
  let r : ℕ := 512 * p
  let cover := wireCoverCenters center r (8 * (p - 1))
  have hp : 0 < p := by dsimp [p]; positivity
  have hspan' : 4 * (p : ℝ) ≤ span := by simpa [p] using hspan
  have hrad : 8 * (p - 1) / 8 + 1 = p := by omega
  have hdiv : (r + 1) / p ≤ 513 := by
    dsimp [r]
    rw [Nat.div_le_iff_le_mul_add_pred hp]
    omega
  have hcard : cover.card ≤ 1029 ^ 2 := by
    have hm := card_wireCoverCenters_le center r (8 * (p - 1))
    rw [hrad] at hm
    exact hm.trans (Nat.pow_le_pow_left (by omega) _)
  have hnear (a : CutStub I) : ∃ j ∈ cover, a.dart.tail ∈ square j p := by
    simpa only [hrad] using
      (mem_wireCoverCenters_cover (r := 8 * (p - 1)) (htail a))
  choose home hh hn using hnear
  let P (j : Vertex) (ω : Config) : ℝ :=
    packingNumber ω (square j (2 * p + 1)) (squarePoints j (2 * p)) p
  have hbound (ω : Config) : (longCount I region span ω : ℝ) ≤ ∑ j ∈ cover, P j ω := by
    have h := (longCount_mono_span I region ω hspan').trans
      (Geometry.longCount_le_packingCover I region ω cover home id p p hp hh hn)
    have he : p + p = 2 * p := by omega
    rw [he] at h
    have hcast : (longCount I region span ω : ℝ) ≤
        ((∑ j ∈ cover, packingNumber ω (square j (2 * p + 1))
          (squarePoints j (2 * p)) (p : ℝ) : ℕ) : ℝ) := Nat.cast_le.mpr h
    simpa only [P, Nat.cast_sum] using hcast
  have hint (j : Vertex) : Integrable (P j) (iidLaw q hq) :=
    CenteredMean.integrable_squarePacking _ _ _ _
  have hmean (j : Vertex) : (∫ ω, P j ω ∂iidLaw q hq) ≤ κ q hq u := by
    simpa only [P, p, Nat.cast_pow, Nat.cast_ofNat] using
      CenteredMean.mean_smallPacking_le_kappa q hq u j
  have hfinal : (∫ ω, (longCount I region span ω : ℝ) ∂iidLaw q hq) ≤
      (1029 : ℝ)^2 * κ q hq u := calc
    _ ≤ ∫ ω, ∑ j ∈ cover, P j ω ∂iidLaw q hq :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        (integrable_finsetSum _ fun j _ ↦ hint j) (ae_of_all _ hbound)
    _ = ∑ j ∈ cover, ∫ ω, P j ω ∂iidLaw q hq :=
      integral_finsetSum _ (fun j _ ↦ hint j)
    _ ≤ ∑ _j ∈ cover, κ q hq u := Finset.sum_le_sum fun j _ ↦ hmean j
    _ = (cover.card : ℝ) * κ q hq u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (zero_le_one.trans (one_le_κ q hq u))
  exact hfinal

/-- Long paths in the actual entrance cell are charged at a scale six
dyadic levels below the cell width. -/
theorem goodCell_longCount_mean_le (q : ℝ) (hq : 0 < q ∧ q < 1)
    (center : Vertex) (u : ℕ) :
    (∫ ω, (longCount (entranceTestSquare center (2 ^ (u + 6)))
      (PackingExits.cutSquare center (8 * 2 ^ (u + 6)))
      ((8 * ((2 ^ (u + 6) : ℕ) : ℝ) + 1 / 2) / 100) ω : ℝ) ∂iidLaw q hq) ≤
        (1029 : ℝ) ^ 2 * κ q hq u := by
  apply boundedWindow_longCount_mean_le q hq center u
  · have hp : 0 ≤ (2 : ℝ)^u := by positivity
    push_cast
    rw [pow_add]
    norm_num
    linarith only [hp]
  · intro a
    have he : 8 * 2^(u + 6) = 512 * (2 : ℕ)^u := by rw [pow_add]; norm_num; ring
    simpa only [he] using CutStub.tail_mem_enlarged_square a

/-- The long-path cap in the actual good cell has the checked exponential
tail, at a constant multiple of the lower-scale packing mean. -/
theorem goodCell_longCount_upper_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (center : Vertex) (u : ℕ) :
    let K := (1029 : ℝ)^2 * κ q hq u
    (iidLaw q hq).real {ω | 2 * K ≤
      (longCount (entranceTestSquare center (2 ^ (u + 6)))
        (PackingExits.cutSquare center (8 * 2 ^ (u + 6)))
        ((8 * ((2 ^ (u + 6) : ℕ) : ℝ) + 1 / 2) / 100) ω : ℝ)} ≤
      Real.exp (-K / 192) :=
  longCount_upper_tail_twice_scale _ _ _ q hq _
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_κ q hq u)))
    (goodCell_longCount_mean_le q hq center u)

/-- The route test uses only its queried trace. Its last dart supplies the
other inward stub, which also determines the canonical orientation. -/
private def entranceRouteTraceTest (center : Vertex) (r : ℕ) (g : Fin 9)
    (a : CutStub (square center r)) (trace : List Dart) : Prop :=
  ∃ b : CutStub (square center r), trace.getLast? = some b.dart.reverse ∧
    Fintype.equivFin (CutStub (square center r)) a <
      Fintype.equivFin (CutStub (square center r)) b ∧
    let u := entranceNormalize center r (a.dart.point (1 / 2))
    let v := entranceNormalize center r (b.dart.point (1 / 2))
    ((entranceTopWindow g true u ∧ entranceTopWindow g false v) ∨
      (entranceTopWindow g false u ∧ entranceTopWindow g true v)) ∧
      ∀ p ∈ tracePoints (PackingExits.cutSquare center r) trace,
        entranceRouteTube g (entranceNormalize center r p)

private theorem entranceRouteTraceTest_iff (center : Vertex) (r : ℕ) (g : Fin 9)
    (a : CutStub (square center r)) (ω : Config) :
    entranceRouteTraceTest center r g a (a.trace ω) ↔ a ∈ entranceRoutePaths center r g ω := by
  classical
  have hlast : (a.trace ω).getLast? = some (otherEnd a ω).dart.reverse := by
    simp only [otherEnd, Dart.reverse_reverse]
    rw [List.getLast?_eq_getElem?, CutStub.trace_length, Nat.add_sub_cancel,
      List.getElem?_eq_getElem (by simp), a.trace_getElem]
  unfold entranceRouteTraceTest entranceRoutePaths
  rw [Finset.mem_filter]
  simp only [ArmCollisionSums.terminals, Finset.mem_filter, Finset.mem_univ, true_and,
    crossesEntranceRoute, hlast]
  constructor
  · rintro ⟨b, hb, hrank, hroute⟩
    have he : b = otherEnd a ω :=
      stub_eq_of_dart_eq (by simpa using congrArg Dart.reverse (Option.some.inj hb).symm)
    simpa only [he] using And.intro hrank hroute
  · rintro ⟨hrank, hroute⟩
    exact ⟨otherEnd a ω, rfl, hrank, hroute⟩

private theorem entranceRoutePaths_card_eq_windowCount (center : Vertex) (r : ℕ)
    (g : Fin 9) (ω : Config) :
    (entranceRoutePaths center r g ω).card =
      windowCount (fun _ : CutStub (square center r) ↦ ()) (fun _ ↦ square center r)
        id (entranceRouteTraceTest center r g) ω := by
  classical
  unfold windowCount Adaptive.terminalCount
  congr 1
  ext a
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] using
    (entranceRouteTraceTest_iff center r g a ω).symm

/-- A lower bound on the mean of the actual seven-leg route count yields
an exponential lower tail for the actual unoriented count in the good-cell
test, with its original tube and boundary windows. -/
theorem entranceRoutePaths_lower_tail_half_scale (q : ℝ) (hq : 0 < q ∧ q < 1)
    (center : Vertex) (r : ℕ) (g : Fin 9) (K : ℝ)
    (hmean : K ≤ ∫ ω, ((entranceRoutePaths center r g ω).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | ((entranceRoutePaths center r g ω).card : ℝ) ≤ K / 2} ≤
      Real.exp (-K / 1536) := by
  simp only [entranceRoutePaths_card_eq_windowCount] at hmean ⊢
  exact windowCount_lower_tail_half_scale (sites := square center r)
    (fun _ : CutStub (square center r) ↦ ()) (fun _ ↦ square center r)
    id (entranceRouteTraceTest center r g) (fun _ ↦ Finset.Subset.rfl)
    (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim)
    (fun _ _ h ↦ stub_eq_of_dart_eq h) q hq K hmean

/-- The simultaneous nine-gap lower-tail bound in one actual test cell. -/
theorem goodCell_routePaths_lower_tail (q : ℝ) (hq : 0 < q ∧ q < 1)
    (center : Vertex) (step routes : ℕ) (K : ℝ)
    (hroutes : (routes : ℝ) ≤ K / 2)
    (hmean : ∀ g : Fin 9,
      K ≤ ∫ ω, ((entranceRoutePaths center (8 * step) g ω).card : ℝ) ∂iidLaw q hq) :
    (iidLaw q hq).real {ω | ∃ g : Fin 9, (entranceRoutePaths center (8 * step) g ω).card < routes} ≤
      9 * Real.exp (-K / 1536) := by
  let E (g : Fin 9) := {ω | (entranceRoutePaths center (8 * step) g ω).card < routes}
  rw [Set.ofPred_exists]
  calc
    _ ≤ ∑ g, (iidLaw q hq).real (E g) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _g : Fin 9, Real.exp (-K / 1536) := by
      apply Finset.sum_le_sum
      intro g _
      have hsub : E g ⊆ {ω | ((entranceRoutePaths center (8 * step) g ω).card : ℝ) ≤ K / 2} :=
        fun _ h ↦ (Nat.cast_le.mpr (le_of_lt h)).trans hroutes
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        (entranceRoutePaths_lower_tail_half_scale q hq center (8 * step) g K (hmean g))
    _ = _ := by simp

end Lorentz.Exposure

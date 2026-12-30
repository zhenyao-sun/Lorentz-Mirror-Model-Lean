module

public import Lorentz.BackwardMoments
public import Lorentz.CenteredMean
public import Lorentz.LocalCounts.WindowCounts
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RankedSeedBridge

open Classical MeasureTheory Lorentz.BackwardMoments Lorentz.CenteredMean
  Lorentz.Geometry Lorentz.LocalCounts Lorentz.Surgery Lorentz.PackingExits

noncomputable def crossingStubs (r : ℕ) (ω : Config) : Finset (CutStub (square 0 r)) :=
  Finset.univ.filter (fun a => crosses r a.dart (a.trace ω))

@[simp] theorem mem_crossingStubs (r : ℕ) (ω : Config) (a : CutStub (square 0 r)) :
    a ∈ crossingStubs r ω ↔ crosses r a.dart (a.trace ω) := by
  simp only [crossingStubs, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def stripStubs (u : ℕ) (ω : Config) : Finset (CutStub (middleCut u)) :=
  Finset.univ.filter (stripCrosses u ω)

@[simp] theorem mem_stripStubs (u : ℕ) (ω : Config) (a : CutStub (middleCut u)) :
    a ∈ stripStubs u ω ↔ stripCrosses u ω a := by
  simp only [stripStubs, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def smallCount (u : ℕ) (ω : Config) : ℝ :=
  ((crossingStubs (2 ^ u / 8) ω).card : ℝ)

noncomputable def stripCount (u : ℕ) (ω : Config) : ℝ :=
  ((stripStubs u ω).card : ℝ)

theorem crosses_not_reverse {r : ℕ} {ω : Config} {a b : CutStub (square 0 r)}
    (ha : crosses r a.dart (a.trace ω)) (hb : crosses r b.dart (b.trace ω)) :
    a ≠ reverseStub b ω := by
  intro he
  have ht : a.dart.tail = ((successor ω)^[b.exitIndex ω] b.dart).head :=
    congrArg (fun t => t.dart.tail) he
  obtain ⟨d, hd, hx⟩ := hb.2
  rw [last_trace_eq b ω, Option.mem_def, Option.some.injEq] at hd
  have hcoord := congrArg Prod.fst ht
  rw [ha.1, hd, hx] at hcoord
  omega

private theorem trimmedPoints_full_head_mem {l : List Dart} {d : Dart} (hd : d ∈ l) :
    d.head.toPoint ∈ TraceSegment.trimmedPoints l 0 1 := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hd
  refine ⟨⟨n, hn⟩, 1, ⟨?_, ?_⟩, ?_⟩
  · simp [TraceSegment.lower]
  · simp [TraceSegment.upper]
  · simp [Dart.point, List.get_eq_getElem]

theorem crossing_trace_admissible {r w : ℕ} (hfit : r + 1 ≤ 8 * 2 ^ w)
    (hspan : 2 ^ w ≤ 2 * r + 2) (ω : Config) {a : CutStub (square 0 r)}
    (ha : crosses r a.dart (a.trace ω)) :
    TraceSegment.admissible ω (squarePoints 0 (8 * 2 ^ w)) (2 ^ w) (a.trace ω) := by
  obtain ⟨d, hd, hx⟩ := ha.2
  have hdm := List.mem_of_getLast? hd
  have hdis : (2 : ℝ) ^ w ≤ euclideanDistance d.head.toPoint a.dart.tail.toPoint := by
    have hs : (2 : ℤ) ^ w ≤ supRadius a.dart.tail d.head := by
      have hh : (2 : ℤ) ^ w ≤ 2 * (r : ℤ) + 2 := by exact_mod_cast hspan
      apply hh.trans
      refine le_trans ?_ (le_max_left _ _)
      rw [ha.1, hx, abs_of_nonneg (by omega)]
      omega
    exact (by exact_mod_cast hs : (2 : ℝ)^w ≤ (supRadius a.dart.tail d.head : ℝ)).trans
      (cast_supRadius_le_euclideanDistance _ _)
  refine ⟨by intro he; have h := congrArg List.length he; simp at h,
    a.trace_bond_nodup ω, a.trace_follows ω, 0, 1, by simp, by simp, ?_, ?_,
    d.head.toPoint, trimmedPoints_full_head_mem hdm, a.dart.tail.toPoint,
    trimmedPoints_full_mem (List.mem_of_head? (terminal_head?_eq a ω)), hdis⟩
  · intro n
    simp [TraceSegment.lower, TraceSegment.upper]
  · rintro _ ⟨n, t, ht, rfl⟩
    have hh := trace_endpoints_in_enlargement 0 r a ω (List.get_mem _ n)
    exact dart_point_mem_squarePoints _ _ _ (square_mono 0 hfit hh.1)
      (square_mono 0 hfit hh.2) (by simpa [TraceSegment.lower, TraceSegment.upper] using ht)

theorem crossingStubs_card_le_packing {r w : ℕ} (hfit : r + 1 ≤ 8 * 2 ^ w)
    (hspan : 2 ^ w ≤ 2 * r + 2) (ω : Config) :
    (crossingStubs r ω).card ≤ scalePacking ω w := by
  have hadm (a : CutStub (square 0 r)) (ha : a ∈ crossingStubs r ω) :=
    crossing_trace_admissible hfit hspan ω (Finset.mem_filter.mp ha).2
  exact terminal_count_le_packing ω (crossingStubs r ω) (fun a => a.trace ω)
    _ _ _ (fun _ ha _ hb _ => crosses_not_reverse (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    (fun _ _ _ hd => hd)
    (fun a ha _ hd => TraceSegment.mem_windowDarts_of_admissible (hadm a ha) hd)
    hadm

theorem small_radius_eq (u : ℕ) (hu : 3 ≤ u) : 2 ^ u / 8 = 2 ^ (u - 3) := by
  have h : (2 : ℕ)^u = 2 ^ (u - 3) * 8 := calc
    _ = 2 ^ (u - 3 + 3) := congrArg (fun n : ℕ => 2 ^ n) (by omega)
    _ = _ := by rw [pow_add]; rfl
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 8)]

theorem smallCount_le_packing (u : ℕ) (ω : Config) :
    smallCount u ω ≤ scalePacking ω (u - 3) := by
  have hp : (0 : ℕ) < 2 ^ (u - 3) := by positivity
  unfold smallCount
  apply Nat.cast_le.mpr
  apply crossingStubs_card_le_packing
  · by_cases hu : 3 ≤ u
    · rw [small_radius_eq u hu]; omega
    · interval_cases u <;> decide
  · by_cases hu : 3 ≤ u
    · rw [small_radius_eq u hu]; omega
    · interval_cases u <;> decide

theorem stripCount_le_packing (u : ℕ) (ω : Config) : stripCount u ω ≤ scalePacking ω u := by
  classical
  have hp : (0 : ℕ) < 2^u := by positivity
  unfold stripCount
  apply Nat.cast_le.mpr
  refine (Finset.card_le_card (t := crossingStubs (2 ^ u) ω) ?_).trans
    (crossingStubs_card_le_packing (by omega) (by omega) ω)
  intro a ha
  have hh := (mem_stripStubs u ω a).mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1⟩

private theorem integrable_count_comp (r : ℕ) (test : CutStub (square 0 r) → List Dart → Prop)
    (g : ℕ → ℝ) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω => g ((Finset.univ.filter fun a => test a (a.trace ω)).card)) μ :=
  integrable_windowCount_comp (sites := square 0 r) (fun _ : CutStub (square 0 r) => ())
    (fun _ => square 0 r) id test (fun _ => Finset.Subset.rfl) μ g

theorem integrable_smallCount (u : ℕ) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (smallCount u) μ :=
  integrable_count_comp (2 ^ u / 8) (fun a l => crosses (2 ^ u / 8) a.dart l) Nat.cast μ

theorem integrable_stripCount_pow (u k : ℕ) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (fun ω => stripCount u ω ^ k) μ :=
  integrable_count_comp (2 ^ u)
    (fun a l => crosses (2 ^ u) a.dart l ∧
      ∀ d ∈ l, |d.tail.2| ≤ ((2^u/32 : ℕ) : ℤ) ∧ |d.head.2| ≤ ((2^u/32 : ℕ) : ℤ))
    (fun n => (n : ℝ)^k) μ

theorem integrable_stripCount (u : ℕ) (μ : Measure Config) [IsFiniteMeasure μ] :
    Integrable (stripCount u) μ := by simpa only [pow_one] using integrable_stripCount_pow u 1 μ

theorem mean_smallCount_le (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (hreg : RegularOne (κ q hq) u) :
    (∫ ω, smallCount u ω ∂iidLaw q hq) ≤ 8 * κ q hq u := by
  let μ := iidLaw q hq
  have hh := regularAt_one_of_regularOne q hq u hreg (u - 3) (Nat.sub_le _ _)
  rw [one_mul, Real.rpow_natCast] at hh
  calc
    _ ≤ ∫ ω, (scalePacking ω (u - 3) : ℝ) ∂μ :=
      integral_mono (integrable_smallCount u μ) (integrable_scalePacking μ _) (smallCount_le_packing u)
    _ ≤ κ q hq (u - 3) := by unfold κ; linarith
    _ ≤ (2 : ℝ)^(u - (u - 3)) * κ q hq u := hh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (one_le_κ q hq u))
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : u - (u - 3) ≤ 3)).trans
        (by norm_num)

noncomputable def stripMomentConstant := secondMomentConstant (centeredMeanConstant 64)

theorem stripMomentConstant_nonneg : 0 ≤ stripMomentConstant := by
  unfold stripMomentConstant secondMomentConstant
  positivity

theorem mean_stripCount_sq_le (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ)
    (hreg : RegularOne (κ q hq) u) :
    (∫ ω, stripCount u ω ^ 2 ∂iidLaw q hq) ≤ stripMomentConstant * (κ q hq u)^2 := by
  let μ := iidLaw q hq
  have hPacking : Integrable (fun ω => (scalePacking ω u : ℝ)^2) μ := by
    let W := square 0 (8 * 2^u + 1)
    let f (ω : Config) := (scalePacking ω u : ℝ)^2
    let B : ℕ := ((windowDarts W).image Dart.bond).powerset.powerset.sup Finset.card
    have hb : ∀ ω : Config, ‖f ω‖ ≤ (B : ℝ)^2 := by
      intro ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr _) _
      exact packingNumber_le_candidates _ _ _ _
    exact Integrable.of_bound (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_scalePacking u)).pow_const 2).aestronglyMeasurable _ (Filter.Eventually.of_forall hb)
  calc
    _ ≤ ∫ ω, (scalePacking ω u : ℝ)^2 ∂μ := integral_mono (integrable_stripCount_pow u 2 μ)
      hPacking (fun ω => pow_le_pow_left₀ (Nat.cast_nonneg _) (stripCount_le_packing u ω) 2)
    _ ≤ _ := scalePacking_second_moment_of_regularOne q hq u hreg

end Lorentz.RankedSeedBridge

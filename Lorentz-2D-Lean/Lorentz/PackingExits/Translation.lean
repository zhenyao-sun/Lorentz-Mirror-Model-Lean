module

public import Lorentz.PackingExits.Cover
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.PackingExits

open Function LocalCounts MeasureTheory

private theorem dart_head_translate (c : Vertex) (e : Dart) :
    (e.translate c).head = e.head + c := by
  simp [Dart.translate, Dart.head, add_right_comm]

private theorem mem_square_translate (c v : Vertex) (r : ℕ) :
    v + c ∈ square c r ↔ v ∈ square 0 r := by
  simp only [mem_square, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  omega

private def translateStub (c : Vertex) (r : ℕ) : CutStub (square 0 r) ≃ CutStub (square c r) where
  toFun a :=
    ⟨a.dart.translate c, by
      rw [dart_head_translate, mem_square_translate]
      exact a.head_inside,
    by
      change a.dart.tail + c ∉ square c r
      rw [mem_square_translate]
      exact a.tail_outside⟩
  invFun a := ⟨a.dart.translate (-c), by
      rw [dart_head_translate, ← mem_square_translate c]
      simpa using a.head_inside,
    by
      change a.dart.tail + -c ∉ square (0 : Vertex) r
      rw [← mem_square_translate c]
      simpa using a.tail_outside⟩
  left_inv a := stub_eq_of_dart_eq (by simp [Dart.translate])
  right_inv a := stub_eq_of_dart_eq (by simp [Dart.translate])

private theorem translateStub_exitIndex (c : Vertex) (r : ℕ) (a : CutStub (square 0 r))
    (ω : Config) :
    ((translateStub c r) a).exitIndex ω = a.exitIndex (translateConfig c ω) := by
  have he (n : ℕ) :
      ((successor ω)^[n] ((translateStub c r) a).dart).head ∈ square c r ↔
      ((successor (translateConfig c ω))^[n] a.dart).head ∈ square 0 r := by
    change ((successor ω)^[n] (a.dart.translate c)).head ∈ square c r ↔ _
    rw [← (translate_successor c ω).iterate_right n a.dart, dart_head_translate,
      mem_square_translate]
  apply le_antisymm
  · exact Nat.find_min' _ (fun hin => a.head_exitIndex _ ((he _).mp hin))
  · exact Nat.find_min' _ (fun hin => ((translateStub c r) a).head_exitIndex _ ((he _).mpr hin))

private theorem translateStub_trace (c : Vertex) (r : ℕ) (a : CutStub (square 0 r))
    (ω : Config) :
    ((translateStub c r) a).trace ω = (a.trace (translateConfig c ω)).map (Dart.translate c) := by
  apply List.ext_getElem
  · simp [translateStub_exitIndex]
  · intro i hi hj
    rw [CutStub.trace_getElem, List.getElem_map, CutStub.trace_getElem]
    exact ((translate_successor c ω).iterate_right i a.dart).symm

private theorem translate_point (c : Vertex) (e : Dart) (t : ℝ) :
    (e.translate c).point t = e.point t + Vertex.toPoint c := by
  unfold Dart.point
  rw [dart_head_translate]
  simp only [Dart.translate]
  apply Prod.ext <;> simp [Vertex.toPoint] <;> ring

private theorem translate_cutSquare (c : Vertex) (r : ℕ) (p : Point) :
    p + Vertex.toPoint c ∈ cutSquare c r ↔ p ∈ cutSquare 0 r := by
  simp only [cutSquare, Set.mem_prod, Set.mem_Icc, Vertex.toPoint,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  constructor <;> rintro ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem translate_tracePoints (c : Vertex) (r : ℕ) (l : List Dart) :
    tracePoints (cutSquare c r) (l.map (Dart.translate c)) =
      (fun p => p + Vertex.toPoint c) '' tracePoints (cutSquare 0 r) l := by
  ext p
  constructor
  · rintro ⟨hp, d, hd, t, ht, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    rw [translate_point] at hp ⊢
    exact ⟨e.point t, ⟨(translate_cutSquare c r _).mp hp, e, he, t, ht, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨hp, e, he, t, ht, rfl⟩, rfl⟩
    exact ⟨(translate_cutSquare c r _).mpr hp,
      e.translate c, List.mem_map.mpr ⟨e, he, rfl⟩, t, ht, translate_point c e t⟩

private theorem distance_translate (c : Vertex) (p q : Point) :
    euclideanDistance (p + Vertex.toPoint c) (q + Vertex.toPoint c) =
      euclideanDistance p q := by
  simp [euclideanDistance]

private theorem spanTest_translate (c : Vertex) (r : ℕ) (l : List Dart) (span : ℝ) :
    spanTest (cutSquare c r) span (l.map (Dart.translate c)) ↔
      spanTest (cutSquare 0 r) span l := by
  unfold spanTest
  rw [translate_tracePoints]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hspan⟩
    exact ⟨p, hp, q, hq, by simpa only [distance_translate] using hspan⟩
  · rintro ⟨p, hp, q, hq, hspan⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, by simpa only [distance_translate]⟩

/-- Translation reindexes the physical long paths of a clipped square. -/
theorem longCount_cutSquare_translate (c : Vertex) (r : ℕ) (span : ℝ) (ω : Config) :
    longCount (square c r) (cutSquare c r) span ω =
      longCount (square 0 r) (cutSquare 0 r) span (translateConfig c ω) := by
  have he : orientedWindowCount (square 0 r) (spanTest (cutSquare 0 r) span) (translateConfig c ω) =
      orientedWindowCount (square c r) (spanTest (cutSquare c r) span) ω := by
    unfold orientedWindowCount windowCount Adaptive.terminalCount
    apply Finset.card_bij (fun a _ => translateStub c r a)
    · intro a ha
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq,
        translateStub_trace, spanTest_translate] using ha
    · intro a _ b _ h
      exact (translateStub c r).injective h
    · intro b hb
      refine ⟨(translateStub c r).symm b, ?_, (translateStub c r).apply_symm_apply b⟩
      have hh : spanTest (cutSquare c r) span (((translateStub c r) ((translateStub c r).symm b)).trace ω) := by
        simpa only [Equiv.apply_symm_apply, Finset.mem_filter, Finset.mem_univ, true_and, id_eq] using hb
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq,
        translateStub_trace, spanTest_translate] using hh
  rw [orientedLongCount_eq, orientedLongCount_eq] at he
  omega

/-- Under the exact iid law a translated clipped-square long count has the same mean. -/
theorem mean_longCount_cutSquare_translate (c : Vertex) (r : ℕ) (span q : ℝ)
    (hq : 0 < q ∧ q < 1) :
    (∫ ω, (longCount (square c r) (cutSquare c r) span ω : ℝ) ∂iidLaw q hq) =
      ∫ ω, (longCount (square 0 r) (cutSquare 0 r) span ω : ℝ) ∂iidLaw q hq := by
  simp only [longCount_cutSquare_translate c r span]
  let f (ω : Config) : ℝ := longCount (square 0 r) (cutSquare 0 r) span ω
  have hm : Measurable (translateConfig c) := .of_eval fun v => measurable_pi_apply (v + c)
  have hf : AEStronglyMeasurable f ((iidLaw q hq).map (translateConfig c)) := by
    rw [iidLaw_translate]
    exact (integrable_longCount_comp _ _ _ _ (fun n => (n : ℝ))).aestronglyMeasurable
  change (∫ ω, f (translateConfig c ω) ∂iidLaw q hq) = ∫ ω, f ω ∂iidLaw q hq
  rw [← integral_map hm.aemeasurable hf, iidLaw_translate]

/-- The packing moment estimate needs a long-count mean comparison only in the centered
smaller square. Stationarity supplies it for all windows of the concrete exit cover. -/
theorem scalePacking_second_moment_of_centered_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hmean : (∫ ω, (longCount (square 0 (2 * 2 ^ u))
        (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      C * κ q hq (u + 4)) :
    (∫ ω, (scalePacking ω (u + 4) : ℝ) ^ 2 ∂iidLaw q hq) ≤
      (4 * (Fintype.card GridIndex : ℝ) ^ 2 * (2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * (1 + C) ^ 2)) *
        (κ q hq (u + 4)) ^ 2 := by
  apply scalePacking_second_moment_of_grid_mean q hq u C hC
  intro j
  rw [mean_longCount_cutSquare_translate]
  exact hmean

/-- A deterministic finite bound for the four scales below the grid argument. -/
def smallPackingCap : ℕ :=
  (Finset.range 4).sup fun v =>
    (((windowDarts (square 0 (8 * 2 ^ v + 1))).image Dart.bond).powerset.powerset).sup Finset.card

theorem scalePacking_le_smallPackingCap (ω : Config) {v : ℕ} (hv : v < 4) :
    scalePacking ω v ≤ smallPackingCap := by
  exact (packingNumber_le_candidates ω _ _ _).trans
    (Finset.le_sup (s := Finset.range 4) (f := fun v =>
      (((windowDarts (square 0 (8 * 2 ^ v + 1))).image Dart.bond).powerset.powerset).sup Finset.card)
      (Finset.mem_range.mpr hv))

/-- The exceptional four small scales have a uniform deterministic second-moment bound. -/
theorem scalePacking_second_moment_small (q : ℝ) (hq : 0 < q ∧ q < 1) {v : ℕ} (hv : v < 4) :
    (∫ ω, (scalePacking ω v : ℝ) ^ 2 ∂iidLaw q hq) ≤
      (smallPackingCap : ℝ) ^ 2 * (κ q hq v) ^ 2 := by
  have hpoint (ω : Config) : (scalePacking ω v : ℝ) ^ 2 ≤ (smallPackingCap : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast scalePacking_le_smallPackingCap ω hv) 2
  have h := integral_mono_of_nonneg
    (μ := iidLaw q hq) (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_const ((smallPackingCap : ℝ) ^ 2)) (ae_of_all _ hpoint)
  have hκ : (1 : ℝ) ≤ (κ q hq v) ^ 2 := by
    simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) (one_le_κ q hq v) 2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  exact h.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hκ (sq_nonneg (smallPackingCap : ℝ)))

/-- A common second-moment coefficient for the finite exceptions and the dyadic exit cover. -/
noncomputable def secondMomentConstant (C : ℝ) : ℝ :=
  (smallPackingCap : ℝ) ^ 2 +
    4 * (Fintype.card GridIndex : ℝ) ^ 2 * (2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * (1 + C) ^ 2)

/-- The second moment at every dyadic scale, with a centered long-count mean input only
at the large scales. This input is the separate terminal-to-packing comparison. -/
theorem scalePacking_second_moment (q : ℝ) (hq : 0 < q ∧ q < 1)
    (v : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hmean : ∀ u, v = u + 4 →
      (∫ ω, (longCount (square 0 (2 * 2 ^ u))
        (cutSquare 0 (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤ C * κ q hq v) :
    (∫ ω, (scalePacking ω v : ℝ) ^ 2 ∂iidLaw q hq) ≤
      secondMomentConstant C * (κ q hq v) ^ 2 := by
  rcases lt_or_ge v 4 with hv | hv
  · refine (scalePacking_second_moment_small q hq hv).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold secondMomentConstant
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [Nat.add_comm 4] at hmean ⊢
    refine (scalePacking_second_moment_of_centered_mean q hq u C hC (hmean u rfl)).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold secondMomentConstant
    exact le_add_of_nonneg_left (sq_nonneg _)

end Lorentz.PackingExits

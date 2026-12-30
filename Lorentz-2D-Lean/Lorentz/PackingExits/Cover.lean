module

public import Lorentz.PackingExits.Assignment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.PackingExits

open LocalCounts Function
open scoped BigOperators
open Classical

/-- Injective assignments to oriented exits charge a given physical terminal path
at most twice in any fixed window. The path is specified by one of its inward starts. -/
theorem exitAssignment_card_le_two {I : Type*} {inside : Finset Vertex}
    (ω : Config) (intervals : Finset I) (assign : I → CutStub inside)
    (hinj : (intervals : Set I).InjOn assign) (a : CutStub inside) :
    (intervals.filter fun i => assign i = a ∨ assign i = otherEnd a ω).card ≤ 2 := by
  let charged := intervals.filter fun i => assign i = a ∨ assign i = otherEnd a ω
  have hmap : Set.MapsTo assign (charged : Set I) (↑({a, otherEnd a ω} : Finset (CutStub inside))) := by
    intro i hi
    exact Finset.mem_insert.mpr ((Finset.mem_filter.mp hi).2.imp id Finset.mem_singleton.mpr)
  have hsub : (charged : Set I) ⊆ intervals := Finset.filter_subset _ _
  exact (Finset.card_le_card_of_injOn assign hmap (hinj.mono hsub)).trans Finset.card_le_two

/-- A cover by core lattice squares assigns each packed interval to a distinct oriented
exit. Counting the two ends of each physical long path gives the factor two. -/
theorem packingNumber_le_two_sum_longCount_of_core_cover {J : Type*} [Fintype J]
    (ω : Config) (vertices : Finset Vertex) (region : Set Point) (span : ℝ)
    (r : ℕ) (hr : 1 ≤ r) (hspan : 8 * (r : ℝ) + 2 < span)
    (center : J → Vertex) (cover : ∀ v ∈ vertices, ∃ j, v ∈ square (center j) r) :
    packingNumber ω vertices region span ≤ 2 * ∑ j,
      longCount (square (center j) (2 * r)) (cutSquare (center j) (2 * r)) r ω := by
  obtain ⟨supports, hfamily, hmax⟩ := exists_packingFamily_card ω vertices region span
  let W (j : J) := square (center j) (2 * r)
  let Test (j : J) (a : CutStub (W j)) := spanTest (cutSquare (center j) (2 * r)) r (a.trace ω)
  let Targets := Σ j : J, {a : CutStub (W j) // Test j a}
  let bond (a : Targets) := a.2.val.dart.bond
  have hwitness (s : supports) : ∃ a : Targets, bond a ∈ s.val := by
    obtain ⟨l, hdarts, hadm, hs⟩ := hfamily.2 s.val s.property
    have hl : 0 < l.length := List.length_pos_iff.mpr hadm.1
    obtain ⟨j, hj⟩ := cover l[0].tail ((mem_windowDarts vertices l[0]).mp
      (hdarts _ (List.getElem_mem hl))).1
    obtain ⟨a, ha, htest, _⟩ := exists_long_exit_of_admissible hr hspan hl hj hadm
    exact ⟨⟨j, a, htest⟩, hs ▸ ha⟩
  choose assign hassign using hwitness
  have hinj : Injective assign := by
    intro s t h
    apply Subtype.ext
    by_contra hne
    have hd : Disjoint s.val t.val := hfamily.1 s.property t.property hne
    exact Finset.disjoint_left.mp hd (hassign s) (h ▸ hassign t)
  have hcard : packingNumber ω vertices region span ≤ Fintype.card Targets := by
    rw [← hmax, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective assign hinj
  refine hcard.trans_eq ?_
  dsimp [Targets]
  rw [Fintype.card_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Fintype.card_subtype]
    exact orientedLongCount_eq _ _ _ _

/-- A fixed index set for a uniformly bounded grid of translated smaller squares. -/
abbrev GridIndex :=
  (Finset.Icc (-130 : ℤ) 130 : Finset ℤ) × (Finset.Icc (-130 : ℤ) 130 : Finset ℤ)

def gridCenter (r : ℕ) (j : GridIndex) : Vertex :=
  (j.1.val * (r : ℤ), j.2.val * (r : ℤ))

private theorem grid_coordinate (r : ℕ) (hr : 1 ≤ r) (x : ℤ)
    (hx₀ : -128 * (r : ℤ) - 1 ≤ x) (hx₁ : x ≤ 128 * (r : ℤ) + 1) :
    ∃ j : (Finset.Icc (-130 : ℤ) 130 : Finset ℤ),
      j.val * (r : ℤ) - r ≤ x ∧ x ≤ j.val * (r : ℤ) + r := by
  have hr₀ : 0 < (r : ℤ) := by exact_mod_cast (show 0 < r by omega)
  have hr₁ : 1 ≤ (r : ℤ) := by exact_mod_cast hr
  have hxj₀ : -130 ≤ x / (r : ℤ) :=
    Int.le_ediv_of_mul_le hr₀ (by linarith)
  have hxj₁ : x / (r : ℤ) ≤ 130 :=
    Int.ediv_le_of_le_mul hr₀ (by linarith)
  refine ⟨⟨x / (r : ℤ), Finset.mem_Icc.mpr ⟨hxj₀, hxj₁⟩⟩, ?_⟩
  have he := Int.mul_ediv_add_emod x (r : ℤ)
  have hlo := Int.emod_nonneg x hr₀.ne'
  have hhi := Int.emod_lt_of_pos x hr₀
  dsimp
  rw [Int.mul_comm (x / (r : ℤ))]
  constructor <;> omega

theorem core_grid_covers (r : ℕ) (hr : 1 ≤ r) (v : Vertex)
    (hv : v ∈ square 0 (128 * r + 1)) : ∃ j : GridIndex, v ∈ square (gridCenter r j) r := by
  have h := (mem_square 0 v (128 * r + 1)).mp hv
  change 0 - ↑(128 * r + 1) ≤ v.1 ∧ v.1 ≤ 0 + ↑(128 * r + 1) ∧
    0 - ↑(128 * r + 1) ≤ v.2 ∧ v.2 ≤ 0 + ↑(128 * r + 1) at h
  push_cast at h
  obtain ⟨i, hi₀, hi₁⟩ := grid_coordinate r hr v.1 (by linarith [h.1]) (by linarith [h.2.1])
  obtain ⟨j, hj₀, hj₁⟩ := grid_coordinate r hr v.2 (by linarith [h.2.2.1]) (by linarith [h.2.2.2])
  exact ⟨(i, j), (mem_square _ _ _).mpr ⟨hi₀, hi₁, hj₀, hj₁⟩⟩

/-- The concrete exit cover for dyadic packing. Smaller windows have radius one eighth
of the packing span, with long threshold one sixteenth of the span. -/
theorem scalePacking_le_two_sum_longCount (ω : Config) (u : ℕ) :
    scalePacking ω (u + 4) ≤ 2 * ∑ j : GridIndex,
      longCount (square (gridCenter (2 ^ u) j) (2 * 2 ^ u))
        (cutSquare (gridCenter (2 ^ u) j) (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω := by
  let r : ℕ := 2 ^ u
  have hr : 1 ≤ r := Nat.one_le_pow _ _ (by decide)
  have hscale : (2 : ℕ) ^ (u + 4) = 16 * r := by simp [r, pow_add, mul_comm]
  have hscaleR : (2 : ℝ) ^ (u + 4) = 16 * (r : ℝ) := by exact_mod_cast hscale
  have hspan : 8 * (r : ℝ) + 2 < (2 : ℝ) ^ (u + 4) := by
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [hscaleR]
    linarith
  unfold scalePacking
  dsimp only
  rw [show 8 * 2 ^ (u + 4) = 128 * r by rw [hscale]; omega]
  exact packingNumber_le_two_sum_longCount_of_core_cover _ _ _ _ r hr hspan (gridCenter r)
    (fun v hv => core_grid_covers r hr v hv)

/-- An iid second moment for dyadic packing, once geometry supplies the small-window
long-count mean comparison. The geometric exit assignment is already discharged. -/
theorem scalePacking_second_moment_of_grid_mean (q : ℝ) (hq : 0 < q ∧ q < 1)
    (u : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hmean : ∀ j : GridIndex,
      (∫ ω, (longCount (square (gridCenter (2 ^ u) j) (2 * 2 ^ u))
        (cutSquare (gridCenter (2 ^ u) j) (2 * 2 ^ u)) ((2 ^ u : ℕ) : ℝ) ω : ℝ) ∂iidLaw q hq) ≤
      C * κ q hq (u + 4)) :
    (∫ ω, (scalePacking ω (u + 4) : ℝ) ^ 2 ∂iidLaw q hq) ≤
      (4 * (Fintype.card GridIndex : ℝ) ^ 2 * (2 * (48 : ℝ) ^ 2 * Real.exp (2 / 48) * (1 + C) ^ 2)) *
        (κ q hq (u + 4)) ^ 2 :=
  scalePacking_second_moment_of_exit_cover q hq (u + 4) _ _ _ C hC hmean
    (fun ω => scalePacking_le_two_sum_longCount ω u)

end Lorentz.PackingExits

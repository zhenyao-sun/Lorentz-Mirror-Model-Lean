module

public import Lorentz.SpanPiece
public import Lorentz.LocalCounts

@[expose] public section

namespace Lorentz.Geometry

theorem tracePoints_subset_untrimmed (region : Set Point) (l : List Dart) :
    LocalCounts.tracePoints region l ⊆ TraceSegment.trimmedPoints l 0 1 := by
  rintro p ⟨_, d, hd, t, ht, hpt⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
  refine ⟨⟨i, hi⟩, t, ?_, congrArg (fun a : Dart ↦ a.point t) he |>.trans hpt⟩
  simpa [TraceSegment.lower, TraceSegment.upper] using ht

/-- The deterministic trim-and-cover input for the canonical physical
long-count statistic. The factor of two in the oriented cover cancels
against the exact two-orientation count. -/
theorem longCount_le_packingCover {ι : Type*} [DecidableEq ι]
    (inside : Finset Vertex) (region : Set Point) (ω : Config)
    (windows : Finset ι) (home : CutStub inside → ι) (center : ι → Vertex)
    (r shift : ℕ) (hr : 0 < r)
    (hhome : ∀ a : CutStub inside, home a ∈ windows)
    (hnear : ∀ a : CutStub inside, a.dart.tail ∈ square (center (home a)) shift) :
    LocalCounts.longCount inside region (4 * (r : ℝ)) ω ≤ ∑ j ∈ windows,
      packingNumber ω (square (center j) (r + shift + 1)) (squarePoints (center j) (r + shift)) r := by
  classical
  let starts : Finset (CutStub inside) :=
    Finset.univ.filter fun a ↦ LocalCounts.spanTest region (4 * (r : ℝ)) (a.trace ω)
  have h := longTerminalCount_le_packingCover ω starts windows home center r shift hr
    (fun a _ ↦ hhome a) (fun a _ ↦ hnear a) (fun a ha ↦ by
      obtain ⟨p, hp, q, hq, hpq⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨0, 1, by simp, by simp, p, tracePoints_subset_untrimmed _ _ hp,
        q, tracePoints_subset_untrimmed _ _ hq, hpq⟩)
  have hs : starts.card = 2 * LocalCounts.longCount inside region (4 * (r : ℝ)) ω :=
    LocalCounts.orientedLongCount_eq inside region (4 * (r : ℝ)) ω
  rw [hs] at h
  omega

/-- The translated-cover input for the local-count mean comparison. The
integrable packing terms and their expected scale bounds are supplied by
the geometric comparison at the selected radius. -/
theorem mean_longCount_le_of_packingCover {J : Type*} [Fintype J]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (exponent : ℝ) (v : ℕ)
    (hreg : LocalCounts.RegularAt q hq exponent v) (u : J → ℕ) (hu : ∀ j, u j ≤ v)
    (inside : Finset Vertex) (region : Set Point)
    (home : CutStub inside → J) (center : J → Vertex) (r shift : ℕ) (hr : 0 < r)
    (hnear : ∀ a : CutStub inside, a.dart.tail ∈ square (center (home a)) shift)
    (hP : ∀ j : J, MeasureTheory.Integrable (fun ω =>
      (packingNumber ω (square (center j) (r + shift + 1))
        (squarePoints (center j) (r + shift)) r : ℝ)) (iidLaw q hq))
    (hPmean : ∀ j : J, (∫ ω, (packingNumber ω (square (center j) (r + shift + 1))
        (squarePoints (center j) (r + shift)) r : ℝ) ∂iidLaw q hq) ≤ κ q hq (u j)) :
    (∫ ω, (LocalCounts.longCount inside region (4 * (r : ℝ)) ω : ℝ) ∂iidLaw q hq) ≤
      (∑ j, (2 : ℝ) ^ (exponent * (v - u j : ℕ))) * κ q hq v := by
  classical
  let P (j : J) (ω : Config) := (packingNumber ω (square (center j) (r + shift + 1))
    (squarePoints (center j) (r + shift)) r : ℝ)
  have h := LocalCounts.mean_longCount_le_of_regular_cover q hq exponent v hreg u hu
    inside region (4 * (r : ℝ)) 1 zero_le_one P hP hPmean (fun ω => by
      rw [one_mul]
      have h := longCount_le_packingCover inside region ω Finset.univ home center r shift hr
        (fun _ => Finset.mem_univ _) hnear
      simpa only [P, Nat.cast_sum] using (Nat.cast_le.mpr h :
        (LocalCounts.longCount inside region (4 * (r : ℝ)) ω : ℝ) ≤
          (↑(∑ j, packingNumber ω (square (center j) (r + shift + 1))
            (squarePoints (center j) (r + shift)) r) : ℝ)))
  simpa only [one_mul] using h

end Lorentz.Geometry

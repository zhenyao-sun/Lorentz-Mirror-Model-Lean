module

public import Lorentz.RootedAnnularInverse

@[expose] public section

namespace Lorentz.Surgery

open Geometry Function
open scoped Classical

theorem terminal_last?_eq_reverseStub {inside : Finset Vertex} (ω : Config) (stub : CutStub inside) :
    (stub.trace ω).getLast? = some (reverseStub stub ω).dart.reverse := by
  rw [List.getLast?_eq_getElem?,stub.trace_length,Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by simp),stub.trace_getElem]
  simp [reverseStub,Dart.reverse_reverse]

private theorem point_of_terminal_endpoint {c : Vertex} {v : ℕ} (hv : 0 < v) (ω : Config)
    (stub : CutStub (square c (2^v-1))) (d : Dart) (hd : d ∈ stub.trace ω) :
    d.tail.toPoint ∈ LocalCounts.tracePoints (squarePoints c (2^v)) (stub.trace ω) ∧
    d.head.toPoint ∈ LocalCounts.tracePoints (squarePoints c (2^v)) (stub.trace ω) := by
  have he := BackwardMoments.trace_endpoints_in_enlargement c (2^v-1) stub ω hd
  have hs : (2^v-1 : ℕ)+1 = 2^v := by
    have h : 0 < (2:ℕ)^v := by positivity
    omega
  rw [hs] at he
  constructor
  · refine ⟨?_,d,hd,0,by simp,by simp [Dart.point]⟩
    simpa [Dart.point] using dart_point_mem_squarePoints c (2^v) d he.1 he.2 (by simp : (0:ℝ) ∈ Set.Icc 0 1)
  · refine ⟨?_,d,hd,1,by simp,by simp [Dart.point]⟩
    simpa [Dart.point] using dart_point_mem_squarePoints c (2^v) d he.1 he.2 (by simp : (1:ℝ) ∈ Set.Icc 0 1)

theorem terminal_spanTest_of_outer_endpoints {c : Vertex} {v : ℕ} (hv : 0 < v) (ω : Config)
    (stub : CutStub (square c (2^v-1))) (last : Dart) (hlast : (stub.trace ω).getLast? = some last)
    (hsep : (2 : ℝ)^v / 100 ≤ |(stub.dart.tail.1 : ℝ) - last.head.1|) :
    LocalCounts.spanTest (squarePoints c (2^v)) ((2 : ℝ)^v / 100) (stub.trace ω) := by
  have hfirst := List.mem_of_head? (terminal_head?_eq stub ω)
  have hlast' := List.mem_of_getLast? hlast
  refine ⟨stub.dart.tail.toPoint,(point_of_terminal_endpoint hv ω stub _ hfirst).1,
    last.head.toPoint,(point_of_terminal_endpoint hv ω stub _ hlast').2,?_⟩
  have hh : |(stub.dart.tail.1 : ℝ) - last.head.1| ≤
      (supRadius last.head stub.dart.tail : ℝ) := by
    unfold supRadius
    exact_mod_cast le_max_left |stub.dart.tail.1 - last.head.1| |stub.dart.tail.2 - last.head.2|
  exact hsep.trans (hh.trans (cast_supRadius_le_euclideanDistance last.head stub.dart.tail))

private theorem normalized_gap_separates_endpoints {v : ℕ} (hv : 7 ≤ v) (g : Fin 9)
    (window outer : Vertex)
    (hfar : (1 : ℝ) / 25 ≤ |(outer.1 : ℝ) / (2 : ℝ)^v - Exposure.entranceGapCoordinate g|)
    (hnear : |(window.1 : ℝ) / (2 : ℝ)^v - Exposure.entranceGapCoordinate g| ≤
      101 / 5000 + ((2 : ℝ)^v)⁻¹) :
    (2 : ℝ)^v / 100 ≤ |(window.1 : ℝ) - outer.1| := by
  let N : ℝ := (2 : ℝ)^v
  have hN : (0 : ℝ) < N := by positivity
  have hN' : (128 : ℝ) ≤ N := by
    have h : (128 : ℕ) ≤ 2^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
    dsimp [N]
    exact_mod_cast h
  have hR : N⁻¹ ≤ (49 : ℝ) / 5000 := (inv_le_comm₀ hN (by positivity)).mpr (by
    norm_num
    linarith)
  have h := Exposure.entrance_leftover_horizontal_span g
    ((outer.1 : ℝ)/N) ((window.1 : ℝ)/N) N⁻¹ hfar hnear hR
  rw [← sub_div,abs_div,abs_of_pos hN,abs_sub_comm] at h
  exact (le_div_iff₀ hN).mp h |>.trans_eq' (by ring)

namespace RootedClosingPieces

/-- The two leftover orientations returned by the physical splice are
long. Their endpoints are the two route windows and the two old arm
endpoints, so the selected gap supplies a horizontal span of one percent. -/
theorem leftovers_long {v : ℕ} (hv : 7 ≤ v) {ω output : Config}
    {route tagged : CutStub (square 0 (2^v-1))} {hit : Dart}
    (D : RootedClosingPieces ω route tagged hit) (g : Fin 9)
    (hL : route.trace output = (D.routeBefore ++ [D.routeFirst]) ++
      (D.taggedBefore ++ [D.taggedFirst]).reverse.map Dart.reverse)
    (hR : (reverseStub route ω).trace output = D.routeAfter.reverse.map Dart.reverse ++ D.taggedAfter)
    (hl : |(route.dart.tail.1 : ℝ) / (2 : ℝ)^v - Exposure.entranceGapCoordinate g| ≤
      101 / 5000 + ((2 : ℝ)^v)⁻¹)
    (hr : |((reverseStub route ω).dart.tail.1 : ℝ) / (2 : ℝ)^v - Exposure.entranceGapCoordinate g| ≤
      101 / 5000 + ((2 : ℝ)^v)⁻¹)
    (htl : (1 : ℝ) / 25 ≤ |(tagged.dart.tail.1 : ℝ) / (2 : ℝ)^v -
      Exposure.entranceGapCoordinate g|)
    (htr : (1 : ℝ) / 25 ≤ |((reverseStub tagged ω).dart.tail.1 : ℝ) / (2 : ℝ)^v -
      Exposure.entranceGapCoordinate g|) :
    LocalCounts.spanTest (squarePoints 0 (2^v)) ((2 : ℝ)^v / 100) (route.trace output) ∧
    LocalCounts.spanTest (squarePoints 0 (2^v)) ((2 : ℝ)^v / 100) ((reverseStub route ω).trace output) := by
  have hprefix : (D.taggedBefore ++ [D.taggedFirst]).head? = some tagged.dart := by
    have h := terminal_head?_eq tagged ω
    rw [D.taggedTrace] at h
    simpa [List.head?_append] using h
  have hLastL : (route.trace output).getLast? = some tagged.dart.reverse := by
    rw [hL,List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_map,List.getLast?_reverse,hprefix]
    rfl
  have hLastR : ((reverseStub route ω).trace output).getLast? = some (reverseStub tagged ω).dart.reverse := by
    rw [hR,List.getLast?_append_of_ne_nil _ D.taggedAfter_ne,← terminal_last?_eq_reverseStub ω tagged,
      D.taggedTrace,List.getLast?_append_of_ne_nil _ D.taggedAfter_ne]
  constructor
  · apply terminal_spanTest_of_outer_endpoints (by omega) _ _ _ hLastL
    rw [Dart.head_reverse]
    exact normalized_gap_separates_endpoints hv g _ _ htl hl
  · apply terminal_spanTest_of_outer_endpoints (by omega) _ _ _ hLastR
    rw [Dart.head_reverse]
    exact normalized_gap_separates_endpoints hv g _ _ htr hr

end RootedClosingPieces

end Lorentz.Surgery

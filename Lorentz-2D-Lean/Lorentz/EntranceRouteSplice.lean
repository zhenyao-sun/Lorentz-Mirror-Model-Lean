module

public import Lorentz.EntranceRouteLayout
public import Lorentz.LowerUTemplate

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts unitInterval

/-- Joining takes place in the union of the seven actual local cuts. -/
def entranceUnionCut (cuts : Fin 7 → Finset Vertex) : Finset Vertex := Finset.univ.biUnion cuts

theorem entranceCut_subset_union (cuts : Fin 7 → Finset Vertex) (j : Fin 7) :
    cuts j ⊆ entranceUnionCut cuts := fun _ hv ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩

structure EntranceStripPaths (g : ℝ) (N : C(Point, Point)) (cuts : Fin 7 → Finset Vertex)
    (ω : Config) where
  start : (j : Fin 7) → CutStub (cuts j)
  last : Fin 7 → Dart
  exit : ∀ j, ((start j).trace ω).getLast? = some (last j)
  cutBand : ∀ j, ∀ v ∈ cuts j, entranceBand g j.val (N v.toPoint)
  traceBand : ∀ j, ∀ d ∈ (start j).trace ω, ∀ t : I, entranceBand g j.val (N (d.point t))
  near : ∀ j, entranceNear g j.val (N (start j).dart.tail.toPoint)
  far : ∀ j, entranceFar g j.val (N (last j).head.toPoint)

theorem EntranceStripPaths.start_mem_band {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω) (j : Fin 7) :
    entranceBand g j.val (N (P.start j).dart.tail.toPoint) := by
  have h := P.traceBand j (P.start j).dart (List.mem_of_head? (terminal_head?_eq _ _)) 0
  simpa [Dart.point] using h

theorem EntranceStripPaths.last_mem_band {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω) (j : Fin 7) :
    entranceBand g j.val (N (P.last j).head.toPoint) := by
  have h := P.traceBand j (P.last j) (List.mem_of_getLast? (P.exit j)) 1
  simpa [Dart.point] using h

theorem EntranceStripPaths.start_outside_union {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω)
    (hg : |g| ≤ 0.4) (j : Fin 7) : (P.start j).dart.tail ∉ entranceUnionCut cuts := by
  intro hm
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
  by_cases he : j = i
  · exact (P.start j).tail_outside (he ▸ hi)
  · exact entranceNear_excludes_band g hg j.val i.val (by omega) (by omega)
      (fun h ↦ he (Fin.ext h)) _ (P.start_mem_band j) (P.near j) (P.cutBand i _ hi)

theorem EntranceStripPaths.last_outside_union {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω)
    (hg : |g| ≤ 0.4) (j : Fin 7) : (P.last j).head ∉ entranceUnionCut cuts := by
  intro hm
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
  by_cases he : j = i
  · exact (reverseStub (P.start j) ω).tail_outside (by
      rw [reverseStub_dart_of_last _ _ _ (P.exit j)]
      change (P.last j).head ∈ cuts j
      exact he ▸ hi)
  · exact entranceFar_excludes_band g hg j.val i.val (by omega) (by omega)
      (fun h ↦ he (Fin.ext h)) _ (P.last_mem_band j) (P.far j) (P.cutBand i _ hi)

def EntranceStripPaths.liftedStart {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω)
    (hg : |g| ≤ 0.4) (j : Fin 7) : CutStub (entranceUnionCut cuts) :=
  liftCutStub (entranceCut_subset_union cuts j) (P.start j) (P.start_outside_union hg j)

theorem EntranceStripPaths.lifted_trace {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω)
    (hg : |g| ≤ 0.4) (j : Fin 7) : (P.liftedStart hg j).trace ω = (P.start j).trace ω :=
  liftCutStub_trace_eq _ _ _ _ _ (P.exit j) (P.last_outside_union hg j)

/-- Reverse-order labels for the six leftovers in the actual union cut. -/
def EntranceStripPaths.leftoverLabels {g : ℝ} {N : C(Point, Point)}
    {cuts : Fin 7 → Finset Vertex} {ω : Config} (P : EntranceStripPaths g N cuts ω)
    (hg : |g| ≤ 0.4) : List (CutStub (entranceUnionCut cuts)) :=
  routeChainLabels (fun j ↦ P.liftedStart hg (Fin.ofNat 7 j)) 6

/-- Six actual switches in the exact normalized entrance tube. The original
top starts and their whole cut traces are preserved as observable endpoints,
while every internal leftover is separated at the required cap scale. -/
theorem entrance_route_switch (g : ℝ) (hg : |g| ≤ 0.4) (N : C(Point, Point))
    (hN : Function.Injective N) (cuts : Fin 7 → Finset Vertex) (ω : Config)
    (P : EntranceStripPaths g N cuts ω) :
    ∃ out : Config, ∃ changed : Finset Vertex,
      changed ⊆ entranceUnionCut cuts ∧ changed.card ≤ 6 ∧ (∀ x ∉ changed, ω x = out x) ∧
      ((P.liftedStart hg 0).trace out).getLast? = some (P.last 6) ∧
      (∀ d ∈ (P.liftedStart hg 0).trace out, ∀ t : I,
        ∃ j : Fin 7, entranceBand g j.val (N (d.point t))) ∧
      (∀ i : Fin 6, ((P.liftedStart hg i.succ).trace out).getLast? = some (P.last i.castSucc)) ∧
      ω ∈ routeChainCandidates (P.liftedStart hg 0) out (P.leftoverLabels hg) := by
  let start (j : ℕ) := P.liftedStart hg (Fin.ofNat 7 j)
  let last (j : ℕ) := P.last (Fin.ofNat 7 j)
  have hIndex (j : ℕ) (hj : j ≤ 6) : (Fin.ofNat 7 j).val = j := Nat.mod_eq_of_lt (by omega)
  have hnear (j : ℕ) (hj : j ≤ 6) : entranceNear g j (N (start j).dart.tail.toPoint) := by
    change entranceNear g j (N (P.start (Fin.ofNat 7 j)).dart.tail.toPoint)
    simpa only [hIndex j hj] using P.near (Fin.ofNat 7 j)
  have hfar (j : ℕ) (hj : j ≤ 6) : entranceFar g j (N (last j).head.toPoint) := by
    simpa only [hIndex j hj] using P.far (Fin.ofNat 7 j)
  let L := entranceChainLayout g hg N hN start last hnear hfar
  have hEnds (j : ℕ) (_ : j ≤ 6) : ((start j).trace ω).getLast? = some (last j) := by
    simp only [start, last, P.lifted_trace, P.exit]
  have hs (i : ℕ) (hi : i ≤ 6) : entranceBand g i (N (start i).dart.tail.toPoint) := by
    change entranceBand g i (N (P.start (Fin.ofNat 7 i)).dart.tail.toPoint)
    simpa only [hIndex i hi] using P.start_mem_band (Fin.ofNat 7 i)
  have he (i : ℕ) (hi : i ≤ 6) : entranceBand g i (N (last i).head.toPoint) := by
    simpa only [last, hIndex i hi] using P.last_mem_band (Fin.ofNat 7 i)
  have hStart (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 6) (hn : i ≠ j) : start i ≠ start j := by
    intro h
    exact entranceNear_excludes_band g hg i j hi hj hn _ (hs i hi) (hnear i hi) (h ▸ hs j hj)
  have hSep (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 6) : (start i).dart ≠ (last j).reverse := by
    intro h
    have hh : (start i).dart.tail = (last j).head := congrArg Dart.tail h
    by_cases heq : i = j
    · subst j
      exact entranceNear_excludes_far g hg i hi _ (hnear i hi) (hh ▸ hfar i hi)
    · exact entranceNear_excludes_band g hg i j hi hj heq _ (hs i hi) (hnear i hi) (hh ▸ he j hj)
  have hBand (j : ℕ) (hj : j ≤ 6) (d : Dart) (hd : d ∈ (start j).trace ω) (t : I) :
      d.point t ∈ L.band j := by
    simp only [start, P.lifted_trace] at hd
    exact hIndex j hj ▸ P.traceBand (Fin.ofNat 7 j) d hd t
  obtain ⟨out, changed, hsub, hcard, hagree, hExit, hUses, hLeft, hInv⟩ :=
    route_chain_assemble 6 start last L ω hEnds hStart hSep hBand
  refine ⟨out, changed, hsub, hcard, hagree, hExit, ?_, ?_, hInv⟩
  · intro d hd t
    obtain ⟨j, hj, hmem⟩ := hUses d hd
    refine ⟨⟨j, by omega⟩, ?_⟩
    exact hBand j hj d hmem t
  · intro i
    have hi := hLeft (i.val + 1) (by omega) (by omega)
    have hi₁ : Fin.ofNat 7 (i.val + 1) = i.succ := Fin.ext (hIndex _ (by omega))
    have hi₂ : Fin.ofNat 7 i.val = i.castSucc := Fin.ext (hIndex _ (by omega))
    simpa only [start, last, Nat.add_sub_cancel, hi₁, hi₂] using hi

end Lorentz.Geometry

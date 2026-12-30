module

public import Lorentz.RouteChainWeights

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts unitInterval

/-- A layout for a chain of perpendicular overlaps. The projected bounds
only involve adjacent strips. Nonadjacent strips have disjoint point sets,
so the next joint can only touch the current last leg. -/
structure RouteChainLayout {inside : Finset Vertex} (n : ℕ)
    (start : ℕ → CutStub inside) (last : ℕ → Dart) where
  band : ℕ → Set Point
  frame : ℕ → C(Point, ℂ)
  frame_injective : ∀ i < n, Function.Injective (frame i)
  separate : ∀ i j, i + 1 < j → j ≤ n → Disjoint (band i) (band j)
  initial : ∀ p ∈ band 1, (frame 0 (start 0).dart.tail.toPoint).re ≤ (frame 0 p).re
  afterJoint : ∀ i, 0 < i → i < n → ∀ x ∈ band (i - 1) ∩ band i, ∀ p ∈ band (i + 1),
    (frame i x).re ≤ (frame i p).re
  far : ∀ i < n, ∀ p ∈ band (i + 1), (frame i p).re ≤ (frame i (last i).head.toPoint).re
  transverse : ∀ i < n, ∀ p ∈ band i,
    (frame i (start (i + 1)).dart.tail.toPoint).im < (frame i p).im ∧
    (frame i p).im < (frame i (last (i + 1)).head.toPoint).im

/-- Inverse labels are the original starts, in reverse joining order. -/
def routeChainLabels {inside : Finset Vertex} (start : ℕ → CutStub inside) : ℕ → List (CutStub inside)
  | 0 => []
  | n + 1 => start (n + 1) :: routeChainLabels start n

@[simp] theorem routeChainLabels_length {inside : Finset Vertex} (start : ℕ → CutStub inside)
    (n : ℕ) : (routeChainLabels start n).length = n := by
  induction n <;> simp [routeChainLabels, *]

private structure ChainState {inside : Finset Vertex} {n : ℕ}
    {start : ℕ → CutStub inside} {last : ℕ → Dart} (L : RouteChainLayout n start last)
    (ω out : Config) (i : ℕ) (changed : Finset Vertex) : Prop where
  sites : changed ⊆ inside
  size : changed.card ≤ i
  agree : ∀ x ∉ changed, ω x = out x
  exit : ((start 0).trace out).getLast? = some (last i)
  uses : ∀ d ∈ (start 0).trace out, ∃ j ≤ i, d ∈ (start j).trace ω
  leftover : ∀ j, 0 < j → j ≤ i → ((start j).trace out).getLast? = some (last (j - 1))
  unused : ∀ j, i < j → j ≤ n → (start j).trace out = (start j).trace ω
  tail : ∃ a : Vertex, ∃ l : List Dart, l ≠ [] ∧ l <:+ (start 0).trace out ∧
    l <:+ (start i).trace ω ∧ EdgeWalk a l (last i).head ∧
    (if i = 0 then a = (start 0).dart.tail else a.toPoint ∈ L.band (i - 1) ∩ L.band i)
  recover : ω ∈ routeChainCandidates (start 0) out (routeChainLabels start i)

private theorem routeChain_disjoint {inside : Finset Vertex} {ω : Config}
    {a b : CutStub inside} {e : Dart} (hne : a ≠ b)
    (hExit : (b.trace ω).getLast? = some e) (hsep : a.dart ≠ e.reverse) :
    Disjoint (TraceSegment.support (a.trace ω)) (TraceSegment.support (b.trace ω)) :=
  terminalSupports_disjoint ω a b hne fun h ↦
    hsep ((congrArg CutStub.dart h).trans (reverseStub_dart_of_last b ω e hExit))

/-- Join every overlap using the actual terminal switch. The output carrier
uses only original leg darts, the leftover exits are exact, and every
unmodified coordinate is retained for the iid finite-energy estimate. -/
theorem route_chain_assemble {inside : Finset Vertex} (n : ℕ)
    (start : ℕ → CutStub inside) (last : ℕ → Dart) (L : RouteChainLayout n start last)
    (ω : Config) (hEnds : ∀ j ≤ n, ((start j).trace ω).getLast? = some (last j))
    (hStart : ∀ i j, i ≤ n → j ≤ n → i ≠ j → start i ≠ start j)
    (hSep : ∀ i j, i ≤ n → j ≤ n → (start i).dart ≠ (last j).reverse)
    (hBand : ∀ j ≤ n, ∀ d ∈ (start j).trace ω, ∀ t : I, d.point t ∈ L.band j) :
    ∃ out : Config, ∃ changed : Finset Vertex,
      changed ⊆ inside ∧ changed.card ≤ n ∧ (∀ x ∉ changed, ω x = out x) ∧
      ((start 0).trace out).getLast? = some (last n) ∧
      (∀ d ∈ (start 0).trace out, ∃ j ≤ n, d ∈ (start j).trace ω) ∧
      (∀ j, 0 < j → j ≤ n → ((start j).trace out).getLast? = some (last (j - 1))) ∧
      ω ∈ routeChainCandidates (start 0) out (routeChainLabels start n) := by
  classical
  have hState : ∀ i ≤ n, ∃ out changed, ChainState L ω out i changed := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨ω, ∅, ?_⟩
      constructor
      · simp
      · simp
      · simp
      · exact hEnds 0 hi
      · exact fun _ hd ↦ ⟨0, le_rfl, hd⟩
      · omega
      · intros; rfl
      · refine ⟨(start 0).dart.tail, (start 0).trace ω, ?_, List.suffix_rfl, List.suffix_rfl,
          edgeWalk_of_followed ((start 0).trace_follows ω) (terminal_head?_eq _ _) (hEnds 0 hi), by simp⟩
        intro h
        have he := terminal_head?_eq (start 0) ω
        simp [h] at he
      · simp [routeChainLabels, routeChainCandidates]
    | succ i ih =>
      obtain ⟨out, changed, S⟩ := ih (by omega)
      have hNextEnd : ((start (i + 1)).trace out).getLast? = some (last (i + 1)) := by
        rw [S.unused _ (by omega) hi]
        exact hEnds _ hi
      have hDis := routeChain_disjoint (hStart 0 (i + 1) (by omega) hi (by omega)) hNextEnd
        (hSep 0 (i + 1) (by omega) hi)
      obtain ⟨a, l, hl, hlsuf, hlu, hw, ha⟩ := S.tail
      have hLong (d : Dart) (hd : d ∈ (start (i + 1)).trace out) (t : I) :
          (L.frame i a.toPoint).re ≤ (L.frame i (d.point t)).re ∧
          (L.frame i (d.point t)).re ≤ (L.frame i (last i).head.toPoint).re := by
        rw [S.unused _ (by omega) hi] at hd
        have hp := hBand _ hi d hd t
        refine ⟨?_, L.far _ (by omega) _ hp⟩
        by_cases hz : i = 0
        · subst i
          simp only [ite_true] at ha
          exact ha ▸ L.initial _ hp
        · simp only [hz, ↓reduceIte] at ha
          exact L.afterJoint _ (Nat.pos_of_ne_zero hz) (by omega) _ ha _ hp
      obtain ⟨hit, hhit⟩ := route_suffix_firstContact (start 0) (start (i + 1)) out _ hNextEnd
        hw hl hlsuf (L.frame i) (L.frame_injective _ (by omega)) hLong
        (fun d hd t ↦ L.transverse _ (by omega) _ (hBand _ (by omega) d (hlu.sublist.subset hd) t))
      have hbNew : hit.site.toPoint ∈ L.band (i + 1) := by
        have hh : hit ∈ eraseCutTrace (start (i + 1)) out := List.mem_of_find?_eq_some hhit
        have hd := List.mem_of_mem_dropLast (arrivals_mem_dart ((eraseCutTrace_sublist _ _).subset hh))
        rw [S.unused _ (by omega) hi] at hd
        simpa [Dart.point, Arrival.site] using hBand _ hi hit.dart hd 1
      have hbOld : hit.site.toPoint ∈ L.band i := by
        have hm : hit.site ∈ terminalSites (start 0) out := by simpa using List.find?_some hhit
        obtain ⟨d, hd, hhead⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
        obtain ⟨j, hj, hdj⟩ := S.uses d (List.mem_of_mem_dropLast hd)
        have hb : hit.site.toPoint ∈ L.band j := by simpa [Dart.point, hhead] using hBand _ (by omega) d hdj 1
        have he : j = i := by
          by_contra hn
          exact Set.disjoint_left.mp (L.separate _ _ (by omega) hi) hb hbNew
        simpa [he] using hb
      obtain ⟨p, _, hInside, hExit, hLeft, hUses, _, hTail, hUndo, hKeep⟩ :=
        route_chain_contact_switch (start 0) (start (i + 1)) out _ _ S.exit hNextEnd hit hhit hDis
      let Ω := switch out hit.site p
      refine ⟨Ω, insert hit.site changed, ?_⟩
      constructor
      · exact Finset.insert_subset_iff.mpr ⟨hInside, S.sites⟩
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ S.size)
      · intro v hv
        have hvne : v ≠ hit.site := fun he ↦ hv (by simp [he])
        change ω v = switch out hit.site p v
        rw [switch_eq_of_ne _ _ _ _ hvne]
        exact S.agree v (fun he ↦ hv (Finset.mem_insert_of_mem he))
      · exact hExit
      · intro d hd
        rcases hUses d hd with hd | hd
        · obtain ⟨j, hj, hmem⟩ := S.uses d hd
          exact ⟨j, by omega, hmem⟩
        · rw [S.unused _ (by omega) hi] at hd
          exact ⟨i + 1, le_rfl, hd⟩
      · intro j hj hj'
        by_cases hEq : j = i + 1
        · subst j
          simpa using hLeft
        · have hpres := hKeep (start j)
            (routeChain_disjoint (hStart _ _ (by omega) (by omega) (by omega)) S.exit
              (hSep _ _ (by omega) (by omega)))
            (routeChain_disjoint (hStart _ _ (by omega) hi (by omega)) hNextEnd (hSep _ _ (by omega) hi))
          rw [hpres]
          exact S.leftover _ hj (by omega)
      · intro j hj hj'
        have hpres := hKeep (start j)
          (routeChain_disjoint (hStart _ _ hj' (by omega) (by omega)) S.exit (hSep _ _ hj' (by omega)))
          (routeChain_disjoint (hStart _ _ hj' hi (by omega)) hNextEnd (hSep _ _ hj' hi))
        rw [hpres]
        exact S.unused _ (by omega) hj'
      · obtain ⟨tail, hne, hSuf, hFresh, hWalk⟩ := hTail
        rw [S.unused _ (by omega) hi] at hFresh
        exact ⟨hit.site, tail, hne, hSuf, hFresh, hWalk, by simpa using And.intro hbOld hbNew⟩
      · exact mem_routeChainCandidates_cons hUndo S.recover
  obtain ⟨out, changed, h⟩ := hState n le_rfl
  exact ⟨out, changed, h.sites, h.size, h.agree, h.exit, h.uses, h.leftover, h.recover⟩

end Lorentz.Geometry

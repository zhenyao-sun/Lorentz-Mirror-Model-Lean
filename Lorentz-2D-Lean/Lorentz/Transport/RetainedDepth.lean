module

public import Lorentz.Transport.RetainedCircuitInverse
public import Lorentz.Transport.DepthEntry

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Geometry Network Network.ExposedWire
open scoped Classical

/-- The physical scan on the completed terminal trace lists every
active arrival in the inserted portion at and after the first depth
hit. Its actual pre-hit memory is disjoint from those arrivals. -/
theorem depthFreshHeads_contains_inserted_tail {cut : Finset Vertex} (stub : CutStub cut)
    (ω : Config) (depth : CutLine) (region : Set Point) (active inside : Finset Vertex)
    (n : ℕ) (pre L post : List Dart)
    (htrace : stub.trace ω = pre ++ L ++ post)
    (hshallow : ∀ d ∈ pre, ¬ depth.Straddles d)
    (hcross : ∃ d ∈ L, depth.Straddles d)
    (hregion : ∀ d ∈ L, depth.Straddles d →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region)
    (hinside : ∀ d ∈ L, d.head ∈ inside)
    (hdis : ∀ d ∈ activeArrivals active L, d.head ∉ ((activeArrivals active pre).map Dart.head).toFinset)
    (hnodup : ((activeArrivals active L).map Dart.head).Nodup)
    (hcap : (activeArrivals active L).length ≤ n) :
    let after := L.dropWhile (fun d ↦ !decide (depth.Straddles d))
    List.IsPrefix (activeArrivals active after) (depthFreshHeads depth region active inside n (stub.trace ω)) := by
  intro after
  let keep (d : Dart) : Bool := !decide (depth.Straddles d)
  let take := L.takeWhile keep
  have hsplit : take ++ after = L := List.takeWhile_append_dropWhile
  have hnonempty : after ≠ [] := by
    intro hn
    have hL : take = L := by simpa only [hn, List.append_nil] using hsplit
    obtain ⟨d,hd,hcross⟩ := hcross
    have hkeep := List.mem_takeWhile_imp (hL.symm ▸ hd)
    simp [keep,hcross] at hkeep
  obtain ⟨e,rest,he⟩ := List.exists_cons_of_ne_nil hnonempty
  rw [he]
  have heL : e ∈ L := by rw [← hsplit, he]; simp
  have hnoBefore (d : Dart) (hd : d ∈ take) : ¬ depth.Straddles d := by
    have h := List.mem_takeWhile_imp hd
    simpa [keep] using h
  have hhit : depth.Straddles e := by
    have he' : L.dropWhile keep = e :: rest := he
    have h := List.head?_dropWhile_not keep L
    rw [he'] at h
    simpa [keep] using h
  have hpre (d : Dart) (hd : d ∈ pre ++ take) : ¬ depth.Straddles d :=
    (List.mem_append.mp hd).elim (hshallow d) (hnoBefore d)
  have hsuffix (d : Dart) (hd : d ∈ e :: rest) : d ∈ L := by
    rw [← hsplit,he]
    exact List.mem_append_right _ hd
  have happ : activeArrivals active L =
      activeArrivals active take ++ activeArrivals active (e :: rest) := by
    rw [← hsplit,he]
    exact activeArrivals_append active take (e :: rest)
  have hdistinct := hnodup
  rw [happ, List.map_append, List.nodup_append] at hdistinct
  have hfresh (d : Dart) (hd : d ∈ activeArrivals active (e :: rest)) :
      d.head ∉ ((activeArrivals active (pre ++ take)).map Dart.head).toFinset := by
    have hmem : d ∈ activeArrivals active L :=
      activeArrivals_mem.mpr ⟨hsuffix d (activeArrivals_mem.mp hd).1,(activeArrivals_mem.mp hd).2⟩
    have hpreTake : activeArrivals active (pre ++ take) =
        activeArrivals active pre ++ activeArrivals active take := activeArrivals_append active pre take
    rw [hpreTake, List.map_append, List.toFinset_append, Finset.mem_union]
    intro h
    rcases h with h | h
    · exact hdis d hmem h
    · exact hdistinct.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_map_of_mem hd) rfl
  have hcap' : (activeArrivals active (e :: rest)).length ≤ n := by
    rw [happ, List.length_append] at hcap
    omega
  apply depthFreshHeads_register_cutStub stub ω depth region active inside n (pre ++ take) rest post e
  · simp only [htrace, ← hsplit, he, List.append_assoc]
  · exact hpre
  · exact hregion e heL hhit
  · exact fun d hd ↦ hinside d (hsuffix d hd)
  · exact hfresh
  · exact hdistinct.2.1
  · exact hcap'

/-- Score a pair of actual active vertices appearing in the completed
fixed-stub depth scan. No stopping index has to be provided by the
choice of contact record. -/
theorem physicalDepthEntry_score_ge_of_members {inside active cut : Finset Vertex} (a : CutStub cut)
    (depth : CutLine) (region : Set Point) (base : Config) (x : ↥(inside ∩ active) → Pairing)
    (u : ExposedVertex inside active → ℝ) (cap : ℕ) (l r : ↥(inside ∩ active))
    (dl dr : Dart)
    (hl : dl ∈ depthFreshHeads depth region active (inside ∩ cut) cap
      (a.trace (fill (inside ∩ active) base x)))
    (hr : dr ∈ depthFreshHeads depth region active (inside ∩ cut) cap
      (a.trace (fill (inside ∩ active) base x)))
    (hL : dl.head = l.val) (hR : dr.head = r.val) :
    (u (.inl l) - u (.inl r)) ^ 2 ≤
      (depthScoreChargeAt base cut u cap (physicalDepthEntry a depth region base x)
        (completionColors (fill (inside ∩ active) base x))).score := by
  let η := fill (inside ∩ active) base x
  let L := depthFreshHeads depth region active (inside ∩ cut) cap (a.trace η)
  have hpos : 0 < L.length := List.length_pos_of_mem hl
  let n := L.length - 1
  have hlen : L.length = n + 1 := by dsimp [n]; omega
  obtain ⟨i,hi,hiL⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨j,hj,hjR⟩ := List.mem_iff_getElem.mp hr
  let i' : Fin (n+1) := ⟨i, hlen ▸ hi⟩
  let j' : Fin (n+1) := ⟨j, hlen ▸ hj⟩
  have h := physicalDepthEntry_pair_le_score a depth region base x u cap n hlen i' j'
  dsimp only at h
  -- The actual proofs of head membership are irrelevant to the label.
  convert h using 1
  · congr 2
    · exact congrArg (fun v : ↥(inside ∩ active) ↦ u (.inl v)) (Subtype.ext ((congrArg Dart.head hiL).trans hL).symm)
    · exact congrArg (fun v : ↥(inside ∩ active) ↦ u (.inl v)) (Subtype.ext ((congrArg Dart.head hjR).trans hR).symm)

end Lorentz.Transport

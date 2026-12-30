module

public import Lorentz.Transport.DepthOutputLaw
public import Lorentz.Transport.RetainedDepthRanks

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Surgery Network Network.ExposedWire Network.PhysicalEnergy
open scoped Classical

variable {inside active cut : Finset Vertex}

/-- An actual physical insertion's endpoint difference is paid by the
same two inward stub scores used by the measured output inverse. The
possible edge between the two depth hits is charged to its marked star. -/
theorem completedDepth_gap_le_registered_scores (stub : CutStub cut) (depth : CutLine)
    (region : Set Point) (geo : PhysicalEnergy.Geometry) (axis : Bool) (ω : Config)
    (cap : ℕ) (pre L post : List Dart) (first : Dart)
    (htrace : stub.trace ω = pre ++ L ++ post) (hfirst : L.head? = some first)
    (hfollow : TraceSegment.follows ω L)
    (hshallowPre : ∀ d ∈ pre, ¬ depth.Straddles d)
    (hshallowPost : ∀ d ∈ post, ¬ depth.Straddles d)
    (hcross : ∃ d ∈ L, depth.Straddles d)
    (hregion : ∀ d ∈ L, depth.Straddles d →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, depth.axis.coord (d.point t) = depth.level ∧ d.point t ∈ region)
    (hinside : ∀ d ∈ L, d.head ∈ inside ∩ cut ∧ d.tail ∈ inside ∩ cut)
    (hdisL : ∀ d ∈ activeArrivals active L, d.head ∉ ((activeArrivals active pre).map Dart.head).toFinset)
    (hdisR : ∀ d ∈ activeArrivals active (L.reverse.map Dart.reverse),
      d.head ∉ ((activeArrivals active (post.reverse.map Dart.reverse)).map Dart.head).toFinset)
    (hnodupL : ((activeArrivals active L).map Dart.head).Nodup)
    (hnodupR : ((activeArrivals active (L.reverse.map Dart.reverse)).map Dart.head).Nodup)
    (hcapL : (activeArrivals active L).length ≤ cap)
    (hcapR : (activeArrivals active (L.reverse.map Dart.reverse)).length ≤ cap)
    (lo hi : Fin L.length) (hlo : (L.get lo).head ∈ active) (hhi : (L.get hi).head ∈ active)
    (hbefore : ∀ k : Fin L.length, k < lo → (L.get k).head ∉ active)
    (hafter : ∀ k : Fin L.length, hi < k → (L.get k).head ∉ active) :
    let l : Active inside active := ⟨(L.get lo).head,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (hinside _ (List.get_mem _ _)).1).1,hlo⟩⟩
    let r : Active inside active := ⟨(L.get hi).head,Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp (hinside _ (List.get_mem _ _)).1).1,hhi⟩⟩
    let u := minimizer (active := active) geo axis ω
    (u (.inl (.inl l)) - u (.inl (.inl r))) ^ 2 ≤
      3 * (completedDepthStubScore inside active geo axis stub depth region cap ω +
        completedDepthStubScore inside active geo axis (reverseStub stub ω) depth region cap ω +
        ∑ k ∈ contactArcHeads inside active L, activeStar ω u k) := by
  intro l r u
  let base := depthReference (inside ∩ active) ω
  let p : ↥(inside ∩ active) → Pairing := fun x ↦ ω x.val
  have hfill : fill (inside ∩ active) base p = ω := fill_depthReference_self _ _
  have hagree (x : Vertex) (hx : x ∈ spliceInterior inside active) : base x = ω x :=
    fill_visible _ _ _ (fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp h).2)
  let u₀ := minimizer (inside := inside) (active := active) geo axis base
  have hU : u₀ = u := outputEnergy_minimizer_eq_of_visible hagree geo axis
  have hH (a : Active inside active) : activeStar base u₀ a = activeStar ω u a :=
    outputEnergy_activeStar_eq_of_visible hagree geo axis a
  have h := retainedDepth_gap_le_physical_scores stub depth region base p u₀ cap pre L post first
    (hfill.symm ▸ htrace) hfirst (hfill.symm ▸ hfollow) hshallowPre hshallowPost hcross hregion hinside
    hdisL hdisR hnodupL hnodupR hcapL hcapR lo hi hlo hhi hbefore hafter
  dsimp only at h
  rw [hfill] at h
  simp_rw [hH] at h
  unfold completedDepthStubScore
  change (u (.inl (.inl l)) - u (.inl (.inl r))) ^ 2 ≤
    3 * ((depthScoreChargeAt base cut (fun y ↦ u₀ (.inl y)) cap
        (physicalDepthEntry stub depth region base p) (completionColors (fill (inside ∩ active) base p))).score +
      (depthScoreChargeAt base cut (fun y ↦ u₀ (.inl y)) cap
        (physicalDepthEntry (reverseStub stub ω) depth region base p)
        (completionColors (fill (inside ∩ active) base p))).score +
      ∑ k ∈ contactArcHeads inside active L, activeStar ω u k)
  rw [hfill]
  simpa only [l,r,hU] using h

end Lorentz.Transport

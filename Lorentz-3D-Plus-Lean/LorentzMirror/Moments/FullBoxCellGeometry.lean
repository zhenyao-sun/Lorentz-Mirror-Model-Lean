import LorentzMirror.Moments.ActualFaceSliceCount

namespace LorentzMirror.Moments
open CutVolume CutVolume.RouteSection LorentzMirror.Retention LorentzMirror.Homogenization
open scoped Classical

variable {d B b top : ℕ} [NeZero B]

theorem physicalProfile_blank_straight (V : CutVolume d) (u : FairProfile V.sites V.cuts)
    (hu : validMarkedProfile V u) (x : Site d) (hx : sampleMark u.1 x = false) :
    profileEnvironment V.sites u.1 x = Matching.straight d := by
  by_cases hm : x ∈ V.sites
  · rw [profileEnvironment,dite_eq_left hm]
    simp only [sampleMark,dite_eq_left hm] at hx
    exact hu ⟨x,hm⟩ hx
  · simp [profileEnvironment,hm]

theorem fullBoxMomentCoreRule_badTop (anchor : Site d) (hb : 0 < b)
    (L K M : ℕ) (h : ℝ) (cut : CutSample (cellSites anchor (B*b^top))) :
    let sites := cellSites anchor (B*b^top)
    let V := sampleVolume sites cut
    ∀ u : FairProfile V.sites V.cuts,
      let base := sampledCellBase sites anchor B L K M h true (u.1,cut)
      ¬physicalTileGood b base top 0 →
        fullBoxMomentCoreRule anchor hb L K M h cut (fun i => (u.1 i).1) (observedActiveBits V u) = ∅ := by
  intro sites V u base hbad
  rw [fullBoxMomentCoreRule_observed anchor hb L K M h cut u]
  change V.retainedCore (profileEnvironment sites u.1) (sampleMark u.1)
    (frontierCorners anchor B b top base) _ = _
  ext x
  simp only [retainedCore, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨_,_,c,hc,_,_,_,_⟩
  simp [frontierCorners,hbad] at hc

namespace CutVolume

variable {V : CutVolume d} {ω : Environment d} {mark : Site d → Bool}
  (anchor : Site d) (hb : 0 < b) (L K M : ℕ) (h : ℝ)

/-- Both face comparison premises follow from the actual retained-cell
slice test, with identical constants at every hierarchy height. -/
theorem momentCellMeans_hasFaceLoss
    (hK : K < B) (transverse : Fin d → Fin d) (hne : ∀ i, transverse i ≠ i)
    (hh : 2 * (d : ℝ) < h) (blank : ∀ x, mark x = false → ω x = Matching.straight d)
    (hroot : physicalTileGood b (momentCellBase V ω mark anchor B L K M h) top 0) :
    (momentCellMeans anchor hb L K M h hK transverse hne hh blank hroot).HasFaceLoss
      (K * B^(d-2)) := by
  intro i a
  exact (momentCellMeans_localTest anchor hb L K M h hK transverse hne hh blank hroot i).faceLoss_le
    a (transverse a) (hne a).symm

end CutVolume
end LorentzMirror.Moments

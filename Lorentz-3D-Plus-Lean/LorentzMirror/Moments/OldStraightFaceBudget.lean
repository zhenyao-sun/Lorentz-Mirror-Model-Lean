import LorentzMirror.Moments.RestrictedJumpCharge

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} (V : CutVolume d) (ω : Environment d) (mark : Site d → Bool)
variable (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites)
local notation "core" => V.retainedCore ω mark corners hcell

/-- In the old uncut network, the charged intervals and face runs
are precisely certified straight routes in its restricted energy. -/
noncomputable def oldStraightFaceBudget (O : V.Orientation ω core)
    (u : V.Interior ω core → ℝ) (hcut : ∀ bond, V.cut bond = false) :
    V.FaceJumpBudget ω mark corners hcell u (oldStraightEnergy mark O u) where
  toLineJumpBudget :=
    { selected := OldSubnetworkEdge mark
      charge := oldStraightJumpCharge mark O u
      consecutive := fun c hc L hL N idx h =>
        V.oldStraightEdges_from_line_pair ω mark corners hcell c hc L hL N idx h hcut }
  shared := fun c L hc hc' hL hR l r hl hr leftBlank rightBlank blank =>
    V.oldStraightEdges_from_face_pair ω mark corners hcell c L hc hc' hL hR l r hl hr
      leftBlank rightBlank blank hcut
  boundary := fun c L hc hL side idx N hm hnext hblank blank hend =>
    V.oldStraightEdges_from_boundary ω mark corners hcell c L hc hL side idx N hm hnext hblank blank hend

end LorentzMirror.Moments.CutVolume

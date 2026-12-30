import LorentzMirror.Affine.RawErasedEdges
import LorentzMirror.Affine.ExteriorMultiplicity

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- Positive-direction coordinates across the two midpoint searches.
Every intermediate site is one of their two blank prefixes. -/
theorem midpoint_segment_position (a : Site d) (i : Fin d) (l j : ℕ) :
    raySite (midpointRay a i false l) (i, true) j =
      if j ≤ l then midpointRay a i false (l - j) else midpointRay a i true (j - (l + 1)) := by
  ext k
  by_cases hk : k = i
  · subst k
    by_cases hj : j ≤ l
    · rw [if_pos hj]
      simp [raySite, midpointRay_normal, Nat.cast_sub hj]
      omega
    · rw [if_neg hj]
      have hh : l + 1 ≤ j := by omega
      simp [raySite, midpointRay_normal, Nat.cast_sub hh]
      omega
  · by_cases hj : j ≤ l
    · simp [hj, raySite, hk, midpointRay, Port.displacement]
    · simp [hj, raySite, hk, midpointRay, Port.displacement]

/-- The first physical marks on the two sides of a midpoint form the
actual central tree link. Intermediate marks are ruled out by the two
blank prefixes; a cut on this bond or either half invalidates the link. -/
theorem midpoint_central_erased_trace (V : CutVolume d) (ω : Environment d)
    (erased : Finset (Site d)) (a : Site d) (i : Fin d) (l r : ℕ)
    (hvol : ∀ j ≤ l + 1 + r,
      raySite (midpointRay a i false l) (i, true) j ∈ V.sites)
    (hcut : ∀ j (hj : j < l + 1 + r),
      ¬V.IsTerminated (⟨raySite (midpointRay a i false l) (i, true) j, hvol j hj.le⟩, (i, true)))
    (hl : midpointRay a i false l ∈ erased) (hr : midpointRay a i true r ∈ erased)
    (hbl : ∀ j < l, midpointRay a i false j ∉ erased ∧
      ω (midpointRay a i false j) = Matching.straight d)
    (hbr : ∀ j < r, midpointRay a i true j ∉ erased ∧
      ω (midpointRay a i true j) = Matching.straight d) :
    ∃ (e : Affine.CutVolume.ErasedLink V ω erased) (xl xr : V.PortAt),
      e.val = .inl xl ∧ ((Affine.CutVolume.erasedAlternating V ω erased).opposite e).val = .inl xr ∧
      xl.1.val = midpointRay a i false l ∧ xr.1.val = midpointRay a i true r ∧
      xl.2 = (i, true) ∧ xr.2 = (i, false) ∧
      (Affine.CutVolume.erasedAlternating V ω erased).length e = l + 1 + r ∧
      ∃ z : V.PortAt, z.1.val = a ∧ z.2 = (i,true) ∧
        (Affine.CutVolume.erasedAlternating V ω erased).step^[l] e.val = .inl z := by
  let n := l + 1 + r
  let x (j : ℕ) := raySite (midpointRay a i false l) (i, true) j
  have hxl : x 0 = midpointRay a i false l := by
    unfold x
    rw [midpoint_segment_position, if_pos (Nat.zero_le _), Nat.sub_zero]
  have hxr : x n = midpointRay a i true r := by
    unfold x n
    rw [midpoint_segment_position, if_neg (by omega), Nat.add_sub_cancel_left]
  let pos (j : ℕ) : V.PortAt :=
    (⟨x (min j n), hvol _ (Nat.min_le_right _ _)⟩, (i, true))
  have he (j : ℕ) (hj : j ≤ n) : pos j = (⟨x j, hvol j hj⟩, (i, true)) := by
    simp [pos, Nat.min_eq_left hj]
  have hblank (j : ℕ) (hj : 0 < j) (hjn : j < n) :
      x j ∉ erased ∧ ω (x j) = Matching.straight d := by
    unfold x
    rw [midpoint_segment_position]
    split
    · exact hbl _ (by omega)
    · exact hbr _ (by dsimp [n] at hjn; omega)
  obtain ⟨e,he₁,he₂,hN,htrace⟩ := Affine.CutVolume.straight_erased_link_trace V ω erased pos (show 0 < n by dsimp [n]; omega)
    (by rw [he _ (Nat.zero_le _)]; change x 0 ∈ erased; rwa [hxl])
    (by rw [he _ le_rfl]; change x n ∈ erased; rwa [hxr])
    (fun j hj => by rw [he _ hj, he _ hj.le]; exact raySite_step _ _ _)
    (fun j hj => by rw [he _ hj, he _ hj.le])
    (fun j hj => by rw [he _ hj.le]; exact hcut j hj)
    (fun j hj hjn => by rw [he _ hjn.le]; exact hblank j hj hjn)
  have hlN : l < n := by dsimp [n]; omega
  refine ⟨e,pos 0,((pos n).1, (pos n).2.opposite),he₁,he₂,?_,?_,rfl,rfl,hN,
    pos l,?_,rfl,htrace l hlN⟩
  · rw [he _ (Nat.zero_le _)]; exact hxl
  · rw [he _ le_rfl]; exact hxr
  · rw [he _ hlN.le]
    change x l = a
    unfold x
    rw [midpoint_segment_position,if_pos le_rfl,Nat.sub_self]
    funext k
    simp [midpointRay,raySite]

theorem midpoint_central_erased_route (V : CutVolume d) (ω : Environment d)
    (erased : Finset (Site d)) (a : Site d) (i : Fin d) (l r : ℕ)
    (hvol : ∀ j ≤ l + 1 + r,
      raySite (midpointRay a i false l) (i, true) j ∈ V.sites)
    (hcut : ∀ j (hj : j < l + 1 + r),
      ¬V.IsTerminated (⟨raySite (midpointRay a i false l) (i, true) j, hvol j hj.le⟩, (i, true)))
    (hl : midpointRay a i false l ∈ erased) (hr : midpointRay a i true r ∈ erased)
    (hbl : ∀ j < l, midpointRay a i false j ∉ erased ∧
      ω (midpointRay a i false j) = Matching.straight d)
    (hbr : ∀ j < r, midpointRay a i true j ∉ erased ∧
      ω (midpointRay a i true j) = Matching.straight d) :
    ∃ (xl xr : V.PortAt), xl.1.val = midpointRay a i false l ∧
      xr.1.val = midpointRay a i true r ∧ xl.2 = (i, true) ∧ xr.2 = (i, false) ∧
      ErasedRoute V ω erased xl xr := by
  obtain ⟨e,xl,xr,he₁,he₂,hl',hr',hdl,hdr,_,_⟩ :=
    midpoint_central_erased_trace V ω erased a i l r hvol hcut hl hr hbl hbr
  exact ⟨xl,xr,hl',hr',hdl,hdr,e,he₁,he₂⟩

end LorentzMirror.Affine.Raw

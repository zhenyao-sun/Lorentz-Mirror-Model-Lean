import LorentzMirror.Homogenization.RareRoot.AnchorCellRoutes
import LorentzMirror.Homogenization.RareRoot.AxialFaceRoutes

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume

variable {b : ℕ}

/-- The original anchor construction gives an actual physical retained
jump route in a containing uncut volume. The grid walk uses the
source's retained two-ancestor patch. -/
theorem zeroCutAnchor_nearby_axialCoreReachable {n B : ℕ} [NeZero B] (hb : 3 ≤ b)
    (L M K slope : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hslope : 0 < slope)
    (mark : Site (n+3) → Bool) (ω : Environment (n+3))
    (hstraight : ∀ x, mark x = false → ω x = Matching.straight (n+3))
    (digits : Fin (n+3) → ℕ → Fin b) (q : Site (n+3)) (i : Fin (n+3))
    (m₁ m₂ : ℕ) (a₁ a₂ : Site (n+3))
    (V : CutVolume (n+3)) (hcut : ∀ a : PhysicalBond (n+3), V.cut a = false)
    (corners : Finset (Site (n+3))) (hcell : ∀ c ∈ corners, cellSites c B ⊆ V.sites) :
    let r := q + Port.displacement (i,true)
    let base := zeroCutMarkedGridBase (B := B) L M K slope mark ω
    let good := goodAt (L := fun _ => Site (n+3)) (alignedTileChildren digits) base
    (∀ k ≥ m₁, good k (alignedAncestor digits q k)) →
    (∀ k ≥ m₂, good k (alignedAncestor digits r k)) →
    a₁ ∈ zeroCutAnchorCandidates (B := B) L M K slope mark ω digits m₁
        (alignedAncestor digits q m₁) →
    a₂ ∈ zeroCutAnchorCandidates (B := B) L M K slope mark ω digits m₂
        (alignedAncestor digits r m₂) →
    let J := max m₁ m₂
    let t := tileOrigin digits 0 J
    let x := physicalAncestor b (q + t) J
    let y := physicalAncestor b (r + t) J
    let P (z : Site (n+3)) := base (z-t)
    let region := physicalTileFrontier b J P {x,y} J
    (∀ z ∈ region, gridCellCorner B (z-t) ∈ corners) →
    Relation.ReflTransGen (axialCoreStep V ω (V.retainedCore ω mark corners hcell) mark) a₁ a₂ := by
  intro r base good hq hr ha₁ ha₂ J t x y P region hrooms
  obtain ⟨hbase,s,u,path,hs,hu,_,_⟩ :=
    zeroCutAnchor_nearby_cell_path hb L K M slope mark ω digits q i m₁ m₂ a₁ a₂ hq hr ha₁ ha₂
  have hact : ∀ a, Nonreturning ω a → Active ω (keptBonds V.sites V.cuts) a :=
    fun _ => active_of_nonreturning ω (keptBonds_finite _ _)
  have hg (z : Site (n+3)) (hz : z ∈ region) :
      MarkedCellGood B L M K slope mark V.sites (gridCellCorner B (z-t))
        (Active ω (keptBonds V.sites V.cuts)) := by
    apply markedCellGood_mono L M K slope mark _ _ hact (hbase z hz).1
    rw [Finset.inter_self]
    exact Finset.inter_subset_right
  have hb' : 0 < b := by omega
  have h₁ := zeroCutAnchorCandidates_subset_core (B := B) L M K slope mark ω digits hb' q m₁ hq ha₁
  have h₂ := zeroCutAnchorCandidates_subset_core (B := B) L M K slope mark ω digits hb' r m₂ hr ha₂
  have hto {a : Site (n+3)} (h :
      completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B a)) a (Nonreturning ω)) :
      completeLineAtSite (B := B) (gridCellCorner B (gridCellIndex B a)) a
        (Active ω (keptBonds V.sites V.cuts)) := by
    obtain ⟨line,k,hk,hl⟩ := h
    exact ⟨line,k,hk,fun j s => hact _ (hl j s)⟩
  have h₁' := hto h₁.2.2
  have h₂' := hto h₂.2.2
  have hs' : s.val - t = gridCellIndex B a₁ := by rw [hs,add_sub_cancel_right]
  have hu' : u.val - t = gridCellIndex B a₂ := by rw [hu,add_sub_cancel_right]
  exact retainedGridWalk_axialCoreReachable V ω mark corners hcell L M K slope
    hcap hsize hslope hstraight hcut region t hrooms hg path a₁ a₂ h₁.1 h₂.1
    (hs'.symm ▸ h₁') (hu'.symm ▸ h₂')

end LorentzMirror.Homogenization

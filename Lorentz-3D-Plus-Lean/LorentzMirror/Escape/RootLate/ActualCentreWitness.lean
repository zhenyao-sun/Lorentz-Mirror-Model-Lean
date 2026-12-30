import LorentzMirror.Escape.RootLate.ActualFaceExterior
import LorentzMirror.Escape.RootLate.ActualRootTile
import LorentzMirror.Moments.PhysicalFaceDensity

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open MeasureTheory ProbabilityTheory
open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open scoped Classical BigOperators ENNReal

set_option maxHeartbeats 800000 in
/-- Half mass on the original good exterior for the actual centre
cell in the uncut finite tile. The face ports are the complete lines
of the base tests, and their opposite endpoints are in the same top
tile, independently of the fair signs. -/
theorem centreTile_goodExterior_half {n width : ℕ} [NeZero width]
    (b H : ℕ) (hb : 3 ≤ b) (hH : 0 < H) (base : Site (n+3) → Prop)
    (hroot : physicalTileGood b base H 0)
    (hchain : ∀ j < H, physicalTileGood b base j
      ((tileParent b)^[j] (fun _ : Fin (n+3) => (b : ℤ)^H/2)))
    {V : CutVolume (n+3)} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond (n+3))))
    (hcut : ∀ e, V.cut e = false) {mark : Site (n+3) → Bool}
    (flags : ↥V.sites → Bool) (known : ↥V.sites → Port (n+3) → Option (Port (n+3)))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width
      (physicalTileFrontier b H base {0} H))
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hvol : V.sites = rootTileSites b H width X.origin 0)
    (loss : ℕ) (hLoss : X.HasFaceLoss loss)
    (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h)
    (hw : β*(width : ℝ)^(n+2) ≤ (width^(n+2)-2*loss : ℕ))
    (expand : X.Expands h)
    (p κ D : ℝ) (hp : 0 < p) (hκ : 0 < κ)
    (Q : LongRootBox (n+3) width)
    (hbox : Q.keep = (↑V.sites : Set (Site (n+3))))
    (hcentre : Q.low = scaledCellCorner X.origin width (fun _ => (b : ℤ)^H/2))
    (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0)
    (hκD : 8*(Fintype.card (Port (n+3)):ℝ)*κ*D ≤ 1) :
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    let L := (4 * max S 1) * ((8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * (M/(width:ℝ)^(n+2)))
    η < 1 → L ≤ D*(p*width)/(width:ℝ)^(n+2) →
    let outside := V.sites \ gridRegion Q.low Q.sign width
    (1/2 : ℝ≥0∞) ≤ (fairProfileLaw V.sites ∅ p)[
      {u | outside.restrict (profileEnvironment V.sites u.1) ∈ goodRootExteriorReports Q V.sites p κ} |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))] := by
  intro η S L hη hscale
  let axis : Fin (n+3) := 0
  let center : Site (n+3) := fun _ => (b : ℤ)^H/2
  let ghost : Site (n+3) := Port.displacement (axis,true)
  have hstep : axisStep 0 ghost axis := by
    exact ⟨by simp [ghost,Port.displacement], fun j hj => by simp [ghost,Port.displacement,hj]⟩
  have hances := centreTile_neighbor_ancestor (d := n+3) hb hH (axis, true)
  let x : ↥(physicalTileFrontier b H base {0} H) :=
    ⟨center, mem_retained_root_frontier_of_ancestors (by omega) base 0 center hances.1 hchain⟩
  let K : ℝ := (width^(n+2)-2*loss : ℕ)
  have hw' : (0 : ℝ) < width := Nat.cast_pos.mpr (NeZero.pos width)
  have hK : 0 < K := (mul_pos hβ (pow_pos hw' _)).trans_le hw
  have hshared i j a : K ≤ (X.sharedPorts i j a).card := by
    dsimp only [K]
    exact_mod_cast (show width^(n+2)-2*loss ≤ (X.sharedPorts i j a).card by
      simpa only [show n+3-1 = n+2 by omega] using X.sharedPorts_of_faceLoss hLoss i j a)
  have houter i a : K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val))
      (X.inside i) a).card := by
    dsimp only [K]
    exact_mod_cast (show width^(n+2)-2*loss ≤ (V.completeFacePorts
      (B.extendField (B.complete A.val J.val)) (X.inside i) a).card by
      simpa only [show n+3-1 = n+2 by omega] using X.outerPorts_of_faceLoss hLoss i a)
  have hcount : 0 < Fintype.card (X.CompleteFace x axis) := by
    rw [Fintype.card_coe]
    exact_mod_cast hK.trans_le (houter x axis)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨k, hthreshold, hratio⟩ := centreFace_pathThreshold (n+3) width p L D κ hp
    (NeZero.pos width) hL hκ (by simpa only [show n+3-1 = n+2 by omega] using hscale) hκD
  apply X.goodExterior_half_of_interior_completeFace B hcut flags known hW A J hmark hknown
    x axis true hcount hp L κ hL k Q (by omega) hbox ?_ ?_ hpos hthreshold ?_ hratio
  · change cellSites (scaledCellCorner X.origin width center) width ⊆ _
    rw [hcentre, cellSites_eq_gridRegion _ Q.sign]
  · intro y hy
    exact hvol ▸ (neighborCell_subset_rootTileSites (by omega) width X.origin 0 center axis true hances.2 hy)
  · exact centreCompleteFace_dual b n H hb base 0 ghost axis hroot hstep x B hcut flags known
      hW A J X hmark hknown
      (fun z hz => (mem_rootTileSites_iff (by omega) H width X.origin 0 z).mp (hvol ▸ hz))
      K hK (fun i j a _ => hshared i j a) (fun i v _ => houter i v.1)
      (fun _ => axis) true (fun i => houter i axis) M h α β hM hmarks hα hβ hh hw expand hη

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

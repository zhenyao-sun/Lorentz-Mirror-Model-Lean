import LorentzMirror.Escape.RootLate.ActualLevelMass
import LorentzMirror.Escape.RootLate.ActualWeightedFaceCount
import LorentzMirror.Moments.PhysicalFaceDensity

namespace LorentzMirror.Moments.CutVolume.PhysicalCellMeans

open LorentzMirror.Retention LorentzMirror.Escape.RootLate
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

set_option maxHeartbeats 750000 in
/-- On the actual centre level-j tile, the face dual gives the literal
finite path count on every positive fair inactive slice. The
denominator is one because the retained descendants split a unit mass
and each complete face averages its own ports. -/
theorem centreLevel_inactiveSlice_pathCount {n width : ℕ} [NeZero width]
    (b j above : ℕ) (hb : 3 ≤ b) (ha : 0 < above) (base : Site (n+3) → Prop)
    (hroot : physicalTileGood b base (j+above) 0)
    (center : ↥(physicalTileFrontier b (j+above) base {0} above))
    (hc : center.val = (fun _ => (b : ℤ)^above/2))
    {V : CutVolume (n+3)} (B : BoxOrientation V.sites (∅ : Set (PhysicalBond (n+3))))
    (hcut : ∀ e, V.cut e = false) {mark : Site (n+3) → Bool}
    (flags : ↥V.sites → Bool) (known : ↥V.sites → Port (n+3) → Option (Port (n+3)))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (X : PhysicalCellMeans V (B.extendField (B.complete A.val J.val)) mark width
      (physicalTileFrontier b (j+above) base {0} (j+above)))
    (hmark : ∀ i : ↥V.sites, flags i = mark i.val)
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (hvol : V.sites = rootTileSites b (j+above) width X.origin 0)
    (loss : ℕ) (hLoss : X.HasFaceLoss loss)
    (M h α β : ℝ) (hM : 1 ≤ M) (hmarks : (X.maxMarks : ℝ)+1 ≤ M)
    (hα : 0 < α) (hβ : 0 < β) (hh : α*M ≤ h)
    (hw : β*(width : ℝ)^(n+2) ≤ (width^(n+2)-2*loss : ℕ))
    (expand : X.Expands h)
    (p : ℝ) (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0)
    (k : ℕ) :
    let gap := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let S := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt gap)+1)^2
    let L := (2 * max S 1) * ((8*(100+1280*((n+3 : ℕ):ℝ)^2/α^2)/β) * (M/(width:ℝ)^(n+2))) *
      (gap^j + 1/((b^(n+3)-1 : ℕ):ℝ)^j)
    let sites := rootTileSites b j width X.origin center.val
    gap < 1 →
      ((fairProfileLaw V.sites ∅ p)[
        {v | ¬ ObservesPaths (profileEnvironment V.sites v.1) (keptBonds V.sites ∅)
          (touchingObservation sites) (k+1)} |
        (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))]).toReal ≤ 4*L*k := by
  intro gap S L sites hgap
  let axis : Fin (n+3) := 0
  let ghost : Site (n+3) := Port.displacement (axis,true)
  let good := groundAugmentedGood b (j+above) ghost base
  let cells := physicalTileFrontier b j good {center.val} j
  let real := physicalTileFrontier b (j+above) base {0} (j+above)
  let mass := physicalTileMass b j good center.val j
  have hb' : 0 < b := by omega
  have hstep : axisStep 0 ghost axis :=
    ⟨by simp [ghost,Port.displacement], fun z hz => by simp [ghost,Port.displacement,hz]⟩
  have hne : (0 : Site (n+3)) ≠ ghost := fun he => by
    have hh := congrFun he axis
    simp [ghost,Port.displacement] at hh
  obtain ⟨hs, hzero⟩ := retainedLevelFace_mass_support hb' base 0 ghost hne center
  let owner : ↥cells ↪ real := ⟨fun i => ⟨i.val, hs i.property⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun y : ↥real => y.val) he)⟩
  have hcenter : physicalTileGood b good j center.val := by
    have htop : physicalTileGood b good (j+above) 0 :=
      groundAugmentedGood_roots hb' base 0 ghost hroot 0 (by simp)
    have hx : center.val ∈ physicalTileFrontier b (j+above) good {0} above :=
      physicalTileFrontier_mono_base hb' (fun _ hh => Or.inl hh) {0} above center.property
    simpa only [Nat.add_sub_cancel] using
      physicalTileFrontier_good hb' good {0} (by simpa using htop) above (by omega) center.val hx
  have hsize : 3 ≤ b^(n+3) := hb.trans (by
    simpa using Nat.pow_le_pow_right hb' (show 1 ≤ n+3 by omega))
  have hnorm : ∑ x : ↥cells, mass x.val = 1 :=
    physicalTileMass_sum_on_frontier hb' hsize good center.val hcenter j
  let K : ℝ := (width^(n+2)-2*loss : ℕ)
  have hw' : (0 : ℝ) < width := Nat.cast_pos.mpr (NeZero.pos width)
  have hK : 0 < K := (mul_pos hβ (pow_pos hw' _)).trans_le hw
  have hshared i i' a : K ≤ (X.sharedPorts i i' a).card := by
    dsimp only [K]
    exact_mod_cast (show width^(n+2)-2*loss ≤ (X.sharedPorts i i' a).card by
      simpa only [show n+3-1 = n+2 by omega] using X.sharedPorts_of_faceLoss hLoss i i' a)
  have houter i a : K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val))
      (X.inside i) a).card := by
    dsimp only [K]
    exact_mod_cast (show width^(n+2)-2*loss ≤ (V.completeFacePorts
      (B.extendField (B.complete A.val J.val)) (X.inside i) a).card by
      simpa only [show n+3-1 = n+2 by omega] using X.outerPorts_of_faceLoss hLoss i a)
  have hcount (i : ↥cells) : 0 < Fintype.card (X.CompleteFace (owner i) axis) := by
    rw [Fintype.card_coe]
    exact_mod_cast hK.trans_le (houter (owner i) axis)
  have hrestrict (f : real → ℝ) :
      ∑ i : real, mass i.val * f i = ∑ i : ↥cells, mass i.val * f (owner i) := by
    let F (z : Site (n+3)) := if hz : z ∈ real then mass z * f ⟨z,hz⟩ else 0
    have he : ∑ z ∈ cells, F z = ∑ z ∈ real, F z := by
      apply Finset.sum_subset hs
      intro z hz hnot
      change (if hz : z ∈ real then mass z * f ⟨z,hz⟩ else 0) = 0
      rw [dite_eq_left hz, show mass z = 0 from hzero z hnot, zero_mul]
    rw [Finset.sum_subtype cells (fun _ => Iff.rfl), Finset.sum_subtype real (fun _ => Iff.rfl)] at he
    have hf (i : real) : F i.val = mass i.val * f i := dite_eq_left i.property
    have hg (i : ↥cells) : F i.val = mass i.val * f (owner i) := dite_eq_left (hs i.property)
    simpa only [hf,hg] using he.symm
  have hL : 0 ≤ L := by
    dsimp only [L,gap]
    positivity
  have hcontact (i : ↥cells) (a : X.CompleteFace (owner i) axis) :
      let q := B.travel (X.completeFaceContact B hcut flags known hW A J hmark hknown a true).val
      physicalBond q ∈ keptBonds V.sites ∅ ∧ q ∈ touchingObservation sites := by
    have hidx : (tileParent b)^[j] i.val = center.val :=
      Finset.mem_singleton.mp ((mem_fullTileSupport_iff hb' {center.val} j i.val).mp
        (physicalTileFrontier_subset_full hb' good (fun _ => id) j i.property))
    rw [show sites = rootTileSites b j width X.origin (fun _ => (b : ℤ)^above/2) from
      congrArg (rootTileSites b j width X.origin) hc]
    exact X.levelCompleteFace_kept_and_touches B hcut flags known hW A J hmark hknown
      hb ha (by rwa [Nat.add_comm above j]) a true (hidx.trans hc)
  apply X.inactiveSlice_few_weighted_completeFaces B hcut flags known hW A J hmark hknown
    owner (fun _ => axis) true (fun i => mass i.val)
    (fun i => physicalTileMass_nonneg b j good center.val j i.val) hnorm hcount p hpos sites L k hL
    ?_ (fun i a => (hcontact i a).1) (fun i a => (hcontact i a).2)
  intro u
  have hd := retainedCompleteFace_dual b n j above hb base 0 ghost axis hroot hstep center
    B hcut flags known hW A J X hmark hknown
    (fun z hz => (mem_rootTileSites_iff hb' (j+above) width X.origin 0 z).mp (hvol ▸ hz))
    K hK (fun i i' a _ => hshared i i' a) (fun i v _ => houter i v.1)
    (fun _ => axis) true (fun i => houter i axis) M h α β hM hmarks hα hβ hh hw expand hgap u
  let f (q : real) := X.completeFaceAverage B hcut flags known hW A J hmark hknown q axis true u
  change (∑ z : real, mass z.val * f z)^2 ≤ L * _ at hd
  rw [hrestrict f] at hd
  exact hd

end LorentzMirror.Moments.CutVolume.PhysicalCellMeans

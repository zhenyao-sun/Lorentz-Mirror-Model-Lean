import LorentzMirror.Affine.OriginalDefectBudget
import LorentzMirror.Moments.FullBoxWitnessTransfer

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section

private theorem markedLineSites_card_eq_lineMarks {d B : ℕ} (c : Site d)
    (L : CellLine d B) (mark : Site d → Bool) :
    (markedLineSites mark L c).card = (lineMarks (c := c) L mark).card := by
  let e : Fin B ↪ Site d := ⟨L.site c,L.site_injective c⟩
  have h : markedLineSites mark L c = (lineMarks (c := c) L mark).map e := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_map.mpr ⟨k,(mem_lineMarks L mark k).mpr hx,rfl⟩
    · intro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,
        (mem_lineMarks L mark k).mp hk⟩
  rw [h,Finset.card_map]

/-- The original expected defect count in a specified full-box cell.
The short loss is the actual slice and line cap. The complement is
paid only by the probability that the cell is absent from the real
hierarchy. -/
theorem fullBox_expectedDefects_of_witness {d B b top : ℕ} [NeZero B] [Nontrivial (Fin d)]
    (haxis : Nonempty (Fin d)) (anchor : Site d) (p : ℝ) (rate : I) (htop : 0 < top)
    (hb : 0 < b) (L K M : ℕ) (h κ : ℝ)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (x : FullBottom b top ({0} : Finset (Site d))) :
    let sites := cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L K M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    let c := tileLower anchor B x.val
    (∫ z, physicalCellDefects corners inside c z ∂markedFiniteLaw sites p rate) ≤
      (d*(K*B^(d-2))*L : ℕ) + (2*Real.exp (-κ)) * ((cellSites c B).card : ℝ) := by
  intro sites base corners inside c
  let ν := markedFiniteLaw sites p rate
  let bad := (cellDefectGood corners inside c K L)ᶜ
  let old (z : MarkedSample sites × CutSample sites) := uncutCellBase sites anchor B L K M h z.1
  let good z i := physicalTileGood b (old z) i ((tileParent b)^[i] x.val)
  let out := {z | ¬∀ i ∈ Finset.Icc 0 top, good z i}
  let : IsProbabilityMeasure ν := by unfold ν markedFiniteLaw; infer_instance
  have hbad : bad ⊆ out := by
    intro z hz hall
    have hmono := goodAt_mono (L := fun _ => Site d) (fun _ => physicalChildren b)
      (sampledCellBase_mono sites anchor B L K M h z true)
    have hlevel (i : ℕ) (hi : i ≤ top) :
        physicalTileGood b (base z) i ((tileParent b)^[i] x.val) :=
      hmono i _ (hall i (Finset.mem_Icc.mpr ⟨Nat.zero_le _,hi⟩))
    have hx : x.val ∈ physicalTileFrontier b top (base z) {0} top :=
      (mem_physicalTileFrontier_chain hb (base z) {0} top le_rfl x.val).mpr
        ⟨x.property, fun i hi => by simpa using hlevel i hi.le⟩
    have hcell : base z x.val := by
      simpa [physicalTileGood,goodAt] using hlevel 0 (Nat.zero_le _)
    obtain ⟨hinside,hlocal⟩ := hcell
    have htt : (tileParent b)^[top] x.val = 0 := Finset.mem_singleton.mp x.property
    have ht : physicalTileGood b (base z) top 0 := htt ▸ hlevel top le_rfl
    have hcorner : c ∈ corners z := by
      dsimp only [corners,c]
      rw [frontierCorners_of_good ht]
      exact Finset.mem_image_of_mem _ hx
    apply hz
    refine ⟨hcorner,?_,?_⟩
    · intro axis tangent hne line hl
      have hp : axis ≠ line.axis := fun h => hne (h.trans hl)
      have hh := hlocal.slices line axis hp
      simp only [actualCompleteLines,Finset.mem_filter,Finset.mem_univ,true_and,hl] at hh
      exact hh
    · intro line
      rw [markedLineSites_card_eq_lineMarks]
      exact hlocal.lineCap line
  have ho : ν.real out ≤ 2 * Real.exp (-κ) := by
    let r := ENNReal.ofReal (Real.exp (-κ))
    have hw (i : ℕ) (hi : i ∈ Finset.Icc 0 top) :
        ν {z | ¬ good z i ∧ ∀ j ∈ Finset.Icc 0 top, i < j → good z j} ≤ r^(2^i) := by
      have he : {z | ¬ good z i ∧ ∀ j ∈ Finset.Icc 0 top, i < j → good z j} =
          Prod.fst ⁻¹' highestBadOnChain (b := b) (top := top)
            (uncutCellBase sites anchor B L K M h) 0 x.val i := by
        ext z
        simp [highestBadOnChain,good,old]
      rw [he,markedFiniteLaw_uncut_event]
      simpa using w 0 x.val (Nat.zero_le _) (Finset.mem_singleton.mp x.property) i (by simpa using hi)
    have hh := measure_not_retained_le_two_mul ν good (bottom := 0) (top := top) hκ hw
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    simpa only [out,r, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using hh
  have hb' : ν.real bad ≤ 2*Real.exp (-κ) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hbad)).trans ho
  exact (originalLaw_cellDefects_le_bad_mass corners inside c K L haxis p rate).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _)) _)

/-- Divide the actual cell budget by its marked intensity. The slice
loss costs at most (2dζ); the nonretention contribution keeps its
original exponential divided only by p. -/
theorem fullBox_normalizedDefects_of_witness {d B b top : ℕ} [NeZero B] [Nontrivial (Fin d)]
    (hd : 2 ≤ d) (haxis : Nonempty (Fin d)) (anchor : Site d) (p : ℝ) (hp : 0 < p)
    (rate : I) (htop : 0 < top) (hb : 0 < b) (L K M : ℕ) (h κ ζ : ℝ)
    (hL : (L : ℝ) ≤ 2*p*B) (hK : (K : ℝ) ≤ ζ*B)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (x : FullBottom b top ({0} : Finset (Site d))) :
    let sites := cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L K M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    (∫ z, physicalCellDefects corners inside (tileLower anchor B x.val) z
      ∂markedFiniteLaw sites p rate) / (p*(B : ℝ)^d) ≤
      2*(d : ℝ)*ζ + 2*Real.exp (-κ)/p := by
  intro sites base corners inside
  let c := tileLower anchor B x.val
  have card : (cellSites c B).card = B^d := by
    unfold cellSites
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b he
      funext i
      have hi := congrFun he i
      apply Fin.ext
      exact_mod_cast add_left_cancel hi
  have hB : 0 < (B : ℝ) := by exact_mod_cast NeZero.pos B
  apply (div_le_iff₀ (by positivity : 0 < p*(B : ℝ)^d)).mpr
  apply (fullBox_expectedDefects_of_witness haxis anchor p rate htop hb L K M h κ hκ w x).trans
  rw [card]
  push_cast
  have hζ : 0 ≤ ζ := nonneg_of_mul_nonneg_left
    ((show (0 : ℝ) ≤ K by positivity).trans hK) hB
  have hs : (d : ℝ)*((K : ℝ)*B^(d-2))*L ≤ (2*(d : ℝ)*ζ)*(p*(B : ℝ)^d) := by
    calc
      _ ≤ (d : ℝ)*((ζ*B)*B^(d-2))*(2*p*B) := by gcongr
      _ = _ := by
        rw [show d = (d-2)+2 by omega, pow_add, pow_two]
        have hsub : d - 2 + 2 - 2 = d - 2 := by omega
        rw [hsub]
        ring
  refine (add_le_add_left hs _).trans_eq ?_
  field_simp

end
end LorentzMirror.Affine.Raw

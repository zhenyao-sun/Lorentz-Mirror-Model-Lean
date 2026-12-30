import LorentzMirror.Escape.Retention.ClippedProbeExpansionScale

namespace LorentzMirror.Retention.ClippedProbeScale

open Filter MeasureTheory ProbabilityTheory LorentzMirror.Moments
open scoped Classical Topology ENNReal ProbabilityTheory

local instance (p : ℝ) : NeZero (box p) := ⟨by
  obtain ⟨n,hn⟩ := odd_box p
  omega⟩

/-- The actual original posterior has an exponentially small local
superset-expansion exception. The slice quota comes from the second
goodness test and the mark cap is included in the event. -/
theorem actualMarkedContact_superset_failure_eventually (d : ℕ) (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (V : CutVolume d) (corner : Site d) (hcell : CutVolume.cellSites corner (box p) ⊆ V.sites)
        (ω : Environment d),
        let B := box p
        let K := expansionSliceQuota p
        let M := lineMarkQuota p
        let complete := V.actualCompleteLines corner hcell ω
        (∀ l : CutVolume.CellLine d B, ∀ j : Fin d, j ≠ l.axis →
          (Finset.univ.filter (fun k : Fin B =>
            CutVolume.CellLine.atOffset j (Function.update l.base l.axis k) ∉ complete)).card ≤ K) →
        cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
          {z | (∀ l ∈ complete, (Finset.univ.filter (fun k : Fin B =>
            (z (V.cellOffsetSite corner hcell (Function.update l.base l.axis k))).1 = true)).card ≤ M) ∧
            ∃ U S : Finset (CutVolume.CellLine d B), complete ⊆ U ∧ S ⊆ U ∧ 2*S.card ≤ U.card ∧
              ((contactsCut (V.physicalMarkedContacts corner hcell z) CutVolume.CellLine.fullContactTail
                CutVolume.CellLine.fullContactHead U S).card:ℝ) < c*p*(B:ℝ)*S.card} ≤
          ENNReal.ofReal (Real.exp (-c*p*(B:ℝ))) := by
  obtain ⟨c,hc,hsc⟩ := expansion_scales_eventually d hd
  refine ⟨c,hc,?_⟩
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    logDensity_tendsto.eventually (eventually_ge_atTop (2:ℝ)),hsc]
    with p hp hp1 hh hs V corner hcell ω B K M complete hslice
  change 0 < p at hp
  let L := expansionBlockLength d p
  let A := CutVolume.expansionBlocksPerLine d B L
  let H := A/2
  obtain ⟨hL,hsmall,hblank,hA,htail,hcoeff⟩ := hs
  have hbudget := CutVolume.expansionBlocksPerLine_budget
    (d := d) (B := B) (K := K) (L := L) (by omega) hsmall
  have hsmall' : 2*(4+8*(d:ℝ)^2)*((2*d*K:ℕ):ℝ) ≤ B := by exact_mod_cast hsmall
  have hblock' : 2*(4+8*(d:ℝ)^2)*((d*d*(A*L):ℕ):ℝ) ≤ B := by exact_mod_cast hbudget.1
  have hcard : complete.card ≤ d*B^(d-1) := by
    calc
      _ ≤ Fintype.card (CutVolume.CellLine d B) := Finset.card_le_univ complete
      _ = _ := CutVolume.card_cellLine (show 0 < d by omega)
  have hA' : (complete.card:ℝ≥0∞)*((2:ℝ≥0∞)⁻¹)^A ≤ (2:ℝ≥0∞)⁻¹ := by
    exact (show (complete.card:ℝ≥0∞)*((2:ℝ≥0∞)⁻¹)^A ≤
      ((d*B^(d-1):ℕ):ℝ≥0∞)*((2:ℝ≥0∞)⁻¹)^A by gcongr).trans hA
  have hpos : 0 < density p := by rwa [density_of_mem ⟨hp.le,hp1.2.le⟩]
  have ht := V.actualMarkedContact_superset_failure_cond corner hcell ω (by omega) p hpos K L A M hL
    (fun l => CutVolume.transverseAxis (by omega) l.axis)
    (fun l => CutVolume.transverseAxis_ne (by omega) l.axis)
    hslice hsmall' hblock' hbudget.2 hblank hA'
  refine (measure_mono ?_).trans (ht.trans ?_)
  · rintro z ⟨hm,U,S,hU,hS,hhalf,hbad⟩
    refine ⟨hm,U,S,hU,hS,hhalf,?_⟩
    have hden : 0 < 2*(H:ℝ)+(d*M:ℕ) := by
      have hh' : 2 ≤ logDensity p := hh
      have hm : 1 ≤ 2*p*(B:ℝ) := by
        have h := (box_mul_bounds hp).1
        have hh₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh' 4
        norm_num at hh₄
        change logDensity p^4 ≤ p*(B:ℝ) at h
        linarith
      have hM : 1 ≤ M := by
        change 1 ≤ ⌊2*p*(B:ℝ)⌋₊
        exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hm)
      have hdM : 0 < d*M := Nat.mul_pos (by omega) (by omega)
      have hhden : 0 < ((d*M:ℕ):ℝ) := Nat.cast_pos.mpr hdM
      positivity
    have hbmul := mul_lt_mul_of_pos_left hbad hden
    have he := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg (α := ℝ) S.card)
    nlinarith only [hbmul,he]
  · calc
      _ ≤ (12*((d*B^(d-1):ℕ):ℝ≥0∞))*((2:ℝ≥0∞)⁻¹)^A := by
        have hh : (complete.card:ℝ≥0∞) ≤ ((d*B^(d-1):ℕ):ℝ≥0∞) := by exact_mod_cast hcard
        have he := add_le_add (show 8*(complete.card:ℝ≥0∞) ≤ 8*((d*B^(d-1):ℕ):ℝ≥0∞) by gcongr)
          (le_refl (4*((d*B^(d-1):ℕ):ℝ≥0∞)))
        rw [← add_mul,show (8:ℝ≥0∞)+4 = 12 by norm_num] at he
        rw [CutVolume.card_cellLine (B := B) (show 0 < d by omega)]
        gcongr
      _ ≤ _ := htail

end LorentzMirror.Retention.ClippedProbeScale

import LorentzMirror.Moments.FullBoxHeatComparison
import LorentzMirror.Moments.ReportHeatTraceTransfer

namespace LorentzMirror.Moments

open CutVolume LorentzMirror.Retention LorentzMirror.Homogenization MeasureTheory DirectedNetwork
open scoped Classical BigOperators Matrix ENNReal unitInterval

variable {d B b top : ℕ} [NeZero B]

theorem fullBox_card (anchor : Site d) :
    (cellSites anchor (B*b^top)).card = (B*b^top)^d := by
  rw [cellSites,Finset.card_image_of_injective]
  · simp
  · intro u v he
    funext i
    have hi := congrFun he i
    apply Fin.ext
    exact_mod_cast add_left_cancel hi

/-- The projected heat comparison on the entire original marked-and-cut
law gives the normalized physical trace of the selected reports. -/
theorem normalizedFullBox_heatTrace_of_uncut_witness (n B b : ℕ) [NeZero B] (hb : 3 ≤ b)
    (p : ℝ) (L K M : ℕ) (slope κ : ℝ) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hK : K < B) (hface : 0 < B^((n+3)-1) - 2*(K*B^((n+3)-2)))
    (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i) :
    let hb₀ : 0 < b := by omega
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (anchor : Site (n+3)) (top : ℕ) (rate : I),
      FullBoxWitnessBound anchor B b top p L K M slope (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L K M slope
      ∀ t > (0 : ℝ), (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
        (z.graph.groundedHeat t).trace) ≤ T * t^(-(4/3) : ℝ) := by
  intro hb₀
  let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
  let C := fullBoxCoercivity (n+3) B L face slope
  have hC : 0 < C := fullBoxCoercivity_pos (by omega) (NeZero.pos B) hface slope
  let r := (b : ℝ)^((2*(n+3)+1)*12)
  have hr : 1 ≤ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  obtain ⟨D₀,hD₀⟩ := projectedLink_weight_integral_le r κ 2 hr hκ (by norm_num)
  let D := max (2*D₀) 0
  have hD : 0 ≤ D := le_max_right _ _
  let F : ℝ := 2 * (n+3 : ℝ)
  let P : ℝ := (b : ℝ)^(n+3)
  let T := (1 + 8*(2*F*D + P)) * (2*C)^(4/3 : ℝ) * Real.Gamma (7/3 : ℝ)
  have hT : 0 ≤ T := by
    have hg := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 7/3)).le
    dsimp [T,F,P]
    positivity
  refine ⟨T,hT,?_⟩
  intro anchor top rate witness sites select t ht
  let Ω := MarkedSample sites × CutSample sites
  let μ := markedFiniteLaw sites p rate
  haveI : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  let α (z : Ω) := μ.real {z}
  let V (z : Ω) := sampleVolume sites z.2
  let a (z : Ω) : FairProfile (V z).sites (V z).cuts := ⟨z.1,(V z).markedProfileReferenceSigns z.1⟩
  let ω (z : Ω) := profileEnvironment sites z.1
  let core (z : Ω) := if validMarkedProfile (V z) (a z) then
    select z.2 (fun x => (z.1 x).1) (observedActiveBits (V z) (a z)) else ∅
  let G (z : Ω) := (V z).directed (ω z) (core z)
    ((V z).orientationFromSigns (ω z) (core z) ((V z).pathSignsOfHalfSigns (ω z) (a z).2))
  let links := PhysicalCellMeans.boxSpectralLinks (0 : Site (n+3)) (b^top)
  have hbranch : 3 ≤ b^(n+3) := hb.trans
    (by simpa using Nat.pow_le_pow_right hb₀ (show 1 ≤ n+3 by omega))
  let base := sampledCellBase sites anchor B L K M slope true
  let W (z : Ω) (f : links) := fullBoxSpectralWeight hb₀ hbranch (base z) f
  have hm (f : links) : (∑ z : Ω, α z * (W z f)^12) ≤ D := by
    let x : FullBottom b top ({0} : Finset (Site (n+3))) := ⟨f.val.1,boxSpectralLinks_tail_ancestor hb₀ f⟩
    let y : FullBottom b top ({0} : Finset (Site (n+3))) :=
      if hy : (tileParent b)^[top] f.val.head ∈ ({0} : Finset (Site (n+3))) then ⟨f.val.head,hy⟩ else x
    have hpoint (z : Ω) : (W z f)^12 = r^(max (sampledProjectionDepth hb₀ hbranch (base z) x)
        (sampledProjectionDepth hb₀ hbranch (base z) y)) := by
      unfold W fullBoxSpectralWeight y
      dsimp only
      split
      · rename_i hy
        simp only [dif_pos hy, r, ← pow_mul]
        congr 1
        ring
      · rename_i hy
        simp only [dif_neg hy, max_self, r, ← pow_mul]
        congr 1
        ring
    simp_rw [hpoint]
    have he := integral_fintype (μ := μ) (f := fun z : Ω =>
      r^(max (sampledProjectionDepth hb₀ hbranch (base z) x)
        (sampledProjectionDepth hb₀ hbranch (base z) y))) Integrable.of_finite
    simp only [smul_eq_mul] at he
    change (∑ z, μ.real {z} * r^(max (sampledProjectionDepth hb₀ hbranch (base z) x)
      (sampledProjectionDepth hb₀ hbranch (base z) y))) ≤ D
    rw [← he]
    exact (hD₀ μ hb₀ hbranch base x y (fun z j hj =>
      sampledCell_ancestor_tail_of_witness anchor p rate hb₀ L K M slope κ true hsmall witness z j hj)).trans
        (le_max_left _ _)
  have hlinks : (Fintype.card links : ℝ) ≤ (sites.card : ℝ) * F := by
    have hcell : (spectralCells (0 : Site (n+3)) (b^top)).card = (b^top)^(n+3) := by
      simp [spectralCells,Finset.card_image_of_injective,spectralSite_injective]
    have hc : Fintype.card links = (b^top)^(n+3) * ((n+3)*2) := by
      rw [Fintype.card_coe]
      change ((PhysicalCellMeans.boxSpectralLinks (0 : Site (n+3)) (b^top))).card = _
      unfold PhysicalCellMeans.boxSpectralLinks
      change ((spectralCells (0 : Site (n+3)) (b^top)) ×ˢ (Finset.univ : Finset (Port (n+3)))).card = _
      rw [Finset.card_product,hcell,Finset.card_univ]
      simp [Port]
    have hbase : (b^top)^ (n+3) ≤ sites.card := by
      rw [show sites.card = (B*b^top)^(n+3) from fullBox_card anchor]
      exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (NeZero.pos B)) _
    rw [hc]
    push_cast
    have hcast : ((b : ℝ)^top)^(n+3) ≤ sites.card := by exact_mod_cast hbase
    calc
      _ ≤ (sites.card : ℝ) * (((n : ℝ)+3)*2) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = _ := by dsimp [F]; ring
  have hcount (z : Ω) (s : ℝ) (_ : 0 < s) : (lowCount (G z).groundedEigenvalues s : ℝ) ≤ sites.card := by
    have hc : Fintype.card ((V z).Interior (ω z) (core z)) ≤ sites.card := by
      have he := Fintype.card_le_of_injective
        (fun x : (V z).Interior (ω z) (core z) => x.val) Subtype.val_injective
      change Fintype.card ((V z).Interior (ω z) (core z)) ≤ Fintype.card ↥sites at he
      rwa [Fintype.card_coe] at he
    have hn := (Finset.card_filter_le (Finset.univ : Finset ((V z).Interior (ω z) (core z)))
      (fun x => (G z).groundedEigenvalues x < s)).trans_eq Finset.card_univ
    change lowCount (G z).groundedEigenvalues s ≤ _ at hn
    exact_mod_cast hn.trans hc
  have hpoint (z : Ω) (R : ℕ) (hR : 0 < R) (s : ℝ) (hs' : 0 < s)
      (hc : C * (R : ℝ) ^ (9/4 : ℝ) * s < 1) :
      (lowCount (G z).groundedEigenvalues s : ℝ) ≤
        2 * ((Finset.univ.filter fun f : links => (R : ℝ)^(1/4 : ℝ) < W z f).card : ℝ) +
          (sites.card : ℝ) * P / (R : ℝ)^3 := by
    by_cases hz : validMarkedProfile (V z) (a z)
    · have hp := fullBoxReport_lowCount n B b top R hb hR anchor L K M slope hK hs
        transverse hne z.2 (a z) hz s hs' hface hc
      have hsize : ((b^top : ℕ) : ℝ)^(n+3) ≤ sites.card := by
        have he : (b^top)^(n+3) ≤ sites.card := by
          rw [show sites.card = (B*b^top)^(n+3) from fullBox_card anchor]
          exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (NeZero.pos B)) _
        exact_mod_cast he
      have he : core z = select z.2 (fun x => (z.1 x).1) (observedActiveBits (V z) (a z)) :=
        ite_eq_left hz
      change (lowCount ((V z).directed (ω z) (core z)
        ((V z).orientationFromSigns (ω z) (core z) ((V z).pathSignsOfHalfSigns (ω z) (a z).2))).groundedEigenvalues s : ℝ) ≤ _
      rw [he]
      refine hp.trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsize (by positivity))
          (by positivity)))
    · haveI : IsEmpty ((V z).Interior (ω z) (core z)) := ⟨fun x => by
        have hx := interior_site_mem_core x
        simpa [core,hz] using hx⟩
      simp [lowCount]
      positivity
  have hnorm : ∑ z : Ω, α z = 1 := by
    simpa [α] using (sum_measureReal_singleton (μ := μ) (Finset.univ : Finset Ω))
  have hheat := annealed_groundedHeat_of_projected_comparison G α
    (fun _ => ENNReal.toReal_nonneg) hnorm W (fun z f => by dsimp [W,fullBoxSpectralWeight]; positivity)
    sites.card C P D F (by positivity) hC (by positivity) hD (by positivity) hlinks hm hcount hpoint ht
  have hnormTrace := PositiveMomentReport.normalized_trace_eq_markedFiniteLaw sites p rate select t
  rw [hnormTrace]
  have he : (∫ z, (V z).fairProfileHeatTrace (select z.2) t (a z) ∂μ) =
      ∫ z, ((G z).groundedHeat t).trace ∂μ := by
    apply integral_congr_ae
    filter_upwards [sampleMark_blank_straight_ae sites p rate] with z hz
    have hv : validMarkedProfile (V z) (a z) := by
      intro x hx
      have hx' : x.val ∈ sites := x.property
      have hb' : sampleMark z.1 x.val = false := by
        rw [sampleMark,dite_eq_left hx']
        exact hx
      have hblank := hz x.val hb'
      rw [extendSample,dite_eq_left hx'] at hblank
      exact hblank
    unfold fairProfileHeatTrace G
    dsimp only
    have hk : core z = select z.2 (fun x => (z.1 x).1) (observedActiveBits (V z) (a z)) := ite_eq_left hv
    rw [hk]
    rfl
  change (∫ z, (V z).fairProfileHeatTrace (select z.2) t (a z) ∂μ) / sites.card ≤ _
  rw [he,integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  calc
    _ ≤ (sites.card * (1 + 8 * (2 * F * D + P)) * (2*C)^(4/3 : ℝ)) *
        Real.Gamma (7/3 : ℝ) * (1/t)^(4/3 : ℝ) / sites.card :=
      div_le_div_of_nonneg_right hheat (by positivity)
    _ ≤ T * t^(-(4/3) : ℝ) := by
      have ht' : (1/t)^(4/3 : ℝ) = t^(-(4/3) : ℝ) := by
        rw [one_div, Real.inv_rpow ht.le, Real.rpow_neg ht.le]
      rw [ht']
      have hm' : (sites.card : ℝ) * (1 + 8 * (2 * F * D + P)) * (2*C)^(4/3 : ℝ) *
          Real.Gamma (7/3 : ℝ) * t^(-(4/3) : ℝ) = sites.card * (T * t^(-(4/3) : ℝ)) := by
        dsimp [T]
        ring
      rw [hm']
      by_cases hv : (sites.card : ℝ) = 0
      · simp [hv, mul_nonneg hT (Real.rpow_nonneg ht.le _)]
      · exact le_of_eq (by field_simp [hv])

end LorentzMirror.Moments

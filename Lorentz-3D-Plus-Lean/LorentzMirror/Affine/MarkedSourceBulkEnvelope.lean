import LorentzMirror.Affine.MarkedResidualError
import LorentzMirror.Affine.MarkedSourceFailure
import LorentzMirror.Affine.MarkedSourceMoment

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention ClippedProbeScale

/-- The original annealed bulk trial converges to the ideal tree value
up to an explicit finite source-scale error. Both the failure mass
and physical fourth moments are discharged using the very same
source hierarchy; neither is assumed as a probability hypothesis. -/
theorem eventually_actualMarked_source_bulk_residual_bound (n : ℕ) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hdepth : (1/20 : ℝ) < 1-c₁*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (extraPower : ℕ := 0) :
    ∃ (b : ℕ) (hb : 0 < b), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧
    (∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^(extraPower+2)))) ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q rate : I), (q : ℝ) = p → ∀ (anchor : Site (n+3)) (top : ℕ), 0 < top →
      ∀ [NeZero (box p)],
      let B := box p
      let K := Affine.depth c₁ p
      let cutoff := B/4
      let radius := (K+1)*cutoff+1
      let side := B*b^top
      let sites := CutVolume.cellSites anchor side
      let base := sampledCellBase sites anchor B (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
      let corners z := frontierCorners anchor B b top (base z)
      let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
      let D : ℝ := (n+3 : ℕ)
      let failure :=
        ((((D+1)*(1+2*D)^2+(1+2*D)+1) + (2*D+1)^(K+1)*(2*D+2)) +
          ((2*D-1)^3*(2*D+1)*(2*D+2))*((2*D-1)^2*(2*D+1))^K) * p^(1/20 : ℝ) +
        ((2*radius+1)^ (n+3) : ℕ)*(2*(n+3) : ℕ)*(rate : ℝ) +
        (markedShellBoundary anchor side radius).card/(side : ℝ)^(n+3)
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let C := 2*b*B
      let fourth :=
        (p*(((C*b : ℕ) : ℝ)+2))^4 *
          (2*D*(p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^4 * (4*D*sites.card * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*(p^2)^2)))
      let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
      let μ := markedFiniteLaw sites q rate
      ∀ (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ)
        (axis : Fin (n+3)),
      let X := actualMarkedBulk corners inside embed axis (q : ℝ) K
      let ideal := idealDecoratedEnergy q axis K K (by omega)
      let R := actualMarkedResidual corners inside embed axis (q : ℝ) K
      let ρ : ℝ := 1/(2*D-1)
      (|(∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂μ) / ((q : ℝ)*sites.card) -
        ∫ t, ideal t ∂idealDecoratedLaw (n+3) q (K+1)| ≤
      √failure * √(2*(D*(8+128*(K : ℝ)^4)*fourth / ((q : ℝ)*sites.card) +
        (Fintype.card (Port (n+3)) : ℝ)^2 * (3 : ℝ)^4 * ((K : ℝ)^4+1) * 5^5))) ∧
      (∫ w, ∑ x : sites, ∫ u, (R (w,x) u)^2 ∂coins ∂μ) / ((q : ℝ)*sites.card) ≤
        D^2*((2+1/(1-D*ρ^2))/D^K) + √failure *
          √((8*D^3 * (((K : ℝ)+1)^4+(K : ℝ)^4))*fourth / ((q : ℝ)*sites.card)) := by
  obtain ⟨b,hb,hodd,hsize,hgap,c,hc,hW,hFail⟩ :=
    eventually_markedReplayFailure_at_source_with_witness n c₁ hc₁.le hdepth extraPower
  refine ⟨b,hb,hodd,hsize,hgap,c,hc,hW,?_⟩
  have hsmall : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1/8 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hW,hFail,eventually_markedReferenceFourth_at_source n b hsize,hsmall,
    logDensity_tendsto.eventually_ge_atTop (max 3 (1/c₁)),self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with p hW hFail hFourth hp8 hH hp
  intro q rate hq anchor top htop _
  intro B K cutoff radius side sites base corners inside D failure A C fourth coins μ embed axis X ideal R ρ
  have hp0 : 0 < (q : ℝ) := hq.symm ▸ hp
  have hB : 0 < B := NeZero.pos B
  have hn : 0 < sites.card := by
    show 0 < (CutVolume.cellSites anchor side).card
    rw [fullBox_card]
    exact Nat.pow_pos (Nat.mul_pos hB (Nat.pow_pos hb))
  have hsites : Nonempty sites := Fintype.card_pos_iff.mp (by rwa [Fintype.card_coe])
  have hK : 0 < K := by
    have hk : 1 ≤ c₁*logDensity p := by
      have h := mul_le_mul_of_nonneg_left ((le_max_right ..).trans hH) hc₁.le
      simpa [div_eq_mul_inv,hc₁.ne'] using h
    exact Nat.succ_le_of_lt (Nat.floor_pos.mpr hk)
  have hcut : 1 < cutoff := (kinetic_quarter_bounds (show 0 < p from hp) hp8 ((by norm_num : (1 : ℝ) ≤ 3).trans ((le_max_left ..).trans hH))).1
  obtain ⟨cells,hcover,hf⟩ := hFail q rate hq anchor top htop
  let rank (a : sites) : StagePort (initialMarked a.val K) ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have hscan (a : sites) : Nonempty (StageScans (initialMarked a.val K)) := by
    have hports : Nonempty (Fin (n+3)) := ⟨⟨0,by omega⟩⟩
    rw [← Fintype.card_pos_iff]
    simp only [StageScans,Fintype.card_fin]
    let s := initialMarked a.val K
    obtain ⟨rest,he,_⟩ := forestPlan_initial_prefix s.discoveries.length s.idealRoots []
      (fun _ h => False.elim (by simpa using h))
    change 0 < (forestPlan s.discoveries.length s.idealRoots).length
    rw [List.append_nil] at he
    rw [he,List.length_append]
    have hpos : 0 < s.idealRoots.length := by
      simp [s,SearchState.idealRoots,initialMarked,ports]
    omega
  let fallback (a : sites) := Classical.choice (hscan a)
  have h := actualMarkedBulk_error (by omega : 0 < n+3) q rate hp0 corners inside cells hcover
    cutoff (markedScanLength cutoff (n+3) K) K hcut le_rfl embed axis (K-1) (by omega) K (by omega) rank fallback
  have hn' : 0 < (sites.card : ℝ) := by exact_mod_cast hn
  have hqV : 0 < (q : ℝ)*sites.card := mul_pos hp0 hn'
  have hm₄ := hFourth anchor top q rate hq (c*p*(B:ℝ)) ((hW anchor top).mono_decay (ENNReal.ofReal_le_ofReal
    (pow_le_pow_of_le_one (show 0 ≤ p from hp.le) (by linarith) (show 2 ≤ extraPower+2 by omega)))) axis
  have hs := actualMarkedBulk_squared_le_reference corners inside embed axis q rate K
  have hScore : (∫ w, ∑ x : sites, ∫ u, (X (w,x) u)^2 ∂coins ∂μ) ≤
      D*(8+128*(K : ℝ)^4)*fourth := by
    exact hs.trans (mul_le_mul_of_nonneg_left hm₄ (by positivity))
  have hJ := div_le_div_of_nonneg_right hScore hqV.le
  have hbulk := h.trans (mul_le_mul (Real.sqrt_le_sqrt hf)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add hJ le_rfl) (by norm_num)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨hbulk,?_⟩
  have hr := actualMarkedResidual_error (by omega : 2 ≤ n+3) q rate hp0 corners inside cells hcover
    cutoff (markedScanLength cutoff (n+3) K) K hcut le_rfl embed axis (K-1) (by omega) K (by omega) rank fallback
  have hsR := actualMarkedResidual_fourth_le_reference corners inside embed axis q rate K
  have hScoreR : (∫ w, ∑ x : sites, ∫ u, (R (w,x) u)^4 ∂coins ∂μ) ≤
      (8*D^3 * (((K : ℝ)+1)^4+(K : ℝ)^4))*fourth := by
    exact hsR.trans (mul_le_mul_of_nonneg_left hm₄ (by positivity))
  have hJR := div_le_div_of_nonneg_right hScoreR hqV.le
  exact hr.trans (add_le_add le_rfl (mul_le_mul (Real.sqrt_le_sqrt hf)
    (Real.sqrt_le_sqrt hJR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- The bulk comparison, keeping its standalone interface. -/
theorem eventually_actualMarkedBulk_source_bound (n : ℕ) (c₁ : ℝ) (hc₁ : 0 < c₁)
    (hdepth : (1/20 : ℝ) < 1-c₁*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) :
    ∃ (b : ℕ) (hb : 0 < b), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q rate : I), (q : ℝ) = p → ∀ (anchor : Site (n+3)) (top : ℕ), 0 < top →
      ∀ [NeZero (box p)],
      let B := box p
      let K := Affine.depth c₁ p
      let cutoff := B/4
      let radius := (K+1)*cutoff+1
      let side := B*b^top
      let sites := CutVolume.cellSites anchor side
      let base := sampledCellBase sites anchor B (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
      let corners z := frontierCorners anchor B b top (base z)
      let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
      let D : ℝ := (n+3 : ℕ)
      let failure :=
        ((((D+1)*(1+2*D)^2+(1+2*D)+1) + (2*D+1)^(K+1)*(2*D+2)) +
          ((2*D-1)^3*(2*D+1)*(2*D+2))*((2*D-1)^2*(2*D+1))^K) * p^(1/20 : ℝ) +
        ((2*radius+1)^ (n+3) : ℕ)*(2*(n+3) : ℕ)*(rate : ℝ) +
        (markedShellBoundary anchor side radius).card/(side : ℝ)^(n+3)
      let A : ℝ := 4 + (2*3^(n+3) : ℕ)*2
      let C := 2*b*B
      let fourth :=
        (p*(((C*b : ℕ) : ℝ)+2))^4 *
          (2*D*(p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^4 * (4*D*sites.card * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*(p^2)^2)))
      let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
      let μ := markedFiniteLaw sites q rate
      ∀ (embed : ∀ cuts : CutSample sites, (sampleVolume sites cuts).Dart ↪ ℕ)
        (axis : Fin (n+3)),
      let X := actualMarkedBulk corners inside embed axis (q : ℝ) K
      let ideal := idealDecoratedEnergy q axis K K (by omega)
      |(∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂μ) / ((q : ℝ)*sites.card) -
        ∫ t, ideal t ∂idealDecoratedLaw (n+3) q (K+1)| ≤
      √failure * √(2*(D*(8+128*(K : ℝ)^4)*fourth / ((q : ℝ)*sites.card) +
        (Fintype.card (Port (n+3)) : ℝ)^2 * (3 : ℝ)^4 * ((K : ℝ)^4+1) * 5^5)) := by
  obtain ⟨b,hb,hodd,hsize,hgap,c,hc,_,h⟩ := eventually_actualMarked_source_bulk_residual_bound n c₁ hc₁ hdepth
  refine ⟨b,hb,hodd,hsize,hgap,c,hc,?_⟩
  filter_upwards [h] with p hp
  intro q rate hq anchor top htop _
  intro B K cutoff radius side sites base corners inside D failure A C fourth coins μ embed axis X ideal
  exact (hp q rate hq anchor top htop embed axis).1

end LorentzMirror.Affine.Raw

import LorentzMirror.Affine.MarkedJointFailure

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention.ClippedProbeScale

/-- At the source slice and trail quotas, all marked-root failures
on the live experiment have the (38) power, plus the explicitly
separated volume and cut terms. -/
theorem eventually_markedReplayFailure_at_source_with_witness (n : ℕ) (c₁ : ℝ) (hc₁ : 0 ≤ c₁)
    (hsmallDepth : (1/20 : ℝ) < 1-c₁*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) (extraPower : ℕ := 0) :
    ∃ (b : ℕ) (hb : 0 < b), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧
    (∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (anchor : Site (n+3)) (top : ℕ), ∀ [NeZero (box p)],
      FullBoxWitnessBound anchor (box p) b top p (lineMarkQuota p) (expansionSliceQuota p)
        (sourceTrailMarkQuota (n+3) p) (c*p*(box p:ℝ)) (ENNReal.ofReal (p^(extraPower+2)))) ∧
    ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q rate : I), (q : ℝ) = p →
      ∀ (anchor : Site (n+3)) (top : ℕ), 0 < top →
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
      let D : ℝ := (n+3 : ℕ)
      ∃ cells : Finset (Site (n+3)),
      (∀ x ∈ sites, ∃ v ∈ cells, x ∈ CutVolume.cellSites v B) ∧
      let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
      (markedExperimentLaw sites q rate).real
        (markedReplayFailure corners inside cells cutoff K) ≤
          ((((D+1)*(1+2*D)^2+(1+2*D)+1) +
            (2*D+1)^(K+1)*(2*D+2)) +
            ((2*D-1)^3*(2*D+1)*(2*D+2))*((2*D-1)^2*(2*D+1))^K) * p^(1/20 : ℝ) +
          ((2*radius+1)^ (n+3) : ℕ)*(2*(n+3) : ℕ)*(rate : ℝ) +
          (markedShellBoundary anchor side radius).card/(side : ℝ)^(n+3) := by
  obtain ⟨b,hodd,hsize,hgap,c,hc,hw⟩ := exists_odd_momentFullBoxWitnessBound n (extraPower+2)
  have hb : 0 < b := (show 0 < 16*(3^(n+3)+2) by positivity).trans_le hsize
  refine ⟨b,hb,hodd,hsize,hgap,c,hc,hw,?_⟩
  have hpr : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1/8 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hw,hpr,logDensity_tendsto.eventually_ge_atTop 3,self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    eventually_kinetic_marked_raw_power (d := n+3) c₁ (1/20) hc₁ hsmallDepth]
    with p hW hp8 hH hp hraw
  intro q rate hq anchor top htop _
  let B := box p
  let κ := -(2*Real.log p)
  have hp0 : 0 < p := hp
  have hq0 : 0 < (q : ℝ) := hq.symm ▸ hp0
  have hB0 : 0 < B := by obtain ⟨j,hj⟩ := odd_box p; dsimp [B]; omega
  have hcut : 1 < B/4 := (kinetic_quarter_bounds hp0 hp8 (by linarith)).1
  have he : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp0]
  have hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 := by
    rw [he,← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    have hsq := pow_le_pow_left₀ hp0.le hp8 2
    norm_num at hsq ⊢
    linarith
  have htail : Real.exp (-κ) ≤ (q : ℝ)^(21/20 : ℝ) := by
    rw [he,hq,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hp0 (by linarith)
    norm_num
  have hL : (lineMarkQuota p : ℝ) ≤ 2*(q : ℝ)*B := by
    rw [hq]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hp0.le) (Nat.cast_nonneg B))
  have hK : (expansionSliceQuota p : ℝ) ≤ (q : ℝ)^(1/20 : ℝ)*B := by
    rw [hq]
    exact Nat.floor_le (mul_nonneg (Real.rpow_nonneg hp0.le _) (Nat.cast_nonneg B))
  have hW' : FullBoxWitnessBound anchor B b top q (lineMarkQuota p) (expansionSliceQuota p)
      (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [he,hq]
    exact (hW anchor top).mono_decay (ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one hp0.le (by linarith) (show 2 ≤ extraPower+2 by omega)))
  let K := Affine.depth c₁ p
  let radius := (K+1)*(B/4)+1
  let side := B*b^top
  let sites := CutVolume.cellSites anchor side
  let base := sampledCellBase sites anchor B (lineMarkQuota p) (expansionSliceQuota p)
    (sourceTrailMarkQuota (n+3) p) (c*p*(B:ℝ)) true
  let corners z := frontierCorners anchor B b top (base z)
  let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
  have haxis : Nonempty (Fin (n+3)) := ⟨⟨0,by omega⟩⟩
  have hcard : sites.card = side^(n+3) := fullBox_card anchor
  have : Nonempty sites := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,hcard]
    exact Nat.pow_pos (Nat.mul_pos hB0 (Nat.pow_pos hb)))
  obtain ⟨cells,hcover,hdef⟩ := fullBox_originalMarkedGapHit_le_of_witness (by omega : 2 ≤ n+3)
    haxis anchor q rate hq0 htop hb (lineMarkQuota p) (expansionSliceQuota p) (sourceTrailMarkQuota (n+3) p)
    K (c*p*(B:ℝ)) κ ((q : ℝ)^(1/20 : ℝ)) hL hK hκ hW'
  refine ⟨cells,hcover,?_⟩
  let D : ℝ := (n+3 : ℕ)
  have hfull := markedReplayFailure_le q rate hq0 corners inside cells (B/4) K
    ((((D+1)*(1+2*D)^2+(1+2*D)+1) : ℝ) * p^(1/20 : ℝ))
    (fun a => hraw q hq a.val (Classical.choice haxis))
  have hx := fullBox_markedExteriorFailure_sourcePower (by omega : 2 ≤ n+3)
    haxis anchor q rate hq0 htop hb (lineMarkQuota p) (expansionSliceQuota p)
    (sourceTrailMarkQuota (n+3) p) K (B/4) hcut (c*p*(B:ℝ)) κ hL hK hκ htail hW'
  have hdiv : Real.exp (-κ)/(q : ℝ) ≤ (q : ℝ)^(1/20 : ℝ) := by
    apply (div_le_iff₀ hq0).mpr
    rw [← Real.rpow_add_one hq0.ne',show (1/20 : ℝ)+1 = 21/20 by norm_num]
    exact htail
  have hlocal : (∫ w, (originalMarkedGapHit corners inside cells (K+1)).indicator
      (1 : MarkedRootSample sites → ℝ) w ∂cond (finiteRootLaw sites q rate) (finiteRootMarked sites)) ≤
      (2*((n+3 : ℕ) : ℝ)+1)^(K+1)*(2*((n+3 : ℕ) : ℝ)+2)*p^(1/20 : ℝ) := by
    refine hdef.trans ?_
    push_cast
    rw [hq] at hdiv ⊢
    rw [mul_div_assoc]
    calc
      _ ≤ _ * (_ + 2*p^(1/20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv (by norm_num))) (by positivity)
      _ = _ := by ring
  have hx' : (∫ w, (originalMarkedExteriorFailure (B/4) K).indicator
      (1 : MarkedRootSample sites → ℝ) w ∂cond (finiteRootLaw sites q rate) (finiteRootMarked sites)) ≤
      ((2*D-1)^3*(2*D+1)*(2*D+2))*(((2*D-1)^2*(2*D+1))^K*p^(1/20 : ℝ)) := by
    simpa only [← hq] using hx
  refine hfull.trans ?_
  have ht : (sites.filter (fun a => ¬HasShell sites (inspectionBox a radius))).card/(sites.card : ℝ) =
      (markedShellBoundary anchor side radius).card/(side : ℝ)^(n+3) := by
    rw [hcard,Nat.cast_pow]
    rfl
  rw [ht]
  refine (add_le_add (add_le_add le_rfl hlocal) hx').trans_eq ?_
  dsimp [D,K,B,side,radius]
  ring

/-- The tagged failure estimate alone, with the same source hierarchy. -/
theorem eventually_markedReplayFailure_at_source (n : ℕ) (c₁ : ℝ) (hc₁ : 0 ≤ c₁)
    (hsmallDepth : (1/20 : ℝ) < 1-c₁*Real.log ((2*((n+3 : ℕ) : ℝ)+1)^2)) :
    ∃ (b : ℕ) (hb : 0 < b), Odd b ∧ 16*(3^(n+3)+2) ≤ b ∧ 4*(n+3)*(12+30*(n+6)) < b ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ (q rate : I), (q : ℝ) = p →
      ∀ (anchor : Site (n+3)) (top : ℕ), 0 < top →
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
      let D : ℝ := (n+3 : ℕ)
      ∃ cells : Finset (Site (n+3)),
      (∀ x ∈ sites, ∃ v ∈ cells, x ∈ CutVolume.cellSites v B) ∧
      let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
      (markedExperimentLaw sites q rate).real
        (markedReplayFailure corners inside cells cutoff K) ≤
          ((((D+1)*(1+2*D)^2+(1+2*D)+1) +
            (2*D+1)^(K+1)*(2*D+2)) +
            ((2*D-1)^3*(2*D+1)*(2*D+2))*((2*D-1)^2*(2*D+1))^K) * p^(1/20 : ℝ) +
          ((2*radius+1)^ (n+3) : ℕ)*(2*(n+3) : ℕ)*(rate : ℝ) +
          (markedShellBoundary anchor side radius).card/(side : ℝ)^(n+3) := by
  obtain ⟨b,hb,hodd,hsize,hgap,c,hc,_,H⟩ :=
    eventually_markedReplayFailure_at_source_with_witness n c₁ hc₁ hsmallDepth
  exact ⟨b,hb,hodd,hsize,hgap,c,hc,H⟩

end LorentzMirror.Affine.Raw

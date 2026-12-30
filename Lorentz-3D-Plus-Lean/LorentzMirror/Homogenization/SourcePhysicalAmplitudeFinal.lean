import LorentzMirror.Homogenization.SourceMassiveCubeLimit
import LorentzMirror.Homogenization.PhysicalAmplitudeAllPorts
import LorentzMirror.Homogenization.PhysicalPortAmplitudeStatement

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open LorentzMirror.Retention.ClippedProbeScale
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

set_option maxHeartbeats 900000 in
/-- The physical amplitude (28) on the original two-source law,
at every physical frequency, rate, port and outward side. The common
coefficient is fixed before all of those choices. -/
theorem physicalPortAmplitudeLimit : PhysicalPortAmplitudeLimit := by
  intro n
  let d := n+3
  let hd : 0 < d := by omega
  let v := (root hd).2
  let rank : State d → ℕ := Encodable.encode
  have hrank : Function.Injective rank := Encodable.encode_injective
  obtain ⟨b,s,ho,hb,hs,hS⟩ := exists_odd_sourceScalarWindows n
  have hb' : 3 ≤ b := by
    have := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  letI : NeZero b := ⟨by omega⟩
  let P (p D : ℝ) : Prop :=
    ∀ [NeZero (box p)],
    let mass := (d:ℝ)*terminalEscapeDensity p v
    ∃ Q : PhysicalSlope d →ₗ[ℝ] PhysicalSlope d,
      0 ≤ D ∧ 0 < mass ∧ (∀ k, physicalFluxSymbol Q k = D*∑ i, (k i)^2) ∧
      SourceMassiveWindows (B := box p) (b := b) (lineMarkQuota p)
        (sourceTrailMarkQuota d p) (expansionSliceQuota p) (s*p*(box p:ℝ)) p mass rank Q
  have hW : ∀ᶠ p : ℝ in 𝓝[>] 0, ∃ D, P p D := by
    filter_upwards [hS] with p hp
    letI : NeZero (box p) := ⟨by obtain ⟨j,hj⟩ := odd_box p; omega⟩
    obtain ⟨Q,D,hD,hm,hQ,hWin⟩ := (@hp inferInstance inferInstance).2 rank hrank
    refine ⟨D,?_⟩
    intro _
    exact ⟨Q,hD,hm,hQ,hWin⟩
  let D (p : ℝ) := if h : ∃ D, P p D then Classical.choose h else 0
  refine ⟨D,?_⟩
  filter_upwards [hS,hW,physicalRareRoot_budget_eventually d b (by omega),
    sourceEscape_positive_eventually n,Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)]
    with p hS hW hBudget hesc hp
  dsimp only
  let B := box p
  let L := lineMarkQuota p
  let K := expansionSliceQuota p
  let M := sourceTrailMarkQuota d p
  let h := s*p*(B:ℝ)
  let κ := -(2*Real.log p)
  let N₀ := B/(12*d)
  let mass := (d:ℝ)*terminalEscapeDensity p v
  obtain ⟨hB,hN,hcap,hsize,hcost⟩ := hBudget
  have hB' : 0 < B := by omega
  letI : NeZero B := ⟨hB'.ne'⟩
  have hP : P p (D p) := by
    dsimp only [D]
    rw [dite_eq_left hW]
    exact Classical.choose_spec hW
  obtain ⟨Q,hD,hm,hQ,hWin⟩ := @hP inferInstance
  have hw := (@hS inferInstance inferInstance).1
  have hh : 0 < h := mul_pos (mul_pos hs hp.1) (by exact_mod_cast hB')
  have hκ : 0 < κ := by dsimp only [κ]; linarith [Real.log_neg hp.1 (by linarith [hp.2])]
  have hExp : Real.exp (-κ) = p^2 := by
    rw [show -κ = (2:ℕ)*Real.log p by simp [κ],Real.exp_nat_mul,Real.exp_log hp.1]
  have hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2 := by
    rw [hExp,← show ENNReal.ofReal (1/2 : ℝ) = 1/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]]
    apply ENNReal.ofReal_le_ofReal
    have hsq := pow_le_pow_left₀ hp.1.le hp.2.le 2
    norm_num at hsq ⊢
    linarith
  have hρ : 0 < density p := by
    rw [density_of_mem ⟨hp.1.le,by linarith [hp.2]⟩]
    exact hp.1
  have hw' (q : Site d) j : FullBoxWitnessBound q B b j p L K M h (ENNReal.ofReal (Real.exp (-κ))) := by
    rw [hExp]
    exact hw q j
  let boxes (j : ℕ) := (Finset.range j).image (fun k => (Encodable.decode (α := Site d) k).getD 0)
  have hboxes (x : Site d) : ∀ᶠ j in atTop, x ∈ boxes j := by
    filter_upwards [eventually_gt_atTop (Encodable.encode x)] with j hj
    apply Finset.mem_image.mpr
    exact ⟨Encodable.encode x,Finset.mem_range.mpr hj,by simp [Encodable.encodek]⟩
  refine ⟨hD,B,b,hB',by omega,L,M,K,h,rank,boxes,hrank,hboxes,?_⟩
  intro ζ t ht w past
  let rate := physicalWindowRate t
  let ε j := Real.sqrt (rate j : ℝ)
  let k := Real.sqrt (p/t) • ζ
  let c := (mass : ℂ)/(mass+D p*‖k‖^2 : ℝ)
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,ε,rate,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      ((predictionWindowRate_tendsto t ht).mono_right nhdsWithin_le_nhds)
  have hε (j : ℕ) : 0 < ε j := Real.sqrt_pos.2 (physicalWindowRate_pos t j)
  have hle (j : ℕ) : ε j ≤ 1 := Real.sqrt_le_one.mpr (rate j).2.2
  have hr (j : ℕ) : (rate j : ℝ) = (ε j)^2 := (Real.sq_sqrt (rate j).2.1).symm
  have hroot := physicalAnchorRoot_mean_tendsto_of_cubeTests (B := B) hb' L K M h p
    hcap hsize hh _ hsmall hw' rank hrank rate ε hε hr he v k c
    (sourceMassiveCubeLimit L M K h p mass (D p) rank Q hWin hm hD hQ rate ε hε hle hr he v k)
  have hθ (w : Port d) : 0 < (environmentLaw d p).real {ω | Nonreturning ω (0,w)} := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    rw [LatticeSymmetry.nonreturning_mass_direction_independent p w v]
    exact hesc.ne'
  have hAll := physicalPortAmplitude_tendsto_of_ordinaryAnchor (B := B) (b := b) p hp.1.le hρ t ht
    hB hb (transverseAxis (show 2 ≤ d by omega)) (transverseAxis_ne (show 2 ≤ d by omega))
    L K M N₀ hN h 1 κ one_pos hκ hcap hsize hh hsmall hcost hw' rank hrank v ζ c w past (hθ w) hroot
  simpa only [c,k,mass,d,v,terminalEscapeDensity,escapeEvent,root,Complex.ofReal_div] using hAll

end LorentzMirror.Homogenization

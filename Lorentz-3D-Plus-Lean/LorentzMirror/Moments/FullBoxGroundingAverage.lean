import LorentzMirror.Moments.FullBoxGroundingGoodOld
import LorentzMirror.Moments.FullBoxAnnealedHeat
import LorentzMirror.Moments.FiniteGroundingExceptional

namespace LorentzMirror.Moments

open CutVolume LorentzMirror.Retention LorentzMirror.Homogenization MeasureTheory DirectedNetwork
open scoped Classical BigOperators ENNReal unitInterval

/-- The average all-ones resolvent on the exact selected reports.
The fixed old representer is integrated over cuts first. A bad old
top is charged using the whole finite graph size and its uncut
highest-bad-witness probability. -/
theorem normalizedFullBox_ones_of_uncut_witness (n B b : ℕ) [NeZero B] (hb : 3 ≤ b)
    (p : ℝ) (L K M : ℕ) (slope κ : ℝ) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hK : K < B) (hface : 0 < B^((n+3)-1) - 2*(K*B^((n+3)-2)))
    (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (axis : Fin (n+3))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1) :
    let hb₀ : 0 < b := by omega
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (anchor : Site (n+3)) (top : ℕ) (rate : I), 0 < (rate : ℝ) →
      FullBoxWitnessBound anchor B b top p L K M slope (ENNReal.ofReal (Real.exp (-κ))) →
      let sites := cellSites anchor (B*b^top)
      let select := fullBoxMomentCoreRule (B := B) (top := top) anchor hb₀ L K M slope
      (∑ z : PositiveMomentReport sites p select, z.normalizedMass rate *
        ∑ x, z.onesPotential x) ≤ U / (rate : ℝ) := by
  intro hb₀
  have hb₂ : 2 ≤ b := by omega
  have branch : 3 ≤ b^(n+3) := hb.trans (by
    simpa using Nat.pow_le_pow_right hb₀ (show 1 ≤ n+3 by omega))
  let face := B^((n+3)-1) - 2*(K*B^((n+3)-2))
  let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
  let H : ℝ := 64 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
  let Q : ℝ := 8 * (L : ℝ) + 2*H
  let rad := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2 * ((10*Q+20)/face)
  let K₀ : ℝ := 16*(L : ℝ)+8+2*H
  let v := (B : ℝ)^(n+3)
  let r := (b : ℝ)^(2*(n+3)+1)
  let w := (b : ℝ)^(4*(n+3))
  have hr : 1 ≤ r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hw : 1 ≤ w := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  obtain ⟨D,hD⟩ := sampledCell_projectionDepthTotal_of_uncut_witness (B := B)
    p L K M slope κ r hκ hr hsmall hb₀ branch
  obtain ⟨F,hF⟩ := oldProjectedMassSq_integral_of_uncut_witness (B := B)
    p L K M slope κ hκ hsmall hb₂ branch
  obtain ⟨J,hJ₀,hJ⟩ := branching_exception_cost_le hw hκ (by norm_num : (0 : ℝ) ≤ 1)
  let E₀ : ℝ := 8*(L : ℝ)*(L+1)+2*H*(L+1)
  let E₁ : ℝ := (2*((10*Q+20)/face)+2*H)*v^2
  let R₀ : ℝ := 8*max rad 0 + 2*K₀
  let N₀ : ℝ := v^4 * (1+2*((n+3 : ℕ) : ℝ))^2
  have hE₁ : 0 ≤ E₁ := by dsimp [E₁,Q,H,v]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀,K₀,H]; positivity
  let U := 6*(E₀+E₁*max D 0) + 2*R₀*max F 0 + N₀*J
  have hU : 0 ≤ U := by dsimp only [U,E₀,H,N₀,v]; positivity
  refine ⟨U,hU,?_⟩
  intro anchor top rate hrate witness sites select
  let μ := markedBoxLaw sites p
  let ν := cutLaw sites rate
  let old := uncutCellBase sites anchor B L K M slope
  let dep z := projectionDepthTotal (top := top) (roots := ({0} : Finset (Site (n+3))))
    hb₀ branch (old z) r
  let mass z := oldProjectedMassSq (top := top) hb₀ branch (old z) v
  let g (z : MarkedSample sites) (cut : CutSample sites) :=
    (sampleVolume sites cut).markedProfileOnesTotal (select cut) z
  let bad : Set (MarkedSample sites) := {z | ¬physicalTileGood b (old z) top 0}
  let N : ℝ := ((sites.card : ℝ) * ((sites.card : ℝ) * (1 + 2 * (n+3 : ℕ))))^2
  have hconst (f : MarkedSample sites → ℝ) :
      (∫ z, f z.1 ∂markedFiniteLaw sites p rate) = ∫ z, f z ∂μ := by
    unfold markedFiniteLaw
    rw [integral_prod _ Integrable.of_finite]
    simp [μ]
  have hd : (∫ z, dep z ∂μ) ≤ max D 0 * sites.card := by
    rw [← hconst dep]
    exact (hD anchor top rate false witness).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hm : (∫ z, mass z ∂μ) ≤ max F 0 * sites.card := by
    rw [← hconst mass]
    exact (hF anchor top rate witness).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hbad : μ.real bad ≤ Real.exp (-κ * (2^top : ℕ)) := by
    have he := witness.top_gap
    have hp : (ENNReal.ofReal (Real.exp (-κ)))^(2^top) =
        ENNReal.ofReal (Real.exp (-κ * (2^top : ℕ))) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hp] at he
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le he
  have hpoly : N = N₀ * w^top := by
    have hc : (sites.card : ℝ) = v * (((b : ℝ)^top)^(n+3)) := by
      rw [show sites.card = (B*b^top)^(n+3) from fullBox_card anchor]
      push_cast
      rw [mul_pow]
    have he : (((b : ℝ)^top)^(n+3))^4 = w^top := by
      dsimp only [w]
      simp only [← pow_mul]
      congr 1
      ring
    dsimp only [N,N₀]
    rw [hc, ← he]
    push_cast
    ring
  have hrare : N * μ.real bad ≤ N₀ * J := by
    calc
      _ ≤ N * Real.exp (-κ * (2^top : ℕ)) :=
        mul_le_mul_of_nonneg_left hbad (sq_nonneg _)
      _ = N₀ * (w^top * (1 * Real.exp (-κ * (2^top : ℕ)))) := by rw [hpoly,one_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ top) (by dsimp [N₀]; positivity)
  have hf (z : MarkedSample sites) (cut : CutSample sites) : g z cut ≤ N := by
    let V := sampleVolume sites cut
    let a : FairProfile V.sites V.cuts := ⟨z,V.markedProfileReferenceSigns z⟩
    let core := select cut (fun i => (z i).1) (observedActiveBits V a)
    let ω := profileEnvironment sites z
    let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω a.2)
    let G := V.directed ω core O
    let u := (G.grounded_existsUnique (V.reachesGround ω core O) (fun _ => 1)).exists.choose
    have hu := (G.grounded_existsUnique (V.reachesGround ω core O) (fun _ => 1)).exists.choose_spec
    exact (G.grounded_ones_card_bound (V.reachesGround ω core O) u hu).trans
      (physicalGrounding_size_bound V ω core)
  have hpoint : ∀ᵐ z ∂μ, (∫ cut, g z cut ∂ν) ≤
      2*(3*((sites.card : ℝ)*E₀+E₁*dep z)+R₀*mass z/rate) +
      bad.indicator (fun _ => N) z := by
    filter_upwards [markedBoxLaw_ae_blank_straight sites p] with z hz
    by_cases hgood : physicalTileGood b (old z) top 0
    · rw [Set.indicator_of_notMem (show z ∉ bad from fun h => h hgood),add_zero]
      have hbz : ∀ x, sampleMark z x = false →
          extendSample sites (fun i => (z i).2) x = Matching.straight (n+3) := by
        intro x hx
        by_cases hh : x ∈ sites
        · simp only [sampleMark,dite_eq_left hh] at hx
          simpa only [extendSample,dite_eq_left hh] using hz ⟨x,hh⟩ hx
        · simp [extendSample,hh]
      exact fullBox_groundedOnes_cond_goodOld n B b top hb anchor z L K M slope hK hs
        transverse hne axis rate hrate hbz hgood hface hη
    · rw [Set.indicator_of_mem (show z ∈ bad from hgood)]
      have hi : (∫ cut, g z cut ∂ν) ≤ N := by
        simpa using integral_mono (μ := ν) Integrable.of_finite (integrable_const N) (hf z)
      have hdep : 0 ≤ dep z := by dsimp [dep,projectionDepthTotal]; positivity
      have hmass : 0 ≤ mass z := by
        unfold mass oldProjectedMassSq
        split <;> positivity
      exact hi.trans (le_add_of_nonneg_left (by dsimp [E₀,H]; positivity))
  have hI := integral_mono_ae Integrable.of_finite Integrable.of_finite hpoint
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul,
    integral_div, integral_const_mul,
    integral_indicator_const N (Set.toFinite bad).measurableSet,smul_eq_mul,
    integral_const_mul,mul_comm (μ.real bad) N] at hI
  have hG : (∫ z, ∫ cut, g z cut ∂ν ∂μ) ≤ U * sites.card / rate := by
    have hrate₁ : (rate : ℝ) ≤ 1 := rate.property.2
    have hcard : 1 ≤ (sites.card : ℝ) := by
      have hlen : 0 < B*b^top := Nat.mul_pos (NeZero.pos B) (pow_pos hb₀ _)
      have hc : 0 < sites.card := by
        rw [show sites.card = (B*b^top)^(n+3) from fullBox_card anchor]
        exact pow_pos hlen _
      exact_mod_cast hc
    have hlin := mul_le_mul_of_nonneg_left hd hE₁
    have hmass := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hR₀) hrate.le
    have htime : (6*(E₀+E₁*max D 0)) * sites.card ≤ (6*(E₀+E₁*max D 0))*sites.card/rate :=
      (le_div_iff₀ hrate).mpr (by
        simpa using mul_le_mul_of_nonneg_left hrate₁ (show 0 ≤ (6*(E₀+E₁*max D 0))*sites.card from by
          dsimp [E₀,H]; positivity))
    have hvolume : N₀*J ≤ N₀*J*sites.card/rate := (le_div_iff₀ hrate).mpr (by
      have hn : 0 ≤ N₀*J := by dsimp [N₀]; positivity
      calc
        _ ≤ N₀*J := by simpa using mul_le_mul_of_nonneg_left hrate₁ hn
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hcard hn)
    calc
      _ ≤ _ := hI
      _ ≤ 2*(3*(sites.card*E₀+E₁*(max D 0*sites.card)) +
            R₀*(max F 0*sites.card)/rate) + N₀*J :=
        add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlin) (by norm_num)) hmass)
          (by norm_num)) hrare
      _ = (6*(E₀+E₁*max D 0))*sites.card +
            (2*R₀*max F 0)*sites.card/rate + N₀*J := by ring
      _ ≤ _ := (add_le_add (add_le_add htime le_rfl) hvolume).trans_eq (by dsimp [U]; ring)
  simp_rw [PositiveMomentReport.normalizedMass,div_mul_eq_mul_div,← Finset.sum_div]
  rw [PositiveMomentReport.annealed_ones_eq_markedFiniteLaw sites p rate select]
  have he : (∫ z, (sampleVolume sites z.2).markedProfileOnesTotal (select z.2) z.1
      ∂markedFiniteLaw sites p rate) = ∫ z, ∫ cut, g z cut ∂ν ∂μ := by
    unfold markedFiniteLaw
    exact integral_prod _ Integrable.of_finite
  rw [he]
  by_cases hv : (sites.card : ℝ) = 0
  · simp [hv,div_nonneg hU hrate.le]
  · exact (div_le_div_of_nonneg_right hG (by positivity)).trans_eq (by field_simp [hv,hrate.ne'])

end LorentzMirror.Moments

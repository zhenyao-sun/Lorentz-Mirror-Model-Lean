import LorentzMirror.Homogenization.AmbientAnnealedCurrentError
import LorentzMirror.Homogenization.PhysicalReportCurrentBudgets
import LorentzMirror.Homogenization.PhysicalReportPolynomialError

open MeasureTheory LorentzMirror.Retention
open scoped Classical ENNReal unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Moments.PositiveMomentReport DirectedNetwork

set_option maxHeartbeats 850000 in
/-- One polynomial order works in every rooted box and at every cut
rate. All three terms in the error are controlled on the actual
signed reports by the same original-law witness bound. -/
theorem rootedCurrent_window_of_fullBoxWitness
    (n B b : ℕ) [NeZero B] [NeZero b] (p : ℝ) (hp : 0 < density p)
    (hB : 6 ≤ B) (hb : 16 * (3^(n+3) + 2) ≤ b)
    (L K M N : ℕ) (hbudget : 2*(n+3)*N + (2*(M+1))*K ≤ B/3+1)
    (slope c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal * N)
    (hK : K < B) (hs : 2 * ((n+3 : ℕ) : ℝ) < slope)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank) :
    let face := B^((n+3)-1) - 2 * (K * B^((n+3)-2))
    let η := ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let Q : ℝ := 8 * (L : ℝ) + 128 * ((n+3 : ℕ) : ℝ)^2 * L * (L+1)^2 / slope^2
    let C : ℝ := (Real.sqrt ((b^(n+3) : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2
    η < 1 → 0 < face → 16 * C * (10 * Q + 20) ≤ face →
    ∃ A F Y : ℝ, 0 ≤ A ∧ 0 ≤ F ∧ 0 ≤ Y ∧
      ∀ (t ε clip : ℝ), 1 ≤ t → 0 < ε → 0 < clip →
        ∃ order : ℕ, ∀ (top : ℕ) (rate : I) (a : State (n+3)) (i : Fin (n+3)),
          FullBoxWitnessBound (d := n+3) (fun _ => -((B*b^top/2 : ℕ) : ℤ)) B b top p L K M slope
            (ENNReal.ofReal (Real.exp (-κ))) →
          eLpNorm (fun z => rootedFiniteResolventAt (B := B)
            L M K slope rank hr top a i z - clipIncidenceCurrent clip
              (rootedFinitePolynomialAt (B := B) L M K slope rank hr top a i order
                (integratedHeatCoeff t) z)) 2 (rootedSignedLaw b (n+3) p rate) ≤
            (ENNReal.ofReal (2*(B : ℝ)^(n+3)) * ENNReal.ofReal
              (4 * (A*t^(-(2/15) : ℝ))^2 + 16 * ((n+3 : ℕ) : ℝ) * ε^2 * F +
                2 * clip^(-(1/8) : ℝ) * Y)) ^ (1/2 : ℝ) := by
  intro face η Q C hη hface hcoercive
  have hd : 0 < n+3 := by omega
  obtain ⟨A,Y,hA,hY,hheat⟩ := fullBox_physical_current_heat_and_clipping n B b p hp hB hb
    L K M N hbudget slope c κ hc hκ hsmall hcost hK hs transverse hne hη hface hcoercive
  obtain ⟨R,hjump⟩ := normalizedFullBox_jumpPower_of_uncut_witness p hp hB hb hd
    transverse hne L K M N hbudget slope c κ hc hκ hsmall hcost 2
  let F : ℝ := 4 * ((n+3 : ℕ) : ℝ) * max R 0
  refine ⟨A,F,Y,hA,by dsimp [F]; positivity,hY,?_⟩
  intro t ε clip ht hε hclip
  obtain ⟨order,hw⟩ := normalized_report_resolvent_polynomial_error (d := n+3)
    (A := (A*t^(-(2/15) : ℝ))^2) (F := F) (Y := Y)
    (zero_le_one.trans ht) hε hclip
  refine ⟨order,?_⟩
  intro top rate a i hwitness
  let anchor : Site (n+3) := fun _ => -((B*b^top/2 : ℕ) : ℤ)
  let sites := cellSites anchor (B*b^top)
  let select := fullBoxMomentCoreRule (B := B) (top := top) anchor (NeZero.pos b) L K M slope
  let Z := PositiveMomentReport sites p select
  obtain ⟨hT,hY',_⟩ := hheat anchor top rate i hwitness
  have ht' := hT t ht
  let sum := ∑ z : Z, z.normalizedMass rate * ∑ e,
      (z.graph.gradient (zeroExtend (z.graph.heatTailPotential
        (z.graph.incidence (z.displacement i)) t)) e)^2
  have hsum : 0 ≤ sum := Finset.sum_nonneg fun z _ =>
    mul_nonneg (z.normalizedMass_nonneg rate) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htail : sum ≤ (A*t^(-(2/15) : ℝ))^2 := by
    have he : sum ^ (1/2 : ℝ) = Real.sqrt sum := (Real.sqrt_eq_rpow _).symm
    change sum ^ (1/2 : ℝ) ≤ _ at ht'
    rw [he] at ht'
    exact (Real.sq_sqrt hsum).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht' _)
  have hR : (∑ z : Z, z.normalizedMass rate * ∑ e, (z.displacement i e)^2) ≤ max R 0 := by
    have h := hjump anchor top rate i hwitness
    simpa only [sq_abs] using h.trans (le_max_left R 0)
  have hforce := normalized_report_coordinate_force_sq hd rate i hR
  have herr := hw (selectCore := select) rate i htail hforce hY'
  have htport := rootedIncidenceCurrentError_eLpNorm_le_report (B := B)
    top (NeZero.pos b) L K M slope rank hr a i order (integratedHeatCoeff t) hclip.le p rate
  refine htport.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  change (∑ z : Z, z.normalizedMass rate * ∑ e,
    physicalArrowCurrentError z.volume z.environment z.core z.orientation i order
      (integratedHeatCoeff t) clip e) ≤ _
  have he (z : Z) :
      z.volume.displacement z.environment z.core z.orientation i = z.displacement i := by
    change z.graph.gradient (z.volume.coordinate z.environment z.core i) = z.displacement i
    rw [← coord_eq_physical sites p select z i]
    rfl
  unfold physicalArrowCurrentError
  simp only [he]
  exact herr

end LorentzMirror.Homogenization

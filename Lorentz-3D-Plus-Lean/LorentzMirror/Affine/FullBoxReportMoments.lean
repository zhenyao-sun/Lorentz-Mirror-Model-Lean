import LorentzMirror.Affine.FullBoxScoreMoments
import LorentzMirror.Affine.OriginalReportBudget
import LorentzMirror.Moments.FullBoxCoreReport

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine
open Moments Retention Homogenization
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

/-- Exact transfer of the scaled coordinate fourth moment from the
actual signed reports back to the original marked sample. -/
theorem report_increment_fourth_eq_marked {d : ℕ}
    (sites : Finset (Site d)) (p : ℝ) (rate : I) (axis : Fin d)
    (keep : ∀ c : CutSample sites, BoxFlags (sampleVolume sites c) →
      BoxBits (sampleVolume sites c) → Finset (Site d)) :
    (∑ z : Moments.PositiveMomentReport sites p keep, z.mass rate *
      ∑ e, (PositiveMomentReport.affineIncrement z axis e)^4) / sites.card =
    (∫ u : MarkedSample sites × CutSample sites,
      let V := sampleVolume sites u.2
      let ω := profileEnvironment sites u.1
      let s := V.markedProfileReferenceSigns u.1
      let core := keep u.2 (fun i => (u.1 i).1) (observedActiveBits V ⟨u.1,s⟩)
      let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω s)
      ∑ e : V.Arrow ω core O, |p * V.displacement ω core O axis e|^4
        ∂markedFiniteLaw sites p rate) / sites.card := by
  have h := Moments.PositiveMomentReport.normalized_displacement_natPower_eq_marked sites p rate keep axis 4
  have ha (z : Moments.PositiveMomentReport sites p keep) (e : z.volume.Arrow z.environment z.core z.orientation) :
      PositiveMomentReport.affineIncrement z axis e = p * z.displacement axis e := by
    simp only [PositiveMomentReport.affineIncrement, Affine.CutVolume.increment,
      Moments.PositiveMomentReport.displacement, Moments.PositiveMomentReport.coord_eq_physical,
      Moments.CutVolume.displacement]
  simp only [ha, mul_pow, ← Finset.mul_sum, mul_left_comm _ (p^4), ← Finset.mul_sum, ← mul_div_assoc]
  rw [mul_div_assoc]
  rw [show (∑ z : Moments.PositiveMomentReport sites p keep, z.mass rate * ∑ e, (z.displacement axis e)^4) /
      sites.card = ∑ z : Moments.PositiveMomentReport sites p keep, z.normalizedMass rate * ∑ e, |z.displacement axis e|^4 by
        simp only [Moments.PositiveMomentReport.normalizedMass, div_mul_eq_mul_div,
          ← Finset.sum_div, show (4 : ℕ) = 2*2 by decide, pow_mul, sq_abs]]
  rw [h]
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [abs_mul,mul_pow, ← Finset.mul_sum,
    show (4 : ℕ) = 2*2 by decide, pow_mul, sq_abs]
  rfl

variable {d B b top : ℕ} [NeZero B]

/-- The report used for affine estimates is exactly the input
selector of the stopped-walk moment theorem. -/
theorem fullBox_affineCore_eq_momentCore (anchor : Site d) (hb : 0 < b)
    (L K M : ℕ) (h : ℝ) (c : CutSample (cellSites anchor (B*b^top))) :
    fullBoxReportCore (B := B) (top := top) anchor hb L K M h c =
      fullBoxMomentCoreRule (B := B) (top := top) anchor hb L K M h c := by
  rfl

/-- The report fourth moment has the short intensity and rare-jump
prefactor on the same reconstructed post-cut physical graph. -/
theorem fullBox_report_increment_fourth_of_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^d+2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N)
    (axis : Fin d) (hseries : (b : ℝ)^4 * Real.exp (-min c κ) ≤ 1/2)
    (anchor : Site d) (top : ℕ) (rate : I)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let C := 2*b*B
    let A : ℝ := 4 + (2*3^d : ℕ)*2
    let q := Real.exp (-min c κ)
    let sites := cellSites anchor (B*b^top)
    let hb₀ : 0 < b := by
      have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
      omega
    let keep := fullBoxReportCore (B := B) (top := top) anchor hb₀ L K M h
    (∑ z : Moments.PositiveMomentReport sites p keep, z.mass rate *
      ∑ e, (PositiveMomentReport.affineIncrement z axis e)^4) / sites.card ≤
      ((p*(((C*b : ℕ) : ℝ)+2))^4 *
          (2*(d : ℝ)*(density p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^4 * (4*(d : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^4 * (2*A*(b : ℝ)^4*q^2)))) /
          sites.card := by
  intro C A q sites hb₀ keep
  rw [report_increment_fourth_eq_marked]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let base := sampledCellBase sites anchor B L K M h true
  let corners z := frontierCorners anchor B b top (base z)
  let vol (z : MarkedSample sites × CutSample sites) := sampleVolume sites z.2
  let env (z : MarkedSample sites × CutSample sites) := profileEnvironment sites z.1
  let core z := (vol z).retainedCore (env z) (sampleMark z.1) (corners z)
    (frontierCorners_inside anchor hb₀ (base z))
  let O z := (vol z).orientationFromSigns (env z) (core z)
    ((vol z).pathSignsOfHalfSigns (env z) ((vol z).markedProfileReferenceSigns z.1))
  have ht := fullBox_increment_moment_of_witness p hp hB hb hd transverse offAxis L K M N
    hbudget h c κ hc hκ hsmall hcost axis 4 hseries anchor top rate w O
  refine le_trans (le_of_eq ?_) ht
  apply integral_congr_ae
  filter_upwards with u
  let V := vol u
  let v : FairProfile V.sites V.cuts := ⟨u.1,V.markedProfileReferenceSigns u.1⟩
  have he : keep u.2 (fun x => (u.1 x).1) (observedActiveBits V v) = core u :=
    fullBoxReportCore_eq anchor hb₀ L K M h u.2 v
  let f (k : Finset (Site d)) :=
    ∑ e : V.Arrow (env u) k
        (V.orientationFromSigns (env u) k (V.pathSignsOfHalfSigns (env u) v.2)),
      |p * V.displacement (env u) k _ axis e|^4
  exact congrArg f he

end
end LorentzMirror.Affine

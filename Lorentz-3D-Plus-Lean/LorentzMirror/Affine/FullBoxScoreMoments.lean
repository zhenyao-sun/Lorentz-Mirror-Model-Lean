import LorentzMirror.Affine.FullBoxReportCore
import LorentzMirror.Affine.PhysicalLongJumpMoment
import LorentzMirror.Affine.LocalFaceScoreMoment
import LorentzMirror.Affine.PhysicalWeightedFaceMoment
import LorentzMirror.Moments.ReportJumpTransfer

open MeasureTheory
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine

open Moments Retention Homogenization DirectedNetwork
open _root_.LorentzMirror.Moments.CutVolume

noncomputable section

variable {d B b top : ℕ} [NeZero B]

/-- Keep the factor from the rare long tails alongside the original
mark and cut intensity in the short increment estimate. -/
theorem fullBox_increment_moment_of_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^d+2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N)
    (axis : Fin d) (r : ℕ) (hseries : (b : ℝ)^r * Real.exp (-min c κ) ≤ 1/2)
    (anchor : Site d) (top : ℕ) (rate : I)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let C := 2*b*B
    let A : ℝ := 4 + (2*3^d : ℕ)*2
    let q := Real.exp (-min c κ)
    let sites := cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L K M h true
    let corners z := frontierCorners anchor B b top (base z)
    let vol z := sampleVolume sites z.2
    let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
    let core z := (vol z).retainedCore (env z) (sampleMark z.1) (corners z)
      (frontierCorners_inside anchor (show 0 < b by
        have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
        omega) (base z))
    ∀ O : ∀ z, (vol z).Orientation (env z) (core z),
      (∫ z, ∑ e : (vol z).Arrow (env z) (core z) (O z),
        |p * (vol z).displacement (env z) (core z) (O z) axis e|^r
          ∂markedFiniteLaw sites p rate) ≤
        (p*(((C*b : ℕ) : ℝ)+2))^r *
          (2*(d : ℝ)*(density p + (rate : ℝ))*sites.card + exteriorPortCount sites) +
        (2*p)^r * (4*(d : ℝ)*sites.card * (((C*b : ℕ) : ℝ)^r * (2*A*(b : ℝ)^r*q^2))) := by
  intro C A q sites base corners vol env core O
  have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
  have hb' : 1 < b := by omega
  have hp' : 0 < p := by
    unfold density at hp
    by_contra! hh
    simpa [max_eq_left hh] using hp
  have hq : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_min hc.le hκ.le))
  exact markedFiniteLaw_bulk_increment_moment sites p hp'.le rate axis r hb' (by positivity)
    (Real.exp_pos _).le hq (by positivity) hseries corners
    (fun z => frontierCorners_inside anchor (by omega) (base z))
    (markedFiniteLaw_fullBox_longJump_of_uncut_witness p hp hB hb hd transverse offAxis L K M N
      hbudget h c κ hc hκ hsmall hcost anchor top rate w) O

/-- Every actual oriented face score in the full box, including
failed-coupling samples, has the same explicit moment estimate. -/
theorem fullBox_bondScore_moment_of_witness
    (p : ℝ) (hp : 0 < density p) (hB : 6 ≤ B) (hb : 16*(3^d+2) ≤ b)
    (hd : 0 < d) (transverse : Fin d → Fin d) (offAxis : ∀ i, transverse i ≠ i)
    (L K M N : ℕ) (hbudget : 2*d*N + (2*(M+1))*K ≤ B/3+1)
    (h c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c + Real.log ((((3*b)^d+1)^(3^d) : ℕ) : ℝ) ≤ (flagLowerMass d p).toReal*N)
    (axis : Fin d) (depth r : ℕ) (hseries : (b : ℝ)^(d+r) * Real.exp (-min c κ) ≤ 1/2)
    (anchor : Site d) (top : ℕ) (rate : I)
    (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ)))) :
    let C := 2*b*B
    let A : ℝ := 4 + (2*3^d : ℕ)*2
    let q := Real.exp (-min c κ)
    let sites := cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L K M h true
    let corners z := frontierCorners anchor B b top (base z)
    let vol z := sampleVolume sites z.2
    let env (z : MarkedSample sites × CutSample sites) := extendSample sites (fun i => (z.1 i).2)
    let core z := (vol z).retainedCore (env z) (sampleMark z.1) (corners z)
      (frontierCorners_inside anchor (show 0 < b by
        have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
        omega) (base z))
    ∀ (O : ∀ z, (vol z).Orientation (env z) (core z)) (root : sites × Port d),
      let flux z :=
        let G := (vol z).directed (env z) (core z) (O z)
        let inc e := p * (vol z).displacement (env z) (core z) (O z) axis e
        Affine.CutVolume.bondScore (vol z) (env z) (core z) (O z)
          (G.fluxWeight inc (trial G inc depth)) root
      let F := ((2*d : ℕ) : ℝ) * (7*((depth+1 : ℕ) : ℝ)*(C : ℝ))^d
      (∫ z, |flux z|^r ∂markedFiniteLaw sites p rate) ≤
        ((2*(depth : ℝ)+1)*p*(C*b : ℕ))^r *
          (1+2*(F*A)*(b : ℝ)^r*((b : ℝ)^d*q)^2) := by
  intro C A q sites base corners vol env core O root flux F
  have hn := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^d))
  have hb' : 1 < b := by omega
  have hp' : 0 < p := by
    unfold density at hp
    by_contra! hh
    simpa [max_eq_left hh] using hp
  have hs : (b : ℝ)^r*((b : ℝ)^d*q) ≤ 1/2 := by
    simpa only [pow_add, mul_comm (↑b ^ d : ℝ) (↑b ^ r),mul_assoc] using hseries
  have hq1 : (b : ℝ)^d*q ≤ 1 := by
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from hb'.le)
    have h := le_mul_of_one_le_left (show 0 ≤ (b : ℝ)^d*q from by dsimp [q]; positivity)
      (one_le_pow₀ (n := r) hb1)
    linarith
  have hC : 2 ≤ C := by
    dsimp [C]
    have hpos : 1 ≤ b*B := Nat.mul_pos (by omega) (by omega)
    simpa only [Nat.mul_one, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hpos
  apply markedFiniteLaw_local_bondScore_moment sites p hp' rate axis depth r root hb' hC
    (Real.exp_pos _).le (by positivity) hq1 hs core O
  intro y j hj
  have ht := markedFiniteLaw_fullBox_longJump_of_uncut_witness p hp hB hb hd transverse offAxis L K M N
    hbudget h c κ hc hκ hsmall hcost anchor top rate w (y,false) j hj
  have he : {z | C*b^j ≤ (vol z).dartJumpDiameter (env z) (core z) (.inl y)} =
      {z | (vol z).LongJumpThrough (env z) (core z) ((vol z).sampleDartLabel (y,false)) ((C*b^j : ℕ) : ℝ)} := by
    ext z
    exact (vol z).dartJumpDiameter_tail (env z) (core z) (.inl y)
      (show 0 < C*b^j by positivity)
  rw [he]
  exact ht

/-- Both depths of an actual full-box face use the same original
hierarchy, before or after cuts. The fourth moment is uniform in the box and cut
rate once the one physical witness estimate is supplied. -/
theorem fullBox_face_route_weight_fourth_of_witness
    (d b : ℕ) (hb : 0 < b) (hs : 3 ≤ b^d) (κ : ℝ) (hκ : 0 < κ)
    (hsmall : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2) (post : Bool := false) :
    ∃ T : ℝ, ∀ {B : ℕ} [NeZero B] (anchor : Site d) (p : ℝ) (rate : I)
      (top L K M : ℕ) (h : ℝ)
      (w : FullBoxWitnessBound anchor B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
      (x : FullBottom b top ({0} : Finset (Site d))) (y : Option (FullBottom b top {0})),
      let sites := cellSites anchor (B*b^top)
      let base := sampledCellBase sites anchor B L K M h post
      let W z := (b : ℝ)^((2*d+1)*max (sampledProjectionDepth hb hs (base z) x)
        ((y.map (sampledProjectionDepth hb hs (base z))).getD 0))
      (∫ z, (W z)^4 ∂markedFiniteLaw sites p rate) ≤ T := by
  obtain ⟨T,hT⟩ := actual_face_route_weight_fourth d b hb hs κ 2 hκ (by norm_num)
  refine ⟨T,?_⟩
  intro B _ anchor p rate top L K M h w x y sites base W
  let μ := markedFiniteLaw sites p rate
  let : IsProbabilityMeasure μ := by unfold μ markedFiniteLaw; infer_instance
  exact hT μ base x y (fun z _ j hj =>
    sampledCell_ancestor_tail_of_witness anchor p rate hb L K M h κ post hsmall w z j hj)

end
end LorentzMirror.Affine

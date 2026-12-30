import LorentzMirror.Affine.MarkedSignedBulk
import LorentzMirror.Affine.UnsignedCoinAverage

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention

noncomputable section

variable {d : ℕ} {sites : Finset (Site d)}

/-- An ambient coin observable on the original finite marked tables
and cuts is exactly its expectation under the original finite fair
profile law. The observable may depend on the entire physical signed
graph, including the core and the actual boundary arrows. -/
theorem integral_markedAmbient_eq_fairProfile (p : ℝ) (rate : I)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ)
    (g : ∀ c : CutSample sites, FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts → ℝ) :
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let markedCost (w : MarkedSample sites × CutSample sites) (u : ℕ → Bool) :=
      let V := sampleVolume sites w.2
      let ω := profileEnvironment sites w.1
      g w.2 ⟨w.1,V.pathCoinsEquivHalfSigns ω (fun j => u (embed w.2 j.val.val.val))⟩
    (∫ w, ∫ u, markedCost w u ∂coins ∂markedFiniteLaw sites p rate) =
      ∫ c, ∫ a, g c a ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate := by
  intro coins markedCost
  have : IsProbabilityMeasure (markedFiniteLaw sites p rate) := by unfold markedFiniteLaw; infer_instance
  rw [markedFiniteLaw,integral_prod_symm _ Integrable.of_finite]
  apply integral_congr_ae
  exact ae_of_all _ fun c => by
    let V := sampleVolume sites c
    let cost (w : MarkedSample sites) :=
      let ω := profileEnvironment sites w
      ∫ u, g c ⟨w,V.pathCoinsEquivHalfSigns ω u⟩ ∂V.pathCoinLaw ω
    change (∫ w, ∫ u, markedCost (w,c) u ∂coins ∂markedBoxLaw sites p) =
      ∫ a, g c a ∂fairProfileLaw V.sites V.cuts p
    rw [V.integral_fairProfile_eq_marked_coin p (g c)]
    have he (w : MarkedSample sites) :
        (∫ u, markedCost (w,c) u ∂coins) = cost w := by
      let ω := profileEnvironment sites w
      let f (u : V.PathRepresentative ω → Bool) := g c ⟨w,V.pathCoinsEquivHalfSigns ω u⟩
      let pick (u : ℕ → Bool) (j : V.PathRepresentative ω) := u (embed c j.val.val.val)
      have hm : Measurable pick := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
      change (∫ u, f (pick u) ∂coins) = ∫ u, f u ∂V.pathCoinLaw ω
      rw [← integral_map hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
        ambient_physical_coins_law V ω (embed c)]
    change (∫ w, ∫ u, markedCost (w,c) u ∂coins ∂markedBoxLaw sites p) = _
    simp_rw [he]
    rw [integral_fintype (Integrable.of_finite : Integrable cost (markedBoxLaw sites p))]
    rfl

variable {B : ℕ} [NeZero B]

/-- The normalized marked bulk term in the quantitative comparison
is precisely the signed fair-profile bulk of the original cut graph. -/
theorem actualMarkedBulk_eq_fairProfile (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let X := actualMarkedBulk corners inside embed axis p K
    (∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂markedFiniteLaw sites p rate) =
      ∫ c, ∫ a,
        let V := sampleVolume sites c
        let ω := profileEnvironment sites a.1
        let S := V.pathSignsOfHalfSigns ω a.2
        ∑ x : sites, CutVolume.bulkTrialAt V ω (markedBulkCore corners inside (a.1,c)) S axis p K x
      ∂fairProfileLaw (sampleVolume sites c).sites (sampleVolume sites c).cuts p ∂cutLaw sites rate := by
  intro coins X
  let g (c : CutSample sites) (a : FairProfile (sampleVolume sites c).sites (sampleVolume sites c).cuts) :=
    let V := sampleVolume sites c
    let ω := profileEnvironment sites a.1
    let S := V.pathSignsOfHalfSigns ω a.2
    ∑ x : sites, CutVolume.bulkTrialAt V ω (markedBulkCore corners inside (a.1,c)) S axis p K x
  have hw (w : MarkedSample sites × CutSample sites) :
      (∑ x : sites, ∫ u, X (w,x) u ∂coins) =
        ∫ u, g w.2 ⟨w.1,(sampleVolume sites w.2).pathCoinsEquivHalfSigns (profileEnvironment sites w.1)
            (fun j => u (embed w.2 j.val.val.val))⟩ ∂coins := by
    have hi (x : sites) : Integrable (X (w,x)) coins := by
      let V := sampleVolume sites w.2
      let ω := profileEnvironment sites w.1
      let load (c : V.PathRepresentative ω → Bool) :=
        CutVolume.bulkTrialAt V ω (markedBulkCore corners inside w)
          (V.signsOfCoins ω c) axis p K x
      let read (u : ℕ → Bool) (j : V.PathRepresentative ω) := u (embed w.2 j.val.val.val)
      have h : MeasurePreserving read coins (V.pathCoinLaw ω) :=
        ⟨measurable_pi_iff.mpr (fun _ => measurable_pi_apply _),ambient_physical_coins_law V ω (embed w.2)⟩
      exact (h.integrable_comp (measurable_of_countable load).aestronglyMeasurable).2 Integrable.of_finite
    rw [← integral_finsetSum _ (fun x _ => hi x)]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      simp only [g,X,actualMarkedBulk,Moments.CutVolume.pathCoinsEquivHalfSigns,
        Moments.CutVolume.pathCoinsEquivSigns,Equiv.trans_apply,Equiv.coe_fn_mk]
      rw [Moments.CutVolume.pathSignsOfHalfSigns_physicalHalfSigns]
  exact (integral_congr_ae (ae_of_all _ hw)).trans (integral_markedAmbient_eq_fairProfile p rate embed g)

/-- Exact bulk and terminal decomposition under the original finite
fair-profile law. The bulk is the one in the marked coupling, and
the boundary term uses the same retained graph and trial corrector. -/
theorem actualMarkedBulk_add_terminal_eq_fairTrial (p : ℝ) (rate : I) (axis : Fin d) (K : ℕ)
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ w c, c ∈ corners w → CutVolume.cellSites c B ⊆ (sampleVolume sites w.2).sites)
    (embed : ∀ c : CutSample sites, (sampleVolume sites c).Dart ↪ ℕ) :
    let coins := Measure.infinitePi (fun _ : ℕ => fairCoin)
    let X := actualMarkedBulk corners inside embed axis p K
    let V (c : CutSample sites) := sampleVolume sites c
    let ω (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) := profileEnvironment sites a.1
    let S (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) := (V c).pathSignsOfHalfSigns (ω c a) a.2
    let core (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) :=
      markedBulkCore corners inside (a.1,c)
    let G (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) :=
      (V c).directed (ω c a) (core c a) ((V c).orientationFromSigns (ω c a) (core c a) (S c a))
    let inc (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) :=
      CutVolume.increment (V c) (ω c a) (core c a) (S c a) axis p
    let u (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) := trial (G c a) (inc c a) K
    (∫ c, ∫ a, affineEnergy (G c a) (inc c a) (u c a) ∂fairProfileLaw (V c).sites (V c).cuts p ∂cutLaw sites rate) =
      (∫ w, ∑ x : sites, ∫ u, X (w,x) u ∂coins ∂markedFiniteLaw sites p rate) +
      ∫ c, ∫ a, ∑ e ∈ (G c a).boundaryEdges, (corrected (G c a) (inc c a) (u c a) e)^2
        ∂fairProfileLaw (V c).sites (V c).cuts p ∂cutLaw sites rate := by
  intro coins X V ω S core G inc u
  rw [actualMarkedBulk_eq_fairProfile p rate axis K corners inside embed]
  let bulk (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) :=
    ∑ x : sites, CutVolume.bulkTrialAt (V c) (ω c a) (core c a) (S c a) axis p K x
  let boundary (c : CutSample sites) (a : FairProfile (V c).sites (V c).cuts) :=
    ∑ e ∈ (G c a).boundaryEdges, (corrected (G c a) (inc c a) (u c a) e)^2
  let μ (c : CutSample sites) := fairProfileLaw (V c).sites (V c).cuts p
  change (∫ c, ∫ a, affineEnergy (G c a) (inc c a) (u c a) ∂μ c ∂cutLaw sites rate) =
    (∫ c, ∫ a, bulk c a ∂μ c ∂cutLaw sites rate) + ∫ c, ∫ a, boundary c a ∂μ c ∂cutLaw sites rate
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  apply integral_congr_ae
  exact ae_of_all _ fun c => by
    haveI : IsProbabilityMeasure (μ c) := by unfold μ; infer_instance
    change (∫ a, affineEnergy (G c a) (inc c a) (u c a) ∂μ c) =
      (∫ a, bulk c a ∂μ c) + ∫ a, boundary c a ∂μ c
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    apply integral_congr_ae
    exact ae_of_all _ fun a =>
      CutVolume.affineEnergy_eq_bulkTrial_add_boundary (V c) (ω c a) (core c a) (S c a) axis p K

end
end LorentzMirror.Affine.Raw

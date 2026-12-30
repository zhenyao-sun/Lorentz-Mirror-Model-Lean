import LorentzMirror.Moments.ReportHeatTraceTransfer

namespace LorentzMirror.Affine.CutVolume.SameUnsignedExposure
open Moments DirectedNetwork
open scoped BigOperators Matrix Classical
variable {d : ℕ} {V : Moments.CutVolume d} {ω η : Environment d} {core : Finset (Site d)}
  (H : SameUnsignedExposure V ω η core) (O : V.Orientation η core)

local notation "R" => H.pullOrientation O
local notation "G" => V.directed ω core R
local notation "G'" => V.directed η core O
local notation "J" => H.interiorEquiv
local notation "E" => H.pullArrowEquiv O

include H in
theorem pull_displacement_eq (i : Fin d) (e : V.Arrow ω core R) :
    V.displacement η core O i (E e) = V.displacement ω core R i e := by
  have hc (x : V.Interior ω core ⊕ V.Terminal) :
      V.coordinate η core i (x.map J id) = V.coordinate ω core i x := by cases x <;> rfl
  simp only [Moments.CutVolume.displacement,gradient,H.pullArrow_tail,H.pullArrow_head,hc]

include H in
theorem pull_incidence_eq (a : V.Arrow ω core R → ℝ) :
    (G').incidence (a ∘ (E).symm) = (G).incidence a ∘ (J).symm := by
  have hp (v : V.Interior ω core → ℝ) :
      (∑ y, (v ∘ (J).symm) y * (G').incidence (a ∘ (E).symm) y) = ∑ x, v x * (G).incidence a x := by
    rw [(G').pair_incidence,(G).pair_incidence]
    symm
    apply Finset.sum_equiv E (by simp)
    intro e _
    have hv (x : V.Interior ω core ⊕ V.Terminal) :
        zeroExtend (v ∘ (J).symm) (x.map J id) = zeroExtend v x := by cases x <;> simp
    simp only [Function.comp_apply,Equiv.symm_apply_apply,H.pullArrow_tail,H.pullArrow_head,hv]
  funext y
  have hl : Pi.single ((J).symm y) (1 : ℝ) ∘ (J).symm = Pi.single y 1 := by
    funext x
    simp [Pi.single_apply,Equiv.apply_eq_iff_eq]
  have he := hp (Pi.single ((J).symm y) 1)
  rw [hl] at he
  simpa [Pi.single_apply,ite_mul,Function.comp_apply] using he

include H in
theorem signedHeat_pair_transport (i : Fin d) (t M : ℝ) :
    (G').energy ((G').groundedHeat t *ᵥ (G').incidence (V.displacement η core O i)) =
      (G).energy ((G).groundedHeat t *ᵥ (G).incidence (V.displacement ω core R i)) ∧
    (∑ y, (G').incidenceVariance M (V.displacement η core O i) y * (G').groundedHeat t y y) =
      ∑ x, (G).incidenceVariance M (V.displacement ω core R i) x * (G).groundedHeat t x x := by
  have ha : V.displacement η core O i = V.displacement ω core R i ∘ (E).symm := by
    funext f
    simpa using H.pull_displacement_eq O i ((E).symm f)
  constructor
  · rw [ha,H.pull_incidence_eq O,H.groundedHeat_energy_transport R O]
  · rw [← H.groundedHeat_transport R O]
    unfold incidenceVariance
    have he : (fun y => (V.displacement η core O i y)^2) =
        (fun x => (V.displacement ω core R i x)^2) ∘ (E).symm := by
      rw [ha]
      rfl
    simp_rw [he,H.pull_incidence_eq O]
    exact (J).symm.sum_comp (fun x => 2*M * (G).incidence
      (fun f => (V.displacement ω core R i f)^2) x * (G).groundedHeat t x x)

end LorentzMirror.Affine.CutVolume.SameUnsignedExposure

namespace LorentzMirror.Moments.CutVolume
open Affine.Raw Retention Homogenization DirectedNetwork
open scoped BigOperators Matrix Classical
variable {d : ℕ} (V : CutVolume d) (select : BoxFlags V → BoxBits V → Finset (Site d))

noncomputable def fairProfileVarianceTrace (i : Fin d) (t M : ℝ) (u : FairProfile V.sites V.cuts) : ℝ :=
  let ω := profileEnvironment V.sites u.1
  let core := select (fun x => (u.1 x).1) (observedActiveBits V u)
  let O := V.orientationFromSigns ω core (V.pathSignsOfHalfSigns ω u.2)
  let G := V.directed ω core O
  ∑ x, G.incidenceVariance M (V.displacement ω core O i) x * G.groundedHeat t x x

noncomputable def fairProfileHeatCurrent (i : Fin d) (t : ℝ) (u : FairProfile V.sites V.cuts) : ℝ :=
  physicalFairHeatEnergy V (select (fun x => (u.1 x).1) (observedActiveBits V u)) i t u

/-- Both observables descend to the exact signed report. The equality
uses the measured orientation of every active dart. -/
theorem fairProfileHeatCovariance_eq_of_report (i : Fin d) (t M : ℝ)
    {a b : FairProfile V.sites V.cuts}
    (ha : validMarkedProfile V a) (hb : validMarkedProfile V b)
    (h : finiteObservedGrid V select a = finiteObservedGrid V select b) :
    V.fairProfileHeatCurrent select i t a = V.fairProfileHeatCurrent select i t b ∧
      V.fairProfileVarianceTrace select i t M a = V.fairProfileVarianceTrace select i t M b := by
  obtain ⟨hB,hf,hcore,hknown⟩ := finiteObservedGrid_data_eq V select ha hb h
  let ω := profileEnvironment V.sites a.1
  let η := profileEnvironment V.sites b.1
  let c := select (fun x => (a.1 x).1) (observedActiveBits V a)
  have hh : unsignedReport V c a = unsignedReport V c b := by
    refine Prod.ext hf (Prod.ext ?_ (congrArg BoxOrientation.active hB))
    change V.exposureKnown ω c = V.exposureKnown η c
    exact hknown.trans (congrArg (V.exposureKnown η) hcore.symm)
  let H := unsignedReport_common V c a b hh
  let s := V.pathSignsOfHalfSigns ω a.2
  let u := V.pathSignsOfHalfSigns η b.2
  let R := V.orientationFromSigns ω c s
  let O := V.orientationFromSigns η c u
  have he : H.pullOrientation O = R := H.pullOrientation_eq_of_report s u hB
  have htr := H.signedHeat_pair_transport O i t M
  rw [he] at htr
  constructor
  · let F (k : Finset (Site d)) := physicalFairHeatEnergy V k i t b
    exact htr.1.symm.trans (congrArg F hcore)
  · let F (k : Finset (Site d)) : ℝ :=
      let P := V.orientationFromSigns η k u
      let G := V.directed η k P
      ∑ x, G.incidenceVariance M (V.displacement η k P i) x * G.groundedHeat t x x
    exact htr.2.symm.trans (congrArg F hcore)

end LorentzMirror.Moments.CutVolume

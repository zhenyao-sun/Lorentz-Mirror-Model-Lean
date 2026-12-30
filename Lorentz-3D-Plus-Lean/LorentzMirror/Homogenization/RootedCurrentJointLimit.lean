import LorentzMirror.Homogenization.RootedFiniteCurrentMeasurable
import LorentzMirror.Homogenization.RootedCurrentMeasurable
import LorentzMirror.Homogenization.RootedScoreProjection

open Filter MeasureTheory
open scoped Classical BigOperators unitInterval Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

variable (lineCap trailCap incompleteCap expansion : ℝ) (rank : State d → ℕ)

noncomputable def rootedInfinitePolynomialAt (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) (z : RootedSignedSample b d) : ℝ :=
  let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
  if a.2 ∈ reportedActiveCorePorts g a.1 then
    ((reportedCurrentEndpoint g (.inl a)).map
      (reportedPolynomialCurrent g (fun q => (g q).2.2.2.1) i N coeff (.inl a))).getD 0
  else 0

local instance jointCurrentReadoutSpace : MeasurableSpace (RootedGraphReadout d) := ⊤

theorem measurable_rootedInfinitePolynomialAt (a : State d) (i : Fin d)
    (N : ℕ) (coeff : ℕ → ℝ) :
    Measurable (rootedInfinitePolynomialAt (B := B) (b := b) lineCap trailCap incompleteCap expansion
      rank a i N coeff) := by
  let R := rootedGraphReport (B := B) (b := b) lineCap trailCap incompleteCap expansion rank
  have hm := measurable_rootedGraphReport (B := B) (b := b)
    lineCap trailCap incompleteCap expansion rank
  have hactive := measurableSet_reportedActiveCorePort a.1 a.2
  unfold rootedInfinitePolynomialAt
  exact ((measurable_reportedPhysicalPolynomialCurrent_at i N coeff (.inl a)).comp hm).ite
    (hm hactive) measurable_const

private theorem rootedPolynomial_cutSection
    (hr : Function.Injective rank) (ξ : Fin d × ℕ → Fin b)
    (η : Site d → Bool × Matching d) (bits : State d → Bool)
    (rate : I) (hpos : 0 < (rate : ℝ))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (fun j k => ξ (j,k)) n)
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    ∀ᵐ cut ∂latticeCutLaw d rate, ∀ᶠ n in atTop,
      rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank hr
        n a i N coeff ((ξ,η,cut),bits) =
      rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank
        a i N coeff ((ξ,η,cut),bits) := by
  filter_upwards [finiteRootedGraphAt_eventually_eq (B := B) lineCap trailCap incompleteCap expansion
      rank hr ξ η bits rate hpos hex,
    finiteNamedPolynomialCurrent_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
      rank hr ξ η bits rate hpos hex,
    markedGridCore_eventually_ae (B := B) lineCap trailCap incompleteCap expansion
      (fun x => (η x).1) (fun x => (η x).2) (fun j k => ξ (j,k))
      (Nat.pos_of_ne_zero (NeZero.ne b)) rate hpos hex] with cut hReport hCurrent hK
  let z : RootedSignedSample b d := ((ξ,η,cut),bits)
  let g := rootedGraphReport (B := B) lineCap trailCap incompleteCap expansion rank z
  let V n := rootedCurrentVolume (B := B) n z
  let K n := rootedCurrentCore (B := B) lineCap trailCap incompleteCap expansion n z
  let s n := rootedCurrentSigns (B := B) rank hr n z
  have gate : ∀ᶠ n in atTop, a.2 ∈ finiteCurrentPorts (V n) (sampleMatching z.1) (s n) (K n) a.1 ↔
      a.2 ∈ reportedActiveCorePorts g a.1 := by
    filter_upwards [hex a.1,hReport a,hK a.1] with n hx h he
    have ha := congrArg (fun r : RootedGraphReadout d => r.2.2.1) h
    change (finiteRootedGraphAt (V n) (sampleMatching z.1) (s n) (K n) (sampleMark z.1) a).2.2.1 =
      (g a).2.2.1 at ha
    have hx' : a.1 ∈ (V n).sites := hx
    simp only [finiteRootedGraphAt,dite_eq_left hx'] at ha
    have hk : a.1 ∈ K n ↔ a.1 ∈ reportedCore g := he.trans (by
      rw [reportedCore_eq_rootedInfiniteCore (B := B) lineCap trailCap incompleteCap expansion rank z a.2]
      rfl)
    simp only [finiteCurrentPorts,reportedActiveCorePorts,Finset.mem_filter,Finset.mem_univ,true_and,hk,
      ← ha,decide_eq_true_eq]
  change ∀ᶠ n in atTop, rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion
    rank hr n a i N coeff z = rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion
    rank a i N coeff z
  by_cases ha : a.2 ∈ reportedActiveCorePorts g a.1
  · have h := hCurrent a.1 a.2 i N coeff ha
    filter_upwards [gate,h] with n hg he
    unfold rootedFinitePolynomialAt rootedInfinitePolynomialAt
    rw [ite_eq_left (hg.mpr ha),ite_eq_left ha]
    exact congrArg (fun y : Option ℝ => y.getD 0) he
  · filter_upwards [gate] with n hg
    unfold rootedFinitePolynomialAt rootedInfinitePolynomialAt
    rw [ite_eq_right (fun h => ha (hg.mp h)),ite_eq_right ha]

private def cutLastCurrent (z : (((Fin d × ℕ → Fin b) × (Site d → Bool × Matching d)) ×
      (State d → Bool)) × (PhysicalBond d → Bool)) : RootedSignedSample b d :=
  ((z.1.1.1,z.1.1.2,z.2),z.1.2)

theorem cutLastCurrent_preserves (p : ℝ) (rate : I) :
    MeasurePreserving (cutLastCurrent : _ → RootedSignedSample b d)
      ((((gridDigitLaw b d).prod (markedEnvironmentLaw d p)).prod (commonSignLaw d)).prod
        (latticeCutLaw d rate))
      (rootedSignedLaw b d p rate) := by
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := commonSignLaw d
  let U := latticeCutLaw d rate
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let p₁ := measurePreserving_prodAssoc (D.prod E) T U
  let p₂ := (MeasurePreserving.id (D.prod E)).prod (Measure.measurePreserving_swap (μ := T) (ν := U))
  let p₃ := (measurePreserving_prodAssoc (D.prod E) U T).symm
  let p₄ := (measurePreserving_prodAssoc D E U).prod (MeasurePreserving.id T)
  exact p₄.comp (p₃.comp p₂ |>.comp p₁)

/-- The finite incidence current converges on the actual joint signed
rooted law, with the absent-port branch also accounted for. -/
theorem rootedPolynomialAt_eventually_eq (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ))
    (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ᶠ n in atTop,
      rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank hr n a i N coeff z =
      rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank a i N coeff z := by
  let F n := rootedFinitePolynomialAt (B := B) (b := b) lineCap trailCap incompleteCap expansion rank hr n a i N coeff
  let G := rootedInfinitePolynomialAt (B := B) (b := b) lineCap trailCap incompleteCap expansion rank a i N coeff
  have hE : MeasurableSet {z | ∀ᶠ n in atTop, F n z = G z} := by
    rw [show {z | ∀ᶠ n in atTop, F n z = G z} =
        ⋃ k : ℕ, ⋂ n : ℕ, ⋂ _ : k ≤ n, {z | F n z = G z} by ext z; simp [eventually_atTop]]
    refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_eq_fun
      (measurable_rootedFinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank hr n a i N coeff)
      (measurable_rootedInfinitePolynomialAt (B := B) lineCap trailCap incompleteCap expansion rank a i N coeff)
  let D := gridDigitLaw b d
  let E := markedEnvironmentLaw d p
  let T := commonSignLaw d
  let _ : IsProbabilityMeasure D := by unfold D gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure E := by unfold E markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure T := by unfold T commonSignLaw; infer_instance
  let hmap := cutLastCurrent_preserves (b := b) (d := d) p rate
  change ∀ᵐ z ∂_, ∀ᶠ n in atTop, F n z = G z
  rw [← hmap.map_eq]
  apply (ae_map_iff hmap.measurable.aemeasurable hE).mpr
  apply (Measure.ae_prod_iff_ae_ae (hmap.measurable hE)).mpr
  have hd := (Measure.quasiMeasurePreserving_fst (μ := D.prod E) (ν := T)).ae
    ((Measure.quasiMeasurePreserving_fst (μ := D) (ν := E)).ae
      (digitRootBox_exhausts_ae (B := B) (d := d) hb (Nat.pos_of_ne_zero (NeZero.ne B))))
  filter_upwards [hd] with z hbox
  exact rootedPolynomial_cutSection (B := B) lineCap trailCap incompleteCap expansion
    rank hr z.1.1 z.1.2 z.2 rate hpos hbox a i N coeff

end LorentzMirror.Homogenization

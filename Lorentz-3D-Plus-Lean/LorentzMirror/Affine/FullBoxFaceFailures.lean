import LorentzMirror.Affine.CutAveragedExterior
import LorentzMirror.Affine.FullBoxFaceEnvelope
import LorentzMirror.Affine.OriginalFaceSuccess

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments Retention
open _root_.LorentzMirror.Moments.CutVolume.RouteSection

noncomputable section
set_option quotPrecheck false

variable {d B b top : ℕ} [NeZero B] [Nontrivial (Fin d)]
variable {R : Type*} [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Anneal actual local defects and same-root exterior identifications
on the very same padded full-box experiment. The physical expected
defect count is multiplied only by the explicitly bounded window
multiplicity and the inverse same-root forcing probability. -/
theorem fullBox_face_local_sameRoot_le_of_witness
    (hd : 2 ≤ d) (haxis : Nonempty (Fin d)) (anchor center : Site d)
    (p rate : I) (hp : 0 < (p : ℝ)) (htop : 0 < top) (hb : 0 < b)
    (L sliceCap M K cutoff : ℕ) (hc : 1 < cutoff) (hcutoff : cutoff ≤ B) (h κ ζ : ℝ)
    (hL : (L : ℝ) ≤ 2*(p : ℝ)*B) (hK : (sliceCap : ℝ) ≤ ζ*B)
    (hκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (w : FullBoxWitnessBound anchor B b top p L sliceCap M h (ENNReal.ofReal (Real.exp (-κ))))
    (root : R → Site d) (normal : Fin d) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane)
    (hroot : ∀ r, root r ∈ CutVolume.cellSites (tileLower anchor B center) B)
    (hint : faceInspectionRegion root ((K+1)*cutoff+1) ⊆ CutVolume.cellSites anchor (B*b^top)) :
    let sites := CutVolume.cellSites anchor (B*b^top)
    let base := sampledCellBase sites anchor B L sliceCap M h true
    let corners z := frontierCorners anchor B b top (base z)
    let inside z := frontierCorners_inside (B := B) (top := top) anchor hb (base z)
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let project (z : FaceExperiment sites × (R × R)) :=
      ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    ∃ cells : Finset (FullBottom b top ({0} : Finset (Site d))),
      let window := cells.image (fun j => tileLower anchor B j.val)
      (∀ x ∈ region, ∃ c ∈ window, x ∈ CutVolume.cellSites c B) ∧
      μ.real ((project ⁻¹' originalCellGapHit corners inside window root normal K) ∪
        originalFaceSameRoot root cutoff normal K hc region) ≤
        (1+(2*(d : ℝ)-1)^(2*K+2)) *
          ((2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)) *
            (((2*(K+3)+1)^d : ℕ) * ((2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)) * ((p : ℝ)*(B : ℝ)^d)))) := by
  intro sites base corners inside μ project region
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  obtain ⟨cells,hsize,hcover⟩ := fullBox_faceInspection_cell_cover root anchor center K cutoff
    hcutoff hroot hint
  refine ⟨cells,hcover,?_⟩
  let window := cells.image (fun j => tileLower anchor B j.val)
  let D := project ⁻¹' originalCellGapHit corners inside window root normal K
  let S := originalFaceSameRoot (sites := sites) root cutoff normal K hc region
  let q : ℝ := (2*(d : ℝ)-1)^(2*K+2)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < q := pow_pos (by linarith) _
  have hprob : ENNReal.ofReal (1/q) * μ S ≤ μ D := by
    simpa only [q,one_div,inv_pow] using
      (originalFaceSameRoot_charge p rate hp corners inside window root cutoff normal K hc region hcover)
  have hS : μ.real S ≤ q * μ.real D := by
    have R := ENNReal.toReal_mono (measure_ne_top μ D) hprob
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at R
    change 1/q * μ.real S ≤ μ.real D at R
    have hdiv : μ.real S / q ≤ μ.real D := by
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using R
    exact ((div_le_iff₀ hq).mp hdiv).trans_eq (mul_comm _ _)
  have hD := fullBox_faceExperiment_cellGapHit_of_witness hd haxis anchor p rate hp htop hb
    L sliceCap M K h κ ζ hL hK hκ w cells root normal plane hinj hplane
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hζ : 0 ≤ ζ := nonneg_of_mul_nonneg_left
    ((show (0 : ℝ) ≤ sliceCap by positivity).trans hK) hB
  have hD' : μ.real D ≤
      (2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)) *
        (((2*(K+3)+1)^d : ℕ) * ((2*(d : ℝ)*ζ + 2*Real.exp (-κ)/(p : ℝ)) * ((p : ℝ)*(B : ℝ)^d))) := by
    refine hD.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity)
  change μ.real (D ∪ S) ≤ (1+q) * _
  calc
    _ ≤ μ.real D + μ.real S := by
      have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ D,measure_ne_top μ S⟩)
        (measure_union_le D S)
      simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top μ D) (measure_ne_top μ S)] using hh
    _ ≤ (1+q) * μ.real D := by rw [add_mul,one_mul]; exact add_le_add le_rfl hS
    _ ≤ _ := mul_le_mul_of_nonneg_left hD' (by positivity)

/-- The four actual face-report failures are on one live law.
The estimate keeps the base failure mass, the physical defect and
same-root budget, and the squared-denominator retained path count. -/
theorem originalFace_physicalFailure_le
    (p rate : I) (hp : 0 < (p : ℝ)) {sites : Finset (Site d)}
    (corners : MarkedSample sites × CutSample sites → Finset (Site d))
    (inside : ∀ z c, c ∈ corners z → CutVolume.cellSites c B ⊆ (sampleVolume sites z.2).sites)
    (cells : Finset (Site d)) (hcell : ∀ c ∈ cells, CutVolume.cellSites c B ⊆ sites)
    (root : R → Site d) (cutoff : ℕ) (normal : Fin d) (plane : ℤ)
    (hinj : Function.Injective root) (hplane : ∀ r, root r normal = plane) (K : ℕ) (hc : 1 < cutoff)
    (hd : 2 ≤ d)
    (hcover : ∀ x ∈ faceInspectionRegion root ((K+1)*cutoff+1),
      ∃ c ∈ cells, x ∈ CutVolume.cellSites c B) :
    let μ := (faceExperimentLaw sites p rate).prod (uniformOn (Set.univ : Set (R × R)))
    let project (z : FaceExperiment sites × (R × R)) :=
      ((sites.restrict (faceExperimentPhysical z.1).1,z.1.2),z.2)
    let region := faceInspectionRegion root ((K+1)*cutoff+1)
    let core (w : MarkedSample sites × CutSample sites) :=
      (sampleVolume sites w.2).retainedCore (profileEnvironment sites w.1) (finiteMarkField w.1)
        (corners w) (inside w)
    let base := faceBaseFailure (sites := sites) root normal K cutoff
    let defect := project ⁻¹' originalCellGapHit corners inside cells root normal K
    let same := originalFaceSameRoot (sites := sites) root cutoff normal K hc region
    let cross := {z : FaceExperiment sites × (R × R) | selectedAdaptiveCross (sampleVolume sites z.1.2)
      (core (project z).1) root z.2.1 z.2.2 cutoff normal K hc (faceExperimentPhysical z.1).1}
    μ (base ∪ defect ∪ same ∪ cross) ≤ μ base +
      ENNReal.ofReal ((1+(2*(d : ℝ)-1)^(2*K+2)) *
        ((2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)) *
          ∑ c ∈ cells, ∫ z, physicalCellDefects corners inside c z ∂markedFiniteLaw sites p rate)) +
      (((2*d+1)^K : ℕ) : ℝ≥0∞)^2 *
        ∫⁻ cuts, (∫⁻ η, (selectedSamePathPairs (sampleVolume sites cuts) (fun x => (η x).2)
            (core (sites.restrict η,cuts)) region).card / (Fintype.card R : ℝ≥0∞)^2
          ∂markedEnvironmentLaw d (p : ℝ)) ∂cutLaw sites rate := by
  intro μ project region core base defect same cross
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let q : ℝ := (2*(d : ℝ)-1)^(2*K+2)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < q := pow_pos (by linarith) _
  have hsame : ENNReal.ofReal (1/q) * μ same ≤ μ defect := by
    simpa only [q,one_div,inv_pow] using
      (originalFaceSameRoot_charge p rate hp corners inside cells root cutoff normal K hc region hcover)
  have hsame' : μ.real same ≤ q * μ.real defect := by
    have h := ENNReal.toReal_mono (measure_ne_top μ defect) hsame
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have hdiv : μ.real same / q ≤ μ.real defect := by
      simpa only [Measure.real,div_eq_mul_inv,one_mul,mul_comm] using h
    exact ((div_le_iff₀ hq).mp hdiv).trans_eq (mul_comm _ _)
  have hboth : μ defect + μ same ≤
      ENNReal.ofReal ((1+q) *
        ((2 * ((2*d+1)^K : ℕ) / (Fintype.card R : ℝ)) *
          ∑ c ∈ cells, ∫ z, physicalCellDefects corners inside c z ∂markedFiniteLaw sites p rate)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ defect),
      ← ENNReal.ofReal_toReal (measure_ne_top μ same), ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    change μ.real defect + μ.real same ≤ _
    calc
      _ ≤ μ.real defect + q * μ.real defect := add_le_add le_rfl hsame'
      _ = (1+q)*μ.real defect := by rw [add_mul,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (faceExperiment_cellGapHit_le p rate corners inside cells hcell root normal plane hinj hplane K) (by positivity)
  have hx := originalFaceCross_charge p rate core root cutoff normal plane hinj hplane K hc
  have hu : μ (base ∪ defect ∪ same ∪ cross) ≤
      ((μ base + μ defect) + μ same) + μ cross :=
    (measure_union_le (base ∪ defect ∪ same) cross).trans
    (add_le_add ((measure_union_le (base ∪ defect) same).trans
      (add_le_add (measure_union_le base defect) le_rfl)) le_rfl)
  rw [add_assoc (μ base)] at hu
  exact hu.trans (add_le_add (add_le_add le_rfl hboth) hx)

/-- On the geometric face, division by the actual number of crossing
bonds leaves the kinetic factor `p*B`. The forcing cost stays outside
that normalization. -/
theorem fullBox_face_local_sameRoot_exponent
    (hd : 0 < d) (p : ℝ) (hp : 0 < p)
    (cardR K : ℕ) (hcard : cardR = B^(d-1)) (ζ κ : ℝ)
    (hslice : ζ ≤ p^(1/20 : ℝ)) (hrare : Real.exp (-κ) ≤ p^(1+1/20 : ℝ)) :
    (1+(2*(d : ℝ)-1)^(2*K+2)) *
      ((2 * ((2*d+1)^K : ℕ) / (cardR : ℝ)) *
        (((2*(K+3)+1)^d : ℕ) * ((2*(d : ℝ)*ζ + 2*Real.exp (-κ)/p) * (p*(B : ℝ)^d)))) ≤
      ((1+(2*(d : ℝ)-1)^(2*K+2)) * (2 * ((2*d+1)^K : ℕ)) *
        (((2*(K+3)+1)^d : ℕ) * ((2*(d : ℝ)+2) * (p*B)))) * p^(1/20 : ℝ) := by
  have hB : (0 : ℝ) < B := by exact_mod_cast NeZero.pos B
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he : Real.exp (-κ) / p ≤ p^(1/20 : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    simpa only [Real.rpow_add hp,Real.rpow_one,mul_comm] using hrare
  have hD : 2*(d : ℝ)*ζ + 2*Real.exp (-κ)/p ≤ (2*(d : ℝ)+2)*p^(1/20 : ℝ) := by
    rw [mul_div_assoc]
    simpa only [add_mul] using
      add_le_add (mul_le_mul_of_nonneg_left hslice (by positivity : 0 ≤ 2*(d : ℝ)))
        (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
  have hforcing : 0 ≤ (1+(2*(d : ℝ)-1)^(2*K+2)) := by
    have hf : 0 ≤ 2*(d : ℝ)-1 := by linarith
    positivity
  calc
    _ ≤ (1+(2*(d : ℝ)-1)^(2*K+2)) *
      ((2 * ((2*d+1)^K : ℕ) / (cardR : ℝ)) *
        (((2*(K+3)+1)^d : ℕ) * (((2*(d : ℝ)+2)*p^(1/20 : ℝ)) * (p*(B : ℝ)^d)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity)) (by positivity)) hforcing
    _ = _ := by
      rw [hcard,Nat.cast_pow,show (B : ℝ)^d = (B : ℝ)^(d-1)*B by
        rw [← pow_succ,show d-1+1 = d by omega]]
      field_simp
      push_cast
      rfl

end
end LorentzMirror.Affine.Raw

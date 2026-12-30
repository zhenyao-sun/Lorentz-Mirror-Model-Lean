import LorentzMirror.Homogenization.RareRoot.DoubleSourceLaw
import LorentzMirror.Homogenization.RootedCutLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

def escapingDoubleSource (a : State d) (rank : State d → ℕ) :
    Set (DoubleSourceSample d) :=
  doubleSourceEvent a rank ∩ Prod.fst ⁻¹' {z | Nonreturning z.1 a}

theorem measurableSet_escapingDoubleSource (a : State d) (rank : State d → ℕ) :
    MeasurableSet (escapingDoubleSource a rank) :=
  (measurableSet_doubleSourceEvent a rank).inter
    (measurable_fst (measurable_fst (measurableSet_nonreturning a)))

/-- Exact escaping two-source normalizer. The physical escape
probability remains outside the forced cut and sign factors. -/
theorem escapingDoubleSource_mass (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (rank : State d → ℕ) :
    doubleSourceSampleLaw d p rate (escapingDoubleSource a rank) =
      ((2 : ℝ≥0∞)⁻¹)^2 * environmentLaw d p {ω | Nonreturning ω a} *
        ENNReal.ofReal (rate : ℝ) := by
  have hA : MeasurableSet {z : CutSampleSpace d | Nonreturning z.1 a} :=
    measurable_fst (measurableSet_nonreturning a)
  rw [escapingDoubleSource,doubleSourceEvent_geometry_mass p rate hr a rank _ hA,
    escaping_separatedRoot_eq,escapingCutRoot_weight,mul_assoc]

/-- The escaping two-source conditioning has exactly the same
geometry marginal as the escaping cut-root conditioning. -/
theorem escapingDoubleSource_cond_geometry (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    {E : Set (CutSampleSpace d)} (hE : MeasurableSet E) :
    (doubleSourceSampleLaw d p rate)[Prod.fst ⁻¹' E | escapingDoubleSource a rank] =
      (cutSampleLaw d p rate)[E | escapingCutRoot a] := by
  let A : Set (CutSampleSpace d) := {z | Nonreturning z.1 a}
  let q := ((2:ℝ≥0∞)⁻¹)^2
  have hA : MeasurableSet A := measurable_fst (measurableSet_nonreturning a)
  have hsep : separatedRootEvent a ∩ A = escapingCutRoot a := escaping_separatedRoot_eq a
  have hzero : cutSampleLaw d p rate (escapingCutRoot a) ≠ 0 := by
    rw [escapingCutRoot_weight]
    exact mul_ne_zero hp (ENNReal.ofReal_pos.mpr hr).ne'
  rw [cond_apply (measurableSet_escapingDoubleSource a rank),
    cond_apply (measurableSet_escapingCutRoot a)]
  have hm :
      doubleSourceSampleLaw d p rate (escapingDoubleSource a rank) =
        q * cutSampleLaw d p rate (escapingCutRoot a) := by
    rw [escapingDoubleSource,doubleSourceEvent_geometry_mass p rate hr a rank A hA,hsep]
  have he : escapingDoubleSource a rank ∩ Prod.fst ⁻¹' E =
      doubleSourceEvent a rank ∩ Prod.fst ⁻¹' (A ∩ E) := by
    rw [escapingDoubleSource,preimage_inter,inter_assoc]
  rw [hm,he,doubleSourceEvent_geometry_mass p rate hr a rank _ (hA.inter hE),
    ← inter_assoc,hsep]
  have hq : q ≠ 0 := by norm_num [q]
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hzero)]
  calc
    _ = (q⁻¹ * q) * ((cutSampleLaw d p rate (escapingCutRoot a))⁻¹ *
        cutSampleLaw d p rate (escapingCutRoot a ∩ E)) := by
      dsimp only [q]
      ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hq (by simp [q]),one_mul]

/-- The dyadic bad cut-count probability under the actual escaping
double-source law, including the planted physical cut. -/
theorem escapingDoubleSource_dyadic_cube_cut_cap (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (R N : ℕ) (hR : 0 < R) (hd : 0 < d) {K : ℝ}
    (hK : 2 ≤ K) (hKC : 2 * ((2 * d : ℝ) * 21 ^ d) ≤ K) :
    let C := (2 * d : ℝ) * 21 ^ d
    ((doubleSourceSampleLaw d p rate)[{z | ∃ j < N,
      K * (1 + ((rate : ℝ) * (R : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ j) ≤
        unforcedCutCount (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)) z.1.2} |
      escapingDoubleSource a rank]).toReal ≤ 4 * C / K + 8 * C / K ^ 2 := by
  let E : Set (CutSampleSpace d) := {z | ∃ j < N,
    K * (1 + ((rate : ℝ) * (R : ℝ) ^ d) * ((2 : ℝ) ^ d) ^ j) ≤
      unforcedCutCount (cubeIncidentBonds d (20 * (R * 2 ^ j) + 1)) z.2}
  have hm : MeasurableSet E := by
    dsimp only [E]
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases hj : j < N
    · simp only [hj,true_and]
      exact measurableSet_le measurable_const
        ((Finset.measurable_sum _ fun b _ => measurable_cutBit b).comp measurable_snd)
    · simp [hj]
  intro C
  change ((doubleSourceSampleLaw d p rate)[Prod.fst ⁻¹' E |
    escapingDoubleSource a rank]).toReal ≤ _
  rw [escapingDoubleSource_cond_geometry p a rate hr rank hp hm]
  exact rooted_dyadic_cube_cut_cap_on_escape p a rate hr hp R N hR hd hK hKC

/-- The retained matching under the escaping double-source event
has exactly the ordinary environment law conditioned on physical escape. -/
theorem escapingDoubleSource_cond_matching (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (F : Set (Environment d)) (hF : MeasurableSet F) :
    (doubleSourceSampleLaw d p rate)[{z | z.1.1 ∈ F} | escapingDoubleSource a rank] =
      (environmentLaw d p)[F | {ω | Nonreturning ω a}] := by
  let S : Set (Environment d) := {ω | Nonreturning ω a}
  let T : Set (PhysicalBond d → Bool) := {cut | cut (physicalBond a) = true}
  let E := environmentLaw d p
  let L := latticeCutLaw d rate
  change (doubleSourceSampleLaw d p rate)[Prod.fst ⁻¹' (Prod.fst ⁻¹' F) |
    escapingDoubleSource a rank] = _
  rw [escapingDoubleSource_cond_geometry p a rate hr rank hp (measurable_fst hF),
    cond_apply (measurableSet_escapingCutRoot a),cond_apply (measurableSet_nonreturning a)]
  have he : escapingCutRoot a ∩ Prod.fst ⁻¹' F = (S ∩ F) ×ˢ T := by
    ext z
    change (z.1 ∈ S ∧ z.2 ∈ T) ∧ z.1 ∈ F ↔ (z.1 ∈ S ∧ z.1 ∈ F) ∧ z.2 ∈ T
    tauto
  rw [he,escapingCutRoot_weight,cutSampleLaw,Measure.prod_prod,
    ← latticeCutLaw_root a rate]
  change (E S * L T)⁻¹ * (E (S ∩ F) * L T) = (E S)⁻¹ * E (S ∩ F)
  have hL : L T ≠ 0 := by
    rw [show L T = ENNReal.ofReal (rate : ℝ) from latticeCutLaw_root a rate]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top L T)) (Or.inr hL)]
  calc
    _ = ((L T)⁻¹ * L T) * ((E S)⁻¹ * E (S ∩ F)) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hL (measure_ne_top L T),one_mul]

/-- Every finite window off the planted root contains no other cut
with exactly the independent Bernoulli probability. -/
theorem escapingDoubleSource_no_other_cut (p : ℝ) (a : State d) (rate : I)
    (hr : 0 < (rate : ℝ)) (rank : State d → ℕ)
    (hp : environmentLaw d p {ω | Nonreturning ω a} ≠ 0)
    (W : Finset (PhysicalBond d)) (ha : physicalBond a ∉ W) :
    (doubleSourceSampleLaw d p rate)[{z | ∀ c ∈ W, z.1.2 c = false} |
      escapingDoubleSource a rank] = (ENNReal.ofReal (1 - (rate : ℝ))) ^ W.card := by
  classical
  let F : Set (PhysicalBond d → Bool) := {cut | ∀ c ∈ W, cut c = false}
  have hF : MeasurableSet F := by
    rw [show F = ⋂ c ∈ W, {cut : PhysicalBond d → Bool | cut c = false} by ext cut; simp [F]]
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply c : Measurable fun cut : PhysicalBond d → Bool => cut c)
        (measurableSet_singleton false)
  change (doubleSourceSampleLaw d p rate)[Prod.fst ⁻¹' (Prod.snd ⁻¹' F) |
    escapingDoubleSource a rank] = _
  rw [escapingDoubleSource_cond_geometry p a rate hr rank hp (measurable_snd hF),
    cutSampleLaw_cond_escapingCutRoot_cuts p a rate hr hp hF]
  have hforce : forceRootCut (physicalBond a) ⁻¹' F = F := by
    ext cut
    change (∀ c ∈ W, forceRootCut (physicalBond a) cut c = false) ↔
      ∀ c ∈ W, cut c = false
    have he (c) (hc : c ∈ W) : c ≠ physicalBond a := fun h => ha (h ▸ hc)
    constructor <;> intro h c hc <;> simpa [forceRootCut,he c hc] using h c hc
  rw [hforce]
  simpa [F] using cut_pattern_weight rate W ∅ (Finset.disjoint_empty_right W)

end LorentzMirror.Homogenization

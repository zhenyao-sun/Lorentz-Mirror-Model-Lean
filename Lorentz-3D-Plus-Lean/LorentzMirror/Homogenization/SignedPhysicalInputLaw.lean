import LorentzMirror.Homogenization.SignedGridSymmetry
import LorentzMirror.Homogenization.MarkedRootLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory ProbabilityTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

variable {b d : ℕ}

/-- The signed coordinate permutation on positions and physical ports. -/
def signedLatticeSymmetry (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    LatticeSymmetry d where
  site :=
    { toFun := signedCellName e flip
      invFun := fun x i => if flip (e i) then -x (e i) else x (e i)
      left_inv := by
        intro x
        funext i
        cases h : flip (e i) <;> simp [signedCellName,h]
      right_inv := by
        intro x
        funext i
        cases h : flip i <;> simp [signedCellName,h]
      map_add' := by
        intro x y
        funext i
        cases h : flip i <;> simp [signedCellName,h,add_comm] }
  port :=
    { toFun := fun v => (e v.1,if flip (e v.1) then !v.2 else v.2)
      invFun := fun v => (e.symm v.1,if flip v.1 then !v.2 else v.2)
      left_inv := by
        rintro ⟨i,v⟩
        cases h : flip (e i) <;> simp [h]
      right_inv := by
        rintro ⟨i,v⟩
        cases h : flip i <;> simp [h] }
  opposite := by
    rintro ⟨i,v⟩
    cases h : flip (e i) <;> simp [Port.opposite,h]
  displacement := by
    rintro ⟨i,v⟩
    funext j
    have he : e.symm j = i ↔ j = e i := by
      rw [Equiv.symm_apply_eq]
    change signedCellName e flip (Port.displacement (i,v)) j =
      Port.displacement (e i,if flip (e i) then !v else v) j
    by_cases hj : j = e i
    · subst j
      cases hv : v <;> cases hf : flip (e i) <;> simp [signedCellName,Port.displacement,hf]
    · simp [signedCellName,Port.displacement,he,hj]

/-- Shift for the affine action around the midpoint of the physical root cell. -/
def signedCellOffset (B : ℕ) (flip : Fin d → Bool) : Site d :=
  fun i => if flip i then (B : ℤ)-1 else 0

def signedCellSiteEquiv (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    Site d ≃ Site d :=
  (signedLatticeSymmetry e flip).site.toEquiv.trans (Equiv.addLeft (signedCellOffset B flip))

theorem signedCellSiteEquiv_apply (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (x : Site d) :
    signedCellSiteEquiv B e flip x = signedCellSite B e flip x := by
  funext i
  change signedCellOffset B flip i + signedCellName e flip x i = _
  cases h : flip i <;> simp [signedCellOffset,signedCellName,signedCellSite,h,sub_eq_add_neg]

private theorem markedSite_signed_preserves (g : LatticeSymmetry d) (p : ℝ) :
    MeasurePreserving (fun m : Bool × Matching d => (m.1,g.matching m.2))
      (markedSiteLaw d p) (markedSiteLaw d p) := by
  let f (m : Bool × Matching d) := (m.1,g.matching m.2)
  have hf : Measurable f := measurable_of_countable _
  refine ⟨hf,?_⟩
  unfold markedSiteLaw
  rw [Measure.map_add _ _ hf,Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable,Measure.map_dirac' hf,
    Measure.map_map hf (measurable_of_countable _)]
  change _ + _ • (uniformMatching d).map ((fun m : Matching d => (true,m)) ∘ g.matching) = _
  rw [← Measure.map_map (measurable_of_countable _) g.uniformMatching_preserves.measurable,
    g.uniformMatching_preserves.map_eq]
  simp [f,g.matching_straight]

private theorem identicalIndex_preserves {ι E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (e : ι ≃ ι) :
    MeasurePreserving (fun f : ι → E => f ∘ e.symm)
      (Measure.infinitePi (fun _ : ι => μ)) (Measure.infinitePi (fun _ : ι => μ)) := by
  let perm := MeasurableEquiv.piCongrLeft (fun _ : ι => E) e
  have he : (fun f : ι → E => f ∘ e.symm) = perm := by
    funext f i
    symm
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,perm] using
      (MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => E) f (e.symm i))
  rw [he]
  exact ⟨perm.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : ι => μ) e⟩

/-- Transform the original flags and matchings with the same affine
position map and port conjugation. -/
def signedMarkedEnvironment (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (f : Site d → Bool × Matching d) : Site d → Bool × Matching d := fun x =>
  let m := f ((signedCellSiteEquiv B e flip).symm x)
  (m.1,(signedLatticeSymmetry e flip).matching m.2)

theorem signedMarkedEnvironment_preserves (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (p : ℝ) :
    MeasurePreserving (signedMarkedEnvironment B e flip)
      (markedEnvironmentLaw d p) (markedEnvironmentLaw d p) := by
  let g := signedLatticeSymmetry e flip
  let h (m : Bool × Matching d) := (m.1,g.matching m.2)
  have hs := markedSite_signed_preserves g p
  have hE : MeasurePreserving (fun (f : Site d → Bool × Matching d) x => h (f x))
      (markedEnvironmentLaw d p) (markedEnvironmentLaw d p) := by
    refine ⟨measurable_pi_iff.mpr fun x => hs.measurable.comp (measurable_pi_apply x),?_⟩
    unfold markedEnvironmentLaw
    rw [Measure.infinitePi_map_pi _ (fun _ => hs.measurable)]
    simp only [hs.map_eq]
  exact hE.comp (identicalIndex_preserves (markedSiteLaw d p) (signedCellSiteEquiv B e flip))

def signedCellBondEquiv (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    PhysicalBond d ≃ PhysicalBond d where
  toFun := Sym2.map (signedCellSiteEquiv B e flip)
  invFun := Sym2.map (signedCellSiteEquiv B e flip).symm
  left_inv a := by induction a using Sym2.ind with | h x y => simp
  right_inv a := by induction a using Sym2.ind with | h x y => simp

/-- Relabel the original iid physical-bond flags by the same site
equivalence. The unordered bond label handles reflected ports. -/
def signedCutField (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (cut : PhysicalBond d → Bool) : PhysicalBond d → Bool :=
  cut ∘ (signedCellBondEquiv B e flip).symm

theorem signedCutField_preserves (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (rate : I) :
    MeasurePreserving (signedCutField B e flip) (latticeCutLaw d rate) (latticeCutLaw d rate) :=
  identicalIndex_preserves (bernoulliMeasure true false rate) (signedCellBondEquiv B e flip)

/-- The actual marked and cut geometry, including independent hierarchy
digits, is invariant under the affine signed permutation. -/
theorem signedOriginalGeometry_preserves [NeZero b] (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (p : ℝ) (rate : I) :
    MeasurePreserving (fun z : GridDigits b d × MarkedCutSample d =>
      (signedGridDigits e flip z.1,(signedMarkedEnvironment B e flip z.2.1,signedCutField B e flip z.2.2)))
      ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate))
      ((gridDigitLaw b d).prod (markedCutSampleLaw d p rate)) := by
  let : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  let : IsProbabilityMeasure (gridDigitLaw b d) := by unfold gridDigitLaw; infer_instance
  exact (signedGridDigits_preserves e flip).prod
    ((signedMarkedEnvironment_preserves B e flip p).prod (signedCutField_preserves B e flip rate))

/-- The affine action relabels each actual directed state and commutes
with the path step in the transformed marked matching. -/
def signedCellState (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool) :
    State d ≃ State d :=
  (signedCellSiteEquiv B e flip).prodCongr (signedLatticeSymmetry e flip).port

theorem signedCellState_step (B : ℕ) (e : Equiv.Perm (Fin d))
    (flip : Fin d → Bool) (f : Site d → Bool × Matching d) (a : State d) :
    step (fun x => (signedMarkedEnvironment B e flip f x).2) (signedCellState B e flip a) =
      signedCellState B e flip (step (fun x => (f x).2) a) := by
  let g := signedLatticeSymmetry e flip
  let t := signedCellOffset B flip
  let P := signedCellSiteEquiv B e flip
  obtain ⟨x,v⟩ := a
  have hp : P (x+v.displacement) = P x+(g.port v).displacement := by
    change t + g.site (x+v.displacement) = (t + g.site x)+(g.port v).displacement
    rw [map_add,g.displacement,add_assoc]
  change (P x+(g.port v).displacement,
      g.matching (f (P.symm (P x+(g.port v).displacement))).2 (g.port v).opposite) =
    (P (x+v.displacement),g.port ((f (x+v.displacement)).2 v.opposite))
  rw [← hp,Equiv.symm_apply_apply,← g.opposite,g.matching_apply_port]

theorem signedCellState_bond (B : ℕ) (e : Equiv.Perm (Fin d)) (flip : Fin d → Bool)
    (a : State d) :
    physicalBond (signedCellState B e flip a) = signedCellBondEquiv B e flip (physicalBond a) := by
  let g := signedLatticeSymmetry e flip
  let t := signedCellOffset B flip
  let P := signedCellSiteEquiv B e flip
  obtain ⟨x,v⟩ := a
  change s(P x,P x + (g.port v).displacement) = s(P x,P (x+v.displacement))
  have hp : P x+(g.port v).displacement = P (x+v.displacement) := by
    change (t + g.site x) + (g.port v).displacement = t + g.site (x+v.displacement)
    rw [map_add,g.displacement,add_assoc]
  rw [hp]

/-- The plane-wave phase shift from the cell-centre offset has the
correct order in the physical scaling parameter, uniformly in the
reflection choices. -/
theorem signedCellOffset_phase_le (B : ℕ) (flip : Fin d → Bool) (k : Fin d → ℝ)
    (ε : ℝ) (hB : 0 < B) :
    ‖Complex.exp (Complex.I * ((ε * ∑ i, k i * (signedCellOffset B flip i : ℝ) : ℝ) : ℂ))-1‖ ≤
      |ε| * ((B : ℝ) * ∑ i, |k i|) := by
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := _)).trans ?_
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg ε)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_comm (B : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  cases hf : flip i <;> simp [signedCellOffset,hf,abs_of_nonneg (sub_nonneg.mpr hB')]

end LorentzMirror.Homogenization

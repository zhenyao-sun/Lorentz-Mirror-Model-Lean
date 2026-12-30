import LorentzMirror.Homogenization.NamedRouteCellTranslation

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

theorem groundedPotential_shiftDart (u : Site d → ℝ) (x : Site d) (a : PhysicalDart d) :
    rootedGroundedPotential (fun t => u (x+t)) a =
      rootedGroundedPotential u (shiftDart x a) := by
  cases a <;> rfl

theorem coordinate_shiftDart (x : Site d) (a : PhysicalDart d) (i : Fin d) :
    rootedDartPosition (shiftDart x a) i = (realSite x) i + rootedDartPosition a i := by
  cases a with
  | inl q => simp [rootedDartPosition,shiftDart,shiftState,realSite]
  | inr q =>
    change bondMidpoint (shiftState x q) i = realSite x i + bondMidpoint q i
    unfold bondMidpoint
    rw [reverseState_shiftState]
    change (1/2 : ℝ) * (realSite (x+q.1) i + realSite (x+(reverseState q).1) i) =
      realSite x i + (1/2 : ℝ) * (realSite q.1 i + realSite (reverseState q).1 i)
    simp [realSite]
    ring

theorem zeroCurrentOperator_cellTranslate (ω : Environment d) (K : Set (Site d))
    (x : Site d) (u : Site d → ℝ) (y : Site d) :
    zeroCurrentOperator (translate x ω) ((x + ·) ⁻¹' K) (fun t => u (x+t)) y =
      zeroCurrentOperator ω K u (x+y) := by
  unfold zeroCurrentOperator
  rw [zeroCurrentPorts_cellTranslate]
  apply Finset.sum_congr rfl
  intro p _
  have he := zeroCurrentEndpoint_cellTranslate ω K x (y,p)
  change zeroCurrentEndpoint ω K (x+y,p) = _ at he
  rw [he]
  cases h : zeroCurrentEndpoint (translate x ω) ((x + ·) ⁻¹' K) (y,p) <;>
    simp [groundedPotential_shiftDart]

theorem zeroCurrentForce_cellTranslate (ω : Environment d) (K : Set (Site d))
    (x : Site d) (sign : State d → Bool) (i : Fin d) (y : Site d) :
    zeroCurrentForce (translate x ω) ((x + ·) ⁻¹' K) (sign ∘ shiftState x) i y =
      zeroCurrentForce ω K sign i (x+y) := by
  unfold zeroCurrentForce
  rw [zeroCurrentPorts_cellTranslate]
  apply Finset.sum_congr rfl
  intro p _
  have he := zeroCurrentEndpoint_cellTranslate ω K x (y,p)
  change zeroCurrentEndpoint ω K (x+y,p) = _ at he
  rw [he]
  cases h : zeroCurrentEndpoint (translate x ω) ((x + ·) ⁻¹' K) (y,p) with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.getD_some,Function.comp_apply,shiftState,coordinate_shiftDart]
    have hd : rootedDartPosition a i - realSite y i =
        realSite x i + rootedDartPosition a i - realSite (x+y) i := by
      simp [realSite]
    rw [hd]
    rfl

theorem zeroPolynomialPotential_cellTranslate (ω : Environment d) (K : Set (Site d))
    (x : Site d) (sign : State d → Bool) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) (y : Site d) :
    zeroPolynomialPotential (translate x ω) ((x + ·) ⁻¹' K) (sign ∘ shiftState x) i N coeff y =
      zeroPolynomialPotential ω K sign i N coeff (x+y) := by
  let Z := zeroCurrentOperator ω K
  let A := zeroCurrentOperator (translate x ω) ((x + ·) ⁻¹' K)
  let t (u : Site d → ℝ) (y : Site d) := u (x+y)
  have hA : Function.Semiconj t Z A := fun u =>
    funext fun y => (zeroCurrentOperator_cellTranslate ω K x u y).symm
  have hF : zeroCurrentForce (translate x ω) ((x + ·) ⁻¹' K) (sign ∘ shiftState x) i =
      t (zeroCurrentForce ω K sign i) :=
    funext fun y => zeroCurrentForce_cellTranslate ω K x sign i y
  unfold zeroPolynomialPotential
  rw [hF]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun u : Site d → ℝ => coeff k * u y)
    ((hA.iterate_right k (zeroCurrentForce ω K sign i)).symm)

theorem zeroPolynomialCurrent_cellTranslate (ω : Environment d) (K : Set (Site d))
    (x : Site d) (sign : State d → Bool) (a : State d) (i : Fin d) (N : ℕ) (coeff : ℕ → ℝ) :
    zeroPolynomialCurrent (translate x ω) ((x + ·) ⁻¹' K) (sign ∘ shiftState x) a i N coeff =
      zeroPolynomialCurrent ω K sign (shiftState x a) i N coeff := by
  have hP : zeroPolynomialPotential (translate x ω) ((x + ·) ⁻¹' K) (sign ∘ shiftState x) i N coeff =
      fun y => zeroPolynomialPotential ω K sign i N coeff (x+y) :=
    funext fun y => zeroPolynomialPotential_cellTranslate ω K x sign i N coeff y
  unfold zeroPolynomialCurrent
  rw [zeroCurrentPorts_cellTranslate,hP,zeroCurrentEndpoint_cellTranslate]
  change (if a.2 ∈ zeroCurrentPorts ω K (x+a.1) then _ else _) =
    (if a.2 ∈ zeroCurrentPorts ω K (x+a.1) then _ else _)
  split
  · cases h : zeroCurrentEndpoint (translate x ω) ((x + ·) ⁻¹' K) a <;>
      simp [groundedPotential_shiftDart,shiftState]
  · rfl

end LorentzMirror.Homogenization

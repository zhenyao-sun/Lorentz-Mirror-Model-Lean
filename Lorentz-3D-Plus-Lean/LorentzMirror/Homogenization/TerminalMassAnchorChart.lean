import LorentzMirror.Homogenization.TerminalAnchorAverage
import LorentzMirror.Homogenization.PhysicalPortAmplitudeBridge
import LorentzMirror.Homogenization.RootedCoreCellTranslation

open MeasureTheory
open scoped Classical BigOperators NNReal

namespace LorentzMirror.Homogenization

open Moments Retention
noncomputable section
variable {d b B : ℕ} [NeZero b] [NeZero B]

private def terminalAnchorCubeEmbedding (q : Site d) (R : ℕ) :
    (Fin d → Fin (2*R+1)) ↪ Site d :=
  ⟨exclusionCubeSite q R, fun x y he => by
    funext i
    have hi := congrFun he i
    change q i - (R:ℤ)+(x i:ℤ) = q i-(R:ℤ)+(y i:ℤ) at hi
    exact Fin.ext (by omega)⟩

theorem terminalAnchorWindow_eq_exclusionCube (q : Site d) (R : ℕ) :
    terminalAnchorWindow R q = Finset.univ.map (terminalAnchorCubeEmbedding q R) := by
  ext y
  rw [mem_terminalAnchorWindow,Finset.mem_map]
  constructor
  · intro h
    let x (i : Fin d) : Fin (2*R+1) :=
      ⟨(y i-q i+R).toNat, by
        have hi := abs_le.mp (h i)
        omega⟩
    refine ⟨x,Finset.mem_univ _,?_⟩
    funext i
    have hi := abs_le.mp (h i)
    change q i-(R:ℤ)+(((y i-q i+R).toNat:ℕ):ℤ) = y i
    omega
  · rintro ⟨x,_,rfl⟩ i
    rw [abs_le]
    change -(R:ℤ) ≤ q i-(R:ℤ)+(x i:ℤ)-q i ∧ q i-(R:ℤ)+(x i:ℤ)-q i ≤ R
    have hi := (x i).isLt
    omega

/-- The Palm cube mean equals the box-smoothed weak anchor chart,
with its exact cardinal normalization. -/
theorem rootedAnchorMean_eq_terminalAnchorAverage (L M K h : ℝ) (rank : State d → ℕ)
    (f : State d → ℂ) (ref : Port d) (q : Site d) (R : ℕ) (z : RootedSignedSample b d) :
    rootedAnchorMean (B := B) L M K h rank f ref q R z =
      terminalAnchorAverage (fun x => spatialAnchorValue (B := B) L M K h rank f ref x z) R q := by
  unfold rootedAnchorMean exclusionCubeMean terminalAnchorAverage
  rw [terminalAnchorWindow_eq_exclusionCube,Finset.sum_map]
  simp only [terminalAnchorCubeEmbedding,
    rootedAnchorWalkValue_eq_spatialAnchorValue,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast,
    Complex.ofReal_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,div_eq_mul_inv,mul_comm]
  rfl

/-- Index at the positive bond base in the exact physical cell chart.
This holds on the entire lattice, including negative coordinates. -/
theorem terminalAnchorIndex_meshPoint_mul (ε : ℝ) (hε : 0 < ε) (x : Site d) :
    terminalAnchorIndex (ε*(B:ℝ)) (terminalMassMeshPoint ε x) = fun i => x i / (B:ℤ) := by
  funext i
  have hB : 0 < (B:ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  change ⌊(ε*(x i:ℝ))/(ε*(B:ℝ))⌋ = x i/(B:ℤ)
  rw [mul_div_mul_left _ _ hε.ne']
  apply Int.floor_eq_iff.mpr
  have hBz : 0 < (B:ℤ) := Nat.cast_pos.mpr (NeZero.pos B)
  constructor
  · apply (le_div_iff₀ hB).mpr
    exact_mod_cast Int.ediv_mul_le (x i) hBz.ne'
  · apply (div_lt_iff₀ hB).mpr
    exact_mod_cast (show x i < (x i/(B:ℤ)+1)*(B:ℤ) by
      have h₁ := Int.emod_lt_of_pos (x i) hBz
      have h₂ := Int.emod_add_ediv_mul (x i) (B:ℤ)
      rw [add_mul,one_mul]
      linarith)

/-- A translated positive bond occupies one of exactly the in-cell
representatives. Euclidean remainders place negative coordinates in
the same half-open cell convention as the spatial fields. -/
theorem positiveRootSlot_eq_shift_cellResidue (x : Site d) (i : Fin d) :
    (x,(i,true)) = shiftState (cellOffset B (fun j => x j/(B:ℤ)))
      ((fun j => x j % (B:ℤ)),(i,true)) ∧
      ∀ j, 0 ≤ x j % (B:ℤ) ∧ x j % (B:ℤ) < (B:ℤ) := by
  have hB : 0 < (B:ℤ) := Nat.cast_pos.mpr (NeZero.pos B)
  constructor
  · have ht : x = cellOffset B (fun j => x j/(B:ℤ)) + (fun j => x j % (B:ℤ)) := by
      funext j
      change x j = (B:ℤ) * (x j/(B:ℤ)) + x j % (B:ℤ)
      rw [add_comm,mul_comm (B:ℤ)]
      exact (Int.emod_add_ediv_mul (x j) (B:ℤ)).symm
    exact congrArg (fun y : Site d => (y,(i,true))) ht
  · exact fun j => ⟨Int.emod_nonneg _ hB.ne',Int.emod_lt_of_pos _ hB⟩

theorem terminalAnchorAverageField_eq_rootedAnchorMean_at_site
    (L M K h : ℝ) (rank : State d → ℕ) (f : State d → ℂ)
    (ref : Port d) (ε δ : ℝ) (hε : 0 < ε) (x : Site d) (z : RootedSignedSample b d) :
    terminalAnchorAverageField
      (fun q => spatialAnchorValue (B := B) L M K h rank f ref q z)
      (ε*(B:ℝ)) δ (terminalMassMeshPoint ε x) =
    rootedAnchorMean (B := B) L M K h rank f ref (fun i => x i/(B:ℤ))
      ⌊δ/(ε*(B:ℝ))⌋₊ z := by
  rw [rootedAnchorMean_eq_terminalAnchorAverage,terminalAnchorAverageField,terminalAnchorIndex_meshPoint_mul ε hε x]

end
end LorentzMirror.Homogenization

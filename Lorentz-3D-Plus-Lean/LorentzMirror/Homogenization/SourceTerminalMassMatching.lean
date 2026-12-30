import LorentzMirror.Homogenization.TerminalMassPlaneWave
import LorentzMirror.Homogenization.TerminalMassPhysicalErrors
import LorentzMirror.Homogenization.SpatialSlotEnergyTransport
import LorentzMirror.Homogenization.PhysicalFluxTerminalMass

open Filter Set MeasureTheory
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical BigOperators ENNReal Topology InnerProductSpace unitInterval

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B] [NeZero b]

theorem terminalMassPlaneWave_scaled_bondMidpoint
    (k : Space d) (ε : ℝ) (a : State d) :
    terminalMassPlaneWave k (ε • terminalMassBondMidpoint (physicalBond a)) =
      midpointFourierPayoff k ε a := by
  rw [terminalMassBondMidpoint_eq]
  simp [terminalMassPlaneWave,midpointFourierPayoff,real_inner_smul_right,mul_comm (Complex.I)]

/-- The terminal observable of (32) and the terminal observable of
(33) are pointwise identical once both windows cover the test support.
The reindexing retains the outgoing and incoming readings separately. -/
theorem rootedTestedTerminalMass_eq_physicalBox (L M K h : ℝ) (rank : State d → ℕ)
    (ε : ℝ) (k : Space d) (φ : Space d → ℝ) (W : Finset (Site d)) (l u : Space d)
    (hW : ∀ a : State d, a.1 ∉ W → φ (ε • bondMidpoint a) = 0)
    (hBox : ∀ (x : Site d) (i : Fin d), x ∉ terminalMassSites ε l u →
      φ (ε • bondMidpoint (x,(i,true))) = 0)
    (z : RootedSignedSample b d) :
    rootedTestedTerminalMass (B := B) L M K h rank W ε (midpointFourierPayoff k ε) φ z =
      rootedPhysicalTerminalBoxMass ε l u rank
        (fun r => φ (ε • terminalMassBondMidpoint r))
        (fun r => terminalMassPlaneWave k (ε • terminalMassBondMidpoint r))
        (fun a z => reportedWalkMean a (midpointFourierPayoff k ε)
          (rootedGraphReport (B := B) L M K h rank z)) z := by
  let f := midpointFourierPayoff k ε
  let U a := reportedWalkMean a f (rootedGraphReport (B := B) L M K h rank z)
  let T (a : State d) := if sampleCut z.1 (physicalBond a) = true then
    let v : ℂ := φ (ε • bondMidpoint a)
    if rootedOutgoingCutSource rank a z then -(v * U a) else v * f a
    else 0
  have hzero (a : State d) (ha : φ (ε • bondMidpoint a) = 0) : T a = 0 := by
    dsimp only [T]
    rw [ha,Complex.ofReal_zero]
    split <;> simp
  let A := W ×ˢ (Finset.univ : Finset (Port d))
  let P := terminalMassSites ε l u ×ˢ (Finset.univ : Finset (Fin d))
  let s (v : Site d × Fin d) : State d := (v.1,(v.2,true))
  let C := P.image s
  let C' := C.image reverseState
  have hs : Function.Injective s := by
    intro a b he
    exact Prod.ext (congrArg (fun t : State d => t.1) he) (congrArg (fun t : State d => t.2.1) he)
  have hr : Function.Injective (reverseState : State d → State d) := fun _ _ he => by
    simpa only [reverseState_reverseState] using congrArg reverseState he
  have hsign : ∀ a ∈ C, a.2.2 = true := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    rfl
  have hdis : Disjoint C C' := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    simpa [reverseState,Port.opposite,hsign _ hq] using hsign _ ha
  have hnotA (a : State d) (ha : a ∉ A) : T a = 0 := by
    apply hzero a
    apply hW a
    intro hx
    exact ha (Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩)
  have hnotC (a : State d) (ha : a ∉ C ∪ C') : T a = 0 := by
    apply hzero a
    cases hsignA : a.2.2 with
    | true =>
      have hstate : s (a.1,a.2.1) = a := by
        obtain ⟨x,i,v⟩ := a
        exact congrArg (fun u => (x,(i,u))) hsignA.symm
      rw [← hstate]
      exact hBox a.1 a.2.1 (fun hx => ha (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_,Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hstate⟩)))
    | false =>
      let a' := reverseState a
      have hstate : s (a'.1,a'.2.1) = a' := by
        obtain ⟨x,i,v⟩ := a
        have hv : v = false := hsignA
        subst v
        rfl
      have hx : a'.1 ∉ terminalMassSites ε l u := by
        intro hx
        apply ha
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨a',Finset.mem_image.mpr
          ⟨_,Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hstate⟩,reverseState_reverseState a⟩
      have ht := hBox a'.1 a'.2.1 hx
      change φ (ε • bondMidpoint (s (a'.1,a'.2.1))) = 0 at ht
      rwa [hstate,bondMidpoint_reverse] at ht
  have he : ∑ a ∈ A, T a = ∑ a ∈ C ∪ C', T a := by
    calc
      _ = ∑ a ∈ A ∪ (C ∪ C'), T a := (Finset.sum_subset
        (Finset.subset_union_left (s₁ := A) (s₂ := C ∪ C')) (fun a _ h => hnotA a h))
      _ = _ := (Finset.sum_subset (Finset.subset_union_right (s₁ := A) (s₂ := C ∪ C')) (fun a _ h => hnotC a h)).symm
  change (ε^(d-2) : ℝ) • (∑ a ∈ A, T a) = _
  rw [he,Finset.sum_union hdis]
  unfold C' C
  rw [Finset.sum_image hr.injOn,Finset.sum_image hs.injOn,Finset.sum_image hs.injOn,← Finset.sum_add_distrib]
  rw [Finset.sum_product]
  unfold rootedPhysicalTerminalBoxMass
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  let a : State d := (x,(i,true))
  change T a + T (reverseState a) = rootedTerminalMassSlot rank a
    (fun r => φ (ε • terminalMassBondMidpoint r))
    (fun r => terminalMassPlaneWave k (ε • terminalMassBondMidpoint r))
    (fun a z => reportedWalkMean a f (rootedGraphReport (B := B) L M K h rank z)) z
  have hf : f (reverseState a) = f a := by
    simp [f,midpointFourierPayoff,bondMidpoint_reverse]
  unfold T rootedTerminalMassSlot
  dsimp only
  rw [physicalBond_reverseState,bondMidpoint_reverse,terminalMassPlaneWave_scaled_bondMidpoint,
    terminalMassBondMidpoint_eq,hf]
  by_cases hcut : sampleCut z.1 (physicalBond a) = true
  · simp only [hcut,ite_true,Complex.real_smul]
    by_cases ha : rootedOutgoingCutSource rank a z <;>
      by_cases hr : rootedOutgoingCutSource rank (reverseState a) z <;>
      simp only [ha,hr,ite_true,ite_false,U,f] <;> ring
  · simp [hcut]

/-- Padding a compact ball by one mesh unit in each coordinate includes
all positive representatives of its physical cut midpoints. -/
theorem rootedTestedTerminalMass_eq_paddedBox (L M K h : ℝ) (rank : State d → ℕ)
    (ε : ℝ) (hε : 0 < ε) (hle : ε ≤ 1) (k : Space d) (φ : Space d → ℝ)
    (W : Finset (Site d)) (R : ℝ) (hφ : ∀ x, R < ‖x‖ → φ x = 0)
    (hW : ∀ v : NamedCurrentVertex d, ‖ε • RootedFluxPairing.vertexPosition v‖ ≤ R →
      v ∈ fluxVertexWindow W) (z : RootedSignedSample b d) :
    let l : Space d := WithLp.toLp 2 (fun _ => -(R+2))
    let u : Space d := WithLp.toLp 2 (fun _ => R+2)
    rootedTestedTerminalMass (B := B) L M K h rank W ε (midpointFourierPayoff k ε) φ z =
      rootedPhysicalTerminalBoxMass ε l u rank
        (fun r => φ (ε • terminalMassBondMidpoint r))
        (fun r => terminalMassPlaneWave k (ε • terminalMassBondMidpoint r))
        (fun a z => reportedWalkMean a (midpointFourierPayoff k ε)
          (rootedGraphReport (B := B) L M K h rank z)) z := by
  intro l u
  apply rootedTestedTerminalMass_eq_physicalBox
  · intro a ha
    apply hφ
    by_contra! hn
    have hmem := hW (.inr a) hn
    apply ha
    simpa [fluxVertexWindow] using hmem
  · intro x i hx
    apply hφ
    by_contra! hn
    apply hx
    rw [mem_terminalMassSites hε]
    let P := terminalMassMeshPoint ε x
    let M := ε • terminalMassBondMidpoint (physicalBond (x,(i,true)))
    have hM : ‖M‖ ≤ R := hn
    have hP : ‖P‖ ≤ R + ε / 2 := by
      have ht := norm_sub_le M (M-P)
      rw [sub_sub_cancel, norm_terminalMassMidpoint_sub_meshPoint ε hε.le x i] at ht
      linarith
    intro j
    have hj : |P j| ≤ R + ε / 2 := (PiLp.norm_apply_le P j).trans hP
    have hj' := abs_le.mp hj
    change -(R+2) ≤ P j ∧ P j < R+2
    constructor <;> linarith [hj'.1,hj'.2]

end LorentzMirror.Homogenization

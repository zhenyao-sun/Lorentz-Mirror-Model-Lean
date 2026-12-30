import LorentzMirror.Homogenization.SignedErgodicity.AnnealedWindowVariance
import LorentzMirror.Homogenization.SignedErgodicity.ObservedCylinders

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open Moments Retention
open Moments.CutVolume

variable {B b : ℕ} [NeZero B] [NeZero b]

private theorem finiteWindow_has_margin {d : ℕ} (win : Finset (State d)) :
    ∃ margin : ℕ, ∀ a ∈ win, a.1 ∈
      cellSites (fun _ => -(B : ℤ)*(margin : ℤ)) (B*(2*margin+1)) := by
  let W := ∑ a ∈ win, ∑ i : Fin d, (a.1 i).natAbs
  refine ⟨W,fun a ha => mem_cellSites_iff_coordinates.mpr fun i => ?_⟩
  have hi : (a.1 i).natAbs ≤ W :=
    (Finset.single_le_sum (f := fun j : Fin d => (a.1 j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun a : State d => ∑ j : Fin d, (a.1 j).natAbs) (fun _ _ => Nat.zero_le _) ha)
  have hB : (1 : ℤ) ≤ B := by exact_mod_cast NeZero.pos B
  have hW : (0 : ℤ) ≤ W := by positivity
  have hh := mul_le_mul_of_nonneg_right hB hW
  have hz : |a.1 i| ≤ (W : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  rw [abs_le] at hz
  push_cast
  constructor <;> nlinarith only [hz.1,hz.2,hh,hB]

/-- A measured observable of a finite window in the actual signed
observation law, after centring over signs given its geometry, has
vanishing block-average variance. -/
theorem tendsto_observedCylinder_centeredVariance {n : ℕ} (p slope : ℝ) (axis : Fin (n+3))
    (hb : 3 ≤ b) (L K M : ℕ) (hK : K < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(K*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (hmiss : ∀ a : State (n+3), unsignedZeroLaw b (n+3) p
      (rootedZeroCutMiss (B := B) (b := b) L M K slope a) = 0)
    (rank : State (n+3) → ℕ) (hr : Function.Injective rank)
    (win : Finset (State (n+3)))
    (F : RootedZeroCutSample b (n+3) × (win → Bool) → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hF : ∀ z, |F z| ≤ C) :
    let d := n+3
    let μ := unsignedZeroLaw b d p
    let ν := commonSignLaw d
    let A (q : Site d) (z : RootedZeroSignedSample b d) :=
      let w := shiftZeroObserved (B := B) q (observeZeroSigns rank z)
      F (w.1,win.restrict w.2)
    let v (q : Site d) (z : RootedZeroCutSample b d) (bits : State d → Bool) :=
      A q (z,bits) - ∫ tape, A q (z,tape) ∂ν
    let I (k : ℕ) := cellSites (0 : Site d) (b^k)
    Tendsto (fun k : ℕ => (∫ z, ∫ bits, (∑ q ∈ I k, v q z bits)^2 ∂ν ∂μ) /
      ((I k).card : ℝ)^2) atTop (𝓝 0) := by
  intro d μ ν A v I
  obtain ⟨margin,hmargin⟩ := finiteWindow_has_margin (B := B) win
  let i (q : Site d) (s : win) : shiftSignWindow B win q :=
    ⟨shiftState (cellOffset B q) s.val,Finset.mem_image_of_mem _ s.property⟩
  let f (q : Site d) (z : RootedZeroCutSample b d) (v : shiftSignWindow B win q → Bool) :=
    F (translateZeroGeometry (B := B) q z,v ∘ i q)
  exact tendsto_annealed_centeredSignVariance (B := B) (b := b) p slope axis hb
    L K M hK hs hP hη transverse hne hmiss rank hr win margin hmargin f C hC (fun _ _ _ => hF _)

end LorentzMirror.Homogenization

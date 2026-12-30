import LorentzMirror.Homogenization.PhysicalFluxObservedDisplacement
import LorentzMirror.Homogenization.PhysicalFluxCylinderCurrent

open Filter MeasureTheory
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization
open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

/-- A bounded real rule on the actual uncut geometry and finitely
many physical departure signs. -/
structure RealDepartureCylinder (b d : ℕ) [NeZero b] where
  labels : Finset (State d)
  eval : RootedZeroCutSample b d × (labels → Bool) → ℝ
  measurable_eval : Measurable eval
  bound : ℝ
  bounded : ∀ z, |eval z| ≤ bound

namespace RealDepartureCylinder

noncomputable def positive (F : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) (z : RootedSignedSample b d) : ℝ :=
  F.eval (forgetRootedCuts z, fun v => rootedInfiniteOutgoing (B := B) L M K h rank v.val z)

noncomputable def zero (F : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) (z : RootedZeroSignedSample b d) : ℝ :=
  F.eval (z.1, fun v => rootedZeroOutgoing (B := B) L M K h rank v.val z)

/-- The displacement and current readouts use the union of the two
finite physical departure charts. -/
noncomputable def add (F G : RealDepartureCylinder b d) : RealDepartureCylinder b d where
  labels := F.labels ∪ G.labels
  eval z := F.eval (z.1,fun a => z.2 ⟨a.val,Finset.mem_union_left _ a.property⟩) +
    G.eval (z.1,fun a => z.2 ⟨a.val,Finset.mem_union_right _ a.property⟩)
  measurable_eval := (F.measurable_eval.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun a => (measurable_pi_apply (⟨a.val,Finset.mem_union_left _ a.property⟩ : ↥(F.labels ∪ G.labels))).comp
      measurable_snd))).add (G.measurable_eval.comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun a => (measurable_pi_apply (⟨a.val,Finset.mem_union_right _ a.property⟩ : ↥(F.labels ∪ G.labels))).comp
      measurable_snd)))
  bound := F.bound + G.bound
  bounded z := (abs_add_le _ _).trans (add_le_add (F.bounded _) (G.bounded _))

theorem positive_add (F G : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) :
    (F.add G).positive (B := B) L M K h rank =
      F.positive (B := B) L M K h rank + G.positive (B := B) L M K h rank := rfl

theorem zero_add (F G : RealDepartureCylinder b d) (L M K h : ℝ)
    (rank : State d → ℕ) :
    (F.add G).zero (B := B) L M K h rank =
      F.zero (B := B) L M K h rank + G.zero (B := B) L M K h rank := rfl

/-- Truncated displacement uses its one actual physical port flag. -/
noncomputable def displacement (L M K h : ℝ) (a : State d) (i : Fin d) (C : ℝ) (hC : 0 ≤ C) :
    RealDepartureCylinder b d where
  labels := {a}
  eval z := clipIncidenceCurrent C (zeroCoreDepartureDisplacement (B := B) L M K h a i
    z.1 (z.2 ⟨a,Finset.mem_singleton_self _⟩))
  measurable_eval := (lipschitz_clipIncidenceCurrent C).continuous.measurable.comp
    ((measurable_zeroCoreDepartureDisplacement (B := B) L M K h a i).comp
      (measurable_fst.prodMk ((measurable_pi_apply (⟨a,Finset.mem_singleton_self _⟩ : ↥({a} : Finset (State d)))).comp
        measurable_snd)))
  bound := C
  bounded _ := abs_clipIncidenceCurrent_le hC _

/-- Clipped current uses the exact finite field stencil and its
original outgoing flags on the supplied chart. -/
noncomputable def current (L M K h : ℝ) (a : State d) (i : Fin d)
    (N : ℕ) (c : ℕ → ℝ) (M₀ : ℝ) (hM : 0 ≤ M₀) (S : Finset (State d)) :
    RealDepartureCylinder b d where
  labels := S
  eval := Function.uncurry (zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ S)
  measurable_eval := measurable_zeroClippedCurrentCylinder (B := B) L M K h a i N c M₀ S
  bound := M₀
  bounded := by
    intro z
    unfold Function.uncurry zeroClippedCurrentCylinder
    exact abs_clipIncidenceCurrent_le hM _


end RealDepartureCylinder

/-- The same bounded physical cylinder approximates the actual sum
of displacement and current on both the positive and zero laws,
once the verified respective cylinder approximations are chosen. -/
theorem rootedAffineCoefficient_cylinderL2_le
    (L M K h p : ℝ) (rank : State d → ℕ) (rates : ℕ → I)
    (D : RootedSignedSample b d → ℝ) (D₀ : RootedZeroSignedSample b d → ℝ)
    (J : ℕ → RootedSignedSample b d → ℝ) (J₀ : RootedZeroSignedSample b d → ℝ)
    (F G : RealDepartureCylinder b d) (e₀ e : ℝ≥0∞)
    (hD₀ : eLpNorm (D₀ - F.zero (B := B) L M K h rank) 2 (rootedZeroSignedLaw b d p) ≤ e₀)
    (hJ₀ : eLpNorm (J₀ - G.zero (B := B) L M K h rank) 2 (rootedZeroSignedLaw b d p) ≤ e₀)
    (hD : ∀ᶠ j in atTop,
        eLpNorm (D - F.positive (B := B) L M K h rank) 2 (rootedSignedLaw b d p (rates j)) ≤ e)
    (hJ : ∀ᶠ j in atTop,
        eLpNorm (J j - G.positive (B := B) L M K h rank) 2 (rootedSignedLaw b d p (rates j)) ≤ e) :
    eLpNorm (D₀ + J₀ - (F.add G).zero (B := B) L M K h rank) 2 (rootedZeroSignedLaw b d p) ≤ e₀+e₀ ∧
      ∀ᶠ j in atTop, eLpNorm (D + J j - (F.add G).positive (B := B) L M K h rank) 2
        (rootedSignedLaw b d p (rates j)) ≤ e+e := by
  refine ⟨?_,?_⟩
  · rw [RealDepartureCylinder.zero_add]
    rw [show D₀ + J₀ - (F.zero (B := B) L M K h rank + G.zero (B := B) L M K h rank) =
      (D₀ - F.zero (B := B) L M K h rank) + (J₀ - G.zero (B := B) L M K h rank) by abel]
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hD₀ hJ₀)
  · filter_upwards [hD,hJ] with j hDj hJj
    rw [RealDepartureCylinder.positive_add]
    rw [show D + J j - (F.positive (B := B) L M K h rank + G.positive (B := B) L M K h rank) =
      (D - F.positive (B := B) L M K h rank) + (J j - G.positive (B := B) L M K h rank) by abel]
    exact (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (add_le_add hDj hJj)

/-- Package the verified displacement approximation as a single
local physical observation. -/
theorem exists_displacementDepartureCylinder
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h a) = 0)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0)) (a : State d) (i : Fin d)
    (A : ℝ≥0∞) (hAfin : A ≠ ∞)
    (hA : ∀ n, (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B)
      L M K h rank (.inl a) i 4 z) ∂rootedSignedLaw b d p (rates n)) ≤ A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    let D := rootedCoreDepartureDisplacement (B := B) (b := b) L M K h rank a i
    let D₀ (z : RootedZeroSignedSample b d) := zeroCoreDepartureDisplacement (B := B) L M K h a i z.1
      (rootedZeroOutgoing (B := B) L M K h rank a z)
    ∃ F : RealDepartureCylinder b d,
      eLpNorm (D₀ - F.zero (B := B) L M K h rank) 2 (rootedZeroSignedLaw b d p) ≤ ENNReal.ofReal ρ ∧
      ∀ᶠ n in atTop, eLpNorm (D - F.positive (B := B) L M K h rank) 2
        (rootedSignedLaw b d p (rates n)) ≤ ENNReal.ofReal (2*ρ) := by
  intro D D₀
  obtain ⟨C,hC,hD₀,hD⟩ := exists_rootedDisplacement_cylinderL2_near (B := B) L M K h p
    rank hr hb hmiss rates hpos hlim a i A hAfin hA ρ hρ
  exact ⟨RealDepartureCylinder.displacement (B := B) L M K h a i C hC.le,hD₀,hD⟩


/-- Package the verified resolvent approximation on the exact same
kind of local observation as the displacement approximation. -/
theorem exists_currentDepartureCylinder
    (L M K h p : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ q : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K h q) = 0)
    (a : State d) (i : Fin d)
    (S : ℕ → Finset (State d)) (hS : ∀ q, ∀ᶠ n in atTop, q ∈ S n)
    (rates : ℕ → I) (hpos : ∀ n, 0 < (rates n : ℝ))
    (hlim : Tendsto (fun n => (rates n : ℝ)) atTop (𝓝 0))
    (N : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (M₀ : ℕ → ℝ) (hM : ∀ j, 0 ≤ M₀ j)
    (δ : ℕ → ℝ≥0∞) (hδ : Tendsto δ atTop (𝓝 0))
    (J₀ : Lp ℝ 2 (rootedZeroSignedLaw b d p))
    (J : (n : ℕ) → Lp ℝ 2 (rootedSignedLaw b d p (rates n)))
    (h₀ : Tendsto (fun j => eLpNorm ((clipIncidenceCurrent (M₀ j) ∘ rootedZeroPolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) - (J₀ : _ → ℝ)) 2 (rootedZeroSignedLaw b d p)) atTop (𝓝 0))
    (hR : ∀ n j, eLpNorm ((J n : _ → ℝ) - clipIncidenceCurrent (M₀ j) ∘ rootedInfinitePolynomialAt (B := B)
      L M K h rank a i (N j) (c j)) 2 (rootedSignedLaw b d p (rates n)) ≤ δ j)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ F : RealDepartureCylinder b d,
      eLpNorm ((J₀ : RootedZeroSignedSample b d → ℝ) - F.zero (B := B) L M K h rank) 2 (rootedZeroSignedLaw b d p) ≤ ENNReal.ofReal (2*ρ) ∧
      ∀ᶠ n in atTop, eLpNorm ((J n : RootedSignedSample b d → ℝ) - F.positive (B := B) L M K h rank) 2
        (rootedSignedLaw b d p (rates n)) ≤ ENNReal.ofReal (2*ρ) := by
  obtain ⟨j,m,hJ₀,hJ⟩ := exists_rootedCurrent_cylinderL2_near (B := B) L M K h p rank hr hb hmiss
    a i S hS rates hpos hlim N c M₀ hM δ hδ J₀ J h₀ hR ρ hρ
  let F : RealDepartureCylinder b d := RealDepartureCylinder.current (B := B) L M K h a i (N j) (c j) (M₀ j) (hM j) (S m)
  refine ⟨F,?_,?_⟩
  · rw [eLpNorm_sub_comm]
    exact hJ₀
  · filter_upwards [hJ] with n hn
    rw [eLpNorm_sub_comm]
    exact hn


end LorentzMirror.Homogenization

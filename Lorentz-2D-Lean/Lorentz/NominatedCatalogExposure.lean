module

public import Lorentz.NominatedFrames
public import Lorentz.NominatedTemplateCatalog

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Geometry Exposure Function MeasureTheory

theorem measurable_nominatedFrameField (a : Vertex) (n : ℕ) :
    Measurable (nominatedFrameField a n) :=
  Measurable.of_eval fun x ↦ (measurable_of_finite (nominatedFramePairing n)).comp
    (measurable_pi_apply ((nominatedFrameSite a n).symm x))

theorem iidLaw_nominatedFrameField (q : ℝ) (hq : 0 < q ∧ q < 1) (a : Vertex) (n : ℕ) :
    (iidLaw q hq).map (nominatedFrameField a n) = iidLaw q hq := by
  have hm₀ : Measurable (translateConfig a) := Measurable.of_eval fun v ↦ measurable_pi_apply (v + a)
  have hm : Measurable rotateConfig := Measurable.of_eval fun v ↦
    (measurable_of_finite Pairing.swapTurns).comp (measurable_pi_apply (rotateVertex.symm v))
  have h (j : ℕ) : (iidLaw q hq).map (rotateConfig^[j]) = iidLaw q hq := by
    induction j with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ', ← Measure.map_map hm (hm.iterate k), ih, iidLaw_rotate]
  have he : (nominatedFrameField a n : Config → Config) =
      (rotateConfig^[n]) ∘ translateConfig a := funext (nominatedFrameField_eq a n)
  rw [he, ← Measure.map_map (hm.iterate _) hm₀, iidLaw_translate, h]

/-- The padded physical sampling square contains every support cut
after each of the four support frames, including the square used when
restriction closes the original segment into a circuit. -/
theorem nominated_catalog_padding {sites : Finset Vertex} (a : Vertex) (k n : ℕ)
    (hSites : square a (2 ^ (k + 3)) ⊆ sites) :
    square 0 (2 ^ (k + 3)) ⊆ sites.map (nominatedFrameSite a n).toEmbedding := by
  intro z hz
  obtain ⟨x,rfl⟩ := (nominatedFrameSite a n).surjective z
  exact Finset.mem_map.mpr ⟨x,hSites ((nominatedFrame_square_zero_iff a x n _).mp hz),rfl⟩

/-- Actual insufficient-return event on a physical filling before the
nominations have been read. The frame and grid indices are fixed. -/
def nominatedCatalogFailure {ι : Type*} {sites : Finset Vertex} (k : ℕ) (w : ι → ℕ)
    (exterior : Config) (a : Vertex) (n m₀ : ℕ) : Set (sites → Pairing) :=
  {f | ∃ l : NominatedUKey k w,
    (lowerReturnStarts (nominatedUCut l) (nominatedUNear l) (nominatedUUnit (w l.1))
      (nominatedFrameField a n (fill sites exterior f))).card < m₀}

theorem nominatedCatalogFailure_measureReal_eq {ι : Type*} [Fintype ι] {sites : Finset Vertex}
    (k : ℕ) (w : ι → ℕ) (exterior : Config) (q : ℝ) (hq : 0 < q ∧ q < 1)
    (a : Vertex) (n m₀ : ℕ) (hSites : square a (2 ^ (k + 3)) ⊆ sites) :
    ((iidLaw q hq).map sites.restrict).real (nominatedCatalogFailure k w exterior a n m₀) =
      (iidLaw q hq).real {ω | ∃ l : NominatedUKey k w,
        (lowerReturnStarts (nominatedUCut l) (nominatedUNear l) (nominatedUUnit (w l.1)) ω).card < m₀} := by
  classical
  let E : Set Config := {ω | ∃ l : NominatedUKey k w,
    (lowerReturnStarts (nominatedUCut l) (nominatedUNear l) (nominatedUUnit (w l.1)) ω).card < m₀}
  have hM : MeasurableSet E := by
    simpa [E] using measurableSet_returnCounts (Finset.univ : Finset (NominatedUKey k w))
      (square 0 (2 ^ (k + 3))) nominatedUCut nominatedUNear (fun l ↦ nominatedUUnit (w l.1))
      (fun _ _ ↦ Finset.filter_subset _ _) (fun counts ↦ ∃ l, counts l < m₀)
  have hset : sites.restrict ⁻¹' nominatedCatalogFailure k w exterior a n m₀ =
      nominatedFrameField a n ⁻¹' E := by
    ext ω
    change (∃ l : NominatedUKey k w, _) ↔ (∃ l : NominatedUKey k w, _)
    have he (l : NominatedUKey k w) : lowerReturnStarts (nominatedUCut l) (nominatedUNear l)
        (nominatedUUnit (w l.1)) (nominatedFrameField a n (fill sites exterior (sites.restrict ω))) =
          lowerReturnStarts (nominatedUCut l) (nominatedUNear l) (nominatedUUnit (w l.1))
            (nominatedFrameField a n ω) := by
      apply lowerReturnStarts_congr
      intro z hz
      obtain ⟨x,hx,hEq⟩ := Finset.mem_map.mp
        (nominated_catalog_padding a k n hSites ((Finset.filter_subset _ _) hz))
      change nominatedFrameSite a n x = z at hEq
      rw [← hEq, nominatedFrameField_apply, nominatedFrameField_apply]
      simp [fill, hx]
    simp only [he]
  rw [measureReal_def, Measure.map_apply (Finset.measurable_restrict sites)
    (nominatedCatalogFailure k w exterior a n m₀).to_countable.measurableSet, hset]
  rw [← Measure.map_apply (measurable_nominatedFrameField a n) hM, iidLaw_nominatedFrameField]
  rfl

end Lorentz.ArmCollisionSums

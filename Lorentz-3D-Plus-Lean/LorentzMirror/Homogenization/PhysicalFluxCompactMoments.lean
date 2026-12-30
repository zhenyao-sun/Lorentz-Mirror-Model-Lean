import LorentzMirror.Homogenization.PhysicalFluxArrivalMoments

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

theorem departureFluxSlotMoment_at_tail (e : RootedFluxArrow (B := B) L M K h rank z)
    (i : Fin d) (r : ℕ) :
    rootedInfiniteFluxSlotMoment (B := B) L M K h rank e.val.val i r z =
      |P.displacement i e|^r := by
  rw [rootedInfiniteFluxSlotMoment,if_pos e.property,← P.inDart_eq_chartEnd]
  unfold displacement
  change _ = |vertexPosition (namedCurrentVertex (P.inDart e)) i -
    vertexPosition (namedCurrentVertex e.val.val) i|^r
  simp only [vertexPosition_namedCurrentVertex]

/-- Bound the actual compact union of stars by charging the physical
departing label if the tail is supported, and the physical arriving
label otherwise. Parallel arrows at a site keep their distinct labels. -/
theorem testedArrows_coordinateMoment_le (S : Finset (NamedCurrentVertex d))
    (D : Finset (PhysicalDart d))
    (hD : ∀ a : PhysicalDart d, namedCurrentVertex a ∈ S → a ∈ D)
    (i : Fin d) (r : ℕ) :
    (∑ e ∈ P.network.testedArrows S, ENNReal.ofReal (|P.displacement i e|^r)) ≤
      (∑ a ∈ D, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z)) +
      ∑ a ∈ D, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i r z) := by
  classical
  let G := P.network
  let F (e : RootedFluxArrow (B := B) L M K h rank z) := ENNReal.ofReal (|P.displacement i e|^r)
  let A := G.testedArrows S
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := A) (p := fun e => G.tail e ∈ S) F
  change (∑ e ∈ A, F e) ≤ _
  rw [← hsplit]
  apply add_le_add
  · refine Finset.sum_le_sum_of_injOn (fun e => e.val.val)
      (Subtype.val_injective.comp Subtype.val_injective).injOn ?_ ?_
      (fun _ _ _ => zero_le)
    · intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      exact hD _ (Finset.mem_filter.mp he).2
    · intro e _
      rw [P.departureFluxSlotMoment_at_tail]
  · refine Finset.sum_le_sum_of_injOn P.inDart P.inDart_injective.injOn ?_ ?_
      (fun _ _ _ => zero_le)
    · intro a ha
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
      have hmem := (G.mem_testedArrows S e).mp (Finset.mem_filter.mp he).1
      exact hD _ (hmem.resolve_right (Finset.mem_filter.mp he).2)
    · intro e _
      rw [rootedArrivalFluxSlotMoment_at_head P]

end RootedFluxPairing

/-- The measurable fixed-label bound on the coordinate moments of
the actual tested arrows. Its slots are drawn from the original law. -/
noncomputable def testedFluxCoordinateBudget (L M K h : ℝ) (rank : State d → ℕ)
    (D : Finset (PhysicalDart d)) (i : Fin d) (r : ℕ) (z : RootedSignedSample b d) : ℝ≥0∞ :=
  (∑ a ∈ D, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i r z)) +
  ∑ a ∈ D, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i r z)

theorem testedFluxCoordinateBudget_lintegral_le (L M K h : ℝ) (rank : State d → ℕ)
    (D : Finset (PhysicalDart d)) (i : Fin d) (p : ℝ) (rate : I) (A : ℝ≥0∞)
    (hA : ∀ a ∈ D,
      (∫⁻ z, ENNReal.ofReal (rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A ∧
      (∫⁻ z, ENNReal.ofReal (rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4 z)
        ∂rootedSignedLaw b d p rate) ≤ A) :
    (∫⁻ z, testedFluxCoordinateBudget (B := B) L M K h rank D i 4 z
      ∂rootedSignedLaw b d p rate) ≤ 2 * D.card * A := by
  classical
  let F a := fun z : RootedSignedSample b d => ENNReal.ofReal (rootedInfiniteFluxSlotMoment
    (B := B) L M K h rank a i 4 z)
  let R a := fun z : RootedSignedSample b d => ENNReal.ofReal (rootedArrivalFluxSlotMoment
    (B := B) L M K h rank a i 4 z)
  have hF (a : PhysicalDart d) : Measurable (F a) :=
    (measurable_rootedInfiniteFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal
  have hR (a : PhysicalDart d) : Measurable (R a) :=
    (measurable_rootedArrivalFluxSlotMoment (B := B) L M K h rank a i 4).ennreal_ofReal
  change (∫⁻ z, (∑ a ∈ D, F a z) + ∑ a ∈ D, R a z ∂rootedSignedLaw b d p rate) ≤ _
  rw [lintegral_add_left (Finset.measurable_sum D fun a _ => hF a),lintegral_finsetSum _ (fun a _ => hF a),
    lintegral_finsetSum _ (fun a _ => hR a)]
  calc
    _ ≤ (∑ _a ∈ D, A) + ∑ _a ∈ D, A :=
      add_le_add (Finset.sum_le_sum fun a ha => (hA a ha).1)
        (Finset.sum_le_sum fun a ha => (hA a ha).2)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,two_mul,add_mul]

end LorentzMirror.Homogenization

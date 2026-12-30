import LorentzMirror.Homogenization.PhysicalFluxCompactMoments
import LorentzMirror.Homogenization.PhysicalFluxSourceCurrentBudget

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d b B : ℕ} [NeZero b] [NeZero B]

namespace RootedFluxPairing

variable {L M K h : ℝ} {rank : State d → ℕ} {z : RootedSignedSample b d}
variable (P : RootedFluxPairing (B := B) L M K h rank z)

/-- A compact collection of actual incidences is controlled by its
two original fixed-label measures, for arbitrary nonnegative edge
weights. Endpoint charging counts parallel incidences separately. -/
theorem testedArrows_weightedIncidence_le (S : Finset (NamedCurrentVertex d))
    (D : Finset (PhysicalDart d))
    (hD : ∀ a : PhysicalDart d, namedCurrentVertex a ∈ S → a ∈ D)
    (F : RootedFluxArrow (B := B) L M K h rank z → ℝ≥0∞)
    (T H : PhysicalDart d → ℝ≥0∞)
    (ht : ∀ e, F e ≤ T e.val.val) (hh : ∀ e, F e ≤ H (P.inDart e)) :
    (∑ e ∈ P.network.testedArrows S, F e) ≤ (∑ a ∈ D, T a) + ∑ a ∈ D, H a := by
  classical
  let A := P.network.testedArrows S
  have hs := Finset.sum_filter_add_sum_filter_not (s := A)
    (p := fun e => P.network.tail e ∈ S) F
  change (∑ e ∈ A, F e) ≤ _
  rw [← hs]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_injOn (fun e => e.val.val)
      (Subtype.val_injective.comp Subtype.val_injective).injOn ?_ (fun e _ => ht e)
      (fun _ _ _ => zero_le)
    rintro _ ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    exact hD _ (Finset.mem_filter.mp he).2
  · refine Finset.sum_le_sum_of_injOn P.inDart P.inDart_injective.injOn ?_ (fun e _ => hh e)
      (fun _ _ _ => zero_le)
    rintro _ ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    have hm := (P.network.mem_testedArrows S e).mp (Finset.mem_filter.mp he).1
    exact hD _ (hm.resolve_right (Finset.mem_filter.mp he).2)

/-- The current-square charge at the tail of a physical edge uses
the clipped-open departure's core current or the true transported
terminal-source current. -/
noncomputable def departureCurrentSq (J : State d → RootedSignedSample b d → ℝ)
    (a : PhysicalDart d) (w : RootedSignedSample b d) : ℝ≥0∞ :=
  a.elim (fun t => ENNReal.ofReal ((J t (observePositiveSigns rank w)) ^ 2))
    (fun t => positiveObservedTerminalCurrentSq (B := B) L M K h J t (observePositiveSigns rank w))

theorem departureCurrentSq_at_tail (J : State d → RootedSignedSample b d → ℝ)
    (e : RootedFluxArrow (B := B) L M K h rank z) :
    departureCurrentSq (B := B) (L := L) (M := M) (K := K) (h := h) (rank := rank) J e.val.val z =
      ENNReal.ofReal ((P.edgeCurrent (fun t => J t (observePositiveSigns rank z)) e)^2) := by
  unfold departureCurrentSq
  cases he : e.val.val with
  | inl t =>
    unfold edgeCurrent
    rw [he]
    rfl
  | inr t =>
    exact (P.edgeCurrent_sq_eq_positiveObservedTerminalCurrentSq e t he J).symm

/-- For a receiving core slot, the same physical current-square is
read with the opposite incidence orientation. A terminal head has
grounded value zero and contributes zero to this weighted charge. -/
theorem currentSq_at_receivingCore (J : State d → ℝ)
    (hanti : ∀ a a', rootedFluxDart (B := B) L M K h z (.inl a) →
      rootedInfiniteArrowEnd (B := B) L M K h z (.inl a) = .inl a' → J a + J a' = 0)
    (e : RootedFluxArrow (B := B) L M K h rank z) (a : State d)
    (ha : P.inDart e = .inl a) :
    ENNReal.ofReal ((P.edgeCurrent J e)^2) = ENNReal.ofReal ((J a)^2) := by
  have hh : P.network.head e = .inl a.1 := by
    change namedCurrentVertex (P.inDart e) = _
    rw [ha]
    rfl
  let v : P.network.inArrows (.inl a.1) := ⟨e,(P.network.mem_inArrows e _).mpr hh⟩
  have hp := P.inPortEquiv_name a.1 v
  change P.inDart e = .inl (a.1,(P.inPortEquiv a.1 v).val) at hp
  rw [ha] at hp
  have he : (a.1,(P.inPortEquiv a.1 v).val) = a := (Sum.inl.inj hp).symm
  change ENNReal.ofReal ((P.edgeCurrent J v.val)^2) = _
  rw [P.edgeCurrent_at_core_head J hanti,he,neg_sq]

end RootedFluxPairing
end LorentzMirror.Homogenization

import LorentzMirror.Escape.Retention.PlaneProbeSelectedLaw

namespace LorentzMirror.Retention.ProbeTurnPrefix

open scoped Classical BigOperators

variable {d N k : ℕ}

/-- Label the chronological flight indices by their first selected
normal slots, selected tangent slot, and the unselected complement. -/
noncomputable def flightIndexPartition (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (cover : history.hasAllAxes desired) :
    Fin N ≃ Fin (k+1) ⊕ {j : Fin N // j ∉ Set.range (history.selectedFlight desired cover)} :=
  ((Equiv.ofInjective (history.selectedFlight desired cover)
    (history.selectedFlight desired cover).injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl (fun j : Fin N => j ∈ Set.range (history.selectedFlight desired cover))) |>.symm

theorem flightIndexPartition_selected (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (cover : history.hasAllAxes desired) (i : Fin (k+1)) :
    (history.flightIndexPartition desired cover).symm (.inl i) =
      history.selectedFlight desired cover i := rfl

theorem flightIndexPartition_unselected (history : ProbeTurnPrefix d N)
    (desired : Fin (k+1) ↪ Fin d) (cover : history.hasAllAxes desired)
    (j : {j : Fin N // j ∉ Set.range (history.selectedFlight desired cover)}) :
    (history.flightIndexPartition desired cover).symm (.inr j) = j.val := rfl

theorem unselected_flight_card (history : ProbeTurnPrefix d N) (desired : Fin (k+1) ↪ Fin d)
    (cover : history.hasAllAxes desired) :
    Fintype.card {j : Fin N // j ∉ Set.range (history.selectedFlight desired cover)} = N-(k+1) := by
  have he := Fintype.card_congr (history.flightIndexPartition desired cover)
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  omega

/-- Fixed directions distinguish every selected and unselected
length coordinate. Thus two decoded words with equal direction
record and equal values of both parts have identical complete
flight prefixes. -/
theorem ext_of_split_extras {first second : ProbeTurnPrefix d N}
    (hdir : first.departure = second.departure)
    (hhead : first.firstStraight = second.firstStraight)
    (desired : Fin (k+1) ↪ Fin d) (h₁ : first.hasAllAxes desired) (h₂ : second.hasAllAxes desired)
    (hs : ∀ i, first.extraStraight (first.selectedFlight desired h₁ i) =
      second.extraStraight (second.selectedFlight desired h₂ i))
    (hu : ∀ j, j ∉ Set.range (first.selectedFlight desired h₁) →
      first.extraStraight j = second.extraStraight j) :
    first = second := by
  have he := selectedFlight_congr_departures hdir desired h₁ h₂
  have hlen : first.extraStraight = second.extraStraight := by
    funext j
    by_cases hj : j ∈ Set.range (first.selectedFlight desired h₁)
    · obtain ⟨i,rfl⟩ := hj
      rw [← he] at hs
      exact hs i
    · exact hu j hj
  cases first
  cases second
  simp_all

/-- A specified class, selected tuple and padded residual word
represent at most one observed word at a fixed clock. This is
the uniqueness needed when summing over the padded schedule
instead of the original decision words. -/
theorem observed_word_eq_of_same_padded_schedule
    {d N R : ℕ} (history : ProbeTurnPrefix d N) (initial next : Port d)
    (padding : List (Port d)) {first second suffix₁ suffix₂ : List (Port d)}
    (h₁ : first = List.replicate history.firstStraight initial ++
      ((List.ofFn fun i : Fin N => (history.departure i,history.extraStraight i)).flatMap ProbeFlight.word) ++
        next::suffix₁)
    (h₂ : second = List.replicate history.firstStraight initial ++
      ((List.ofFn fun i : Fin N => (history.departure i,history.extraStraight i)).flatMap ProbeFlight.word) ++
        next::suffix₂)
    (hclock₁ : suffix₁.length = R-history.timeThroughFollowingTurn)
    (hclock₂ : suffix₂.length = R-history.timeThroughFollowingTurn)
    (hp₁ : padding.take suffix₁.length = suffix₁) (hp₂ : padding.take suffix₂.length = suffix₂) :
    first = second := by
  rw [hclock₁] at hp₁
  rw [hclock₂] at hp₂
  rw [h₁,h₂,hp₁.symm,hp₂.symm]

end LorentzMirror.Retention.ProbeTurnPrefix

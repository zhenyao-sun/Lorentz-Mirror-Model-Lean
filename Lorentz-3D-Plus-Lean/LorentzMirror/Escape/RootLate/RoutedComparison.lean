import LorentzMirror.Escape.RootLate.SeedPrefix

open scoped BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d : ℕ} {ι : Type*}

theorem routed_rows (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (h : List (Port d)) :
    (∀ b, 0 ≤ frozenDeparture site L start C p h b) ∧
    (∑ b, frozenDeparture site L start C p h b) ≤ 1 ∧
    (∀ b, 0 ≤ iidDeparture site L start C p h b) ∧
    (∑ b, iidDeparture site L start C p h b) ≤ 1 := by
  unfold frozenDeparture iidDeparture
  cases routedHistory site L start C h with
  | none => simp
  | some q =>
    obtain ⟨y,R⟩ := q
    change (∀ b, 0 ≤ (if L.move (y.1,b) = none then 0
        else departureInRecord R p (site y.1) y.2 b)) ∧
      (∑ b, if L.move (y.1,b) = none then 0 else departureInRecord R p (site y.1) y.2 b) ≤ 1 ∧
      (∀ b, 0 ≤ (if L.move (y.1,b) = none then 0 else freshScatter p y.2 b)) ∧
      (∑ b, if L.move (y.1,b) = none then 0 else freshScatter p y.2 b) ≤ 1
    have hP := departureInRecord_nonneg R p (site y.1) y.2
    have hQ := freshScatter_nonneg hp y.2
    refine ⟨fun b => by split <;> first | exact le_rfl | exact hP b,?_,
      fun b => by split <;> first | exact le_rfl | exact hQ b,?_⟩
    · refine le_trans (Finset.sum_le_sum fun b _ => ?_) (departureInRecord_row_le R p (site y.1) y.2)
      split <;> first | exact hP b | exact le_rfl
    · refine le_trans (Finset.sum_le_sum (g := freshScatter p y.2) fun b _ => ?_) ?_
      · split <;> first | exact hQ b | exact le_rfl
      · rw [freshScatter_row_sum]

/-- The next query is charged once if its site already has a report.
Killed routes have no further queries. -/
noncomputable def repeatQuery (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (h : List (Port d)) : ℕ :=
  match routedHistory site L start C h with
  | none => 0
  | some (y,R) => if site y.1 ∈ R.sites then 1 else 0

theorem routed_local_discrepancy (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (h : List (Port d))
    (hblank : ∀ y R, routedHistory site L start C h = some (y,R) →
      (false,Matching.straight d) ∈ R.localReport (site y.1)) :
    (∑ b, max (frozenDeparture site L start C p h b - iidDeparture site L start C p h b) 0) ≤
      2*p*repeatQuery site L start C h := by
  unfold frozenDeparture iidDeparture repeatQuery
  cases hh : routedHistory site L start C h with
  | none => simp
  | some a =>
    obtain ⟨y,R⟩ := a
    change (∑ b, max ((if L.move (y.1,b) = none then 0
      else departureInRecord R p (site y.1) y.2 b) -
        (if L.move (y.1,b) = none then 0 else freshScatter p y.2 b)) 0) ≤
      2*p*((if site y.1 ∈ R.sites then 1 else 0 : ℕ) : ℝ)
    by_cases hz : site y.1 ∈ R.sites
    · rw [ite_eq_left hz,Nat.cast_one,mul_one]
      refine (Finset.sum_le_sum (g := fun b =>
        max (departureInRecord R p (site y.1) y.2 b - freshScatter p y.2 b) 0)
        fun b _ => ?_).trans
        (departureInRecord_oneSided_le hp R (site y.1) y.2 (hblank y R hh))
      by_cases hm : L.move (y.1,b) = none
      · simpa [hm] using le_max_right (departureInRecord R p (site y.1) y.2 b -
          freshScatter p y.2 b) 0
      · simp [hm]
    · simp only [ite_eq_right hz,Nat.cast_zero,mul_zero]
      apply Finset.sum_nonpos
      intro b _
      rw [departureInRecord_eq_freshScatter hp R _ _ _ hz]
      simp

/-- Finite-prefix comparison with the exact frozen conditional rows from
the entire adaptive record. The remaining budget counts exceptional
queries along safe common prefixes. -/
theorem routed_prefix_comparison (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (safe : List (Port d) → Prop) (terminal : List (Port d) → ℝ)
    (remaining : List (Port d) → ℕ)
    (hterminal : ∀ h, terminal h ∈ Set.Icc 0 1)
    (hblank : ∀ h, safe h → ∀ y R, routedHistory site L start C h = some (y,R) →
      (false,Matching.straight d) ∈ R.localReport (site y.1))
    (hspend : ∀ h b, safe h → repeatQuery site L start C h + remaining (h ++ [b]) ≤ remaining h)
    (n : ℕ) (h : List (Port d)) :
    prefixPayoff (frozenDeparture site L start C p) terminal n h ≤
      prefixPayoffUntil (iidDeparture site L start C p) safe terminal n h +
        2*p*remaining h := by
  have hr := routed_rows site L start C hp
  have hp2 : 0 ≤ 2*p := by positivity [hp.1]
  refine prefixPayoff_le_until_add_budget _ _ safe terminal
    (fun w => 2*p*repeatQuery site L start C w) (fun w => 2*p*remaining w)
    (fun w => (hr w).1) (fun w => (hr w).2.1)
    (fun w => (hr w).2.2.1) (fun w => (hr w).2.2.2) hterminal
    (fun _ => mul_nonneg hp2 (Nat.cast_nonneg _))
    (fun w hw => routed_local_discrepancy site L start C hp w (hblank w hw)) ?_ ?_ n h
  · intro w b hw
    rw [← mul_add,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hspend w b hw) hp2
  · intro w hw
    apply mul_le_mul_of_nonneg_left _ hp2
    cases hx : routedHistory site L start C w with
    | none => simp [repeatQuery,hx]
    | some u =>
      have hb := hspend w u.1.2 hw
      exact_mod_cast (Nat.le_add_right _ _).trans hb


/-- Sum a terminal payoff against the joint mass of the preceding
record and exact routed history at each leaf. -/
noncomputable def frozenLeafPayoff (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (terminal : List (Port d) → ℝ) :
    ℕ → List (Port d) → ℝ
  | 0, h => routedMass site L start C p h * terminal h
  | n+1, h => ∑ b, frozenLeafPayoff site L start C p terminal n (h ++ [b])

theorem frozenLeafPayoff_eq (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (terminal : List (Port d) → ℝ)
    (n : ℕ) (h : List (Port d)) :
    frozenLeafPayoff site L start C p terminal n h =
      routedMass site L start C p h *
        prefixPayoff (frozenDeparture site L start C p) terminal n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [frozenLeafPayoff,prefixPayoff,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih,routedMass_append,mul_assoc]

/-- The comparison can be summed with the actual, unnormalized
successful-vector weights. The fresh payoff and its unsafe part are
both averaged over the same seed vectors. -/
theorem weighted_seed_prefix_comparison {J : Type*} (vectors : Finset J)
    (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : J → ι × Port d) (rec : J → DepartureCylinder d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (safe : J → List (Port d) → Prop) (terminal : J → List (Port d) → ℝ)
    (remaining : J → List (Port d) → ℕ)
    (hterminal : ∀ j h, terminal j h ∈ Set.Icc 0 1)
    (hblank : ∀ j h, safe j h → ∀ y R, routedHistory site L (start j) (rec j) h = some (y,R) →
      (false,Matching.straight d) ∈ R.localReport (site y.1))
    (hspend : ∀ j h b, safe j h →
      repeatQuery site L (start j) (rec j) h + remaining j (h ++ [b]) ≤ remaining j h)
    (n : ℕ) :
    (∑ j ∈ vectors, frozenLeafPayoff site L (start j) (rec j) p (terminal j) n []) ≤
      ∑ j ∈ vectors, (rec j).mass p *
        (prefixPayoffUntil (iidDeparture site L (start j) (rec j) p) (safe j) (terminal j) n [] +
          2*p*remaining j []) := by
  apply Finset.sum_le_sum
  intro j _
  rw [frozenLeafPayoff_eq]
  change (rec j).mass p * _ ≤ _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  exact routed_prefix_comparison site L (start j) (rec j) hp (safe j) (terminal j)
    (remaining j) (hterminal j) (hblank j) (hspend j) n []

end LorentzMirror.Escape.RootLate

import LorentzMirror.Escape.Retention.ActivityMask
import Mathlib.Data.Finset.Interval

namespace LorentzMirror.Retention

open MeasureTheory
open scoped Classical BigOperators ENNReal

/-- Additional cuts only increase physical activity. -/
theorem active_of_fewer_kept {d : ℕ} {ω : Environment d}
    {kept smaller : Set (PhysicalBond d)} (hsub : smaller ⊆ kept) {s : State d} :
    Active ω kept s → Active ω smaller s := by
  rintro (⟨n,hn⟩ | ⟨n,hn⟩)
  · exact Or.inl ⟨n,fun hm => hn (hsub hm)⟩
  · exact Or.inr ⟨n,fun hm => hn (hsub hm)⟩

/-- With more active incidences, every previously complete line stays
complete. A port itself may be counted among the incidences. -/
theorem completeLines_mono {d : ℕ} (ω : Environment d)
    {kept smaller : Set (PhysicalBond d)} (hsub : smaller ⊆ kept)
    {L : Type*} (line : L → Set (State d)) :
    {l | ∀ s ∈ line l, Active ω kept s} ⊆ {l | ∀ s ∈ line l, Active ω smaller s} :=
  fun _ hl s hs => active_of_fewer_kept hsub (hl s hs)

/-- Requiring the expansion test on every superset of the complete
lines makes the test monotone when more lines become complete. -/
theorem supersets_test_mono {L : Type*} {old new : Set L} (hsub : old ⊆ new)
    (test : Set L → Prop) (h : ∀ S, old ⊆ S → test S) :
    ∀ S, new ⊆ S → test S :=
  fun S hS => h S (hsub.trans hS)

variable {L : ℕ → Type*}

/-- A level-zero tile uses its local goodness tests. A higher tile is
good exactly when at most one child is bad. -/
noncomputable def goodAt (children : ∀ j, L (j+1) → Finset (L j))
    (base : L 0 → Prop) : ∀ j, L j → Prop
  | 0, x => base x
  | j+1, x => ((children j x).filter fun c => ¬goodAt children base j c).card ≤ 1

/-- A monotone change of the base tests preserves goodness at every
level of the same hierarchy. -/
theorem goodAt_mono (children : ∀ j, L (j+1) → Finset (L j))
    {old new : L 0 → Prop} (hbase : ∀ x, old x → new x) :
    ∀ j x, goodAt children old j x → goodAt children new j x := by
  intro j
  induction j with
  | zero => exact hbase
  | succ j ih =>
    intro x hx
    unfold goodAt at hx ⊢
    refine (Finset.card_le_card ?_).trans hx
    intro c hc
    obtain ⟨hmem,hbad⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨hmem,fun hg => hbad (ih c hg)⟩

/-- A failed retained chain has a highest bad tile, with all strict
ancestors good. The search stays in the finite height interval. -/
theorem exists_highest_bad_ancestor (good : ℕ → Prop) {bottom top : ℕ}
    (h : ¬∀ j ∈ Finset.Icc bottom top, good j) :
    ∃ j ∈ Finset.Icc bottom top, ¬good j ∧
      ∀ k ∈ Finset.Icc bottom top, j < k → good k := by
  classical
  let bad := (Finset.Icc bottom top).filter fun j => ¬good j
  have hne : bad.Nonempty := by
    by_contra hn
    apply h
    intro j hj
    by_contra hj'
    exact hn ⟨j,Finset.mem_filter.mpr ⟨hj,hj'⟩⟩
  let j := bad.max' hne
  have hj : j ∈ bad := Finset.max'_mem bad hne
  refine ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,?_⟩
  intro k hk hjk
  by_contra hbad
  exact (not_le_of_gt hjk) (Finset.le_max' bad k (Finset.mem_filter.mpr ⟨hk,hbad⟩))

/-- Summing the probabilities of the highest-bad-ancestor events
bounds the failure probability of a retained chain. This choice incurs
one event per height of the prescribed chain. -/
theorem measure_not_retained_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (good : Ω → ℕ → Prop) {bottom top : ℕ} (bound : ℕ → ℝ≥0∞)
    (hbound : ∀ j ∈ Finset.Icc bottom top,
      μ {ω | ¬good ω j ∧ ∀ k ∈ Finset.Icc bottom top, j < k → good ω k} ≤ bound j) :
    μ {ω | ¬∀ j ∈ Finset.Icc bottom top, good ω j} ≤ ∑ j ∈ Finset.Icc bottom top, bound j := by
  let bad (j : ℕ) := {ω | ¬good ω j ∧ ∀ k ∈ Finset.Icc bottom top, j < k → good ω k}
  have hsub : {ω | ¬∀ j ∈ Finset.Icc bottom top, good ω j} ⊆
      ⋃ j ∈ Finset.Icc bottom top, bad j := by
    intro ω hω
    obtain ⟨j,hj,hjbad,hjabove⟩ := exists_highest_bad_ancestor (good ω) hω
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,hjbad,hjabove⟩⟩
  exact (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum hbound))

end LorentzMirror.Retention

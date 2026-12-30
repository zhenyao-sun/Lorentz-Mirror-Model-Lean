import LorentzMirror.Escape.Retention.Stabilization
import Mathlib.MeasureTheory.Measure.Continuity

namespace LorentzMirror.Retention

open Filter MeasureTheory
open scoped ENNReal

/-- An observation meets at least `k` active components in the finite
matching graph when it provides `k` mutually disconnected active bonds. -/
def ObservesPaths (ω : Environment d) (kept : Set (PhysicalBond d))
    (observed : Finset (State d)) (k : ℕ) : Prop :=
  ∃ s : Fin k → State d, (∀ i, s i ∈ observed ∧ Active ω kept (s i)) ∧
    Pairwise fun i j => ¬ ConnectedWithin ω kept (physicalBond (s i)) (physicalBond (s j))

/-- The observation has representatives of `k` distinct nonreturning
trajectories in the full matching graph. -/
def ObservesInfinite (ω : Environment d) (observed : Finset (State d)) (k : ℕ) : Prop :=
  ∃ s : Fin k → State d, (∀ i, s i ∈ observed ∧ Nonreturning ω (s i)) ∧
    Function.Injective (fun i => trajectoryBonds ω (s i))

theorem eventually_observesPaths_iff (ω : Environment d) (kept : ℕ → Set (PhysicalBond d))
    (hfinite : ∀ n, (kept n).Finite) (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n)
    (observed : Finset (State d)) (k : ℕ) :
    ∀ᶠ n in atTop, ObservesPaths ω (kept n) observed k ↔ ObservesInfinite ω observed k := by
  filter_upwards [eventually_observations_stabilize ω kept hfinite hexhaust observed] with n h
  constructor
  · rintro ⟨s, hs, hd⟩
    refine ⟨s, fun i => ⟨(hs i).1, (h.1 _ (hs i).1).mp (hs i).2⟩, ?_⟩
    intro i j heq
    by_contra hne
    exact hd hne ((h.2 _ (hs i).1 _ (hs j).1).mpr heq)
  · rintro ⟨s, hs, hi⟩
    refine ⟨s, fun i => ⟨(hs i).1, (h.1 _ (hs i).1).mpr (hs i).2⟩, ?_⟩
    intro i j hne hc
    exact hne (hi ((h.2 _ (hs i).1 _ (hs j).1).mp hc))

private theorem measure_le_of_eventually_mem {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {event : Set Ω} {fail : ℕ → Set Ω} {δ : ℝ≥0∞}
    (hpoint : ∀ ω ∈ event, ∀ᶠ n in atTop, ω ∈ fail n)
    (hbound : ∀ᶠ n in atTop, μ (fail n) ≤ δ) : μ event ≤ δ := by
  let tail : ℕ → Set Ω := fun N => ⋂ n ≥ N, fail n
  have hmono : Monotone tail := by
    intro N M hNM ω hω
    simp only [tail, Set.mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNM.trans hn)
  have hsub : event ⊆ ⋃ N, tail N := by
    intro ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpoint ω hω)
    exact Set.mem_iUnion.mpr ⟨N, by simpa only [tail, Set.mem_iInter] using hN⟩
  calc
    μ event ≤ μ (⋃ N, tail N) := measure_mono hsub
    _ = ⨆ N, μ (tail N) := hmono.measure_iUnion
    _ ≤ δ := by
      refine iSup_le fun N => ?_
      obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
      have ht : tail N ⊆ fail (max M N) := by
        intro ω hω
        simp only [tail, Set.mem_iInter] at hω
        exact hω _ (le_max_right _ _)
      exact (measure_mono ht).trans (hM _ (le_max_left _ _))

/-- At a fixed observation, any eventual finite-box failure bound
passes to the same count of distinct two-sided frozen trajectories. -/
theorem measure_few_infinite_of_finite_bounds (μ : Measure (Environment d))
    (kept : ℕ → Set (PhysicalBond d)) (hfinite : ∀ n, (kept n).Finite)
    (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n)
    (observed : Finset (State d)) (k : ℕ) (δ : ℝ≥0∞)
    (hbound : ∀ᶠ n in atTop, μ {ω | ¬ ObservesPaths ω (kept n) observed k} ≤ δ) :
    μ {ω | ¬ ObservesInfinite ω observed k} ≤ δ := by
  apply measure_le_of_eventually_mem μ _ hbound
  intro ω hω
  exact (eventually_observesPaths_iff ω kept hfinite hexhaust observed k).mono
    fun _ h hn => hω (h.mp hn)

/-- Each fixed observation may have its own exhausting sequence of
outer boxes. This is needed for aligned centred observations at
different scales. -/
theorem ae_infiniteTrajectories_of_observationwise_bounds (μ : Measure (Environment d))
    (observed : ℕ → Finset (State d)) (kept : ℕ → ℕ → Set (PhysicalBond d))
    (hfinite : ∀ j n, (kept j n).Finite)
    (hexhaust : ∀ j (s : State d), ∀ᶠ n in atTop, physicalBond s ∈ kept j n)
    (hbound : ∀ k : ℕ, ∀ δ : ℝ≥0∞, 0 < δ → ∃ j, ∀ᶠ n in atTop,
      μ {ω | ¬ ObservesPaths ω (kept j n) (observed j) k} ≤ δ) :
    ∀ᵐ ω ∂μ, (infiniteTrajectories ω).Infinite := by
  classical
  have hm (k : ℕ) : ∀ᵐ ω ∂μ, ∃ j, ObservesInfinite ω (observed j) k := by
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    by_contra! hpositive
    obtain ⟨δ, hδ, hlt⟩ := exists_between hpositive
    obtain ⟨j, hj⟩ := hbound k δ hδ
    apply hlt.not_ge
    have hsub : {ω | ∀ i, ¬ ObservesInfinite ω (observed i) k} ⊆
        {ω | ¬ ObservesInfinite ω (observed j) k} := by
      intro ω hω
      exact hω j
    exact (measure_mono hsub).trans
      (measure_few_infinite_of_finite_bounds μ (kept j) (hfinite j) (hexhaust j) (observed j) k δ hj)
  filter_upwards [ae_all_iff.mpr hm] with ω hω
  intro hfin
  let _ : Fintype (infiniteTrajectories ω) := hfin.fintype
  let k := Fintype.card (infiniteTrajectories ω) + 1
  obtain ⟨j, s, hs, hi⟩ := hω k
  let f : Fin k → infiniteTrajectories ω := fun i =>
    ⟨trajectoryBonds ω (s i), ⟨s i, (hs i).2, rfl⟩⟩
  have hf : Function.Injective f := fun _ _ heq => hi (congrArg Subtype.val heq)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, k] at hcard
  omega

/-- The limit step of the multiplicity argument. Quantitative finite-box bounds
supply `hbound`; once supplied for every tolerance and count, the frozen law
has almost surely infinitely many distinct two-sided trajectories. -/
theorem ae_infiniteTrajectories_of_finite_bounds (μ : Measure (Environment d))
    (kept : ℕ → Set (PhysicalBond d)) (hfinite : ∀ n, (kept n).Finite)
    (hexhaust : ∀ s : State d, ∀ᶠ n in atTop, physicalBond s ∈ kept n) (observed : ℕ → Finset (State d))
    (hbound : ∀ k : ℕ, ∀ δ : ℝ≥0∞, 0 < δ → ∃ j, ∀ᶠ n in atTop,
      μ {ω | ¬ ObservesPaths ω (kept n) (observed j) k} ≤ δ) :
    ∀ᵐ ω ∂μ, (infiniteTrajectories ω).Infinite :=
  ae_infiniteTrajectories_of_observationwise_bounds μ observed (fun _ => kept)
    (fun _ => hfinite) (fun _ => hexhaust) hbound

end LorentzMirror.Retention

import LorentzMirror.Homogenization.RootedCompactness

open Filter Set
open scoped Topology BigOperators

namespace LorentzMirror.Homogenization.LocallyFiniteArrows

variable {V E : Type*} (G : LocallyFiniteArrows V E)

/-- Incoming current minus outgoing current, with labelled parallel
arrows counted individually. -/
noncomputable def currentDivergence (j : E → ℝ) (x : V) : ℝ :=
  (∑ e ∈ G.inArrows x, j e) - ∑ e ∈ G.outArrows x, j e

/-- Discrete integration by parts for a finitely supported physical test
uses exactly the union of its incoming and outgoing labelled stars. -/
theorem currentDivergence_weak [DecidableEq E] (j : E → ℝ) (S : Finset V) (test : V → ℝ)
    (hs : ∀ v, v ∉ S → test v = 0) :
    (∑ x ∈ S, currentDivergence G j x * test x) =
      ∑ e ∈ S.biUnion (fun x => G.inArrows x ∪ G.outArrows x),
        j e * (test (G.head e) - test (G.tail e)) := by
  classical
  let A := S.biUnion (fun x => G.inArrows x ∪ G.outArrows x)
  have reindex (star : V → Finset E) (endpt : E → V)
      (mem : ∀ e x, e ∈ star x ↔ endpt e = x)
      (sub : ∀ x ∈ S, star x ⊆ G.inArrows x ∪ G.outArrows x) :
      (∑ x ∈ S, (∑ e ∈ star x, j e) * test x) = ∑ e ∈ A, j e * test (endpt e) := by
    have hdisj : (S : Set V).PairwiseDisjoint star := by
      intro x _ y _ hne
      change Disjoint (star x) (star y)
      rw [Finset.disjoint_left]
      intro e hx hy
      exact hne (((mem e x).mp hx).symm.trans ((mem e y).mp hy))
    have hsub : S.biUnion star ⊆ A := by
      intro e he
      obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨x,hx,sub x hx hm⟩
    calc
      _ = ∑ x ∈ S, ∑ e ∈ star x, j e * test (endpt e) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e he => by rw [(mem e x).mp he]
      _ = ∑ e ∈ S.biUnion star, j e * test (endpt e) := (Finset.sum_biUnion hdisj).symm
      _ = _ := by
        refine Finset.sum_subset hsub fun e _ hout => ?_
        have hn : endpt e ∉ S := fun hx => hout (Finset.mem_biUnion.mpr
          ⟨endpt e,hx,(mem e (endpt e)).mpr rfl⟩)
        rw [hs _ hn, mul_zero]
  change _ = ∑ e ∈ A, _
  simp only [currentDivergence, sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [reindex G.inArrows G.head G.mem_inArrows (fun _ _ => Finset.subset_union_left),
    reindex G.outArrows G.tail G.mem_outArrows (fun _ _ => Finset.subset_union_right)]

/-- Current divergence passes to a rooted local limit, provided the
finite incoming and outgoing stars stabilize and currents converge on
their individual arrow labels. -/
theorem currentDivergence_tendsto (Gₙ : ℕ → LocallyFiniteArrows V E)
    (jₙ : ℕ → E → ℝ) (j : E → ℝ)
    (hj : ∀ e, Tendsto (fun n => jₙ n e) atTop (𝓝 (j e)))
    (hin : ∀ x, ∀ᶠ n in atTop, (Gₙ n).inArrows x = G.inArrows x)
    (hout : ∀ x, ∀ᶠ n in atTop, (Gₙ n).outArrows x = G.outArrows x)
    (x : V) :
    Tendsto (fun n => currentDivergence (Gₙ n) (jₙ n) x) atTop
      (𝓝 (currentDivergence G j x)) := by
  have hIn := tendsto_finsetSum (G.inArrows x) (fun e _ => hj e)
  have hOut := tendsto_finsetSum (G.outArrows x) (fun e _ => hj e)
  apply (hIn.sub hOut).congr'
  filter_upwards [hin x, hout x] with n hi ho
  simp [currentDivergence, hi, ho]

/-- A bounded labelled current family on countably many edge slots has
a subsequence with the prescribed limiting divergence. Its local weak
flux identity then holds on every finitely supported test. -/
theorem current_subseq_weak [Countable E]
    (Gₙ : ℕ → LocallyFiniteArrows V E) (jₙ : ℕ → E → ℝ) (g : V → ℝ)
    (C : ℝ) (hBound : ∀ n e, |jₙ n e| ≤ C)
    (hin : ∀ x, ∀ᶠ n in atTop, (Gₙ n).inArrows x = G.inArrows x)
    (hout : ∀ x, ∀ᶠ n in atTop, (Gₙ n).outArrows x = G.outArrows x)
    (hdiv : ∀ x, Tendsto (fun n => currentDivergence (Gₙ n) (jₙ n) x) atTop (𝓝 (g x))) :
    ∃ (j : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ e, |j e| ≤ C) ∧
      (∀ e, Tendsto (fun n => jₙ (φ n) e) atTop (𝓝 (j e))) ∧
      ∀ x, currentDivergence G j x = g x := by
  obtain ⟨j,φ,hφ,hJ,hj⟩ := bounded_decorations_subseq jₙ C hBound
  have hφT := hφ.tendsto_atTop
  refine ⟨j,φ,hφ,hJ,hj,fun x => ?_⟩
  have h := currentDivergence_tendsto G (Gₙ ∘ φ) (jₙ ∘ φ) j hj
    (fun y => hφT.eventually (hin y)) (fun y => hφT.eventually (hout y)) x
  exact tendsto_nhds_unique h ((hdiv x).comp hφT)

/-- Any eventual square-sum bound on each finite collection of current
slots passes to the total energy of the limit. -/
theorem currentEnergy_of_tendsto (jₙ : ℕ → E → ℝ) (j : E → ℝ) (C : ℝ)
    (hj : ∀ e, Tendsto (fun n => jₙ n e) atTop (𝓝 (j e)))
    (hEnergy : ∀ S : Finset E, ∀ᶠ n in atTop, ∑ e ∈ S, (jₙ n e)^2 ≤ C) :
    Summable (fun e => (j e)^2) ∧ ∑' e, (j e)^2 ≤ C := by
  have hb (S : Finset E) : ∑ e ∈ S, (j e)^2 ≤ C :=
    le_of_tendsto (tendsto_finsetSum S fun e _ => (hj e).pow 2) (hEnergy S)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hb⟩

end LorentzMirror.Homogenization.LocallyFiniteArrows

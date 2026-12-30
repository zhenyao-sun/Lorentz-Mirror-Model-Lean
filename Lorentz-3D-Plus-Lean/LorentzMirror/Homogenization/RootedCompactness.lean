import LorentzMirror.Homogenization.SplitMaximum
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Set
open scoped Topology

namespace LorentzMirror.Homogenization

variable {V E : Type*}

/-- A bounded sequence of decorations on a countable set of rooted slots
has one subsequence giving limits at all slots at once. -/
theorem bounded_decorations_subseq [Countable V] (u : ℕ → V → ℝ) (C : ℝ)
    (h : ∀ n x, |u n x| ≤ C) :
    ∃ w : V → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ x, |w x| ≤ C) ∧ ∀ x, Tendsto (fun n => u (φ n) x) atTop (𝓝 (w x)) := by
  let S : Set (V → ℝ) := {f | ∀ x, f x ∈ Set.Icc (-C) C}
  have hs : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  have hu (n : ℕ) : u n ∈ S := fun x => abs_le.mp (h n x)
  obtain ⟨w, hw, φ, hφ, ht⟩ := hs.tendsto_subseq hu
  refine ⟨w, φ, hφ, fun x => abs_le.mpr (hw x), ?_⟩
  exact tendsto_pi_nhds.mp ht

namespace LocallyFiniteArrows

/-- Outgoing harmonicity in the rooted local chart passes to the
pointwise limit once the star and its endpoint labels stabilize. The
same proof allows an additive error tending to zero. -/
theorem harmonic_of_local_stars_tendsto (G : LocallyFiniteArrows V E)
    (Gₙ : ℕ → LocallyFiniteArrows V E) (u : ℕ → V → ℝ) (w : V → ℝ)
    (error : ℕ → V → ℝ)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (w x)))
    (hstar : ∀ x, ∀ᶠ n in atTop, (Gₙ n).outArrows x = G.outArrows x)
    (hhead : ∀ e, ∀ᶠ n in atTop, (Gₙ n).head e = G.head e)
    (he : ∀ x, Tendsto (fun n => error n x) atTop (𝓝 0))
    (hh : ∀ n x, ∑ e ∈ (Gₙ n).outArrows x, (u n x - u n ((Gₙ n).head e)) = error n x) :
    ∀ x, ∑ e ∈ G.outArrows x, (w x - w (G.head e)) = 0 := by
  classical
  intro x
  have H : Tendsto (fun n => ∑ e ∈ G.outArrows x, (u n x - u n (G.head e)))
      atTop (𝓝 (∑ e ∈ G.outArrows x, (w x - w (G.head e)))) :=
    tendsto_finsetSum _ fun e _ => (hu x).sub (hu (G.head e))
  have ha : (fun n => ∑ e ∈ G.outArrows x, (u n x - u n (G.head e))) =ᶠ[atTop]
      (fun n => error n x) := by
    have hheads : ∀ᶠ n in atTop, ∀ e ∈ G.outArrows x, (Gₙ n).head e = G.head e :=
      (eventually_all_finite (G.outArrows x).finite_toSet).mpr fun e _ => hhead e
    filter_upwards [hstar x, hheads] with n hs ht
    rw [← hh n x, hs]
    exact Finset.sum_congr rfl fun e he => by rw [ht e he]
  exact tendsto_nhds_unique H (he x |>.congr' ha.symm)

/-- Finite total energy passes to the rooted local limit when all finite
sets of labelled edges have the same bound. The edge sets themselves can
change, provided the endpoints of each tested edge stabilize locally. -/
theorem finiteEnergy_of_local_arrows_tendsto (G : LocallyFiniteArrows V E)
    (Gₙ : ℕ → LocallyFiniteArrows V E) (u : ℕ → V → ℝ) (w : V → ℝ) (C : ℝ)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (w x)))
    (ht : ∀ e, ∀ᶠ n in atTop, (Gₙ n).tail e = G.tail e)
    (hh : ∀ e, ∀ᶠ n in atTop, (Gₙ n).head e = G.head e)
    (hb : ∀ S : Finset E, ∀ᶠ n in atTop,
      ∑ e ∈ S, (u n ((Gₙ n).tail e) - u n ((Gₙ n).head e)) ^ 2 ≤ C) :
    Summable (fun e => (w (G.tail e) - w (G.head e)) ^ 2) ∧
      ∑' e, (w (G.tail e) - w (G.head e)) ^ 2 ≤ C := by
  have hbound (S : Finset E) : ∑ e ∈ S, (w (G.tail e) - w (G.head e)) ^ 2 ≤ C := by
    have hT : Tendsto (fun n => ∑ e ∈ S, (u n (G.tail e) - u n (G.head e)) ^ 2)
        atTop (𝓝 (∑ e ∈ S, (w (G.tail e) - w (G.head e)) ^ 2)) :=
      tendsto_finsetSum _ fun e _ => ((hu (G.tail e)).sub (hu (G.head e))).pow 2
    apply le_of_tendsto hT
    have hends : ∀ᶠ n in atTop, ∀ e ∈ S,
        (Gₙ n).tail e = G.tail e ∧ (Gₙ n).head e = G.head e :=
      (eventually_all_finite S.finite_toSet).mpr fun e _ => (ht e).and (hh e)
    filter_upwards [hb S, hends] with n hE hloc
    refine le_trans (le_of_eq ?_) hE
    exact Finset.sum_congr rfl fun e he => by rw [(hloc e he).1, (hloc e he).2]
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hbound⟩

/-- The split-root maximum principle excludes a real harmonic limit once
the strict positive and negative superlevel components are finite. -/
theorem harmonic_eq_zero_of_finite_signed_components (G : LocallyFiniteArrows V E)
    (u : V → ℝ) (hb : ∀ x, (G.inArrows x).card ≤ (G.outArrows x).card)
    (hreach : ∀ x, ∃ s, G.source s ∧ Relation.ReflTransGen G.Undirected x s)
    (hh : ∀ x, ∑ e ∈ G.outArrows x, (u x - u (G.head e)) = 0)
    (h₁ : ∀ r > 0, ∀ x, (G.highComponent u r x).Finite)
    (h₂ : ∀ r > 0, ∀ x, (G.highComponent (fun y => -u y) r x).Finite) :
    u = 0 := by
  have hneg (x : V) :
      ∑ e ∈ G.outArrows x, (-u x - -u (G.head e)) = 0 := by
    simp_rw [neg_sub_neg, ← neg_sub (u x), Finset.sum_neg_distrib, hh x, neg_zero]
  funext x
  have hPositive := G.nonpos_of_finite_high_components u hb hreach hh h₁ x
  have hNegative := G.nonpos_of_finite_high_components (fun y => -u y) hb hreach hneg h₂ x
  exact le_antisymm hPositive (neg_nonpos.mp hNegative)

end LocallyFiniteArrows
end LorentzMirror.Homogenization

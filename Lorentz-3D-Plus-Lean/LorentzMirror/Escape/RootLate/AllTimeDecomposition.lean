import LorentzMirror.Escape.Coefficient.RegularClassLimit
import LorentzMirror.Escape.Retention.LateReduction
import LorentzMirror.Escape.RootLate.RetainedExteriorLateRoot

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LorentzMirror.Escape.RootLate

open Coefficient

theorem shortRootReturn_eq_shortReturnEvent (hd : 0 < d) (N : ℕ) :
    Retention.shortRootReturn hd N = shortReturnEvent hd N := by
  ext ω
  exact ⟨fun ⟨n,hn,hnN,hr⟩ => ⟨n,hnN,hn,hr⟩,
    fun ⟨n,hnN,hn,hr⟩ => ⟨n,hn,hnN,hr⟩⟩

theorem mem_lateReturnEvent_iff (hd : 0 < d) (p : ℝ) (ω : Environment d) :
    ω ∈ Retention.lateRootReturn hd (cutoff p) ↔ ∃ N > cutoff p, ω ∈ ExactReturnEvent hd N := by
  constructor
  · intro h
    have he : ∃ n, 0 < n ∧ stateAt ω (root hd) n = root hd := by
      have hn : ¬∀ n, 0 < n → stateAt ω (root hd) n ≠ root hd := h.1
      push Not at hn
      exact hn
    let N := Nat.find he
    have hspec : 0 < N ∧ stateAt ω (root hd) N = root hd := Nat.find_spec he
    have hlate : cutoff p < N := by
      by_contra! hN
      exact h.2 ⟨N,hspec.1,hN,hspec.2⟩
    exact ⟨N,hlate,hspec.2,fun j hj hjN hr => Nat.find_min he hjN ⟨hj,hr⟩⟩
  · rintro ⟨N,hN,hclose,hfirst⟩
    refine ⟨fun h => h N (by omega) hclose,?_⟩
    rintro ⟨j,hpos,hj,hret⟩
    exact hfirst j hpos (hj.trans_lt hN) hret

theorem closureProbability_short_add_late (hd : 0 < d) (p : ℝ) :
    closureProbability hd p = shortReturnProbability hd p +
      (environmentLaw d p (Retention.lateRootReturn hd (cutoff p))).toReal := by
  simpa only [closureProbability,shortReturnProbability,shortRootReturn_eq_shortReturnEvent]
    using Retention.rootReturn_split hd (cutoff p) p

/-- The all-time coefficient follows once the actual late-return
mass is little-o of the density. -/
theorem closureProbability_limit_of_late {d : ℕ} (hd : 3 ≤ d) (h₀ : 0 < d)
    (hlate : Tendsto (fun p : ℝ => (environmentLaw d p (Retention.lateRootReturn h₀ (cutoff p))).toReal/p)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun p : ℝ => closureProbability h₀ p / p) (𝓝[>] 0)
      (𝓝 (closureConstant d)) := by
  have h := (shortReturn_limit hd h₀).add hlate
  simp only [add_zero] at h
  exact h.congr (fun p => (by rw [closureProbability_short_add_late,add_div]))

/-- A growing exhaustion by kept sets recovers every finite physical
late circuit, with no bounded-return substitution. -/
theorem lateReturnEvent_exhaustion (hd : 0 < d) (p : ℝ)
    (keep : ℕ → Set (Site d)) (hmono : Monotone keep)
    (hcover : ∀ z : Site d, ∃ n, z ∈ keep n) :
    Retention.lateRootReturn hd (cutoff p) =
      ⋃ n, {ω | ∃ N > cutoff p, ω ∈ ExactReturnEvent hd N ∧
        ∀ t ≤ N, (stateAt ω (root hd) t).1 ∈ keep n} := by
  ext ω
  rw [mem_lateReturnEvent_iff]
  constructor
  · rintro ⟨N,hN,hret⟩
    have ht : ∀ t, ∃ n, (stateAt ω (root hd) t).1 ∈ keep n := fun t => hcover _
    choose n hn using ht
    let m := (Finset.range (N+1)).sup n
    refine Set.mem_iUnion.mpr ⟨m,N,hN,hret,?_⟩
    intro t ht'
    exact hmono (Finset.le_sup (f := n) (Finset.mem_range.mpr (by omega))) (hn t)
  · intro h
    obtain ⟨_,N,hN,hret,_⟩ := Set.mem_iUnion.mp h
    exact ⟨N,hN,hret⟩

theorem escape_positive_eventually_of_closure_limit {d : ℕ} (h₀ : 0 < d)
    (h : Tendsto (fun p : ℝ => closureProbability h₀ p/p) (𝓝[>] 0) (𝓝 (closureConstant d))) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧ ∀ p ∈ Ioo 0 p₀, 0 < environmentLaw d p (escapeEvent h₀) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hcl : Tendsto (closureProbability h₀) (𝓝[>] 0) (𝓝 0) := by
    have hm := h.mul hp
    simp only [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact div_mul_cancel₀ _ (show 0 < p from hp).ne'
  obtain ⟨ε,hε,hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hcl.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨min ε 1,lt_min hε zero_lt_one,min_le_right _ _,?_⟩
  intro p hp
  have hlt : closureProbability h₀ p < 1 := hall ⟨hp.1,hp.2.trans_le (min_le_left _ _)⟩
  by_contra! hzero
  have hz : environmentLaw d p (escapeEvent h₀) = 0 := le_antisymm hzero zero_le
  have hmeas : MeasurableSet (escapeEvent h₀) := measurableSet_nonreturning _
  have hcomp := measure_compl (μ := environmentLaw d p) hmeas (measure_ne_top _ _)
  rw [measure_univ,hz,tsub_zero] at hcomp
  exact hlt.ne (by simp [closureProbability,hcomp])

end LorentzMirror.Escape.RootLate

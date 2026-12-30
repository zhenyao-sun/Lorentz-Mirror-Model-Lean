import LorentzMirror.Moments.WalkDuration

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

noncomputable section

/-- Payoff on absorption within at most `n` interior steps. The recursion
is the uniform outgoing walk, with zero payoff for a surviving prefix. -/
def exitPrefix (g : T → ℝ) : ℕ → I → ℝ
  | 0 => 0
  | n + 1 => G.outAverage (potential (exitPrefix g n) g)

omit [Fintype I] in
private theorem outAverage_mono (hs : G.ReachesSink) : Monotone G.outAverage := by
  classical
  intro u v huv x
  apply div_le_div_of_nonneg_right _ (G.positive_outDegree hs x).le
  unfold outFlux
  apply Finset.sum_le_sum
  intro e _
  by_cases he : G.tail e = .inl x
  · simpa only [he, ite_true] using huv (G.head e)
  · simp [he]

omit [Fintype I] in
private theorem outAverage_const (hs : G.ReachesSink) (C : ℝ) (x : I) :
    G.outAverage (fun _ => C) x = C := by
  classical
  unfold outAverage outDegree outFlux
  have he : (∑ e, if G.tail e = .inl x then C else 0) =
      C * ∑ e, if G.tail e = .inl x then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp_all
  rw [he]
  apply mul_div_cancel_right₀
  exact (G.positive_outDegree hs x).ne'

omit [Fintype I] in
private theorem exitPrefix_monotone (hs : G.ReachesSink) {g : T → ℝ} (hg : ∀ t, 0 ≤ g t) :
    Monotone (G.exitPrefix g) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    have hm : (fun _ : I ⊕ T => (0 : ℝ)) ≤ potential 0 g := by
      intro z
      cases z with
      | inl x => rfl
      | inr t => exact hg t
    intro x
    have h := G.outAverage_mono hs hm x
    rw [G.outAverage_const hs] at h
    exact h
  | succ n ih =>
    have hm : potential (G.exitPrefix g n) g ≤ potential (G.exitPrefix g (n + 1)) g := by
      intro z
      cases z with
      | inl x => exact ih x
      | inr t => rfl
    exact G.outAverage_mono hs hm

omit [Fintype I] in
private theorem exitPrefix_le (hs : G.ReachesSink) {g : T → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ t, g t ≤ C) (n : ℕ) (x : I) : G.exitPrefix g n x ≤ C := by
  induction n generalizing x with
  | zero => exact hC
  | succ n ih =>
    have hm : potential (G.exitPrefix g n) g ≤ (fun _ : I ⊕ T => C) := by
      intro z
      cases z with
      | inl y => exact ih y
      | inr t => exact hg t
    have h := G.outAverage_mono hs hm x
    rwa [G.outAverage_const hs] at h

omit [Fintype I] in
/-- The exit prefix limits exist for bounded nonnegative payoffs and solve
the outgoing harmonic equation. With payoff one this shows absorption of
the uniform outgoing walk, including from any actual core vertex. -/
theorem exitPrefix_tendsto_harmonic (hs : G.ReachesSink) {g : T → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ C) :
    ∃ u : I → ℝ, G.Harmonic (potential u g) ∧
      ∀ x, Tendsto (fun n => G.exitPrefix g n x) atTop (𝓝 (u x)) := by
  let u (x : I) := ⨆ n : ℕ, G.exitPrefix g n x
  have ht (x : I) : Tendsto (fun n => G.exitPrefix g n x) atTop (𝓝 (u x)) :=
    tendsto_atTop_ciSup (fun n m h => G.exitPrefix_monotone hs (fun t => (hg t).1) h x)
      ⟨C, fun _ ⟨n, hn⟩ => hn ▸ G.exitPrefix_le hs hC (fun t => (hg t).2) n x⟩
  refine ⟨u, fun x => ?_, ht⟩
  have he (e : E) : Tendsto (fun n => potential (G.exitPrefix g n) g (G.head e))
      atTop (𝓝 (potential u g (G.head e))) := by
    cases G.head e with
    | inl z => exact ht z
    | inr t => exact tendsto_const_nhds
  have hleft : Tendsto (fun n => G.exitPrefix g (n + 1) x) atTop
      (𝓝 (G.outAverage (potential u g) x)) := by
    classical
    simp only [exitPrefix, outAverage, outFlux]
    refine (tendsto_finsetSum _ (fun e _ => ?_)).div_const _
    by_cases hd : G.tail e = .inl x <;> simp only [hd, ite_true, ite_false]
    · exact he e
    · exact tendsto_const_nhds
  have hright : Tendsto (fun n => G.exitPrefix g (n + 1) x) atTop (𝓝 (u x)) :=
    (ht x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hleft hright

theorem exitPrefix_one_tendsto_one (hg : G.ReachesGround) (hb : G.Balanced) (x : I) :
    Tendsto (fun n => G.exitPrefix (fun _ => 1) n x) atTop (𝓝 1) := by
  have hs := G.reachesSink_of_balanced hb hg
  obtain ⟨u, h, hu⟩ := G.exitPrefix_tendsto_harmonic hs zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hone : G.Harmonic (potential (fun _ => 1) (fun _ => 1)) := by
    have hconst : (potential (fun _ => 1) (fun _ => 1) : I ⊕ T → ℝ) = fun _ => 1 := by
      ext z
      cases z <;> rfl
    rw [hconst]
    exact G.outAverage_const hs 1
  obtain ⟨v, _, hv⟩ := G.harmonic_existsUnique hb hg (fun _ => 1)
  have he : u = (fun _ => 1) := (hv u h).trans (hv _ hone).symm
  simpa only [he] using hu x

end
end LorentzMirror.Moments.DirectedNetwork

import LorentzMirror.Moments.SampledDuration
import LorentzMirror.Moments.Balance
import LorentzMirror.Moments.JumpFootprint

open Filter
open scoped BigOperators Topology

namespace LorentzMirror.Moments.DirectedNetwork

variable {I T E : Type*} [Fintype I] [Fintype E] (G : DirectedNetwork I T E)

private theorem walkPayoff_mono : Monotone G.walkPayoff := by
  intro u v h x
  exact Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (G.killedTransition_nonneg x y))

private theorem walkPayoff_nonneg (u : I → ℝ) (hu : ∀ x, 0 ≤ u x) (x : I) :
    0 ≤ G.walkPayoff u x :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (G.killedTransition_nonneg x y) (hu y))

private theorem walkPayoff_tendsto {u : ℕ → I → ℝ} {v : I → ℝ}
    (h : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) (x : I) :
    Tendsto (fun n => G.walkPayoff (u n) x) atTop (𝓝 (G.walkPayoff v x)) := by
  simpa only [walkPayoff] using
    tendsto_finsetSum Finset.univ (fun y _ => (h y).const_mul (G.killedTransition x y))

/-- A strictly positive duration deficit prevents a negative minimum.
Terminal values are zero, so this is directly the finite maximum
principle on the same substochastic transition as the sampled tape. -/
private theorem nonnegative_of_positive_deficit (hs : G.ReachesSink)
    (u : I → ℝ) (h : ∀ x, 0 < u x - G.walkPayoff u x) : ∀ x, 0 ≤ u x := by
  classical
  intro x
  by_contra! hx
  have hnon : (Finset.univ : Finset I).Nonempty := ⟨x, Finset.mem_univ x⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_min_image Finset.univ u hnon
  have hz' : u z < 0 := (hz x (Finset.mem_univ x)).trans_lt hx
  have hval (v : Option I) : u z ≤ v.elim 0 u := by
    cases v with
    | none => exact hz'.le
    | some v => exact hz v (Finset.mem_univ v)
  have hp := Finset.sum_le_sum (s := (Finset.univ : Finset (Option E)))
    (fun c _ => mul_le_mul_of_nonneg_left (hval (G.outgoingStep (.some z) c))
      (G.outgoingChoiceWeight_nonneg hs (.some z) c))
  rw [← Finset.sum_mul, G.sum_outgoingChoiceWeight hs z, one_mul,
    G.sum_outgoingStep_payoff] at hp
  linarith [h z]

private theorem exists_deficit_solution (hg : G.ReachesGround) (hb : G.Balanced)
    (f : I → ℝ) : ∃ u : I → ℝ, ∀ x, u x - G.walkPayoff u x = f x := by
  have hs := G.reachesSink_of_balanced hb hg
  obtain ⟨u, hu, _⟩ := G.dirichlet_existsUnique hg hb (fun x => G.outDegree x * f x)
  refine ⟨u, fun x => ?_⟩
  have h := congrFun hu x
  rw [G.dirichlet_eq_outDegree_mul_deficit hs] at h
  exact mul_left_cancel₀ (G.positive_outDegree hs x).ne' h

/-- The first two actual sampled duration moments have finite limits,
satisfying the exact deficit equations of the summed-source argument. -/
theorem sampledDuration_limits (hg : G.ReachesGround) (hb : G.Balanced) :
    ∃ D S : I → ℝ,
      (∀ x, D x - G.walkPayoff D x = 1) ∧
      (∀ x, S x - G.walkPayoff S x = 1 + 2 * G.walkPayoff D x) ∧
      (∀ x, Tendsto (fun n => G.sampledDuration (fun k => (k : ℝ)) n (.some x)) atTop (𝓝 (D x))) ∧
      (∀ x, Tendsto (fun n => G.sampledDuration (fun k => (k : ℝ) ^ 2) n (.some x)) atTop (𝓝 (S x))) := by
  have hs := G.reachesSink_of_balanced hb hg
  let d (n : ℕ) (x : I) := G.sampledDuration (fun k => (k : ℝ)) n (.some x)
  let s (n : ℕ) (x : I) := G.sampledDuration (fun k => (k : ℝ) ^ 2) n (.some x)
  have hd (n : ℕ) (x : I) : d (n + 1) x = 1 + G.walkPayoff (d n) x := G.sampledDuration_one_succ hs n x
  have hS (n : ℕ) (x : I) : s (n + 1) x = 1 + 2 * G.walkPayoff (d n) x + G.walkPayoff (s n) x :=
    G.sampledDuration_two_succ hs n x
  have d0 (x : I) : d 0 x = 0 := by simp [d, G.sampledDuration_zero]
  have s0 (x : I) : s 0 x = 0 := by dsimp [s]; rw [G.sampledDuration_zero]; norm_num
  have hdm : Monotone d := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero =>
      intro x
      rw [d0, hd]
      linarith [G.walkPayoff_nonneg (d 0) (fun y => (d0 y).ge) x]
    | succ n ih =>
      intro x
      rw [hd (n + 1), hd n]
      exact add_le_add_right (G.walkPayoff_mono ih x) 1
  have hsm : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero =>
      intro x
      rw [s0, hS]
      linarith [G.walkPayoff_nonneg (d 0) (fun y => (d0 y).ge) x,
        G.walkPayoff_nonneg (s 0) (fun y => (s0 y).ge) x]
    | succ n ih =>
      intro x
      rw [hS (n + 1), hS n]
      linarith [G.walkPayoff_mono (hdm (Nat.le_succ n)) x, G.walkPayoff_mono ih x]
  obtain ⟨Db, hDb⟩ := G.exists_deficit_solution hg hb (fun _ => 1)
  have hDb₀ := G.nonnegative_of_positive_deficit hs Db (fun x => by rw [hDb]; norm_num)
  obtain ⟨Sb, hSb⟩ := G.exists_deficit_solution hg hb (fun x => 1 + 2 * G.walkPayoff Db x)
  have hSb₀ := G.nonnegative_of_positive_deficit hs Sb (fun x => by
    rw [hSb]; linarith [G.walkPayoff_nonneg Db hDb₀ x])
  have hdb : ∀ n, d n ≤ Db := by
    intro n
    induction n with
    | zero => intro x; rw [d0]; exact hDb₀ x
    | succ n ih =>
      intro x
      rw [hd]
      linarith [G.walkPayoff_mono ih x, hDb x]
  have hsb : ∀ n, s n ≤ Sb := by
    intro n
    induction n with
    | zero => intro x; rw [s0]; exact hSb₀ x
    | succ n ih =>
      intro x
      rw [hS]
      linarith [G.walkPayoff_mono (hdb n) x, G.walkPayoff_mono ih x, hSb x]
  let D (x : I) := ⨆ n, d n x
  let S (x : I) := ⨆ n, s n x
  have hD (x : I) : Tendsto (fun n => d n x) atTop (𝓝 (D x)) :=
    tendsto_atTop_ciSup (fun n m h => hdm h x) ⟨Db x, fun _ ⟨n, hn⟩ => hn ▸ hdb n x⟩
  have hS' (x : I) : Tendsto (fun n => s n x) atTop (𝓝 (S x)) :=
    tendsto_atTop_ciSup (fun n m h => hsm h x) ⟨Sb x, fun _ ⟨n, hn⟩ => hn ▸ hsb n x⟩
  refine ⟨D, S, ?_, ?_, hD, hS'⟩
  · intro x
    have hshift : Tendsto (fun n => d (n + 1) x) atTop (𝓝 (D x)) :=
      (hD x).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n => 1 + G.walkPayoff (d n) x) atTop
        (𝓝 (1 + G.walkPayoff D x)) := tendsto_const_nhds.add (G.walkPayoff_tendsto hD x)
    have he := tendsto_nhds_unique (by simpa only [hd] using hshift) hlim
    linarith
  · intro x
    have hshift : Tendsto (fun n => s (n + 1) x) atTop (𝓝 (S x)) :=
      (hS' x).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n => 1 + 2 * G.walkPayoff (d n) x + G.walkPayoff (s n) x)
        atTop (𝓝 (1 + 2 * G.walkPayoff D x + G.walkPayoff S x)) :=
      (tendsto_const_nhds.add ((G.walkPayoff_tendsto hD x).const_mul 2)).add
        (G.walkPayoff_tendsto hS' x)
    have he := tendsto_nhds_unique (by simpa only [hS] using hshift) hlim
    linarith

/-- The labelled arrows departing from physical source terminals. -/
noncomputable def sourceArrows : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ∃ t, G.tail e = .inr t)

/-- Count the forced first arrow and then sample at most `n` further
arrows. Each terminal departure is counted once, including direct
terminal-to-terminal arrows. -/
noncomputable def sourceDuration (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ e ∈ G.sourceArrows,
    G.sampledDuration (fun k => φ (1 + k)) n (interiorOption (G.head e))

theorem sum_terminal_departures (u : I → ℝ) :
    (∑ e ∈ G.sourceArrows,
      (interiorOption (G.head e)).elim 0 u) = ∑ y, G.sourceInflow y * u y := by
  classical
  unfold sourceArrows sourceInflow inFlux
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  cases ht : G.tail e <;> cases hh : G.head e <;> simp [ht, hh, interiorOption, ite_mul]

/-- A nondecreasing cost of the capped source length is monotone in the
cap. This permits using the stopped duration limit at every finite cap. -/
theorem sourceDuration_monotone (hs : G.ReachesSink) (φ : ℕ → ℝ) (hφ : Monotone φ) :
    Monotone (G.sourceDuration φ) := by
  have hm : ∀ n (x : Option I) (ψ : ℕ → ℝ), Monotone ψ →
      G.sampledDuration ψ n x ≤ G.sampledDuration ψ (n+1) x := by
    intro n
    induction n with
    | zero =>
      intro x ψ hψ
      rw [G.sampledDuration_zero]
      change ψ 0 ≤ _
      calc
        _ = ∑ z, ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight 1 x z * ψ 0 := by
          rw [← Finset.sum_mul, ChoiceTape.sum_weight _ _ (G.sum_outgoingChoiceWeight hs), one_mul]
        _ ≤ _ := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (hψ (Nat.zero_le _)) (ChoiceTape.weight_nonneg _ _ (G.outgoingChoiceWeight_nonneg hs) _ _ _)
    | succ n ih =>
      intro x ψ hψ
      cases x with
      | none => rw [G.sampledDuration_cemetery hs, G.sampledDuration_cemetery hs]
      | some x =>
        rw [G.sampledDuration_succ, G.sampledDuration_succ]
        exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (ih _ _ (fun j k hjk => hψ (Nat.add_le_add_left hjk 1)))
          (G.outgoingChoiceWeight_nonneg hs _ _)
  apply monotone_nat_of_le_succ
  intro n
  exact Finset.sum_le_sum fun e _ =>
    hm n _ _ (fun j k hjk => hφ (Nat.add_le_add_left hjk 1))

/-- The two aggregate moments of the actual source tapes converge to the
summed-source expressions. The degree-weighted solution gives the exact
second-moment cost. -/
theorem sourceDuration_limits (hg : G.ReachesGround) (hb : G.Balanced) :
    ∃ D : I → ℝ,
      (∀ x, D x - G.walkPayoff D x = 1) ∧
      Tendsto (G.sourceDuration (fun k => (k : ℝ))) atTop
        (𝓝 ((G.sourceArrows.card : ℝ) + ∑ x, G.outDegree x)) ∧
      Tendsto (G.sourceDuration (fun k => (k : ℝ) ^ 2)) atTop
        (𝓝 ((G.sourceArrows.card : ℝ) +
          (∑ x, G.outDegree x) + 2 * ∑ x, G.outDegree x * D x)) := by
  classical
  have hs := G.reachesSink_of_balanced hb hg
  obtain ⟨D, S, hD, hS, hd, hs'⟩ := G.sampledDuration_limits hg hb
  let src := G.sourceArrows
  have h1 (v : Option I) : Tendsto (fun n => G.sampledDuration (fun k => (k : ℝ)) n v)
      atTop (𝓝 (v.elim 0 D)) := by
    cases v with
    | none => simp [G.sampledDuration_cemetery hs]
    | some x => exact hd x
  have h2 (v : Option I) : Tendsto (fun n => G.sampledDuration (fun k => (k : ℝ) ^ 2) n v)
      atTop (𝓝 (v.elim 0 S)) := by
    cases v with
    | none => simp [G.sampledDuration_cemetery hs]
    | some x => exact hs' x
  obtain ⟨he1, he2⟩ := G.duration_moment_identities hs hb (src.card : ℝ) D S hD hS
  refine ⟨D, hD, ?_, ?_⟩
  · have he (v : Option I) (n : ℕ) :
        G.sampledDuration (fun k => ((1 + k : ℕ) : ℝ)) n v =
          1 + G.sampledDuration (fun k => (k : ℝ)) n v := by
      simp only [Nat.cast_add, Nat.cast_one, G.sampledDuration_add, G.sampledDuration_const hs]
    have hlim := tendsto_finsetSum src (fun e _ =>
      (tendsto_const_nhds (x := (1 : ℝ))).add (h1 (interiorOption (G.head e))))
    change Tendsto (fun n => ∑ e ∈ G.sourceArrows,
      G.sampledDuration (fun k => ((1 + k : ℕ) : ℝ)) n
        (interiorOption (G.head e))) atTop _
    simp_rw [he]
    simpa [Finset.sum_add_distrib, G.sum_terminal_departures, he1, src] using hlim
  · have he (v : Option I) (n : ℕ) :
        G.sampledDuration (fun k => ((1 + k : ℕ) : ℝ) ^ 2) n v =
          1 + 2 * G.sampledDuration (fun k => (k : ℝ)) n v +
            G.sampledDuration (fun k => (k : ℝ) ^ 2) n v := by
      have hφ : (fun k : ℕ => ((1 + k : ℕ) : ℝ) ^ 2) =
          fun k : ℕ => 1 + 2 * (k : ℝ) + (k : ℝ) ^ 2 := by
        funext k
        push_cast
        ring
      simp only [hφ, G.sampledDuration_add, G.sampledDuration_smul,
        G.sampledDuration_const hs]
    have hlim := tendsto_finsetSum src (fun e _ =>
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((h1 (interiorOption (G.head e))).const_mul 2)).add
        (h2 (interiorOption (G.head e))))
    change Tendsto (fun n => ∑ e ∈ G.sourceArrows,
      G.sampledDuration (fun k => ((1 + k : ℕ) : ℝ) ^ 2) n
        (interiorOption (G.head e))) atTop _
    simp_rw [he]
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum,
      G.sum_terminal_departures, he2, src] using hlim

theorem sourceCount_add_sum_outDegree :
    (G.sourceArrows.card : ℝ) + (∑ x, G.outDegree x) = Fintype.card E := by
  classical
  have hsrc : (G.sourceArrows.card : ℝ) =
      ∑ e : E, if ∃ t, G.tail e = .inr t then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [sourceArrows]
  rw [hsrc]
  unfold outDegree outFlux
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  trans ∑ _ : E, (1 : ℝ)
  · apply Finset.sum_congr rfl
    intro e _
    cases G.tail e <;> simp [Finset.sum_ite_eq']
  · simp

end LorentzMirror.Moments.DirectedNetwork

namespace LorentzMirror.Moments.CutVolume

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

/-- The duration identities on the actual cut graph and physical path signs.
The aggregate first moment is the number of oriented jumps. The aggregate
second moment is bounded by this count and four times the symmetric
grounded resolvent applied to the degree vector. -/
theorem cutSourceDuration_limits (s : V.PathSigns ω) :
    let O := V.orientationFromSigns ω core s
    let G := V.directed ω core O
    let N : ℝ := Fintype.card (V.Arrow ω core O)
    ∃ (second : ℝ) (z : V.Interior ω core → ℝ), G.grounded z = G.outDegree ∧
      Tendsto (G.sourceDuration (fun k => (k : ℝ))) atTop (𝓝 N) ∧
      Tendsto (G.sourceDuration (fun k => (k : ℝ) ^ 2)) atTop (𝓝 second) ∧
      second ≤ N + 4 * ∑ x, z x * G.outDegree x := by
  dsimp only
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  let N : ℝ := Fintype.card (V.Arrow ω core O)
  have hg : G.ReachesGround := V.reachesGround ω core O
  have hb : G.Balanced := V.orientationFromSigns_balanced ω core s
  have hs := G.reachesSink_of_balanced hb hg
  obtain ⟨D, hD, h1, h2⟩ := G.sourceDuration_limits hg hb
  obtain ⟨z, hz, _⟩ := G.grounded_existsUnique hg G.outDegree
  have hcount : (G.sourceArrows.card : ℝ) + (∑ x, G.outDegree x) = N :=
    G.sourceCount_add_sum_outDegree
  have hsol : G.dirichlet D = G.outDegree := by
    funext x
    rw [G.dirichlet_eq_outDegree_mul_deficit hs, hD, mul_one]
  have hc := G.dirichlet_self_comparison hb hsol hz
  refine ⟨N + 2 * ∑ x, G.outDegree x * D x, z, hz, ?_, ?_, ?_⟩
  · simpa only [hcount] using h1
  · simpa only [hcount] using h2
  · simp_rw [mul_comm (G.outDegree _) (D _)]
    linarith

/-- The two deterministic source-duration estimates, using volume
and the all-ones grounded resolvent on the actual finite cut graph. -/
theorem cutSourceDuration_le_allOnes (s : V.PathSigns ω) :
    let O := V.orientationFromSigns ω core s
    let G := V.directed ω core O
    let N : ℝ := 4 * d * V.sites.card
    ∃ (first second : ℝ) (w : V.Interior ω core → ℝ),
      G.grounded w = (fun _ => 1) ∧
      Tendsto (G.sourceDuration (fun k => (k : ℝ))) atTop (𝓝 first) ∧
      Tendsto (G.sourceDuration (fun k => (k : ℝ) ^ 2)) atTop (𝓝 second) ∧
      first ≤ N ∧ second ≤ N + 4 * (d : ℝ) ^ 2 * ∑ x, w x := by
  dsimp only
  let O := V.orientationFromSigns ω core s
  let G := V.directed ω core O
  have hg : G.ReachesGround := V.reachesGround ω core O
  obtain ⟨second, z, hz, hfirst, hsecond, hbound⟩ := V.cutSourceDuration_limits ω core s
  obtain ⟨w, hw, _⟩ := G.grounded_existsUnique hg (fun _ => 1)
  have hcount : (Fintype.card (V.Arrow ω core O) : ℝ) ≤ 4 * d * V.sites.card := by
    exact_mod_cast V.arrow_count_le ω core O
  have hdegree (x : V.Interior ω core) : 0 ≤ G.outDegree x ∧ G.outDegree x ≤ d := by
    exact ⟨(G.positive_outDegree (G.reachesSink_of_balanced
      (V.orientationFromSigns_balanced ω core s) hg) x).le,
      V.orientationFromSigns_outDegree_le ω core s x⟩
  have hcompare := G.grounded_quadratic_le_constant hg (Nat.cast_nonneg d) hdegree hz hw
  refine ⟨_, second, w, hw, hfirst, hsecond, hcount, ?_⟩
  linarith only [hbound, hcount, hcompare]

end LorentzMirror.Moments.CutVolume

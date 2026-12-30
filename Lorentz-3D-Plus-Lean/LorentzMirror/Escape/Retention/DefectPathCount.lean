import LorentzMirror.Escape.Retention.CompressedPathBound

namespace LorentzMirror.Retention

open scoped Classical BigOperators ENNReal

/-- The squared total probe mass is bounded by the number of occupied
paths times the sum of squared path masses. -/
theorem totalMass_sq_le_pathCount {Z : Type*} [Fintype Z] (mass : Z → ℝ) :
    (∑ z, mass z)^2 ≤ ((Finset.univ.filter (fun z => mass z ≠ 0)).card : ℝ) *
      ∑ z, (mass z)^2 := by
  let S := Finset.univ.filter (fun z => mass z ≠ 0)
  have hsum : (∑ z ∈ S, mass z) = ∑ z, mass z := by
    simp only [S,Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : mass z = 0 <;> simp [h]
  have hsq : (∑ z ∈ S, (mass z)^2) ≤ ∑ z, (mass z)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) mass
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hsum] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

/-- A second-moment bound gives probability at least one half of
meeting at least the displayed number of distinct terminal paths.
The distribution here is written using its finite real atom masses. -/
theorem half_mass_many_terminal_paths {Ω Z : Type*} [Fintype Ω] [Fintype Z]
    (prob : Ω → ℝ) (mass : Ω → Z → ℝ) (W K : ℝ)
    (hprob : ∀ x, 0 ≤ prob x) (hnorm : ∑ x, prob x = 1)
    (htotal : ∀ x, ∑ z, mass x z = W)
    (hK : 0 < K) (hsecond : (∑ x, prob x * (∑ z, (mass x z)^2)) ≤ 4*K) :
    (1/2 : ℝ) ≤
      ∑ x, if W^2 ≤ 8*K*((Finset.univ.filter (fun z => mass x z ≠ 0)).card : ℝ)
        then prob x else 0 := by
  let good (x : Ω) := W^2 ≤ 8*K*((Finset.univ.filter (fun z => mass x z ≠ 0)).card : ℝ)
  let badMass := ∑ x, if good x then 0 else prob x
  let goodMass := ∑ x, if good x then prob x else 0
  have hsplit : goodMass + badMass = 1 := by
    change (∑ x, if good x then prob x else 0) + (∑ x, if good x then 0 else prob x) = _
    rw [← Finset.sum_add_distrib,← hnorm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp_all
  have hbad : 8*K*badMass ≤ 4*K := by
    refine le_trans ?_ hsecond
    change 8*K*(∑ x, if good x then 0 else prob x) ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hg : good x
    · simp only [hg,ite_true,mul_zero]
      exact mul_nonneg (hprob x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · simp only [hg,ite_false,mul_comm (8*K) (prob x)]
      apply mul_le_mul_of_nonneg_left _ (hprob x)
      have hc := totalMass_sq_le_pathCount (mass x)
      rw [htotal x] at hc
      let c : ℝ := (Finset.univ.filter (fun z => mass x z ≠ 0)).card
      change ¬ W^2 ≤ 8*K*c at hg
      have hlt : 8*K*c < W^2 := lt_of_not_ge hg
      have hcpos : 0 < c := by
        have hc0 : 0 ≤ c := Nat.cast_nonneg _
        by_contra! hh
        have he : c = 0 := le_antisymm hh hc0
        have hzero : 8*K*c = 0 := by rw [he,mul_zero]
        have hzero' : c * (∑ z, (mass x z)^2) = 0 := by rw [he,zero_mul]
        change W^2 ≤ c * (∑ z, (mass x z)^2) at hc
        linarith
      apply le_of_mul_le_mul_right _ hcpos
      change W^2 ≤ c * (∑ z, (mass x z)^2) at hc
      nlinarith only [hlt, hc]
  have hhalf : badMass ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*K by positivity)
    calc
      8*K*badMass ≤ 4*K := hbad
      _ = 8*K*(1/2) := by ring
  change (1/2 : ℝ) ≤ goodMass
  linarith

namespace ArrowGraph

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype I]
  (G : ArrowGraph V E) (P : G.DirectedAssignment) (hP : P.Acyclic G)
  (depart : I → E) (w : I → ℝ)

/-- The mass of each probe incidence is assigned to exactly one terminal
label in each actual assignment. -/
theorem sum_terminalPathMass_eq :
    (∑ z, G.terminalPathMass P hP depart w z) = ∑ i, w i := by
  unfold terminalPathMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end ArrowGraph

namespace BoxOrientation

open MeasureTheory ProbabilityTheory

variable {d : ℕ} {region : Finset (Site d)} {cuts : Set (PhysicalBond d)}
  (B : BoxOrientation region cuts) (flags : ↥region → Bool)
  (known : ↥region → Port d → Option (Port d))
  (hW : Nonempty (B.ActiveCompletions flags known))

set_option maxHeartbeats 1000000 in
/-- The actual fair compressed posterior assigns probability at least
one half to fields in which the probe reaches sufficiently many
distinct terminal paths. The count indexes these paths by sinks. -/
theorem fairPhysical_half_mass_many_terminal_paths (p : ℝ)
    (hpos : fairProfileLaw region cuts p
      (Finset.univ.map (B.compressedFairProfile flags known hW)) ≠ 0)
    {I : Type*} [Fintype I] (site : I ↪ (B.physicalCompression flags known hW).graph.OccupiedSite)
    (arrive depart : I → (B.physicalCompression flags known hW).Label) (w : I → ℝ) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.head (arrive i) = some (site i))
    (hd : ∀ i, (B.physicalCompression flags known hW).graph.supportGraph.tail (depart i) = some (site i))
    (hAu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.head e = some (site i) → e = arrive i)
    (hDu : ∀ i e, (B.physicalCompression flags known hW).graph.supportGraph.tail e = some (site i) → e = depart i)
    (hdg : ∀ i, Fintype.card ((B.physicalCompression flags known hW).graph.supportGraph.ExitArrow (site i)) = 1)
    (hdual : ∀ u, (∑ i, w i * u (site i))^2 ≤ K * (B.physicalCompression flags known hW).graph.supportGraph.edgeEnergy u)
    (hK : 0 < K) :
    (1/2 : ℝ) ≤ ∑ Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments,
      if (∑ i, w i)^2 ≤ 8*K *
        ((Finset.univ.filter (fun z => (B.physicalCompression flags known hW).graph.supportGraph.terminalPathMass Q.val Q.property depart w z ≠ 0)).card : ℝ)
      then (B.fairSupportAtom flags known hW p Q).toReal else 0 := by
  have hnonempty : Nonempty (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments := ⟨B.supportedCompletionsEquiv flags known hW
    (B.representativeAssignment flags known hW)⟩
  have hcard : (Fintype.card (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments)))
  refine half_mass_many_terminal_paths
    (fun Q : (B.physicalCompression flags known hW).graph.supportGraph.AcyclicAssignments => (B.fairSupportAtom flags known hW p Q).toReal)
    (fun Q z => (B.physicalCompression flags known hW).graph.supportGraph.terminalPathMass Q.val Q.property depart w z) (∑ i, w i) K
    (fun _ => ENNReal.toReal_nonneg) ?_ (fun Q => (B.physicalCompression flags known hW).graph.supportGraph.sum_terminalPathMass_eq Q.val Q.property depart w) hK ?_
  · simp_rw [B.fairSupportAtom_toReal flags known hW p hpos]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  · exact B.fairPhysical_pathMass_sq_le_four_dual flags known hW p hpos
      site arrive depart w K hw ha hd hAu hDu hdg hdual hK.le

end BoxOrientation

end LorentzMirror.Retention

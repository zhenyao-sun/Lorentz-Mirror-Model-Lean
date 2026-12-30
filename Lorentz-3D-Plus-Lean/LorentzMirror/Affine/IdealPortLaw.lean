import LorentzMirror.Affine.JointAffineLaw
import LorentzMirror.Affine.IdealKernel
import LorentzMirror.Escape.Coefficient.MatchingWeights

open MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

variable {d : ℕ}

private noncomputable def portRank : Port d ≃ Fin (Fintype.card (Port d)) := Fintype.equivFin _

/-- Choose a common index for the fair coin of each matched pair. -/
noncomputable def pairLeader (m : Matching d) (v : Port d) : Port d :=
  if portRank v < portRank (m v) then v else m v

theorem pairLeader_mate (m : Matching d) (v : Port d) :
    pairLeader m (m v) = pairLeader m v := by
  have hv : portRank v ≠ portRank (m v) :=
    fun he => (m.apply_ne v) ((portRank : Port d ≃ _).injective he).symm
  unfold pairLeader
  rw [Matching.apply_apply]
  rcases lt_or_gt_of_ne hv with h | h <;> simp [h,h.not_gt]

/-- Outgoing orientation from the independent pair coins at a root.
Only the representative coordinate of each pair is read. -/
noncomputable def rootOut (m : Matching d) (coins : Port d → Bool) (v : Port d) : Bool :=
  orientCoin (decide (v ≠ pairLeader m v)) (coins (pairLeader m v))

theorem rootOut_mate (m : Matching d) (coins : Port d → Bool) (v : Port d) :
    rootOut m coins (m v) = !(rootOut m coins v) := by
  unfold rootOut
  rw [pairLeader_mate]
  unfold pairLeader
  split <;> simp [orientCoin,m.apply_ne v,Ne.symm (m.apply_ne v)]

/-- At a child, the incoming port is inward and its matched partner
outward. The rest of the pairs read independent fair coins. -/
noncomputable def childOut (m : Matching d) (coins : Port d → Bool) (incoming v : Port d) : Bool :=
  if v = incoming then false else if v = m incoming then true else rootOut m coins v

theorem childOut_mate (m : Matching d) (coins : Port d → Bool) (incoming v : Port d) :
    childOut m coins incoming (m v) = !(childOut m coins incoming v) := by
  by_cases h₁ : v = incoming
  · subst v
    simp [childOut,m.apply_ne incoming,Matching.apply_apply]
  · by_cases h₂ : v = m incoming
    · subst v
      simp [childOut,m.apply_ne incoming,Matching.apply_apply]
    · have h₃ : m v ≠ incoming := fun h => h₂ (by rw [← h,Matching.apply_apply])
      have h₄ : m v ≠ m incoming := fun h => h₁ (m.property.1.injective h)
      simp [childOut,h₁,h₂,h₃,h₄,rootOut_mate]

/-- Exactly one port from each matching pair is outgoing. -/
theorem card_outgoing_ports_eq (m : Matching d) (out : Port d → Bool)
    (h : ∀ v, out (m v) = !out v) :
    (Finset.univ.filter fun v => out v = true).card = d := by
  let yes := Finset.univ.filter fun v => out v = true
  let no := Finset.univ.filter fun v => ¬out v = true
  have had : yes.card + no.card = 2*d := by
    unfold yes no
    rw [Finset.card_filter_add_card_filter_not]
    simp [Port,Nat.mul_comm]
  have hev : yes.card = no.card := by
    apply Finset.card_bij' (fun v _ => m v) (fun v _ => m v)
    · intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h,hv']⟩
    · intro v hv
      have hv' : out v = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h,hv']⟩
    · intro v _
      exact Matching.apply_apply m v
    · intro v _
      exact Matching.apply_apply m v
  change yes.card = d
  omega

theorem integral_rootOut (m : Matching d) (v : Port d) :
    (∫ c, (if rootOut m c v then 1 else 0 : ℝ) ∂localCoinLaw (Port d)) = 1/2 := by
  have he : Measurable (fun (c : Port d → Bool) => rootOut m c v) := by
    exact (measurable_of_countable (orientCoin (decide (v ≠ pairLeader m v)))).comp
      (measurable_pi_apply (pairLeader m v))
  rw [← integral_map he.aemeasurable (f := fun b : Bool => if b then 1 else (0 : ℝ))
    ((measurable_of_countable _).aestronglyMeasurable)]
  let lead := pairLeader m v
  let flip := decide (v ≠ lead)
  have hm : Measurable (orientCoin flip) := measurable_of_countable _
  have hEval : Measurable (fun c : Port d → Bool => c lead) := measurable_pi_apply lead
  change (∫ t, (if t then 1 else 0 : ℝ) ∂(localCoinLaw (Port d)).map
    (orientCoin flip ∘ (fun c => c lead))) = _
  rw [← Measure.map_map hm hEval]
  unfold localCoinLaw
  rw [Measure.pi_map_eval]
  simp only [measure_univ, Finset.prod_const_one,one_smul,map_orientCoin]
  rw [integral_bernoulliMeasure]
  norm_num

private theorem integral_childOut_given_matching (m : Matching d) {incoming v : Port d}
    (hv : v ≠ incoming) :
    (∫ c, (if childOut m c incoming v then 1 else 0 : ℝ) ∂localCoinLaw (Port d)) =
      1/2 + (if m incoming = v then 1 else 0 : ℝ) / 2 := by
  by_cases h : m incoming = v
  · rw [← h] at hv ⊢
    norm_num [childOut,m.apply_ne incoming,measureReal_def,measure_univ]
  · simp only [childOut,ite_eq_right hv,ite_eq_right (Ne.symm h),h,ite_false,zero_div,add_zero]
    exact integral_rootOut m v

/-- The expected outgoing indicator at a child is d/(2d-1) for any
permitted forward port. This uses the actual uniform matching law and
fair pair signs, with the entering pair forced. -/
theorem expected_childOut (incoming v : Port d) (hv : v ≠ incoming) :
    (∫ m, ∫ c, (if childOut m c incoming v then 1 else 0 : ℝ)
      ∂localCoinLaw (Port d) ∂uniformMatching d) = (d : ℝ) / (2 * (d : ℝ) - 1) := by
  simp_rw [fun m => integral_childOut_given_matching m hv]
  have hi (f : Matching d → ℝ) : Integrable f (uniformMatching d) :=
    (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  rw [integral_add (hi _) (hi _),integral_const,integral_div]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have he : (fun (m : Matching d) => (if m incoming = v then 1 else 0 : ℝ)) =
      Set.indicator {m : Matching d | m incoming = v} (1 : Matching d → ℝ) := by
    funext m
    simp [Set.indicator]
  rw [he,integral_indicator_one (μ := uniformMatching d) (Set.to_countable _).measurableSet,measureReal_def,
    Escape.Coefficient.uniformMatching_real_single hv]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt incoming.1.isLt)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt incoming.1.isLt)
  have hn : (2 * (d : ℝ) - 1) ≠ 0 := by linarith
  field_simp
  ring

end LorentzMirror.Affine

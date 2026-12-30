import LorentzMirror.Homogenization.PredictionGridReadout
import LorentzMirror.Homogenization.PredictionAllPortHistory

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology NNReal BigOperators

namespace LorentzMirror.Homogenization

open Moments
noncomputable section
variable {d m : ℕ}

def discreteGridMixed (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (ζ : Space d) (c : ℂ)
    (z : CenteredState d) (k : ℕ) : ℂ :=
  let j := gridClock N t (Fin.last m)
  discreteGridHistoryPhase p N t ξ z *
    (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) (stateAt z.1 (0,z.2) j)
      (stateAt z.1 (0,z.2) (j+k)) - c)

theorem measurable_discreteGridMixed (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (ζ : Space d) (c : ℂ) (k : ℕ) :
    Measurable (fun z : CenteredState d => discreteGridMixed p N t ξ ζ c z k) := by
  unfold discreteGridMixed
  refine Measurable.mul ?_ ?_
  · unfold discreteGridHistoryPhase
    apply Finset.measurable_prod
    intro i _
    apply (continuous_spatialPhase (ξ i)).measurable.comp
    exact (measurable_const (a := Real.sqrt (p/(N:ℝ)))).smul
      ((measurable_stationaryVertex (gridClock N t i.succ)).sub
        (measurable_stationaryVertex (gridClock N t i.castSucc)))
  · apply Measurable.sub _ measurable_const
    apply measurable_from_prod_countable_left
    intro v
    let j := gridClock N t (Fin.last m)
    let h (x : State d × State d) := predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) x.1 x.2
    change Measurable fun ω => h (stateAt ω (0,v) j,stateAt ω (0,v) (j+k))
    exact (measurable_of_countable h).comp
      ((measurable_stateAt (0,v) j).prodMk (measurable_stateAt (0,v) (j+k)))

theorem norm_discreteGridMixed_le (p : ℝ) (N : ℕ) (t : Fin (m+1) → ℝ≥0)
    (ξ : Fin m → Space d) (ζ : Space d) (c : ℂ) (z : CenteredState d) (k : ℕ) :
    ‖discreteGridMixed p N t ξ ζ c z k‖ ≤ 1+‖c‖ := by
  unfold discreteGridMixed discreteGridHistoryPhase
  rw [norm_mul,norm_prod]
  simpa only [norm_spatialPhase,Finset.prod_const_one,one_mul,norm_predictionMidpointPhase]
    using norm_sub_le (predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ)
      (stateAt z.1 (0,z.2) (gridClock N t (Fin.last m)))
      (stateAt z.1 (0,z.2) (gridClock N t (Fin.last m)+k))) c

/-- Exact rerooting of both the directed history and the microscopic
future phase. The initial-port indicator travels through the past,
so stationarity is used only before imposing a fixed direction. -/
theorem originalGrid_integral_eq_stationaryPast (p : ℝ) (hd : 0 < d) (N : ℕ)
    (t : Fin (m+1) → ℝ≥0) (ht : Monotone t) (hzero : t 0 = 0)
    (ξ : Fin m → Space d) (ζ : Space d) (c : ℂ) (v : Port d)
    (η : Measure (ℕ × ℕ)) [IsProbabilityMeasure η] :
    (∫ z : CenteredState d × (ℕ × ℕ),
      gridHistoryTest p N t ξ v (physicalPastPrefix (0,z.1.2) ⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊ z.1.1) *
        (spatialPhase (Real.sqrt (p/(N:ℝ)) • ζ) (midpointDisplacement z.2.2 z.1)-c)
          ∂(stationaryEscapeLaw d p).prod η) =
    (∫ z : Environment d × (ℕ × ℕ), discreteGridMixed p N t ξ ζ c (z.1,v) z.2.2
        ∂(portEscapeLaw p v).prod η) / (Fintype.card (Port d) : ℂ) := by
  let j := gridClock N t (Fin.last m)
  let μ := stationaryEscapeLaw d p
  let G (z : CenteredState d × (ℕ × ℕ)) :=
    gridHistoryTest p N t ξ v (physicalPastPrefix (0,z.1.2) ⌊(t (Fin.last m):ℝ)*(N:ℝ)⌋₊ z.1.1) *
      (spatialPhase (Real.sqrt (p/(N:ℝ)) • ζ) (midpointDisplacement z.2.2 z.1)-c)
  let F (z : CenteredState d × (ℕ × ℕ)) :=
    if z.1.2 = v then discreteGridMixed p N t ξ ζ c z.1 z.2.2 else 0
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro k
    apply Measurable.mul
    · apply measurable_from_prod_countable_left
      intro w
      exact (measurable_of_countable (gridHistoryTest p N t ξ v)).comp
        (measurable_pi_iff.mpr fun i => measurable_stateAtInt (0,w) (-(i.val:ℤ)))
    · exact ((continuous_spatialPhase _).measurable.comp
        (measurable_midpointDisplacement k.2)).sub measurable_const
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro k
    exact (measurable_discreteGridMixed p N t ξ ζ c k.2).ite
      (measurable_snd (measurableSet_singleton v)) measurable_const
  have hbF (z : CenteredState d × (ℕ × ℕ)) : ‖F z‖ ≤ 1+‖c‖ := by
    unfold F
    split
    · exact norm_discreteGridMixed_le p N t ξ ζ c _ _
    · simp only [norm_zero]
      positivity
  let push := Prod.map ((centeredStep (d := d))^[j]) (id : ℕ × ℕ → ℕ × ℕ)
  have hpush := (centeredStep_preserves_escape p hd).iterate j
  have hmap : (μ.prod η).map push = μ.prod η := by
    unfold push
    rw [← Measure.map_prod_map _ _ hpush.measurable measurable_id,hpush.map_eq,Measure.map_id]
  change (∫ z, G z ∂μ.prod η) = _
  rw [← hmap,integral_map (hpush.measurable.prodMap measurable_id).aemeasurable hG.aestronglyMeasurable]
  have hGF : (fun z => G (push z)) = F := by
    funext z
    change G ((centeredStep^[j]) z.1,z.2) = _
    unfold G F
    rw [gridHistoryTest_eq_recentered p N t ht hzero ξ v z.1,midpointDisplacement_centeredStep]
    by_cases hv : z.1.2 = v
    · simp only [hv,ite_true,discreteGridMixed,j,spatialPhase,predictionMidpointPhase]
    · simp [hv]
  change (∫ z, (fun y => G (push y)) z ∂μ.prod η) = _
  rw [hGF,stationaryClock_integral_eq_portAverage p hd η F hF (1+‖c‖) hbF]
  congr 1
  rw [Finset.sum_eq_single v]
  · simp [F]
  · intro w _ hw
    simp [F,hw]
  · simp

private theorem norm_unitProduct_sub_le {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ ∑ i ∈ S, ‖f i-g i‖ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have he : f i * (∏ j ∈ S, f j) - g i * (∏ j ∈ S, g j) =
        (f i-g i) * (∏ j ∈ S, f j) + g i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_prod,hf,hg,Finset.prod_const_one,mul_one,one_mul]
    exact add_le_add le_rfl ih

theorem norm_discreteGridHistoryPhase_sub_continuous_le (p : ℝ) (N : ℕ)
    (t : Fin (m+1) → ℝ≥0) (ξ : Fin m → Space d) (z : CenteredState d) :
    ‖discreteGridHistoryPhase p N t ξ z - historyPhase t ξ (centeredInterpolatedPath p N z)‖ ≤
      (∑ i : Fin m, 2*‖ξ i‖) * Real.sqrt (p/(N:ℝ)) := by
  unfold discreteGridHistoryPhase historyPhase
  refine (norm_unitProduct_sub_le _ _ _ (fun _ => norm_spatialPhase _ _) (fun _ => norm_spatialPhase _ _)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let w := centeredInterpolatedPath p N z
  let q (j : Fin (m+1)) := Real.sqrt (p/(N:ℝ)) • stationaryVertex z (gridClock N t j)
  rw [smul_sub]
  change ‖spatialPhase (ξ i) (q i.succ-q i.castSucc) -
    spatialPhase (ξ i) (w (t i.succ)-w (t i.castSucc))‖ ≤ _
  refine (norm_spatialPhase_sub_le _ _ _).trans ?_
  have he : (q i.succ-q i.castSucc) - (w (t i.succ)-w (t i.castSucc)) =
      (w (t i.castSucc)-q i.castSucc) - (w (t i.succ)-q i.succ) := by abel
  rw [he]
  have h := (norm_sub_le _ _).trans (add_le_add
    (norm_centeredPath_sub_floor_le p N z (t i.castSucc))
    (norm_centeredPath_sub_floor_le p N z (t i.succ)))
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

theorem norm_discreteFuturePhase_sub_continuous_le (p : ℝ) (N : ℕ) (hN : N ≠ 0)
    (t : ℝ≥0) (ζ : Space d) (z : CenteredState d) (k : ℕ) :
    let j := ⌊(N:ℝ)*(t:ℝ)⌋₊
    let w := centeredInterpolatedPath p N z
    ‖predictionMidpointPhase (Real.sqrt (p/(N:ℝ)) • ζ) (stateAt z.1 (0,z.2) j)
      (stateAt z.1 (0,z.2) (j+k)) -
      spatialPhase ζ (w (t+(k:ℝ≥0)/N)-w t)‖ ≤ 3 * ‖ζ‖ * Real.sqrt (p/(N:ℝ)) := by
  intro j w
  let sc := Real.sqrt (p/(N:ℝ))
  let x := sc • stationaryVertex z (j+k)
  let y := sc • stationaryVertex z j
  let u := w (t+(k:ℝ≥0)/N)
  let v := w t
  have hp := norm_predictionMidpointPhase_sub_centeredMesh_le p N hN z ζ j k
  have hread (n : ℕ) : w ((n:ℝ≥0)/N) = sc • stationaryVertex z n := by
    change sc • linearAt (stationaryVertex z) ((N:ℝ≥0)*((n:ℝ≥0)/N)) = _
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN),linearAt_natCast]
  dsimp only at hp
  rw [hread,hread] at hp
  have he : (x-y)-(u-v) = (v-y)-(u-x) := by abel
  have hphase : ‖spatialPhase ζ (x-y)-spatialPhase ζ (u-v)‖ ≤ ‖ζ‖ * (sc+sc) := by
    refine (norm_spatialPhase_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [he]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_centeredPath_sub_floor_le p N z t) (norm_centeredPath_shift_sub_mesh_le p N hN z t k))
  rw [← dist_eq_norm]
  refine (dist_triangle _ (spatialPhase ζ (x-y)) _).trans ?_
  simp only [dist_eq_norm]
  exact (add_le_add hp hphase).trans_eq (by dsimp [sc]; ring)

end
end LorentzMirror.Homogenization

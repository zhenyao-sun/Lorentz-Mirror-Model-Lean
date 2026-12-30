import LorentzMirror.Homogenization.PhysicalAnchorRareRoot
import LorentzMirror.Homogenization.PhysicalSourceCellShift

open Filter MeasureTheory Set
open LorentzMirror.Retention LorentzMirror.Moments
open scoped Classical ENNReal Topology unitInterval

namespace LorentzMirror.Homogenization

variable {B b d : ℕ} [NeZero B] [NeZero b]

private theorem plantedTerminalName_not (a : State d) (s : Bool) :
    plantedTerminalName a (!s) = reverseState (plantedTerminalName a s) := by
  cases s <;> simp [plantedTerminalName]

/-- A port at the origin has a positive representative in the base
cell after a whole-cell shift. On the negative side this representative
is at the far face of the neighboring cell. -/
theorem exists_centered_positiveRootSlot (w : Port d) :
    ∃ (q : Site d) (r : PositiveRootSlot d) (flip : Bool),
      r.1 ∈ CutVolume.cellSites 0 B ∧
        shiftState (cellOffset B q) (0,w) = plantedTerminalName r.state flip := by
  obtain ⟨i,sgn⟩ := w
  have hB : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  cases sgn
  · let q : Site d := Port.displacement (i,true)
    let r : PositiveRootSlot d := (cellOffset B q + Port.displacement (i,false),i)
    refine ⟨q,r,true,?_,?_⟩
    · apply mem_cellSites_iff_coordinates.mpr
      intro j
      simp only [Pi.zero_apply,zero_add]
      change (0 : ℤ) ≤ cellOffset B q j + Port.displacement (i,false) j ∧
        cellOffset B q j + Port.displacement (i,false) j < (B : ℤ)
      by_cases hj : j = i <;> simp [cellOffset,q,Port.displacement,hj] <;> omega
    · rw [plantedTerminalName,if_pos rfl,← reverseState_reverseState (shiftState (cellOffset B q) (0,(i,false)))]
      congr 1
      simp [r,PositiveRootSlot.state,reverseState,shiftState,Port.opposite]
  · refine ⟨0,(0,i),false,?_,?_⟩
    · exact mem_cellSites_iff_coordinates.mpr (fun j => by simpa using hB)
    · simp [cellOffset,shiftState,plantedTerminalName,PositiveRootSlot.state]

private theorem nonreturning_real_shift (p : ℝ) (x : Site d) (a : State d) :
    (environmentLaw d p).real {ω | Nonreturning ω (shiftState x a)} =
      (environmentLaw d p).real {ω | Nonreturning ω a} := by
  have h : {ω | Nonreturning ω (shiftState x a)} = translate x ⁻¹' {ω | Nonreturning ω a} := by
    ext ω
    exact (nonreturning_translate_iff ω x a).symm
  unfold Measure.real
  rw [h,(translate_preserves p x).measure_preimage (measurableSet_nonreturning a).nullMeasurableSet]

private theorem nonreturning_real_planted (p : ℝ) (a : State d) (side : Bool) :
    (environmentLaw d p).real {ω | Nonreturning ω (plantedTerminalName a side)} =
      (environmentLaw d p).real {ω | Nonreturning ω a} := by
  cases side
  · rfl
  · congr 2
    ext ω
    exact nonreturning_reverse_iff ω a

set_option maxHeartbeats 800000 in
/-- The all-port physical clock amplitude follows from ordinary anchor
concentration, using the proved (24) for the original hierarchy and
both actual outward sources. -/
theorem physicalPortAmplitude_tendsto_of_ordinaryAnchor {n : ℕ}
    (p : ℝ) (hp₀ : 0 ≤ p) (hp : 0 < density p) (s : ℝ) (hs : 0 < s)
    (hB : 6 ≤ B) (hb : 16*(3^(n+3)+2) ≤ b)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (L K M N₀ : ℕ) (hbudget : 2*(n+3)*N₀+(2*(M+1))*K ≤ B/3+1)
    (h c₀ κ : ℝ) (hc₀ : 0 < c₀) (hκ : 0 < κ)
    (hcap : 2*(K:ℝ) < B) (hsize : (K:ℝ)+1 < B) (hpos : 0 < h)
    (hsmallκ : ENNReal.ofReal (Real.exp (-κ)) ≤ 1/2)
    (hcost : c₀ + Real.log ((((3*b)^(n+3)+1)^(3^(n+3)) : ℕ) : ℝ) ≤
      (flagLowerMass (n+3) p).toReal*N₀)
    (witness : ∀ (q : Site (n+3)) top,
      FullBoxWitnessBound q B b top p L K M h (ENNReal.ofReal (Real.exp (-κ))))
    (rank : State (n+3) → ℕ) (hrank : Function.Injective rank)
    (ref : Port (n+3)) (ζ : Space (n+3)) (c : ℂ) (w : Port (n+3)) (past : Bool)
    (hθ : 0 < (environmentLaw (n+3) p).real {ω | Nonreturning ω (0,w)})
    (hroot : Tendsto (fun m => ∫ z, ‖spatialAnchorValue (B := B) L M K h rank
      (midpointFourierPayoff (Real.sqrt (p/s) • ζ) (Real.sqrt (physicalWindowRate s m : ℝ))) ref 0 z-c‖
        ∂rootedSignedLaw b (n+3) p (physicalWindowRate s m)) atTop (𝓝 0)) :
    Tendsto (fun N => ∫ z, ‖reportedWalkMean (if past then (0,w) else reverseState (0,w))
      (predictionMidpointPhase (Real.sqrt (p/(N : ℝ)) • ζ) (0,w))
      (rootedGraphReport (B := B) L M K h rank z)-c‖
      ∂predictionDoubleSourceLaw (b := b) p (physicalWindowRate s N) (0,w) rank) atTop (𝓝 0) := by
  let a : State (n+3) := (0,w)
  let t := if past then a else reverseState a
  let k := Real.sqrt (p/s) • ζ
  let rate := physicalWindowRate s
  let ε m := Real.sqrt (rate m : ℝ)
  have hb' : 1 < b := by
    have hlarge := Nat.mul_le_mul_left 16 (Nat.le_add_left 2 (3^(n+3)))
    omega
  have hRate (m : ℕ) : 0 < (rate m : ℝ) := physicalWindowRate_pos s m
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,ε,rate,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp
      ((predictionWindowRate_tendsto s hs).mono_right nhdsWithin_le_nhds)
  apply physicalPortAmplitude_tendsto_of_escapingSource (B := B) L M K h p s hp₀ hs hb'
    rank a t ζ c hθ
  obtain ⟨q,r,flip,hcell,hr⟩ := exists_centered_positiveRootSlot (B := B) w
  change shiftState (cellOffset B q) a = plantedTerminalName r.state flip at hr
  have hθr : 0 < (environmentLaw (n+3) p).real {ω | Nonreturning ω r.state} := by
    rw [← nonreturning_real_planted p r.state flip,← hr,nonreturning_real_shift]
    exact hθ
  let side := if past then flip else !flip
  have ht : shiftState (cellOffset B q) t = plantedTerminalName r.state side := by
    cases past
    · simp only [t,side,Bool.false_eq_true,ite_false]
      rw [← reverseState_shiftState,hr,plantedTerminalName_not]
    · simpa only [t,side,ite_true] using hr
  apply rootedSourceAmplitude_tendsto_of_cellShift (B := B) L M K h p hb' rank hrank
    rate hRate q a t k ε hε c
  have he := rootedSourceAmplitude_tendsto_of_ordinaryAnchor (B := B) (b := b) p hp s hs
    hB hb transverse hne L K M N₀ hbudget h c₀ κ hc₀ hκ hcap hsize hpos hsmallκ hcost
    witness r hcell hθr rank hrank ref k c side hroot
  simp_rw [ht,hr]
  cases flip with
  | false => exact he
  | true =>
    simp only [plantedTerminalName,ite_true]
    simp_rw [escapingSignedPalm_reverseState (B := B) p (rate _) (hRate _) hb' rank hrank r.state]
    exact he

end LorentzMirror.Homogenization

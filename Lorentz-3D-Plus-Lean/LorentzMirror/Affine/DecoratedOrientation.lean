import LorentzMirror.Affine.StageTreeSlots

open MeasureTheory ProbabilityTheory
open scoped Classical unitInterval ENNReal

namespace LorentzMirror.Affine

/-- A fair flip of the central pair changes the crossing orientation
without changing a forward observable rooted at the arriving port.
This statement covers a joint observable of all depths at once. -/
theorem fairOrientation_observable_law {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsFiniteMeasure μ] (flip : X → X) (hflip : MeasurePreserving flip μ μ)
    (b : X → Bool) (f : X → Y)
    (hb : ∀ t, b (flip t) = !b t) (hf : ∀ t, f (flip t) = f t) :
    μ.map (fun t => (b t, f t)) = fairCoin.prod (μ.map f) := by
  have hm : Measurable (fun t => (b t, f t)) := measurable_of_countable _
  have hmf : Measurable f := measurable_of_countable _
  refine Measure.ext_of_singleton fun (u,y) => ?_
  let A (u : Bool) : Set X := {t | b t = u ∧ f t = y}
  have hA (u : Bool) : MeasurableSet (A u) := (Set.to_countable _).measurableSet
  have hpair : (fun t => (b t, f t)) ⁻¹' {(u,y)} = A u := by
    ext t
    simp [A]
  have hpre (u : Bool) : flip ⁻¹' A u = A (!u) := by
    ext t
    cases u <;> cases ht : b t <;> simp [A,hb,hf,ht]
  have he : μ (A (!u)) = μ (A u) := by
    rw [← hpre, ← Measure.map_apply hflip.measurable (hA u), hflip.map_eq]
  have hun : f ⁻¹' {y} = A u ∪ A (!u) := by
    ext t
    cases u <;> cases ht : b t <;> simp [A,ht]
  have hd : Disjoint (A u) (A (!u)) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have : u = !u := ht.1.symm.trans ht'.1
    cases u <;> contradiction
  have fairAtom : fairCoin {u} = (1/2 : ℝ≥0∞) := by
    cases u <;> simp [fairCoin,bernoulliMeasure_apply]
    all_goals
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      norm_num [unitInterval.symm, ENNReal.ofReal_div_of_pos]
  rw [Measure.map_apply hm (measurableSet_singleton _), hpair, ← Set.singleton_prod_singleton,
    Measure.prod_prod, fairAtom, Measure.map_apply hmf (measurableSet_singleton _), hun,
    measure_union hd (hA (!u)), he, mul_add, ← add_mul]
  rw [ENNReal.add_halves, one_mul]

variable {d : ℕ}

theorem IdealDecoratedTree.flip_flip (w : Port d) (n : ℕ) (t : IdealDecoratedTree d n) :
    IdealDecoratedTree.flip w n (IdealDecoratedTree.flip w n t) = t := by
  have h (q : PortSeed d) : (q.flip w).flip w = q := by
    apply Prod.ext
    · rfl
    funext j
    change orientCoin (decide (j = pairLeader q.1 w))
      (orientCoin (decide (j = pairLeader q.1 w)) (q.2 j)) = q.2 j
    cases d : decide (j = pairLeader q.1 w) <;> simp [orientCoin,d]
  cases n with
  | zero => exact Prod.ext (h t.1) rfl
  | succ n => exact Prod.ext (Prod.ext (h t.1.1) rfl) rfl

noncomputable def centralTreeDirection (n : ℕ) (w : Port d) (t : IdealDecoratedTree d n) : Bool :=
  rootOut (IdealDecoratedTree.seed n t).1 (IdealDecoratedTree.seed n t).2 w

theorem centralTreeDirection_flip (n : ℕ) (w : Port d) (t : IdealDecoratedTree d n) :
    centralTreeDirection n w (IdealDecoratedTree.flip w n t) = !centralTreeDirection n w t := by
  simp only [centralTreeDirection,IdealDecoratedTree.seed_flip,PortSeed.flip,rootOut_reversePairCoin_at]

/-- Keep the entire tree and set just the central incident port
inward, as required when that half-root is the arriving endpoint. -/
noncomputable def inwardCentralTree (n : ℕ) (w : Port d) (t : IdealDecoratedTree d n) : IdealDecoratedTree d n :=
  if centralTreeDirection n w t then IdealDecoratedTree.flip w n t else t

theorem inwardCentralTree_flip (n : ℕ) (w : Port d) (t : IdealDecoratedTree d n) :
    inwardCentralTree n w (IdealDecoratedTree.flip w n t) = inwardCentralTree n w t := by
  cases h : centralTreeDirection n w t <;>
    simp [inwardCentralTree,centralTreeDirection_flip,h,IdealDecoratedTree.flip_flip]

/-- Midpoint orientation is independent of the full tree used for an
arrival observable, once the central incident port is read as inward. -/
theorem midpointDirection_inwardTree_law (p : I) (n : ℕ) (w : Port d) :
    (idealDecoratedLaw d p n).map (fun t => (centralTreeDirection n w t,inwardCentralTree n w t)) =
      fairCoin.prod ((idealDecoratedLaw d p n).map (inwardCentralTree n w)) :=
  fairOrientation_observable_law _ _ (IdealDecoratedTree.flip_measurePreserving p w n)
    (centralTreeDirection n w) (inwardCentralTree n w) (centralTreeDirection_flip n w)
    (inwardCentralTree_flip n w)

theorem inwardCentralTree_corrector (p : I) (axis : Fin d) (n K : ℕ) (hK : K ≤ n+1)
    (w : Port d) (t : IdealDecoratedTree d n) :
    idealDecoratedCorrector p axis n K hK (some w.opposite) (inwardCentralTree n w t) =
      idealDecoratedCorrector p axis n K hK (some w.opposite) t := by
  by_cases h : centralTreeDirection n w t = true
  · simpa only [inwardCentralTree,h,ite_true,Port.opposite_opposite] using
      idealDecoratedCorrector_flip p axis n K hK w.opposite t
  · simp [inwardCentralTree, Bool.eq_false_iff.mpr h]

end LorentzMirror.Affine

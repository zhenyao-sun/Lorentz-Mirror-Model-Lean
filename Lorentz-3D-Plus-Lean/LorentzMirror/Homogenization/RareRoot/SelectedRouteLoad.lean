import LorentzMirror.Homogenization.RareRoot.OriginalRouteExistence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal unitInterval Topology BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ} [NeZero B] [NeZero b]

/-- Geometry marginal of the true escaping double-source law. -/
noncomputable def originalRoutePalm (p : ℝ) (a : State d) :
    Measure (AnchorGeometrySample b d) :=
  cond ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
    {z | Nonreturning (fun y => (z.2 y).2) a}

theorem originalRoutePalm_probability (p : ℝ) (a : State d)
    (hθ : environmentLaw d p {ω | Nonreturning ω a} ≠ 0) :
    IsProbabilityMeasure (originalRoutePalm (b := b) p a) := by
  let γ := gridDigitLaw b d
  let ν := markedEnvironmentLaw d p
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  let f (z : AnchorGeometrySample b d) : Environment d := fun y => (z.2 y).2
  have hν : MeasurePreserving (fun η : Site d → Bool × Matching d => fun y => (η y).2)
      ν (environmentLaw d p) :=
    ⟨measurable_pi_iff.mpr fun y => measurable_snd.comp (measurable_pi_apply y),
      markedEnvironmentLaw_map_matching d p⟩
  have hf : MeasurePreserving f (γ.prod ν) (environmentLaw d p) :=
    hν.comp measurePreserving_snd
  exact cond_isProbabilityMeasure (by
    change (γ.prod ν) (f ⁻¹' {ω | Nonreturning ω a}) ≠ 0
    rw [hf.measure_preimage (measurableSet_nonreturning a).nullMeasurableSet]
    exact hθ)

/-- A listed start link uses the given positive original interval
port in its actually selected relative-order word. -/
def selectedOriginalPortUse (L M K h : ℝ) (s : State d) (link : Site d × Fin d) :
    Set (AnchorGeometrySample b d) :=
  {z | ∃ w, selectOriginalAnchorRoute (B := B) L M K h z link.1 link.2 = some w ∧
    ∃ a ∈ w, a.firstPort (gridCellCorner B link.1) = s}

theorem measurableSet_selectedOriginalPortUse (hb : 0 < b) (L M K h : ℝ)
    (s : State d) (link : Site d × Fin d) :
    MeasurableSet (selectedOriginalPortUse (B := B) (b := b) L M K h s link) := by
  let Ω := AnchorGeometrySample b d
  rw [show selectedOriginalPortUse (B := B) L M K h s link =
    ⋃ w : OriginalRouteWord d, {z : Ω | selectOriginalAnchorRoute (B := B) L M K h z link.1 link.2 = some w}
      ∩ {z | ∃ a ∈ w, a.firstPort (gridCellCorner B link.1) = s} by
      ext z
      simp only [selectedOriginalPortUse,mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      rfl]
  exact MeasurableSet.iUnion fun w =>
    (measurableSet_selectOriginalAnchorRoute_some hb L M K h link.1 link.2 w).inter
      (MeasurableSet.const _)

/-- If the original interval lies outside the radius at scale j
then a route using it requires at least one of the two original
anchor heights to exceed j. -/
theorem selectedOriginalPortUse_subset_anchorHeightBad (L M K h : ℝ)
    (s : State d) (link : Site d × Fin d) (j : ℕ) (hb : 0 < b)
    (hfar : ¬ cellWithin (2*b^j) (gridCellIndex B s.1) link.1) :
    selectedOriginalPortUse (B := B) (b := b) L M K h s link ⊆
      originalAnchorHeightBad (B := B) L M K h link.1 j ∪
      originalAnchorHeightBad (B := B) L M K h (link.1 + Port.displacement (link.2,true)) j := by
  intro z hz
  by_contra hn
  obtain ⟨w,hw,a,ha,hs⟩ := hz
  obtain ⟨m₁,m₂,x,y,hx,hy,hw'⟩ :=
    (selectOriginalAnchorRoute_some_iff L M K h z link.1 link.2 w).mp hw |>.1
  have hno₁ : z ∉ originalAnchorHeightBad (B := B) L M K h link.1 j := fun hh => hn (Or.inl hh)
  have hno₂ : z ∉ originalAnchorHeightBad (B := B) L M K h (link.1 + Port.displacement (link.2,true)) j :=
    fun hh => hn (Or.inr hh)
  let good (q : Site d) (k : ℕ) := ∀ l ≥ k, goodAt
    (L := fun _ => Site d) (alignedTileChildren (anchorGeometryDigits z))
    (zeroCutMarkedGridBase (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)) l
      (alignedAncestor (anchorGeometryDigits z) q l)
  have h₁ : m₁ ≤ j := by
    have hh := zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z) link.1 m₁ x
    by_contra! hj
    exact (hh.mp hx).2.1 j hj (show good link.1 j from not_not.mp hno₁)
  have h₂ : m₂ ≤ j := by
    have hh := zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z) (link.1 + Port.displacement (link.2,true)) m₂ y
    by_contra! hj
    exact (hh.mp hy).2.1 j hj
      (show good (link.1 + Port.displacement (link.2,true)) j from not_not.mp hno₂)
  have hmid := (hw'.2.2 a ha).2.2.2.1 0 (Nat.zero_le _)
  have hstate : s.1 = a.site (gridCellCorner B link.1) 0 := congrArg Prod.fst hs.symm
  apply hfar
  rw [hstate]
  intro k
  exact (hmid k).trans (by exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hb (max_le h₁ h₂)))

/-- Uniform one-port use probability from the true escaping
double-source Palm geometry. -/
theorem originalRoutePalm_portUse_le (hb : 1 < b) (L K M : ℕ) (h p : ℝ)
    (s root : State d) (hθ : environmentLaw d p {ω | Nonreturning ω root} ≠ 0)
    (link : Site d × Fin d) (j : ℕ) (r : ℝ≥0∞) (hr : r ≤ 1/2)
    (w : ∀ (anchor : Site d) (top : ℕ), FullBoxWitnessBound anchor B b top p L K M h r)
    (hfar : ¬ cellWithin (2*b^j) (gridCellIndex B s.1) link.1) :
    originalRoutePalm (b := b) p root (selectedOriginalPortUse (B := B) L M K h s link) ≤
      (environmentLaw d p {ω | Nonreturning ω root})⁻¹ * (8*r^(2^j)) := by
  let A := originalAnchorHeightBad (B := B) (b := b) L M K h link.1 j ∪
    originalAnchorHeightBad (B := B) L M K h (link.1 + Port.displacement (link.2,true)) j
  have hA : MeasurableSet A := (measurableSet_originalAnchorHeightBad L M K h _ _).union
    (measurableSet_originalAnchorHeightBad L M K h _ _)
  let rate : I := ⟨1,by norm_num⟩
  let rank : State d → ℕ := fun _ => 0
  refine (measure_mono (selectedOriginalPortUse_subset_anchorHeightBad L M K h s link j
    (Nat.zero_lt_of_lt hb) hfar)).trans ?_
  rw [show originalRoutePalm (b := b) p root A =
      cond (rootedSignedLaw b d p rate)
        (rootedDoubleSourceProjection ⁻¹' escapingDoubleSource root rank)
        {s | (s.1.1,s.1.2.1) ∈ A} from
    (rootedEscapingDoubleSource_marked_cond p rate (by norm_num [rate]) root rank hθ A hA).symm]
  exact escapingDoubleSource_anchorPairHeightBad_le hb L K M h p rate (by norm_num [rate])
    root rank hθ link.1 (link.1 + Port.displacement (link.2,true)) j r hr w

end LorentzMirror.Homogenization

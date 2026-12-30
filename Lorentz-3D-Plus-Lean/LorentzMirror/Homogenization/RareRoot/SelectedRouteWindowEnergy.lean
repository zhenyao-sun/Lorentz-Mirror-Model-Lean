import LorentzMirror.Homogenization.RareRoot.SelectedRouteFamilyComparison
import LorentzMirror.Homogenization.RareRoot.GroundedChargeCoarseWindow

open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical Sym2

namespace LorentzMirror.Homogenization

variable {d : ℕ} {V : CutVolume d} {ω : Environment d} {C : Finset (Site d)}

/-- An interval label has its original left or right core endpoint.
This is true both for complete jumps and for post-cut endpoint jumps. -/
theorem AxialIntervalInVolume.label_has_originalEnd {mark : Site d → Bool}
    {I : OriginalAxialInterval mark} (a : AxialIntervalInVolume V ω C I)
    {j : Sym2 (V.Jump ω C)} (hj : j ∈ a.labels) :
    ∃ e : V.Jump ω C, j = s(e,V.reverseJump ω C e) ∧
      (finiteDartName V e.val.val = .inl I.left ∨ finiteDartName V e.val.val = .inl I.right) := by
  unfold AxialIntervalInVolume.labels at hj
  rcases Finset.mem_insert.mp hj with he | he
  · exact ⟨a.left,he,Or.inl a.left_name⟩
  · exact ⟨a.right,Finset.mem_singleton.mp he,Or.inr a.right_name⟩

/-- Injection from genuine unoriented labels to the actual signed
arrows. It selects the unique orientation and preserves the label. -/
theorem exists_arrow_of_unordered_label (O : V.Orientation ω C)
    {j : Sym2 (V.Jump ω C)}
    (hj : ∃ e : V.Jump ω C, j = s(e,V.reverseJump ω C e)) :
    ∃ a : V.Arrow ω C O, j = s(a.val,V.reverseJump ω C a.val) := by
  obtain ⟨e,he⟩ := hj
  by_cases hn : O.forward e = true
  · exact ⟨⟨e,hn⟩,he⟩
  · have hrev : O.forward (V.reverseJump ω C e) = true := by
      cases hf : O.forward e <;> simp_all [O.reverse_forward]
    exact ⟨⟨V.reverseJump ω C e,hrev⟩,by rw [he,V.reverseJump_reverseJump,Sym2.eq_swap]⟩

/-- The exact squared energy of a finite family of true unsigned jump
labels is charged to the two-end finite rooted window energy whenever
one physical end of each supplied label is inside that window. -/
theorem unorderedJumpEnergy_le_finiteGroundedWindow
    (s : V.PathSigns ω) (f : State d → ℂ) (root : Site d) (R : ℕ)
    (F : Finset (Sym2 (V.Jump ω C)))
    (hF : ∀ j ∈ F, ∃ e : V.Jump ω C, j = s(e,V.reverseJump ω C e) ∧
      cellWithin R (namedChargeSite (finiteDartName V e.val.val)) root) :
    (∑ j ∈ F, (unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f) j)^2) ≤
      finiteGroundedWindow V ω C s f root R := by
  let O := V.orientationFromSigns ω C s
  let u := groundedPhysicalHarmonicWalk V ω C s f
  let a (j : F) := (exists_arrow_of_unordered_label O
    (j := j.val) ⟨(hF j.val j.property).choose,(hF j.val j.property).choose_spec.1⟩).choose
  have ha (j : F) : j.val = s((a j).val,V.reverseJump ω C (a j).val) :=
    (exists_arrow_of_unordered_label O (j := j.val)
      ⟨(hF j.val j.property).choose,(hF j.val j.property).choose_spec.1⟩).choose_spec
  have hai : Function.Injective a := fun i j hij => Subtype.ext ((ha i).trans (hij ▸ (ha j).symm))
  let H (a : V.Arrow ω C O) :=
    let w := Complex.normSq (u ((V.directed ω C O).head a) - u ((V.directed ω C O).tail a))
    (if cellWithin R (namedChargeSite (physicalArrowName V ω C O a)) root then w else 0) +
      (if cellWithin R (namedChargeSite (physicalArrowEnd V ω C O a)) root then w else 0)
  have hH (a : V.Arrow ω C O) : 0 ≤ H a := by
    unfold H
    dsimp only
    exact add_nonneg (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)
      (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)
  have hj (j : F) : (unorderedJumpNorm V ω C u j.val)^2 ≤ H (a j) := by
    obtain ⟨x,hx,hw⟩ := hF j.val j.property
    have ht : (a j).val = x ∨ V.reverseJump ω C (a j).val = x := by
      have hm : x ∈ j.val := by rw [hx]; exact Sym2.mem_iff.mpr (Or.inl rfl)
      rw [ha j] at hm
      exact (Sym2.mem_iff.mp hm).imp Eq.symm Eq.symm
    have he : (unorderedJumpNorm V ω C u j.val)^2 =
        Complex.normSq (u ((V.directed ω C O).head (a j)) - u ((V.directed ω C O).tail (a j))) := by
      rw [ha]
      change ‖u (V.activeTail ω C (a j).val) - u (V.activeTail ω C (V.reverseJump ω C (a j).val))‖^2 = _
      rw [Complex.sq_norm,← Complex.normSq_neg,neg_sub]
      rfl
    rw [he]
    unfold H
    dsimp only
    rcases ht with ht | ht
    · rw [ite_eq_left (show cellWithin R (namedChargeSite (physicalArrowName V ω C O (a j))) root
        from by change cellWithin R (namedChargeSite (finiteDartName V (a j).val.val.val)) root; rwa [ht])]
      exact le_add_of_nonneg_right (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)
    · rw [ite_eq_left (show cellWithin R (namedChargeSite (physicalArrowEnd V ω C O (a j))) root
        from by change cellWithin R (namedChargeSite (finiteDartName V (V.reverseJump ω C (a j).val).val.val)) root; rwa [ht])]
      exact le_add_of_nonneg_left (by split <;> first | exact le_rfl | exact Complex.normSq_nonneg _)
  calc
    _ = ∑ j : F, (unorderedJumpNorm V ω C u j.val)^2 := (Finset.sum_coe_sort F _).symm
    _ ≤ ∑ j : F, H (a j) := Finset.sum_le_sum fun j _ => hj j
    _ = ∑ e ∈ Finset.univ.image a, H e := (Finset.sum_image fun i _ j _ h => hai h).symm
    _ ≤ ∑ e, H e := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hH e
    _ = _ := rfl

variable {b B : ℕ} [NeZero b] [NeZero B]

/-- For starts in the dyadic comparison cube, a selected original
radius at most twice the scale fits in the actual (D_{4L}) window. -/
theorem SelectedRouteComparison.interval_sites_coarse (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {link : Site d × Fin d}
    (p : SelectedRouteComparison (B := B) L M K h z link)
    (scale : ℕ) (hq : cellWithin (2*scale) link.1 0) (hp : p.radius ≤ 2*scale)
    (I : OriginalAxialInterval (fun y => (z.2 y).1))
    (hI : I ∈ p.intervalList L M K h) (n : ℕ) (hn : n ≤ I.gap) :
    cellWithin (4*scale) (gridCellIndex B (I.site n)) 0 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hI
  have hv := p.valid.2.2 a.val a.property
  have he := originalRouteLetterInterval_site L M K h hv n
  rw [he]
  have hw := (hv.2.2.2.1 n hn)
  have hsum := cellWithin_triangle hw hq
  intro i
  exact (hsum i).trans (by exact_mod_cast (show p.radius + 2*scale ≤ 4*scale by omega))

/-- Put all actual descendants of the supplied original intervals in
one set without duplicate labels. Each contributes an arrow incident
to the rooted physical observation cube. -/
theorem selectedIntervalLabels_energy_le (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {V : CutVolume d} {C : Finset (Site d)}
    (intervals : Finset (OriginalAxialInterval (fun y => (z.2 y).1)))
    (cert : ∀ I : intervals, AxialIntervalInVolume V (fun y => (z.2 y).2) C I.val)
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (root : Site d) (scale : ℕ)
    (hroot : root ∈ CutVolume.cellSites 0 B)
    (hwindow : ∀ I ∈ intervals, ∀ n ≤ I.gap,
      cellWithin (4*scale) (gridCellIndex B (I.site n)) 0) :
    let ω := fun y => (z.2 y).2
    let F := (Finset.univ : Finset intervals).biUnion fun I => (cert I).labels
    (∑ j ∈ F, (unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f) j)^2) ≤
      finiteGroundedWindow V ω C s f root (groundedComparisonRadius B scale) := by
  intro ω F
  apply unorderedJumpEnergy_le_finiteGroundedWindow
  intro j hj
  obtain ⟨I,_,hj'⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨a,ha,he⟩ := (cert I).label_has_originalEnd hj'
  refine ⟨a,ha,?_⟩
  rcases he with he | he <;> rw [he] <;> apply coarseWindow_inside_groundedComparison root _ scale hroot
  · have h₀ := hwindow I.val I.property 0 (Nat.zero_le _)
    rw [I.val.site_zero] at h₀
    exact h₀
  · exact hwindow I.val I.property I.val.gap le_rfl

/-- The actual whole-family variation is bounded by the finite grounded
window charge and the original interval-use majorant. -/
theorem selectedRouteFamily_grounded_window_cauchy (L M K h : ℝ)
    {z : AnchorGeometrySample b d} {V : CutVolume d} {C : Finset (Site d)}
    (S : Finset (Site d × Fin d)) (route : ∀ a : S,
      SelectedRouteComparison (B := B) L M K h z a.val)
    (intervals : Finset (OriginalAxialInterval (fun y => (z.2 y).1)))
    (cert : ∀ I : intervals, AxialIntervalInVolume V (fun y => (z.2 y).2) C I.val)
    (hcover : ∀ a : S, ((route a).intervalList L M K h).toFinset ⊆ intervals)
    (hC : ∀ x ∈ C, (z.2 x).1 = true)
    (hs : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d)
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (ref : Port d) (root : Site d) (scale : ℕ) (hroot : root ∈ CutVolume.cellSites 0 B)
    (hwindow : ∀ I ∈ intervals, ∀ n ≤ I.gap,
      cellWithin (4*scale) (gridCellIndex B (I.site n)) 0)
    (corner : Site d) (W : ℕ) (hstart : ∀ I ∈ intervals, I.start ∈ CutVolume.cellSites corner W) :
    let ω := fun y => (z.2 y).2
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    let u (x : Site d) := groundedChartValue A f (.inl (x,ref))
    (∑ a : S, ‖u (route a).start - u (route a).finish‖) ≤
      Real.sqrt (finiteGroundedWindow V ω C s f root (groundedComparisonRadius B scale)) *
      Real.sqrt (4 * ∑ v ∈ originalPortWindow corner W,
        (routeUseCount S (selectedOriginalPortUse (B := B) L M K h (v.1,v.2,true)) z)^2) := by
  intro ω A u
  let F := (Finset.univ : Finset intervals).biUnion fun I => (cert I).labels
  have hF (I : intervals) : (cert I).labels ⊆ F :=
    fun j hj => Finset.mem_biUnion.mpr ⟨I,Finset.mem_univ I,hj⟩
  refine (selectedRouteFamily_grounded_cauchy L M K h S route intervals cert hcover hC hs s f hf ref
    F hF).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (selectedIntervalLabels_energy_le L M K h
    intervals cert s f root scale hroot hwindow))
    (Real.sqrt_le_sqrt (selectedCutJumpLoad_sq_le_window L M K h z S intervals cert corner W hstart))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end LorentzMirror.Homogenization

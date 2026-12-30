import LorentzMirror.Homogenization.RareRoot.SelectedRouteWindowReplay
import LorentzMirror.Homogenization.RareRoot.SelectedRouteGroundedComparison

open LorentzMirror.Moments LorentzMirror.Retention
open scoped Classical

namespace LorentzMirror.Homogenization

variable {d b B : ℕ} [NeZero B] [NeZero b]

/-- The fixed selected word and its endpoints in the original deeply
retained geometry. -/
structure SelectedRouteComparison (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (link : Site d × Fin d) where
  word : OriginalRouteWord d
  chosen : selectOriginalAnchorRoute (B := B) L M K h z link.1 link.2 = some word
  radius : ℕ
  start : Site d
  finish : Site d
  valid : originalRouteEligible (B := B) L M K h z link.1 radius start finish word

variable (L M K h : ℝ) {z : AnchorGeometrySample b d}

noncomputable def SelectedRouteComparison.intervalList {link : Site d × Fin d}
    (p : SelectedRouteComparison (B := B) L M K h z link) :
    List (OriginalAxialInterval (fun y => (z.2 y).1)) :=
  p.word.attach.map fun a => originalRouteLetterInterval L M K h (p.valid.2.2 a.val a.property)

theorem SelectedRouteComparison.intervalList_nodup {link : Site d × Fin d}
    (p : SelectedRouteComparison (B := B) L M K h z link) :
    (p.intervalList L M K h).Nodup := by
  have he : (p.intervalList L M K h).map OriginalAxialInterval.left =
      p.word.map (OriginalRouteLetter.firstPort (gridCellCorner B link.1)) := by
    unfold SelectedRouteComparison.intervalList
    rw [List.map_map]
    calc
      _ = p.word.attach.map (fun a => OriginalRouteLetter.firstPort (gridCellCorner B link.1) a.val) := by
        apply List.map_congr_left
        intro a _
        exact originalRouteLetterInterval_left L M K h (p.valid.2.2 a.val a.property)
      _ = _ := List.attach_map_val
  exact List.Nodup.of_map OriginalAxialInterval.left
    (he.symm ▸ originalRouteEligible_firstPorts_nodup L M K h p.valid)

theorem SelectedRouteComparison.portUse_of_mem_intervalList {link : Site d × Fin d}
    (p : SelectedRouteComparison (B := B) L M K h z link)
    (I : OriginalAxialInterval (fun y => (z.2 y).1)) (hI : I ∈ p.intervalList L M K h) :
    z ∈ selectedOriginalPortUse (B := B) L M K h I.left link := by
  obtain ⟨a,_,he⟩ := List.mem_map.mp hI
  exact ⟨p.word,p.chosen,a.val,a.property,
    (originalRouteLetterInterval_left L M K h (p.valid.2.2 a.val a.property)).symm.trans
      (congrArg OriginalAxialInterval.left he)⟩

variable {V : CutVolume d} {C : Finset (Site d)}

/-- A whole family of original selected anchor comparisons is charged
to the actual finite jump loads. Each interval is counted once per
selected simple route before replaying its interruptions. -/
theorem selectedRouteFamily_grounded_variation_le
    (starts : Finset (Site d × Fin d)) (route : ∀ a : starts,
      SelectedRouteComparison (B := B) L M K h z a.val)
    (intervals : Finset (OriginalAxialInterval (fun y => (z.2 y).1)))
    (cert : ∀ I : intervals, AxialIntervalInVolume V (fun y => (z.2 y).2) C I.val)
    (hcover : ∀ a : starts, ((route a).intervalList L M K h).toFinset ⊆ intervals)
    (hC : ∀ x ∈ C, (z.2 x).1 = true)
    (hs : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d)
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (ref : Port d) :
    let ω := fun y => (z.2 y).2
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    let u (x : Site d) := groundedChartValue A f (.inl (x,ref))
    let δ := unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f)
    (∑ a : starts, ‖u (route a).start - u (route a).finish‖) ≤
      ∑ e, δ e * selectedCutJumpLoad (B := B) L M K h z starts intervals cert e := by
  intro ω A u δ
  let Ilist (a : starts) := (route a).intervalList L M K h
  let cp (I : intervals) := ∑ e ∈ (cert I).labels, δ e
  have hstep (a : starts) :
      ‖u (route a).start - u (route a).finish‖ ≤
        ∑ I : intervals, if z ∈ selectedOriginalPortUse (B := B) L M K h I.val.left a.val then cp I else 0 := by
    let p := route a
    let S := (Ilist a).toFinset
    let put (I : S) : intervals := ⟨I.val,hcover a I.property⟩
    have hinj : Function.Injective put := fun _ _ hh => Subtype.ext
      (congrArg (fun I : intervals => I.val) hh)
    let g (l : {l // l ∈ p.word}) : OriginalAxialInterval (fun y => (z.2 y).1) :=
      originalRouteLetterInterval L M K h (p.valid.2.2 l.val l.property)
    have hmem (l : {l // l ∈ p.word}) : g l ∈ S :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,List.mem_attach _ _,rfl⟩)
    let c (l : {l // l ∈ p.word}) := cert (put ⟨g l,hmem l⟩)
    let value (I : OriginalAxialInterval (fun y => (z.2 y).1)) : ℝ :=
      if hI : I ∈ S then cp (put ⟨I,hI⟩) else 0
    have hpath := originalRoute_grounded_norm_le L M K h p.valid V C c hC hs s f hf ref
    change ‖u p.start - u p.finish‖ ≤ (p.word.attach.map (fun l => cp (put ⟨g l,hmem l⟩))).sum at hpath
    have hcost : (p.word.attach.map (fun l => cp (put ⟨g l,hmem l⟩))).sum = ∑ I ∈ S, value I := by
      rw [List.sum_toFinset value (p.intervalList_nodup L M K h)]
      change (p.word.attach.map (fun l => cp (put ⟨g l,hmem l⟩))).sum =
        ((p.word.attach.map g).map value).sum
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro l _
      simp [value,hmem l]
    refine (hpath.trans_eq hcost).trans ?_
    have hsum : (∑ I ∈ S, value I) =
        ∑ I : S, (if z ∈ selectedOriginalPortUse (B := B) L M K h (put I).val.left a.val then cp (put I) else 0) := by
      rw [← Finset.sum_coe_sort S value]
      apply Finset.sum_congr rfl
      intro I _
      have hu := p.portUse_of_mem_intervalList L M K h I.val (List.mem_toFinset.mp I.property)
      simp [value,I.property,show (put I).val = I.val from rfl,hu]
    rw [hsum]
    let F (I : intervals) := if z ∈ selectedOriginalPortUse (B := B) L M K h I.val.left a.val
      then cp I else 0
    change (∑ I : S, F (put I)) ≤ ∑ I : intervals, F I
    calc
      _ = ∑ I ∈ Finset.univ.image put, F I := (Finset.sum_image fun a _ b _ h => hinj h).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun I _ _ => by
        unfold F
        split
        · exact Finset.sum_nonneg fun e _ => by
            change 0 ≤ unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f) e
            induction e using Sym2.inductionOn with
            | _ a b => simp [unorderedJumpNorm]
        · exact le_rfl
  refine (Finset.sum_le_sum fun a _ => hstep a).trans_eq ?_
  let uses (I : intervals) := selectedOriginalPortUse (B := B) (b := b) L M K h I.val.left
  calc
    _ = ∑ I : intervals, ∑ a : starts, if z ∈ uses I a.val then cp I else 0 := Finset.sum_comm
    _ = ∑ I : intervals, cp I * routeUseCount starts (uses I) z := by
      apply Finset.sum_congr rfl
      intro I _
      rw [routeUseCount,Finset.mul_sum]
      rw [Finset.sum_coe_sort starts (fun a => if z ∈ uses I a then cp I else 0)]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases h : z ∈ uses I a <;> simp [Set.indicator_apply,h]
    _ = ∑ I : intervals, ∑ e, if e ∈ (cert I).labels then
          δ e * routeUseCount starts (uses I) z else 0 := by
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.sum_mul, ← Finset.sum_filter]
      simp
    _ = ∑ e, ∑ I : intervals, if e ∈ (cert I).labels then
          δ e * routeUseCount starts (uses I) z else 0 := Finset.sum_comm
    _ = _ := by
      unfold selectedCutJumpLoad
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      by_cases h : e ∈ (cert I).labels <;> simp [h,uses]

/-- Only post-cut labels supplied by the actually used original
intervals contribute to the whole-family bound. Thus the energy factor
can be restricted to their physical observations, while the load
factor uses the proved uniform second moment bound. -/
theorem selectedRouteFamily_grounded_cauchy
    (starts : Finset (Site d × Fin d)) (route : ∀ a : starts,
      SelectedRouteComparison (B := B) L M K h z a.val)
    (intervals : Finset (OriginalAxialInterval (fun y => (z.2 y).1)))
    (cert : ∀ I : intervals, AxialIntervalInVolume V (fun y => (z.2 y).2) C I.val)
    (hcover : ∀ a : starts, ((route a).intervalList L M K h).toFinset ⊆ intervals)
    (hC : ∀ x ∈ C, (z.2 x).1 = true)
    (hs : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d)
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (ref : Port d) (F : Finset (Sym2 (V.Jump (fun y => (z.2 y).2) C)))
    (hF : ∀ I : intervals, (cert I).labels ⊆ F) :
    let ω := fun y => (z.2 y).2
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    let u (x : Site d) := groundedChartValue A f (.inl (x,ref))
    let δ := unorderedJumpNorm V ω C (groundedPhysicalHarmonicWalk V ω C s f)
    (∑ a : starts, ‖u (route a).start - u (route a).finish‖) ≤
      Real.sqrt (∑ e ∈ F, δ e ^ 2) *
        Real.sqrt (∑ e, selectedCutJumpLoad (B := B) L M K h z starts intervals cert e ^ 2) := by
  intro ω A u δ
  let N := selectedCutJumpLoad (B := B) L M K h z starts intervals cert
  have hzero (e : Sym2 (V.Jump ω C)) (he : e ∉ F) : N e = 0 := by
    unfold N selectedCutJumpLoad
    refine Finset.sum_eq_zero fun I _ => if_neg fun hI => he (hF I hI)
  calc
    _ ≤ ∑ e, δ e * N e :=
      selectedRouteFamily_grounded_variation_le L M K h starts route intervals cert hcover hC hs s f hf ref
    _ = ∑ e ∈ F, δ e * N e := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun e _ he => by rw [hzero e he,mul_zero]
    _ ≤ Real.sqrt (∑ e ∈ F, δ e ^ 2) * Real.sqrt (∑ e ∈ F, N e ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt F δ N
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => sq_nonneg _

end LorentzMirror.Homogenization

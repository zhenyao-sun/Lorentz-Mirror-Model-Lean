import LorentzMirror.Escape.Retention.ClippedLatePrefixFamilies

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem prefixMass_append_local (K : List (Port d) → Port d → ℝ) (h u v : List (Port d)) :
    probePrefixMass K h (u++v) = probePrefixMass K h u * probePrefixMass K (u.reverse++h) v := by
  induction u generalizing h with
  | nil => simp [probePrefixMass]
  | cons a u ih => simp [probePrefixMass,ih,List.reverse_cons,List.append_assoc,mul_assoc]

private theorem prefixMass_pos_left (K : List (Port d) → Port d → ℝ)
    (hK : ∀ h a, 0 ≤ K h a) (u v : List (Port d)) (h : 0 < probePrefixMass K [] (u++v)) :
    0 < probePrefixMass K [] u := by
  rw [prefixMass_append_local] at h
  exact pos_of_mul_pos_left h (probePrefixMass_nonneg K hK _ _)

private theorem prefixMass_pos_under_fresh (K P : List (Port d) → Port d → ℝ)
    (hK : ∀ h a, 0 ≤ K h a) (hKP : ∀ h a, K h a ≤ P h a)
    (h w : List (Port d)) (hw : 0 < probePrefixMass K h w) :
    0 < probePrefixMass P h w := by
  have hP (h a) := (hK h a).trans (hKP h a)
  induction w generalizing h with
  | nil => exact zero_lt_one
  | cons a w ih =>
      have h : 0 < K h a*probePrefixMass K (a::h) w := hw
      have hk := pos_of_mul_pos_left h (probePrefixMass_nonneg K hK _ _)
      have hp := ih _ (pos_of_mul_pos_right h (hK _ _))
      exact mul_pos (hk.trans_le (hKP _ _)) hp

private theorem selected_of_positive_late_prefix {k : ℕ}
    (x : FlightVelocity width) (desired : Fin (k+1) ↪ Fin d) (N R : ℕ)
    (P : List (Port d) → Port d → ℝ) (stop : List (Port d) → Prop)
    (hstop : ∀ u : ProbeWords d R, ¬selectedProbeWord x.2 u.ports N desired →
      report.exteriorLinks.wordArrival u.ports x ≠ none → stop u.ports.reverse)
    (w : List (Port d)) (hw : R < w.length)
    (hlive : report.exteriorLinks.wordArrival w x ≠ none)
    (hpos : 0 < probePrefixMass (probeSafeKernel P stop) [] w) :
    selectedProbeWord x.2 (w.take R) N desired := by
  have htake : (w.take R).length = R := by simp [Nat.min_eq_left (Nat.le_of_lt hw)]
  let u : ProbeWords d R := cast (congrArg (ProbeWords d) htake) (ProbeWords.ofPorts (w.take R))
  have hu : u.ports = w.take R := by
    unfold u
    rw [ProbeWords.ports_cast htake,ProbeWords.ports_ofPorts]
  by_contra! hsel
  have hs : stop u.ports.reverse := by
    refine hstop u (by simpa only [hu] using hsel) ?_
    intro he
    apply hlive
    rw [← List.take_append_drop R w,report.wordArrival_append_tape,← hu,he,Option.bind_none]
  have hdrop : w.drop R ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp at hh
    omega
  rw [← List.take_append_drop R w,prefixMass_append_local,← hu,List.append_nil] at hpos
  cases he : w.drop R with
  | nil => exact (hdrop he).elim
  | cons b v => simp [he,probePrefixMass,probeSafeKernel,hs] at hpos

/-- The actual in-probe residual is covered by the late disclosed
sites and the paid pivot prefixes, after its earlier selection
gate has been applied. Each source prefix is counted once. -/
theorem clippedOneProbeResidual_prefix_family_le
    (origin : I → Site d) (B R : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i =
          origin a.1.1 i+3*(B : ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C F M : ℕ) (hC : ∀ j i, C+1 ≤ width j i) (hRC : R+C ≤ B)
    (j : I) (x : FlightVelocity width)
    (hx : x.1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {k : ℕ} (desired : Fin (k+1) ↪ Fin d) (N : ℕ)
    (known : Finset (Site d)) (record : known → Matching d)
    (prior : Finset (FlightVelocity width))
    (rows : Finset (ClippedProbeRow (d := d) width)) (sites : Finset (Σ j, ClippedGrid (width j)))
    (old : Finset (Σ j, ClippedGrid (width j))) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start := some (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p start
    let extra := report.clippedOneProbeExtra C F N R x desired known prior rows sites
    let stop h := physicalProbeUnsafeCost report.exteriorLinks physical start known record h = 1 ∨ extra h
    let K := probeSafeKernel P stop
    let S := (Finset.range M).biUnion fun t => report.selectedOldPrefixFamily x desired N R t old ∪
      report.selectedPivotPrefixFamily x desired N R t
    (∀ a : Σ j, ClippedGrid (width j), physical a ∈ known → a ∈ old) →
    (∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites) →
    (∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior, physical u.1 = physical a) →
    (∑ n ∈ Finset.range M, probePayoff K (fun h =>
      @ite ℝ (report.clippedOneProbeResidual x known record prior h ∧
        ¬report.protectedProbeReject C F x rows sites h) (Classical.propDecidable _) 1 0) n []) ≤
      ∑ w ∈ S, report.exteriorLinks.wordPayoff p (fun _ => 1) w x := by
  intro physical start P extra stop K S hold hmarked hprior
  let bad h := report.clippedOneProbeResidual x known record prior h ∧
      ¬report.protectedProbeReject C F x rows sites h
  have hP := physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start
  have hm (h : List (Port d)) : ∑ b, P h b ≤ 1 := by
    unfold P physicalProbeFreshKernel
    cases (physicalProbeReplay report.exteriorLinks physical start h).2 with
    | none => simp
    | some a => simpa using (freshScatter_row_sum p a.2).le
  have hK (h : List (Port d)) (b : Port d) : 0 ≤ K h b := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact hP _ _
  have hKP (h : List (Port d)) (b : Port d) : K h b ≤ P h b := by
    unfold K probeSafeKernel
    split
    · exact hP _ _
    · rfl
  have hbad (h : List (Port d)) (hb : bad h) : stop h := by
    rcases hb.1 with hunsafe | ⟨a,ha,hknown,hmissing⟩
    · exact Or.inl hunsafe
    · exact Or.inr (Or.inr ⟨a,ha,Or.inr ⟨hknown,hmissing⟩⟩)
  have hgate (u : ProbeWords d R) := report.clippedOneProbeStop_rejects_selection C F N R x desired
    known prior rows sites u
  have hcover (w : List (Port d)) (hw : w.length < M)
      (hpos : 0 < probePrefixMass K [] w) (hb : bad (w.reverse++[])) :
      ∃ u ∈ S, u <+: w := by
    rw [List.append_nil] at hb
    have hlive : report.exteriorLinks.wordArrival w x ≠ none := by
      intro he
      have hre := (report.comparisonReplay_eq_wordVisits physical x w.reverse).1
      rw [List.reverse_reverse,he] at hre
      have hn : (physicalProbeReplay report.exteriorLinks physical start w.reverse).2 = none := by
        cases hh : (physicalProbeReplay report.exteriorLinks physical start w.reverse).2 with
        | none => rfl
        | some a =>
            change (physicalProbeReplay report.exteriorLinks physical start w.reverse).2.map _ = none at hre
            rw [hh] at hre
            contradiction
      rcases hb.1 with hunsafe | ⟨a,ha,_,_⟩
      · change physicalProbeUnsafeCost report.exteriorLinks physical start known record w.reverse = 1 at hunsafe
        simp [physicalProbeUnsafeCost,hn] at hunsafe
      · change (physicalProbeReplay report.exteriorLinks physical start w.reverse).2 = some a at ha
        rw [hn] at ha
        contradiction
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hlive
    have hm := prefixMass_pos_under_fresh K P hK hKP [] w hpos
    rw [report.comparisonFreshPrefixMass_of_live physical p start [] w x y rfl hy] at hm
    have hs := report.clippedOneProbeResidual_late_source origin B R hface hgeom hlink C F hC hRC j x
      w.reverse hx (by simpa using hm) known record prior rows sites hb.2 hb.1 hmarked hprior
    simp only [List.reverse_reverse,List.length_reverse] at hs
    have hgate' (u : ProbeWords d R) (hr : ¬selectedProbeWord x.2 u.ports N desired)
        (hlu : report.exteriorLinks.wordArrival u.ports x ≠ none) : stop u.ports.reverse :=
      Or.inr (hgate u hr hlu)
    rcases hs with ⟨z,hz,hl,hk⟩ | ⟨r,u,v,he,harr,hR,ht,hpivot⟩
    · let t := w.length-R
      have hsel := report.selected_of_positive_late_prefix x desired N R P stop hgate' w hl hlive hpos
      refine ⟨w,Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by dsimp [t]; omega),
        Finset.mem_union_left _ (report.selectedOldPrefixFamily_mem x desired N R t old w
          (by dsimp [t]; omega) hsel z hz (hold _ hk))⟩,⟨[],by simp⟩⟩
    · let q := u++[r.departure]
      have hq : w = q++v := by simp [q,he,List.append_assoc]
      have hmov : report.exteriorLinks.move (r.arrival.1,r.departure) ≠ none := by
        intro hnone
        apply hlive
        rw [he,report.wordArrival_append_tape,harr]
        simp [wordArrival,hnone]
      have hqlive : report.exteriorLinks.wordArrival q x ≠ none := by
        intro hnone
        apply hlive
        rw [hq,report.wordArrival_append_tape,hnone,Option.bind_none]
      have hqpos : 0 < probePrefixMass K [] q := by
        rw [hq] at hpos
        exact prefixMass_pos_left K hK q v hpos
      have hlen : R < q.length := by simp [q]; omega
      have hsel := report.selected_of_positive_late_prefix x desired N R P stop hgate' q hlen hqlive hqpos
      have htake : q.take R = u.take R := by
        unfold q
        simp [List.take_append_of_le_length hR]
      let t := u.length-R
      refine ⟨q,Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by rw [he] at hw; simp at hw; dsimp [t]; omega),
        Finset.mem_union_right _ (report.selectedPivotPrefixFamily_mem x desired N R t u
          (by dsimp [t]; omega) (htake ▸ hsel) r.arrival harr hpivot r.departure ht hmov)⟩,⟨v,hq.symm⟩⟩
  have hbound := probeFirstStopClass_le_prefixCover P stop bad hP hm hbad M [] S hcover
  rw [probeCharge_eq_sum_prefix] at hbound
  refine hbound.trans_eq (Finset.sum_congr rfl fun w hw => ?_)
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hw
  have hl : ∃ y, report.exteriorLinks.wordArrival w x = some y := by
    rcases Finset.mem_union.mp ht with he | he
    · exact report.selectedOldPrefixFamily_live x desired N R t old w he
    · exact report.selectedPivotPrefixFamily_live x desired N R t w he
  obtain ⟨y,hy⟩ := hl
  exact report.comparisonFreshPrefixMass_of_live physical p start [] w x y rfl hy


private theorem paidResidualFamily_mass_le {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) (desired : Fin (k+1) ↪ Fin d) (N R M : ℕ)
    (old : Finset (Σ j, ClippedGrid (width j))) :
    (∑ w ∈ (Finset.range M).biUnion (fun t => report.selectedOldPrefixFamily x desired N R t old ∪
      report.selectedPivotPrefixFamily x desired N R t),
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      ∑ t ∈ Finset.range M,
        ((∑ u : ProbeWords d R, ∑ v : ProbeWords d t, if selectedProbeWord x.2 u.ports N desired then
          report.exteriorLinks.wordPayoff p (selectedOldSiteReward old) (u.ports++v.ports) x else 0) +
        (∑ u : ProbeWords d R, ∑ v : ProbeWords d t, if selectedProbeWord x.2 u.ports N desired then
          report.exteriorLinks.wordPayoff p (report.selectedPivotDepartureReward p) (u.ports++v.ports) x else 0)) := by
  let f w := report.exteriorLinks.wordPayoff p (fun _ => 1) w x
  have hn (w) : 0 ≤ f w := report.exteriorLinks.wordPayoff_nonneg hp _ (fun _ => zero_le_one) w x
  refine (sum_biUnion_le_of_nonneg (Finset.range M) _ f hn).trans ?_
  apply Finset.sum_le_sum
  intro t _
  let oldF := report.selectedOldPrefixFamily x desired N R t old
  let pivotF := report.selectedPivotPrefixFamily x desired N R t
  have he : oldF ∪ pivotF = oldF ∪ (pivotF \ oldF) := by ext; simp
  have hdis : Disjoint oldF (pivotF \ oldF) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
  change (∑ w ∈ oldF ∪ pivotF, f w) ≤ _
  rw [he,Finset.sum_union hdis]
  refine add_le_add (report.selectedOldPrefixFamily_mass_le hp x desired N R t old) ?_
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun b _ _ => hn b)).trans
    (report.selectedPivotPrefixFamily_mass_le hp x desired N R t)

/-- The normalized available-box average of every actual late
residual is bounded by the normalized original selected word
payoffs for its old-site and paid pivot sources. -/
theorem clippedOneProbeResidual_available_le
    (origin : I → Site d) (B R : ℕ)
    (hface : ∀ {a y : FlightVelocity width}, report.link a = some y →
      ∃ i, unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i ∨
        unionPhysicalSite (lower := lower) (positive := positive) a.1 i = origin a.1.1 i+3*(B : ℤ)-1)
    (hgeom : Function.Injective (fun a : Σ j, ClippedGrid (width j) =>
      clippedSite (lower a.1) (positive a.1) a.2))
    (hlink : ∀ a, report.link a ≠ some a)
    (C F M : ℕ) (hC : ∀ j i, C+1 ≤ width j i) (hRC : R+C ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {k : ℕ} (available : Finset I)
    (axis : I → Fin k ⊕ Bool ≃ Fin d) (N : ℕ)
    (x : I → Fin B × Fin B → FlightVelocity width)
    (hx : ∀ j ∈ available, ∀ u, (x j u).1 ∈ earlyEnvelope (lower := lower) (positive := positive) origin B j 0)
    (known : Finset (Site d)) (record : known → Matching d)
    (prior : I → Finset (FlightVelocity width))
    (rows : I → Finset (ClippedProbeRow (d := d) width)) (sites : I → Finset (Σ j, ClippedGrid (width j)))
    (old : Finset (Σ j, ClippedGrid (width j))) :
    let physical (a : Σ j, ClippedGrid (width j)) := clippedSite (lower a.1) (positive a.1) a.2
    let start j u := some ((x j u).1,(x j u).2.opposite)
    let stop j u h := physicalProbeUnsafeCost report.exteriorLinks physical (start j u) known record h = 1 ∨
      report.clippedOneProbeExtra C F N R (x j u) (PlaneProbeSchedule.desiredAxes (axis j)) known
        (prior j) (rows j) (sites j) h
    (∀ a : Σ j, ClippedGrid (width j), physical a ∈ known → a ∈ old) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → ∀ hk : physical a ∈ known,
      record ⟨physical a,hk⟩ ≠ Matching.straight d → a ∈ sites j) →
    (∀ j ∈ available, ∀ a : Σ j, ClippedGrid (width j), a.1 = j → physical a ∈ known →
      ∃ u ∈ prior j, physical u.1 = physical a) →
    (∑ j ∈ available, (1/(available.card : ℝ)) * ∑ u, (1/(B : ℝ)^2) *
      ∑ t ∈ Finset.range M, probePayoff
        (probeSafeKernel (physicalProbeFreshKernel report.exteriorLinks physical p (start j u)) (stop j u))
        (fun h => @ite ℝ (report.clippedOneProbeResidual (x j u) known record (prior j) h ∧
          ¬report.protectedProbeReject C F (x j u) (rows j) (sites j) h) (Classical.propDecidable _) 1 0) t []) ≤
    (∑ t ∈ Finset.range M, report.selectedAvailableWeightedPayoff p available axis N R t x
      (selectedOldSiteReward old)) +
    (∑ t ∈ Finset.range M, report.selectedAvailableWeightedPayoff p available axis N R t x
      (report.selectedPivotDepartureReward p)) := by
  intro physical start stop hold hmarked hprior
  let f (j : I) (u : Fin B × Fin B) (t : ℕ) := ∑ a : ProbeWords d R, ∑ b : ProbeWords d t,
    if selectedProbeWord (x j u).2 a.ports N (PlaneProbeSchedule.desiredAxes (axis j)) then
      report.exteriorLinks.wordPayoff p (selectedOldSiteReward old) (a.ports++b.ports) (x j u) else 0
  let g (j : I) (u : Fin B × Fin B) (t : ℕ) := ∑ a : ProbeWords d R, ∑ b : ProbeWords d t,
    if selectedProbeWord (x j u).2 a.ports N (PlaneProbeSchedule.desiredAxes (axis j)) then
      report.exteriorLinks.wordPayoff p (report.selectedPivotDepartureReward p) (a.ports++b.ports) (x j u) else 0
  calc
    _ ≤ ∑ j ∈ available, (1/(available.card : ℝ)) * ∑ u, (1/(B : ℝ)^2) *
        ∑ t ∈ Finset.range M, (f j u t+g j u t) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (report.clippedOneProbeResidual_prefix_family_le origin B R hface hgeom hlink C F M hC hRC
        j (x j u) (hx j hj u) hp (PlaneProbeSchedule.desiredAxes (axis j)) N known record
        (prior j) (rows j) (sites j) old hold (hmarked j hj) (hprior j hj)).trans
        (report.paidResidualFamily_mass_le hp (x j u) (PlaneProbeSchedule.desiredAxes (axis j)) N R M old)
    _ = _ := by
      unfold selectedAvailableWeightedPayoff
      change _ = (∑ t ∈ Finset.range M, ∑ j ∈ available, (1/(available.card : ℝ)) *
        ∑ u, (1/(B : ℝ)^2)*f j u t) + ∑ t ∈ Finset.range M, ∑ j ∈ available,
        (1/(available.card : ℝ)) * ∑ u, (1/(B : ℝ)^2)*g j u t
      rw [← Finset.sum_add_distrib]
      simp only [Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_comm (s := Finset.range M) (t := available)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end LorentzMirror.Retention.ClippedUnionExterior

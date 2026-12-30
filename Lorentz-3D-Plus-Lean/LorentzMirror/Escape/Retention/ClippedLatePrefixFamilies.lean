import LorentzMirror.Escape.Retention.ClippedOneProbeMixture
import LorentzMirror.Escape.Retention.ClippedPhysicalBlockedFamily

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem mark_source_word_mass {p : ℝ} (x y : FlightVelocity width)
    (w : List (Port d)) (hy : report.exteriorLinks.wordArrival w x = some y)
    (old : Finset (Σ j, ClippedGrid (width j))) (h : y.1 ∈ old) :
    report.exteriorLinks.wordPayoff p (fun _ => 1) w x =
      report.exteriorLinks.wordPayoff p (selectedOldSiteReward old) w x := by
  conv_rhs => rw [report.wordPayoff_factor_at_arrival _ _ _ _ _ hy]
  simp [selectedOldSiteReward,h]

/-- Old-hit prefixes grouped by their deterministic late clock. -/
noncomputable def selectedOldPrefixFamily {k : ℕ} (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) (old : Finset (Σ j, ClippedGrid (width j))) :
    Finset (List (Port d)) := by
  classical
  exact ((Finset.univ : Finset (ProbeWords d R × ProbeWords d t)).filter fun uv =>
    selectedProbeWord x.2 uv.1.ports N desired ∧
      ∃ y, report.exteriorLinks.wordArrival (uv.1.ports++uv.2.ports) x = some y ∧ y.1 ∈ old).image
    fun uv => uv.1.ports++uv.2.ports

/-- The paid pivot source includes the actual transverse decision
at the pivot, before the subsequent short flight can revisit it. -/
noncomputable def selectedPivotPrefixFamily {k : ℕ} (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) : Finset (List (Port d)) := by
  classical
  exact ((Finset.univ : Finset (ProbeWords d R × ProbeWords d t × Port d)).filter fun q =>
    selectedProbeWord x.2 q.1.ports N desired ∧
      ∃ y, report.exteriorLinks.wordArrival (q.1.ports++q.2.1.ports) x = some y ∧
        report.transversePivot y.1 ∧ q.2.2.1 ≠ y.2.1 ∧ report.exteriorLinks.move (y.1,q.2.2) ≠ none).image
    fun q => q.1.ports++q.2.1.ports++[q.2.2]

private theorem appendProbeWords_inj (R t : ℕ) :
    Function.Injective (fun uv : ProbeWords d R × ProbeWords d t => uv.1.ports++uv.2.ports) := by
  intro a b h
  have h₁ : a.1.ports = b.1.ports := by simpa using congrArg (List.take R) h
  have h₂ : a.2.ports = b.2.ports := by simpa using congrArg (List.drop R) h
  exact Prod.ext (ProbeWords.ports_injective h₁) (ProbeWords.ports_injective h₂)

private theorem appendPivotWords_inj (R t : ℕ) :
    Function.Injective (fun q : ProbeWords d R × ProbeWords d t × Port d =>
      q.1.ports++q.2.1.ports++[q.2.2]) := by
  intro a b h
  have hab : a.2.2 = b.2.2 := by
    have he := congrArg List.getLast? h
    simpa using he
  have hc : a.1.ports++a.2.1.ports = b.1.ports++b.2.1.ports := by
    simpa using congrArg List.dropLast h
  have he : (a.1,a.2.1) = (b.1,b.2.1) := appendProbeWords_inj (d := d) R t hc
  exact Prod.ext (Prod.mk.inj he).1 (Prod.ext (Prod.mk.inj he).2 hab)

/-- The finite old-hit family pays exactly the selected live-hit
word masses at that late clock. -/
theorem selectedOldPrefixFamily_mass_le {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ)
    (old : Finset (Σ j, ClippedGrid (width j))) :
    (∑ w ∈ report.selectedOldPrefixFamily x desired N R t old,
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      ∑ u : ProbeWords d R, ∑ v : ProbeWords d t,
        if selectedProbeWord x.2 u.ports N desired then
          report.exteriorLinks.wordPayoff p (selectedOldSiteReward old) (u.ports++v.ports) x else 0 := by
  classical
  unfold selectedOldPrefixFamily
  rw [Finset.sum_image (fun _ _ _ _ he => appendProbeWords_inj R t he),Finset.sum_filter]
  conv_rhs => rw [← Fintype.sum_prod_type (α₁ := ProbeWords d R) (α₂ := ProbeWords d t)
    (f := fun q => if selectedProbeWord x.2 q.1.ports N desired then
      report.exteriorLinks.wordPayoff p (selectedOldSiteReward old) (q.1.ports++q.2.ports) x else 0)]
  apply Finset.sum_le_sum
  intro uv _
  split
  · rename_i hs
    obtain ⟨hsel,y,hy,hold⟩ := hs
    rw [if_pos hsel]
    exact (report.mark_source_word_mass x y _ hy old hold).le
  · split
    · exact report.exteriorLinks.wordPayoff_nonneg hp _ (fun a => by simp [selectedOldSiteReward]; split <;> norm_num) _ _
    · exact le_rfl

/-- The finite pivot-prefix family retains the one-decision
transverse weight at the actual late source. -/
theorem selectedPivotPrefixFamily_mass_le {k : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (x : FlightVelocity width) (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) :
    (∑ w ∈ report.selectedPivotPrefixFamily x desired N R t,
      report.exteriorLinks.wordPayoff p (fun _ => 1) w x) ≤
      ∑ u : ProbeWords d R, ∑ v : ProbeWords d t,
        if selectedProbeWord x.2 u.ports N desired then
          report.exteriorLinks.wordPayoff p (report.selectedPivotDepartureReward p) (u.ports++v.ports) x else 0 := by
  classical
  unfold selectedPivotPrefixFamily
  rw [Finset.sum_image (fun _ _ _ _ he => appendPivotWords_inj R t he),Finset.sum_filter,
    Fintype.sum_prod_type (α₁ := ProbeWords d R) (α₂ := ProbeWords d t × Port d)]
  apply Finset.sum_le_sum
  intro u _
  rw [Fintype.sum_prod_type (α₁ := ProbeWords d t) (α₂ := Port d)]
  apply Finset.sum_le_sum
  intro v _
  by_cases hsel : selectedProbeWord x.2 u.ports N desired
  · rw [if_pos hsel]
    conv_rhs =>
      rw [show report.selectedPivotDepartureReward p =
        (fun a => ∑ b : Port d, if report.transversePivot a.1 ∧ b.1 ≠ a.2.1 then
          report.exteriorLinks.wordPayoff p (fun _ => 1) [b] a else 0) from
        funext (report.selectedPivotDepartureReward_eq_word_sum p)]
    rw [show report.exteriorLinks.wordPayoff p
        (fun a => ∑ b : Port d, if report.transversePivot a.1 ∧ b.1 ≠ a.2.1 then
          report.exteriorLinks.wordPayoff p (fun _ => 1) [b] a else 0) (u.ports++v.ports) x =
        ∑ b : Port d, report.exteriorLinks.wordPayoff p
          (fun a => if report.transversePivot a.1 ∧ b.1 ≠ a.2.1 then
            report.exteriorLinks.wordPayoff p (fun _ => 1) [b] a else 0) (u.ports++v.ports) x from
      ?_]
    · refine Finset.sum_le_sum fun b _ => ?_
      split
      · rename_i hh
        obtain ⟨_,y,hy,hpivot,hturn,hlive⟩ := hh
        conv_lhs => rw [ExteriorLinks.wordPayoff_append,report.wordPayoff_factor_at_arrival _ _ _ _ _ hy]
        conv_rhs => rw [report.wordPayoff_factor_at_arrival _ _ _ _ _ hy]
        simp [hpivot,hturn]
      · exact report.exteriorLinks.wordPayoff_nonneg hp _ (fun a => by
          split
          · exact report.exteriorLinks.wordPayoff_nonneg hp _ (fun _ => zero_le_one) _ _
          · exact le_rfl) _ _
    · -- The fixed prefix acts linearly on its endpoint score.
      generalize hw : (u.ports++v.ports) = w
      clear hw hsel
      let f (b : Port d) (a : FlightVelocity width) :=
        if report.transversePivot a.1 ∧ b.1 ≠ a.2.1 then
          report.exteriorLinks.wordPayoff p (fun _ => 1) [b] a else 0
      change report.exteriorLinks.wordPayoff p (fun a => ∑ b, f b a) w x =
        ∑ b, report.exteriorLinks.wordPayoff p (f b) w x
      induction w generalizing x with
      | nil => rfl
      | cons a w ih =>
          cases hm : report.exteriorLinks.move (x.1,a) with
          | none => simp [wordPayoff,hm]
          | some y =>
              simp only [wordPayoff,hm,Option.elim_some]
              rw [← Finset.mul_sum]
              exact congrArg (fun r => freshScatter p x.2.opposite a * r)
                (ih (y.1,y.2.opposite))
  · simp [hsel]


private theorem split_probe_word (R t : ℕ) (w : List (Port d)) (hw : w.length = R+t) :
    ∃ u : ProbeWords d R, ∃ v : ProbeWords d t,
      u.ports = w.take R ∧ v.ports = w.drop R ∧ w = u.ports++v.ports := by
  have htake : (w.take R).length = R := by simp [hw]
  have hdrop : (w.drop R).length = t := by simp [hw]
  let u : ProbeWords d R := cast (congrArg (ProbeWords d) htake) (ProbeWords.ofPorts (w.take R))
  let v : ProbeWords d t := cast (congrArg (ProbeWords d) hdrop) (ProbeWords.ofPorts (w.drop R))
  have hu : u.ports = w.take R := by unfold u; rw [ProbeWords.ports_cast htake,ProbeWords.ports_ofPorts]
  have hv : v.ports = w.drop R := by unfold v; rw [ProbeWords.ports_cast hdrop,ProbeWords.ports_ofPorts]
  exact ⟨u,v,hu,hv,by rw [hu,hv,List.take_append_drop]⟩

theorem selectedOldPrefixFamily_mem {k : ℕ} (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) (old : Finset (Σ j, ClippedGrid (width j)))
    (w : List (Port d)) (hw : w.length = R+t)
    (hsel : selectedProbeWord x.2 (w.take R) N desired) (y : FlightVelocity width)
    (hy : report.exteriorLinks.wordArrival w x = some y) (hold : y.1 ∈ old) :
    w ∈ report.selectedOldPrefixFamily x desired N R t old := by
  classical
  obtain ⟨u,v,hu,_,he⟩ := split_probe_word R t w hw
  unfold selectedOldPrefixFamily
  refine Finset.mem_image.mpr ⟨(u,v),?_,he.symm⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨by simpa only [hu] using hsel,y,he ▸ hy,hold⟩

theorem selectedPivotPrefixFamily_mem {k : ℕ} (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) (w : List (Port d)) (hw : w.length = R+t)
    (hsel : selectedProbeWord x.2 (w.take R) N desired) (y : FlightVelocity width)
    (hy : report.exteriorLinks.wordArrival w x = some y) (hpivot : report.transversePivot y.1)
    (b : Port d) (hturn : b.1 ≠ y.2.1) (hlive : report.exteriorLinks.move (y.1,b) ≠ none) :
    w++[b] ∈ report.selectedPivotPrefixFamily x desired N R t := by
  classical
  obtain ⟨u,v,hu,_,he⟩ := split_probe_word R t w hw
  unfold selectedPivotPrefixFamily
  refine Finset.mem_image.mpr ⟨(u,v,b),?_,congrArg (fun z => z++[b]) he.symm⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨by simpa only [hu] using hsel,y,he ▸ hy,hpivot,hturn,hlive⟩

/-- Both selected source families consist of live words and can
therefore be charged at their original physical prefix mass. -/
theorem selectedOldPrefixFamily_live {k : ℕ} (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) (old : Finset (Σ j, ClippedGrid (width j)))
    (w : List (Port d)) (hw : w ∈ report.selectedOldPrefixFamily x desired N R t old) :
    ∃ y, report.exteriorLinks.wordArrival w x = some y := by
  classical
  unfold selectedOldPrefixFamily at hw
  obtain ⟨uv,hm,rfl⟩ := Finset.mem_image.mp hw
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hm
  obtain ⟨_,y,hy,_⟩ := hm
  exact ⟨y,hy⟩

theorem selectedPivotPrefixFamily_live {k : ℕ} (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R t : ℕ) (w : List (Port d))
    (hw : w ∈ report.selectedPivotPrefixFamily x desired N R t) :
    ∃ y, report.exteriorLinks.wordArrival w x = some y := by
  classical
  unfold selectedPivotPrefixFamily at hw
  obtain ⟨q,hm,rfl⟩ := Finset.mem_image.mp hw
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hm
  obtain ⟨_,y,hy,_,_,hl⟩ := hm
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hl
  refine ⟨(z.1,z.2.opposite),?_⟩
  rw [report.wordArrival_append_tape,hy,Option.bind_some]
  simp [wordArrival,hz]

end LorentzMirror.Retention.ClippedUnionExterior

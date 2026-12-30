import LorentzMirror.Escape.Retention.ClippedSelectionStop

namespace LorentzMirror.Retention.ClippedUnionExterior

open ExteriorLinks PlaneProbeSchedule
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
variable {lower : I → Site d} {positive : I → Fin d → Bool}
variable (report : ClippedUnionExterior (width := width) lower positive)

private theorem prefixMass_append {A : Type*} [Fintype A] (K : List A → A → ℝ)
    (h u v : List A) :
    probePrefixMass K h (u++v) = probePrefixMass K h u * probePrefixMass K (u.reverse++h) v := by
  induction u generalizing h with
  | nil => simp [probePrefixMass]
  | cons a u ih => simp [probePrefixMass,ih,List.reverse_cons,List.append_assoc,mul_assoc]

private theorem prefixMass_le_fresh {A : Type*} [Fintype A] {K P : List A → A → ℝ}
    (hK : ∀ h a, 0 ≤ K h a) (hKP : ∀ h a, K h a ≤ P h a) (h w : List A) :
    probePrefixMass K h w ≤ probePrefixMass P h w := by
  have hP (h a) := (hK h a).trans (hKP h a)
  induction w generalizing h with
  | nil => exact le_rfl
  | cons a w ih =>
      exact mul_le_mul (hKP _ _) (ih _) (probePrefixMass_nonneg K hK _ _) (hP _ _)

private def probeWordsAppend (R s : ℕ) (u : ProbeWords d R) (v : ProbeWords d s) :
    ProbeWords d (R+s) :=
  cast (congrArg (ProbeWords d) (by simp)) (ProbeWords.ofPorts (u.ports++v.ports))

private theorem probeWordsAppend_ports (R s : ℕ) (u : ProbeWords d R) (v : ProbeWords d s) :
    (probeWordsAppend R s u v).ports = u.ports++v.ports := by simp [probeWordsAppend]

private noncomputable def probeWordsAppendEquiv (R s : ℕ) :
    ProbeWords d R × ProbeWords d s ≃ ProbeWords d (R+s) :=
  Equiv.ofBijective (fun z => probeWordsAppend R s z.1 z.2) (by
    constructor
    · intro a b h
      have he := congrArg ProbeWords.ports h
      simp only [probeWordsAppend_ports] at he
      have hu : a.1.ports = b.1.ports := by
        simpa using congrArg (List.take R) he
      have hv : a.2.ports = b.2.ports := by
        simpa using congrArg (List.drop R) he
      exact Prod.ext (ProbeWords.ports_injective hu) (ProbeWords.ports_injective hv)
    · intro w
      have htake : (w.ports.take R).length = R := by simp
      have hdrop : (w.ports.drop R).length = s := by simp
      let u : ProbeWords d R := cast (congrArg (ProbeWords d) htake) (ProbeWords.ofPorts (w.ports.take R))
      let v : ProbeWords d s := cast (congrArg (ProbeWords d) hdrop) (ProbeWords.ofPorts (w.ports.drop R))
      refine ⟨(u,v),ProbeWords.ports_injective ?_⟩
      simp [u,v,probeWordsAppend_ports])

/-- Every surviving stopped fresh path has passed the fixed-time
selection. The surviving mass is dominated by the unnormalized
selected killed continuation from the original start. -/
theorem comparisonSelectedSurvivors_le {k : ℕ}
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R s : ℕ) (hs : 0 < s)
    (stop : List (Port d) → Prop)
    (hstop : ∀ u : ProbeWords d R, ¬selectedProbeWord x.2 u.ports N desired →
      report.exteriorLinks.wordArrival u.ports x ≠ none → stop u.ports.reverse) :
    let start := some (x.1,x.2.opposite)
    let P := physicalProbeFreshKernel report.exteriorLinks physical p start
    let K := probeSafeKernel P stop
    probePayoff K (fun h => if (physicalProbeReplay report.exteriorLinks physical start h).2 ≠ none
      then (1 : ℝ) else 0) (R+s) [] ≤
      ∑ u : ProbeWords d R, ∑ v : ProbeWords d s,
        if selectedProbeWord x.2 u.ports N desired then
          report.exteriorLinks.wordPayoff p (fun _ => 1) (u.ports++v.ports) x else 0 := by
  intro start P K
  have hK (h : List (Port d)) (a : Port d) : 0 ≤ K h a := by
    unfold K probeSafeKernel
    split
    · exact le_rfl
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
  have hKP (h : List (Port d)) (a : Port d) : K h a ≤ P h a := by
    unfold K probeSafeKernel
    split
    · exact physicalProbeFreshKernel_nonneg report.exteriorLinks physical hp start h a
    · rfl
  rw [probePayoff_eq_prefix_mass_sum,← Fintype.sum_equiv (probeWordsAppendEquiv (d := d) R s) _ _
    (by intro w; rfl),Fintype.sum_prod_type (α₁ := ProbeWords d R) (α₂ := ProbeWords d s)]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  simp only [List.append_nil]
  change probePrefixMass K [] (probeWordsAppend R s u v).ports *
    (if (physicalProbeReplay report.exteriorLinks physical start (probeWordsAppend R s u v).ports.reverse).2 ≠ none then 1 else 0) ≤ _
  rw [probeWordsAppend_ports]
  by_cases hselected : selectedProbeWord x.2 u.ports N desired
  · rw [ite_eq_left hselected]
    split
    · rename_i hlive
      have hr := (report.comparisonReplay_eq_wordVisits physical x (u.ports++v.ports).reverse).1
      rw [List.reverse_reverse] at hr
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hlive
      rw [hy,Option.map_some] at hr
      rw [mul_one,← report.comparisonFreshPrefixMass_of_live physical p start [] _ x _ rfl hr.symm]
      exact prefixMass_le_fresh hK hKP [] _
    · simpa using report.exteriorLinks.wordPayoff_nonneg hp _ (fun _ => zero_le_one) (u.ports++v.ports) x
  · rw [ite_eq_right hselected]
    by_cases hu : report.exteriorLinks.wordArrival u.ports x = none
    · have harr : report.exteriorLinks.wordArrival (u.ports++v.ports) x = none := by
        rw [report.wordArrival_append_tape,hu,Option.bind_none]
      have hr := (report.comparisonReplay_eq_wordVisits physical x (u.ports++v.ports).reverse).1
      rw [List.reverse_reverse,harr] at hr
      have hdead : (physicalProbeReplay report.exteriorLinks physical start (u.ports++v.ports).reverse).2 = none := by
        cases hh : (physicalProbeReplay report.exteriorLinks physical start (u.ports++v.ports).reverse).2 with
        | none => rfl
        | some z =>
            change (physicalProbeReplay report.exteriorLinks physical start (u.ports++v.ports).reverse).2.map _ = none at hr
            rw [hh] at hr
            cases hr
      rw [hdead]
      norm_num
    · rw [prefixMass_append,List.append_nil]
      have hv : v.ports ≠ [] := by
        intro he
        have hz := congrArg List.length he
        simp at hz
        omega
      cases he : v.ports with
      | nil => exact (hv he).elim
      | cons a w => simp [probePrefixMass,K,probeSafeKernel,hstop u hselected hu]


/-- The uniform actual stopped survival payoff is bounded by
the globally normalized selected killed continuation. In
particular, early success is not used to normalize the box mix. -/
theorem comparisonSelectedSurvivors_uniform_le {k B : ℕ}
    (physical : (Σ j, ClippedGrid (width j)) → Site d)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (start : I → Fin B × Fin B → FlightVelocity width)
    (desired : Fin (k+1) ↪ Fin d) (N R s : ℕ) (hs : 0 < s)
    (stop : I → Fin B × Fin B → List (Port d) → Prop)
    (hstop : ∀ j x (u : ProbeWords d R),
      ¬selectedProbeWord (start j x).2 u.ports N desired →
      report.exteriorLinks.wordArrival u.ports (start j x) ≠ none → stop j x u.ports.reverse) :
    (∑ j, (1/(Fintype.card I : ℝ)) * ∑ x, (1/(B : ℝ)^2) *
      probePayoff (probeSafeKernel (physicalProbeFreshKernel report.exteriorLinks physical
        p (some ((start j x).1,(start j x).2.opposite))) (stop j x))
        (fun h => if (physicalProbeReplay report.exteriorLinks physical
          (some ((start j x).1,(start j x).2.opposite)) h).2 ≠ none then (1 : ℝ) else 0) (R+s) []) ≤
    report.selectedBoxWeightedPayoff p desired N R s start (fun _ => 1) := by
  unfold selectedBoxWeightedPayoff
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact report.comparisonSelectedSurvivors_le physical hp (start j x) desired N R s hs _ (hstop j x)

end LorentzMirror.Retention.ClippedUnionExterior

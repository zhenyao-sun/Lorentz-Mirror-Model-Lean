import LorentzMirror.Escape.RootLate.QuantitativeSeedContinuation

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Escape.RootLate

open Retention Coefficient

variable {d : ℕ} {ι : Type*}

private theorem execute_append_survival (site : ι → Site d) (L : ExteriorLinks ι d)
    (η : MarkedEnvironment d) (x : ι × Port d) (pre post : List (Port d)) :
    execute site L η x (pre++post) =
      (execute site L η x pre).bind (fun y => execute site L η y post) := by
  induction pre generalizing x with
  | nil => rfl
  | cons b pre ih =>
    simp only [List.cons_append,execute]
    split
    · cases h : L.move (x.1,b) with
      | none => rfl
      | some y => exact ih y
    · rfl

/-- The frozen survival event uses exact execution, beginning with the
same previously successful cylinder and prescribed departing prefix. -/
def frozenSurvivalEvent (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (n : ℕ) (pre : List (Port d)) :
    Set (MarkedEnvironment d) :=
  {η | η ∈ C.event ∧ ∃ tail : List (Port d), tail.length = n ∧
    (execute site L η start (pre++tail)).isSome = true}

theorem frozenSurvivalEvent_succ (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (n : ℕ) (pre : List (Port d)) :
    frozenSurvivalEvent site L start C (n+1) pre =
      ⋃ b, frozenSurvivalEvent site L start C n (pre++[b]) := by
  ext η
  constructor
  · rintro ⟨hC,tail,hlen,hE⟩
    cases tail with
    | nil => simp at hlen
    | cons b tail =>
      exact Set.mem_iUnion.mpr ⟨b,hC,tail,by simpa using hlen,by simpa [List.append_assoc] using hE⟩
  · intro h
    obtain ⟨b,hC,tail,hlen,hE⟩ := Set.mem_iUnion.mp h
    exact ⟨hC,b::tail,by simp [hlen],by simpa [List.append_assoc] using hE⟩

private theorem frozenSurvivalEvent_zero_record (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (w : List (Port d)) :
    frozenSurvivalEvent site L start C 0 w =
      (routedHistory site L start C w).elim ∅ (fun r => r.2.event) := by
  ext η
  change (_ ∧ ∃ tail : List (Port d), tail.length = 0 ∧ _) ↔ _
  simp only [List.length_eq_zero_iff,exists_eq_left,List.append_nil]
  constructor
  · rintro ⟨hC,he⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp he
    obtain ⟨R,hR,hη⟩ := (routedHistory_event site L start C w y η).mp ⟨hC,hy⟩
    rwa [hR]
  · intro hm
    cases hR : routedHistory site L start C w with
    | none => simp [hR] at hm
    | some r =>
      obtain ⟨y,R⟩ := r
      have hh := (routedHistory_event site L start C w y η).mpr ⟨R,hR,by simpa [hR] using hm⟩
      exact ⟨hh.1,by simp [hh.2]⟩

theorem frozenSurvivalEvent_measurable (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (n : ℕ) (w : List (Port d)) :
    MeasurableSet (frozenSurvivalEvent site L start C n w) := by
  induction n generalizing w with
  | zero =>
    rw [frozenSurvivalEvent_zero_record]
    cases routedHistory site L start C w with
    | none => exact MeasurableSet.empty
    | some r => exact r.2.measurableSet_event
  | succ n ih =>
    rw [frozenSurvivalEvent_succ]
    exact MeasurableSet.iUnion fun b => ih _

private theorem frozenSurvivalEvent_child_disjoint (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (n : ℕ) (w : List (Port d)) :
    Pairwise fun a b => Disjoint (frozenSurvivalEvent site L start C n (w++[a]))
      (frozenSurvivalEvent site L start C n (w++[b])) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro η ⟨_,v,_,hv⟩ ⟨_,u,_,hu⟩
  have hchosen (b : Port d) (tail : List (Port d))
      (ht : (execute site L η start ((w++[b])++tail)).isSome = true) :
      ∃ y, execute site L η start w = some y ∧ (η (site y.1)).2 y.2 = b := by
    rw [List.append_assoc,execute_append_survival] at ht
    cases hw : execute site L η start w with
    | none => simp [hw] at ht
    | some y =>
      refine ⟨y,rfl,?_⟩
      by_contra hn
      simp [hw,execute,hn] at ht
  obtain ⟨x,hx,ha⟩ := hchosen a v hv
  obtain ⟨y,hy,hb⟩ := hchosen b u hu
  rw [hx,Option.some.injEq] at hy
  subst y
  exact hab (ha.symm.trans hb)

/-- The unnormalized frozen payoff is exactly the mass of actual
survival from that successful seed cylinder. -/
theorem frozenSurvivalEvent_toReal (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (n : ℕ) (w : List (Port d)) :
    (Coefficient.markedEnvironmentLaw d p (frozenSurvivalEvent site L start C n w)).toReal =
      frozenLeafPayoff site L start C p (fun _ => 1) n w := by
  induction n generalizing w with
  | zero =>
    rw [frozenSurvivalEvent_zero_record]
    cases h : routedHistory site L start C w with
    | none => simp [frozenLeafPayoff,routedMass,h]
    | some r => simp [frozenLeafPayoff,routedMass,h,DepartureCylinder.mass]
  | succ n ih =>
    rw [frozenSurvivalEvent_succ,measure_iUnion (frozenSurvivalEvent_child_disjoint site L start C n w)
      (fun b => frozenSurvivalEvent_measurable site L start C n (w++[b])),
      tsum_fintype,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),frozenLeafPayoff]
    exact Finset.sum_congr rfl (fun b _ => ih (w++[b]))

theorem frozenSurvivalEvent_initial_mass (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : ι × Port d) (C : DepartureCylinder d) (p : ℝ) (n : ℕ) :
    (Coefficient.markedEnvironmentLaw d p (frozenSurvivalEvent site L start C n [])).toReal =
      C.mass p * prefixPayoff (frozenDeparture site L start C p) (fun _ => 1) n [] := by
  rw [frozenSurvivalEvent_toReal,frozenLeafPayoff_eq]
  rfl

/-- Sum the exact frozen survival mass over disjoint successful seed
cylinders. The union is over original, unnormalized events. -/
theorem frozenSurvivalEvent_vectors_mass {J : Type*} (seeds : Finset J)
    (site : ι → Site d) (L : ExteriorLinks ι d)
    (start : J → ι × Port d) (C : J → DepartureCylinder d) (p : ℝ) (n : ℕ)
    (hpair : Pairwise fun i j : ↥seeds => Disjoint (C i.val).event (C j.val).event) :
    (Coefficient.markedEnvironmentLaw d p
      (⋃ j : ↥seeds, frozenSurvivalEvent site L (start j.val) (C j.val) n [])).toReal =
      ∑ j ∈ seeds, (C j).mass p *
        prefixPayoff (frozenDeparture site L (start j) (C j) p) (fun _ => 1) n [] := by
  have hdisj : Pairwise fun i j : ↥seeds => Disjoint
      (frozenSurvivalEvent site L (start i.val) (C i.val) n [])
      (frozenSurvivalEvent site L (start j.val) (C j.val) n []) := by
    intro i j hij
    exact (hpair hij).mono (fun _ h => h.1) (fun _ h => h.1)
  rw [measure_iUnion hdisj (fun j => frozenSurvivalEvent_measurable site L (start j.val) (C j.val) n []),
    tsum_fintype,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp_rw [frozenSurvivalEvent_initial_mass]
  exact Finset.sum_coe_sort seeds (fun j : J => (C j).mass p *
    prefixPayoff (frozenDeparture site L (start j) (C j) p) (fun _ => 1) n [])

end LorentzMirror.Escape.RootLate

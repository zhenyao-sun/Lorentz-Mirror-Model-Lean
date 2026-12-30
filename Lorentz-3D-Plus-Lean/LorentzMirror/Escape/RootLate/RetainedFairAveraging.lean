import LorentzMirror.Escape.RootLate.ActualFairSlice
import LorentzMirror.Escape.Retention.PhysicalLineSpacing

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

abbrev FairRevealTable (outer : Finset (Site d)) :=
  RootInactiveReport outer × ((↥outer × Port d) → Bool) ×
    ((↥outer × Port d) → Option (Port d))

/-- A deterministic rule chooses further half-incidences to expose from
the original inactive report. The resulting table records the original
report, the actual fair orientation and the selected matching values. -/
noncomputable def readFairReveal (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d))) :
    FairRevealTable outer :=
  let r := rootInactiveReport outer (extendMarkedProfile outer u.1)
  (r,fun a => decide ((actualFairOrientation u).outward (a.1.val,a.2)),
    fun a => if a ∈ select r then some ((u.1 a.1).2 a.2) else none)

/-- Equality of the refined reports fixes the original report, the
actual active orientations and precisely the matching entries chosen
by the rule. This identifies the extra conditioning events as fibers
of one readout on the existing fair law. -/
theorem readFairReveal_eq_iff (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u v : FairProfile outer (∅ : Set (PhysicalBond d))) :
    let r := rootInactiveReport outer (extendMarkedProfile outer u.1)
    readFairReveal outer select u = readFairReveal outer select v ↔
      r = rootInactiveReport outer (extendMarkedProfile outer v.1) ∧
      (∀ a : ↥outer × Port d,
        (actualFairOrientation u).outward (a.1.val,a.2) ↔
          (actualFairOrientation v).outward (a.1.val,a.2)) ∧
      (∀ a ∈ select r, (u.1 a.1).2 a.2 = (v.1 a.1).2 a.2) := by
  intro r
  constructor
  · intro he
    have hr : r = rootInactiveReport outer (extendMarkedProfile outer v.1) :=
      congrArg Prod.fst he
    refine ⟨hr,?_,?_⟩
    · intro a
      have hb := congrArg (fun w : FairRevealTable outer => w.2.1 a) he
      change decide ((actualFairOrientation u).outward (a.1.val,a.2)) =
        decide ((actualFairOrientation v).outward (a.1.val,a.2)) at hb
      exact decide_eq_decide.mp hb
    · intro a ha
      have hb := congrArg (fun w : FairRevealTable outer => w.2.2 a) he
      change (if a ∈ select r then some ((u.1 a.1).2 a.2) else none) =
        (if a ∈ select (rootInactiveReport outer (extendMarkedProfile outer v.1))
          then some ((v.1 a.1).2 a.2) else none) at hb
      rw [← hr,ite_eq_left ha,ite_eq_left ha] at hb
      exact Option.some.inj hb
  · rintro ⟨hr,ho,hm⟩
    refine Prod.ext hr (Prod.ext ?_ ?_)
    · funext a
      exact decide_eq_decide.mpr (ho a)
    · funext a
      change (if a ∈ select r then some ((u.1 a.1).2 a.2) else none) =
        (if a ∈ select (rootInactiveReport outer (extendMarkedProfile outer v.1))
          then some ((v.1 a.1).2 a.2) else none)
      rw [← hr]
      split_ifs with h
      · exact congrArg some (hm a h)
      · rfl

/-- Combine the observed inactive pairs with the explicitly chosen
matching entries. The inactive part of this report is exhaustive. -/
noncomputable def knownFromFairReveal (outer : Finset (Site d)) (a : FairRevealTable outer) :
    ↥outer → Port d → Option (Port d) :=
  fun i v => (a.1.2 (i,v)).or (a.2.2 (i,v))

theorem knownFromFairReveal_honest (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d))) :
    ∀ i v w, knownFromFairReveal outer (readFairReveal outer select u) i v = some w →
      (u.1 i).2 v = w := by
  intro i v w h
  have hi : extendMarkedProfile outer u.1 i.val = u.1 i := dif_pos i.property
  unfold knownFromFairReveal readFairReveal rootInactiveReport at h
  dsimp only at h
  rw [hi] at h
  split at h
  · split at h
    · exact Option.some.inj h
    · cases h
  · exact Option.some.inj h

theorem knownFromFairReveal_inactive (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d))) (i : ↥outer) (v : Port d)
    (hv : v ∉ (actualFairOrientation u).portMask i) :
    knownFromFairReveal outer (readFairReveal outer select u) i v = some ((u.1 i).2 v) := by
  have hi : extendMarkedProfile outer u.1 i.val = u.1 i := dif_pos i.property
  change ¬ Active (profileEnvironment outer u.1) (keptBonds outer ∅) (i.val,v) at hv
  unfold knownFromFairReveal readFairReveal rootInactiveReport
  dsimp only
  rw [hi,extendMarkedProfile_matching,ite_eq_right hv]
  rfl

theorem inactiveCompletion_unique_of_fairReveal (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d))) (flags : ↥outer → Bool) :
    Subsingleton ((actualFairOrientation u).InactiveCompletions flags
      (knownFromFairReveal outer (readFairReveal outer select u))) := by
  constructor
  intro I J
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext v
  apply Subtype.ext
  have hv := knownFromFairReveal_inactive outer select u i v.val v.property
  exact ((I.property i v).2 _ hv).trans ((J.property i v).2 _ hv).symm

private theorem active_of_outside (outer : Finset (Site d)) (ω : Environment d)
    (s : State d) (hs : s.1 ∉ outer) : Active ω (keptBonds outer ∅) s := by
  refine Or.inl ⟨0,?_⟩
  rw [stateAt_zero]
  exact fun h => hs (physicalBond_mem_keptBonds.mp h).2.1

/-- The finite readout determines both fields of the actual fair
orientation. Activity outside the volume is automatic. -/
theorem actualFairOrientation_eq_of_reveal_eq (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u v : FairProfile outer (∅ : Set (PhysicalBond d)))
    (h : readFairReveal outer select u = readFairReveal outer select v) :
    actualFairOrientation u = actualFairOrientation v := by
  obtain ⟨hr,ho,_⟩ := (readFairReveal_eq_iff outer select u v).mp h
  have hm := (sameInactiveReport_of_rootReport_eq hr).1
  simp only [extendMarkedProfile_matching] at hm
  have ha : (actualFairOrientation u).active = (actualFairOrientation v).active := by
    funext s
    apply propext
    by_cases hs : s.1 ∈ outer
    · exact hm s hs
    · exact iff_of_true (active_of_outside outer _ s hs) (active_of_outside outer _ s hs)
  have hd : (actualFairOrientation u).outward = (actualFairOrientation v).outward := by
    funext s
    apply propext
    by_cases hs : s.1 ∈ outer
    · exact ho (⟨s.1,hs⟩,s.2)
    · exact iff_of_false (fun ⟨hx,_⟩ => hs hx.1) (fun ⟨hx,_⟩ => hs hx.1)
  generalize hu : actualFairOrientation u = A at ha hd ⊢
  generalize hv : actualFairOrientation v = B at ha hd ⊢
  cases A
  cases B
  exact Eq.mpr (BoxOrientation.mk.injEq ..) ⟨ha,hd⟩

/-- A fair completion in a positive refined fiber uses the unique
inactive completion determined by the finite table. Straightness
at blank flags is the literal law-support condition. -/
theorem fairReveal_mem_inactiveSlice_of_eq (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u v : FairProfile outer (∅ : Set (PhysicalBond d)))
    (h : readFairReveal outer select u = readFairReveal outer select v)
    (hblank : ∀ i : ↥outer, (v.1 i).1 = false → (v.1 i).2 = Matching.straight d)
    (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
      (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))))
    (J : (actualFairOrientation u).InactiveCompletions
      (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))) :
    v ∈ (actualFairOrientation u).inactiveSlice (readFairReveal outer select u).1.1
      (knownFromFairReveal outer (readFairReveal outer select u)) hW J := by
  let r := readFairReveal outer select u
  let flags := r.1.1
  let known := knownFromFairReveal outer r
  let B := actualFairOrientation u
  have hf : RespectsMarks flags v.1 := by
    intro i
    have hvi : extendMarkedProfile outer v.1 i.val = v.1 i := dite_eq_left i.property
    have hh := congrArg (fun a : FairRevealTable outer => a.1.1 i) h
    change flags i = (extendMarkedProfile outer v.1 i.val).1 at hh
    rw [hvi] at hh
    exact ⟨hh.symm,fun he => hblank _ (hh.symm.trans he)⟩
  have hk : ∀ i a b, known i a = some b → (v.1 i).2 a = b := by
    intro i a b hn
    change knownFromFairReveal outer (readFairReveal outer select u) i a = some b at hn
    rw [h] at hn
    exact knownFromFairReveal_honest outer select v i a b hn
  have he : B = actualFairOrientation v := actualFairOrientation_eq_of_reveal_eq outer select u v h
  have ho : B.ObservedProfile flags known v.1 := he ▸ actualFairOrientation_observed v flags known hf hk
  have hs : B.SignsAgree v := he ▸ actualFairOrientation_signsAgree v
  obtain ⟨⟨q,j⟩,_,rfl⟩ := Finset.mem_map.mp ((B.mem_compressedFairProfile_iff flags known hW v).mpr ⟨ho,hs⟩)
  have hj : j = J := (inactiveCompletion_unique_of_fairReveal outer select u flags).elim j J
  subst j
  exact Finset.mem_map.mpr ⟨(q,J),Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_singleton_self _⟩,rfl⟩

theorem knownFromFairReveal_selected (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d))) (a : ↥outer × Port d)
    (ha : a ∈ select (readFairReveal outer select u).1) :
    knownFromFairReveal outer (readFairReveal outer select u) a.1 a.2 = some ((u.1 a.1).2 a.2) := by
  have hi : extendMarkedProfile outer u.1 a.1.val = u.1 a.1 := dite_eq_left a.1.property
  unfold knownFromFairReveal
  have he : (readFairReveal outer select u).2.2 a = some ((u.1 a.1).2 a.2) := if_pos ha
  rw [he]
  unfold readFairReveal rootInactiveReport
  dsimp only
  rw [hi]
  split <;> rfl

theorem fairReveal_eq_of_mem_inactiveSlice (outer : Finset (Site d))
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u v : FairProfile outer (∅ : Set (PhysicalBond d)))
    (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
      (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))))
    (J : (actualFairOrientation u).InactiveCompletions
      (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))) :
    v ∈ (actualFairOrientation u).inactiveSlice (readFairReveal outer select u).1.1
      (knownFromFairReveal outer (readFairReveal outer select u)) hW J →
    readFairReveal outer select u = readFairReveal outer select v := by
  let r := (readFairReveal outer select u).1
  let flags := r.1
  let known := knownFromFairReveal outer (readFairReveal outer select u)
  let B := actualFairOrientation u
  intro hv
  obtain ⟨⟨q,j⟩,_,hq⟩ := Finset.mem_map.mp hv
  have hmem : v ∈ Finset.univ.map (B.compressedFairProfile flags known hW) :=
    Finset.mem_map.mpr ⟨(q,j),Finset.mem_univ _,hq⟩
  obtain ⟨⟨hmark,hknown,m,hm,_,hmask⟩,hsign⟩ :=
    (B.mem_compressedFairProfile_iff flags known hW v).mp hmem
  have he : B.extendField m = profileEnvironment outer v.1 := by
    funext z
    by_cases hz : z ∈ outer
    · simpa only [BoxOrientation.extendField,profileEnvironment,dite_eq_left hz] using hm ⟨z,hz⟩
    · simp [BoxOrientation.extendField,profileEnvironment,hz]
  rw [he] at hmask
  apply (readFairReveal_eq_iff outer select u v).mpr
  refine ⟨Prod.ext ?_ ?_,?_,?_⟩
  · funext i
    have hvi : extendMarkedProfile outer v.1 i.val = v.1 i := dite_eq_left i.property
    change flags i = (extendMarkedProfile outer v.1 i.val).1
    rw [hvi]
    exact (hmark i).1.symm
  · funext a
    have hvv : extendMarkedProfile outer v.1 a.1.val = v.1 a.1 := dite_eq_left a.1.property
    have huu : extendMarkedProfile outer u.1 a.1.val = u.1 a.1 := dite_eq_left a.1.property
    change (if Active _ _ (a.1.val,a.2) then none else some _) =
      (if Active _ _ (a.1.val,a.2) then none else some _)
    rw [hvv,huu,extendMarkedProfile_matching,extendMarkedProfile_matching]
    have hh := hmask (a.1.val,a.2) a.1.property
    change Active (profileEnvironment outer u.1) _ _ ↔ _ at hh
    by_cases hu : Active (profileEnvironment outer u.1) (keptBonds outer ∅) (a.1.val,a.2)
    · rw [ite_eq_left hu,ite_eq_left (hh.mp hu)]
    · rw [ite_eq_right hu,ite_eq_right (fun h => hu (hh.mpr h))]
      exact congrArg some (hknown a.1 a.2 _ (knownFromFairReveal_inactive outer select u a.1 a.2 hu)).symm
  · intro a
    change B.outward (a.1.val,a.2) ↔ _
    constructor
    · intro h
      obtain ⟨hu,_⟩ := show B.outward (a.1.val,a.2) from h
      let z : ActiveHalf (profileEnvironment outer v.1) outer ∅ :=
        ⟨(a.1.val,a.2),a.1.property,(hmask _ a.1.property).mp hu.2⟩
      refine ⟨z.property,?_⟩
      rw [hsign z,decide_eq_true h]
    · rintro ⟨hv,htrue⟩
      let z : ActiveHalf (profileEnvironment outer v.1) outer ∅ := ⟨(a.1.val,a.2),hv⟩
      change v.2.sign z = true at htrue
      rwa [hsign z,decide_eq_true_eq] at htrue
  · intro a ha
    exact (hknown a.1 a.2 _ (knownFromFairReveal_selected outer select u a ha)).symm

private theorem fairProfile_blank_ae (outer : Finset (Site d)) (p : ℝ) :
    ∀ᵐ v ∂fairProfileLaw outer (∅ : Set (PhysicalBond d)) p,
      ∀ i : ↥outer, (v.1 i).1 = false → (v.1 i).2 = Matching.straight d := by
  let K : Set (MarkedProfile outer d) :=
    {z | ∀ i : ↥outer, (z i).1 = false → (z i).2 = Matching.straight d}
  have hK : MeasurableSet K := MeasurableSet.of_discrete
  let μ := fairProfileLaw outer (∅ : Set (PhysicalBond d)) p
  let X := (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d)
  have hX : Measurable X := Measurable.of_discrete
  change ∀ᵐ v ∂μ, X v ∈ K
  apply (ae_map_iff hX.aemeasurable hK).mp
  rw [show μ.map X = markedProfileLaw outer d p from fairProfileLaw_map_fst outer ∅ p,
    ← Retention.markedEnvironmentLaw_map_profile p outer]
  have hm : Measurable (fun f : Coefficient.MarkedEnvironment d => outer.restrict f) :=
    Finset.measurable_restrict _
  apply (ae_map_iff hm.aemeasurable hK).mpr
  exact (Retention.markedEnvironment_blank_ae d p).mono (fun w h i => h i.val)

/-- Positive revealed fibers are the actual fair inactive slices
up to null events under the original augmented finite law. -/
theorem fairReveal_ae_eq_inactiveSlice (outer : Finset (Site d)) (p : ℝ)
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (u : FairProfile outer (∅ : Set (PhysicalBond d)))
    (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
      (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))))
    (J : (actualFairOrientation u).InactiveCompletions
      (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))) :
    (readFairReveal outer select ⁻¹' {readFairReveal outer select u}) =ᵐ[fairProfileLaw outer ∅ p]
      (↑((actualFairOrientation u).inactiveSlice (readFairReveal outer select u).1.1
        (knownFromFairReveal outer (readFairReveal outer select u)) hW J) : Set (FairProfile outer ∅)) := by
  filter_upwards [fairProfile_blank_ae outer p] with v hv
  apply propext
  change (readFairReveal outer select v = readFairReveal outer select u) ↔
    v ∈ (actualFairOrientation u).inactiveSlice (readFairReveal outer select u).1.1
      (knownFromFairReveal outer (readFairReveal outer select u)) hW J
  exact ⟨fun h => fairReveal_mem_inactiveSlice_of_eq outer select u v h.symm hv hW J,
    fun h => (fairReveal_eq_of_mem_inactiveSlice outer select u v hW J h).symm⟩

/-- Every positive readout fiber has an actual representative and
the finite fair slice with its recorded inactive completion. -/
theorem exists_inactiveSlice_of_positive_fairReveal (outer : Finset (Site d)) (p : ℝ)
    (select : RootInactiveReport outer → Finset (↥outer × Port d)) (a : FairRevealTable outer)
    (hpos : fairProfileLaw outer (∅ : Set (PhysicalBond d)) p (readFairReveal outer select ⁻¹' {a}) ≠ 0) :
    ∃ (u : FairProfile outer (∅ : Set (PhysicalBond d)))
      (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))))
      (J : (actualFairOrientation u).InactiveCompletions
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))),
      readFairReveal outer select u = a ∧
      (readFairReveal outer select ⁻¹' {a}) =ᵐ[fairProfileLaw outer ∅ p]
        (↑((actualFairOrientation u).inactiveSlice (readFairReveal outer select u).1.1
          (knownFromFairReveal outer (readFairReveal outer select u)) hW J) : Set (FairProfile outer ∅)) := by
  obtain ⟨u,hu,hb⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (fairProfile_blank_ae outer p))
  have hf : RespectsMarks (readFairReveal outer select u).1.1 u.1 := by
    intro i
    have hi : extendMarkedProfile outer u.1 i.val = u.1 i := dite_eq_left i.property
    change (u.1 i).1 = (extendMarkedProfile outer u.1 i.val).1 ∧
      ((extendMarkedProfile outer u.1 i.val).1 = false → (u.1 i).2 = Matching.straight d)
    rw [hi]
    exact ⟨rfl,hb i⟩
  obtain ⟨hW,hm⟩ := actualFairOrientation_mem_compressed u _
    (knownFromFairReveal outer (readFairReveal outer select u)) hf
    (knownFromFairReveal_honest outer select u)
  obtain ⟨⟨_,J⟩,_,_⟩ := Finset.mem_map.mp hm
  change readFairReveal outer select u = a at hu
  refine ⟨u,hW,J,hu,?_⟩
  rw [← hu]
  exact fairReveal_ae_eq_inactiveSlice outer p select u hW J

/-- Further revelations partition the original fair report. A lower
bound on every positive refined fiber therefore transfers to the
original marked law and its literal good-exterior event. -/
theorem goodExterior_cond_ge_of_fairReveal
    (Q : LongRootBox d B) (outer : Finset (Site d)) (p κ : ℝ)
    (r : RootInactiveReport outer)
    (select : RootInactiveReport outer → Finset (↥outer × Port d))
    (c : ℝ≥0∞) :
    let outside := outer \ gridRegion Q.low Q.sign B
    let good := goodRootExteriorReports Q outer p κ
    let μ := fairProfileLaw outer (∅ : Set (PhysicalBond d)) p
    let S := (fun u : FairProfile outer ∅ =>
      rootInactiveReport outer (extendMarkedProfile outer u.1)) ⁻¹' {r}
    let Y := (fun u : FairProfile outer ∅ =>
      outside.restrict (profileEnvironment outer u.1)) ⁻¹' (good : Set _)
    μ S ≠ 0 →
    (∀ a, μ (S ∩ (readFairReveal outer select ⁻¹' {a})) ≠ 0 →
      c ≤ μ[Y | S ∩ (readFairReveal outer select ⁻¹' {a})]) →
    c ≤ (Coefficient.markedEnvironmentLaw d p)[
      (fun η => outside.restrict (Coefficient.matchingField η)) ⁻¹' (good : Set _) |
      rootInactiveReport outer ⁻¹' {r}] := by
  intro outside good μ S Y hS hbound
  rw [goodExterior_cond_fairInactiveReport]
  change c ≤ μ[|S] Y
  have hmap := Measure.map_apply (μ := μ)
    (show Measurable (Sigma.fst : FairProfile outer ∅ → MarkedProfile outer d) from
      Measurable.of_discrete) MeasurableSet.univ
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [fairProfileLaw_map_fst,Set.preimage_univ,measure_univ] at hmap
    exact hmap.symm
  haveI : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure hS
  letI : MeasurableSpace (FairRevealTable outer) := ⊤
  haveI : DiscreteMeasurableSpace (FairRevealTable outer) := ⟨fun _ => trivial⟩
  let X := readFairReveal outer select
  have hX : Measurable X := Measurable.of_discrete
  have hmS : MeasurableSet S := MeasurableSet.of_discrete
  rw [← sum_meas_smul_cond_fiber hX (μ[|S])]
  simp only [Measure.coe_finsetSum,Measure.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  calc
    c = ∑ a, μ[|S] (X ⁻¹' {a}) * c := by
      rw [← Finset.sum_mul]
      rw [sum_measure_preimage_singleton (μ := μ[|S]) (f := X) Finset.univ
        (fun a _ => hX (measurableSet_singleton a)),Finset.coe_univ,Set.preimage_univ,measure_univ,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      let T := X ⁻¹' {a}
      have hmT : MeasurableSet T := hX (measurableSet_singleton a)
      change μ[|S] T * c ≤ μ[|S] T * μ[|S][Y | T]
      by_cases hz : μ (S ∩ T) = 0
      · have hzero : μ[|S] T = 0 := by rw [cond_apply hmS,hz,mul_zero]
        simp [hzero]
      · apply mul_le_mul_of_nonneg_left _ bot_le
        change c ≤ (μ[|S][|T]) Y
        rw [cond_cond_eq_cond_inter hmS hmT]
        exact hbound a hz

/-- A half-mass estimate on the actual finite fair inactive slices
averages to the identical half-mass estimate for the literal
original report. All positive readout fibers are covered. -/
theorem goodExterior_cond_half_of_actualFairSlices
    (Q : LongRootBox d B) (outer : Finset (Site d)) (p κ : ℝ)
    (r : RootInactiveReport outer)
    (select : RootInactiveReport outer → Finset (↥outer × Port d)) :
    let outside := outer \ gridRegion Q.low Q.sign B
    let good := goodRootExteriorReports Q outer p κ
    let μ := fairProfileLaw outer (∅ : Set (PhysicalBond d)) p
    let S := (fun u : FairProfile outer ∅ =>
      rootInactiveReport outer (extendMarkedProfile outer u.1)) ⁻¹' {r}
    let Y := (fun u : FairProfile outer ∅ =>
      outside.restrict (profileEnvironment outer u.1)) ⁻¹' (good : Set _)
    μ S ≠ 0 →
    (∀ (u : FairProfile outer (∅ : Set (PhysicalBond d)))
      (hW : Nonempty ((actualFairOrientation u).ActiveCompletions
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))))
      (J : (actualFairOrientation u).InactiveCompletions
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u))),
      (readFairReveal outer select u).1 = r →
      let Z : Set (FairProfile outer ∅) := (actualFairOrientation u).inactiveSlice
        (readFairReveal outer select u).1.1 (knownFromFairReveal outer (readFairReveal outer select u)) hW J
      μ Z ≠ 0 → 1/2 ≤ μ[Y | Z]) →
    (1/2 : ℝ≥0∞) ≤ (Coefficient.markedEnvironmentLaw d p)[
      (fun η => outside.restrict (Coefficient.matchingField η)) ⁻¹' (good : Set _) |
      rootInactiveReport outer ⁻¹' {r}] := by
  intro outside good μ S Y hS hb
  apply goodExterior_cond_ge_of_fairReveal Q outer p κ r select (1/2) hS
  intro a ha
  let T := readFairReveal outer select ⁻¹' {a}
  have hT : μ T ≠ 0 := fun hz => ha (measure_mono_null Set.inter_subset_right hz)
  obtain ⟨u,hW,J,hu,hZ⟩ := exists_inactiveSlice_of_positive_fairReveal outer p select a hT
  have hr : a.1 = r := by
    obtain ⟨v,hv⟩ := nonempty_of_measure_ne_zero ha
    have he : readFairReveal outer select v = a := hv.2
    have hs : (readFairReveal outer select v).1 = r := hv.1
    exact (congrArg Prod.fst he).symm.trans hs
  have hsub : T ⊆ S := by
    intro v hv
    change (readFairReveal outer select v).1 = r
    exact (congrArg Prod.fst (show readFairReveal outer select v = a from hv)).trans hr
  rw [Set.inter_eq_right.mpr hsub]
  unfold ProbabilityTheory.cond
  rw [measure_congr hZ, Measure.restrict_congr_set hZ]
  exact hb u hW J ((congrArg Prod.fst hu).trans hr) ((measure_congr hZ) ▸ hT)

end LorentzMirror.Escape.RootLate

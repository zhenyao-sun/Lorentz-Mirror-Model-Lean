import LorentzMirror.Escape.Coefficient.CappedExploration

namespace LorentzMirror.Escape.Coefficient

noncomputable section
open Classical MeasureTheory
open scoped ENNReal

/-- Start of the part of the exploration since the latest marked arrival,
with the initial state as a fallback. -/
def breaks (s : State d) (η : MarkedEnvironment d) (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).filter fun k => k = 0 ∨ (answers s η k).1 = true

theorem zero_mem_breaks (s : State d) (η : MarkedEnvironment d) (j : ℕ) :
    0 ∈ breaks s η j :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩

def fragmentStart (s : State d) (η : MarkedEnvironment d) (j : ℕ) : ℕ :=
  (breaks s η j).max' ⟨0, zero_mem_breaks s η j⟩

theorem fragmentStart_mem (s : State d) (η : MarkedEnvironment d) (j : ℕ) :
    fragmentStart s η j ∈ breaks s η j := Finset.max'_mem _ _

theorem breaks_mono (s : State d) (η : MarkedEnvironment d) : Monotone (breaks s η) := by
  intro i j hij
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

theorem fragmentStart_le (s : State d) (η : MarkedEnvironment d) (j : ℕ) :
    fragmentStart s η j ≤ j :=
  Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (fragmentStart_mem s η j)).1)

private theorem fragment_velocity {s : State d} {η : MarkedEnvironment d}
    (hη : ValidMarks η) {j k : ℕ} (hk₁ : fragmentStart s η j ≤ k) (hk₂ : k ≤ j) :
    (walk s η k).2 = (walk s η (fragmentStart s η j)).2 := by
  induction k, hk₁ using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hblank : (answers s η (k+1)).1 = false := by
      cases he : (answers s η (k+1)).1
      · rfl
      · have hm : k+1 ∈ breaks s η j := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), Or.inr he⟩
        have hl : k+1 ≤ fragmentStart s η j := Finset.le_max' _ _ hm
        omega
    have hv : (η (walk s η (k+1)).1).2 = Matching.straight d :=
      hη _ hblank
    have hh : (walk s η (k+1)).2 = (walk s η k).2 := by
      have hp : walk s η (k+1) = step (matchingField η) (walk s η k) := stateAt_succ _ _ _
      rw [hp] at hv ⊢
      simp only [step, matchingField] at hv ⊢
      rw [hv]
      exact Port.opposite_opposite _
    exact hh.trans (ih (by omega))

private theorem fragment_arrival_coord {s : State d} {η : MarkedEnvironment d}
    (hη : ValidMarks η) {j : ℕ} :
    let a := fragmentStart s η j
    let v := (walk s η a).2
    nextSite s η j v.1 = (walk s η a).1 v.1 + ((j - a + 1 : ℕ) : ℤ) * v.displacement v.1 := by
  dsimp
  let a := fragmentStart s η j
  have ha : a ≤ j := fragmentStart_le s η j
  have hp := constant_axis_position (matchingField η) s a (j - a)
    (fun k hk => congrArg Prod.fst (fragment_velocity hη (j := j) (k := a+k) (by omega) (by omega)))
  rw [Nat.add_sub_of_le ha] at hp
  change (walk s η j).1 = (walk s η a).1 + (j-a) • (walk s η a).2.displacement at hp
  have hv := fragment_velocity hη ha (le_rfl : j ≤ j)
  unfold nextSite
  rw [stateAt_succ]
  change ((walk s η j).1 + (walk s η j).2.displacement) _ = _
  rw [hp, hv]
  simp only [Pi.add_apply, Pi.smul_apply]
  dsimp [a]
  ring

/-- At most one opportunity per straight part can have a given old site
as its witness. Two visits with the same witness would have the same moving
coordinate at distinct positions along the same directed line. -/
private theorem fragment_injective {s : State d} {η : MarkedEnvironment d}
    (hη : ValidMarks η) {j k : ℕ} (h : fragmentStart s η j = fragmentStart s η k)
    (hx : nextSite s η j (walk s η (fragmentStart s η j)).2.1 =
      nextSite s η k (walk s η (fragmentStart s η j)).2.1) :
    j = k := by
  have hj := fragment_arrival_coord (s := s) hη (j := j)
  have hk := fragment_arrival_coord (s := s) hη (j := k)
  dsimp at hj hk
  rw [← h] at hk
  rw [hj, hk] at hx
  have hs : (walk s η (fragmentStart s η j)).2.displacement
      (walk s η (fragmentStart s η j)).2.1 ≠ 0 := by
    simp only [Port.displacement, ite_true, eq_self]
    split <;> norm_num
  have hc := mul_right_cancel₀ hs (add_left_cancel hx)
  have hc' : j - fragmentStart s η j + 1 = k - fragmentStart s η j + 1 := by exact_mod_cast hc
  have h₁ := fragmentStart_le s η j
  have h₂ := fragmentStart_le s η k
  omega

/-- Capped opportunities in an M-step prefix. -/
def opportunities (s : State d) (η : MarkedEnvironment d) (B M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun j => η ∈ cappedOpportunity s B j

private theorem breaks_card_le {s : State d} {η : MarkedEnvironment d} {B j : ℕ}
    (h : η ∈ cappedOpportunity s B j) :
    (breaks s η j).card ≤ 1 + 2*d*B := by
  -- The final state has not returned either, so include its visit in the
  -- same injectivity bound rather than charging an extra marked visit.
  have hall := count_visits_before_return (matchingField η) s (j+1)
    (fun k hk hkj => h.2.2.1 k hk (Nat.le_of_lt_succ hkj)) (knownMarks s η j)
  let T := (Finset.range (j+1)).filter fun k => (walk s η k).1 ∈ knownMarks s η j
  have hsub : breaks s η j ⊆ insert 0 T := by
    intro k hk
    obtain ⟨hr, hz | hm⟩ := Finset.mem_filter.mp hk
    · subst k
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨hr, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hr,hm⟩,rfl⟩⟩)
  have hcount : T.card ≤ 2*d*B := hall.trans (Nat.mul_le_mul_left _ h.2.1)
  have hcard := ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))
  omega

/-- The deterministic number of opportunities on a valid capped walk. The
two factors count straight parts and possible old coordinate witnesses. -/
theorem opportunities_card_le (s : State d) (η : MarkedEnvironment d)
    (hη : ValidMarks η) (B M : ℕ) :
    (opportunities s η B M).card ≤ (1 + 2*d*B) * (B+1) := by
  let E := opportunities s η B M
  by_cases he : E.Nonempty
  · let J := E.max' he
    have hJ := (Finset.mem_filter.mp (Finset.max'_mem E he)).2
    let witness (j : ℕ) : Site d :=
      if h : j ∈ E then Classical.choose (Finset.mem_filter.mp h).2.2.2.2 else s.1
    have hw (j : ℕ) (hj : j ∈ E) :
        witness j ∈ insert s.1 (knownMarks s η j) ∧
        (witness j) (walk s η j).2.1 = nextSite s η j (walk s η j).2.1 := by
      simpa only [witness, dite_eq_left hj] using Classical.choose_spec (Finset.mem_filter.mp hj).2.2.2.2
    let f := fun j => (fragmentStart s η j, witness j)
    have hinj : Set.InjOn f (E : Set ℕ) := by
      intro j hj k hk heq
      have ha := congrArg Prod.fst heq
      have hb := congrArg Prod.snd heq
      apply fragment_injective hη ha
      have hvj := fragment_velocity hη (fragmentStart_le s η j) (le_rfl : j ≤ j)
      have hvk := fragment_velocity hη (fragmentStart_le s η k) (le_rfl : k ≤ k)
      change fragmentStart s η j = fragmentStart s η k at ha
      change witness j = witness k at hb
      rw [← hvj, ← (hw j hj).2, hb]
      have hvjk := hvj.trans (ha.symm ▸ hvk.symm)
      rw [hvjk, (hw k hk).2]
    have hmap : Set.MapsTo f (E : Set ℕ)
        ((breaks s η J).product (insert s.1 (knownMarks s η J)) : Finset _) := by
      intro j hj
      have hjJ := Finset.le_max' E j hj
      exact Finset.mem_product.mpr
        ⟨breaks_mono s η hjJ (fragmentStart_mem s η j),
          (Finset.insert_subset_insert _ (knownMarks_mono s η hjJ)) (hw j hj).1⟩
    have hc := Finset.card_le_card_of_injOn f hmap hinj
    have hc' : E.card ≤ (breaks s η J).card * (insert s.1 (knownMarks s η J)).card :=
      hc.trans_eq (Finset.card_product _ _)
    exact hc'.trans (Nat.mul_le_mul (breaks_card_le hJ)
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hJ.2.1 1)))
  · change E.card ≤ _
    rw [show E = ∅ from Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]
    exact Nat.zero_le _

private theorem rank_lt_opportunities {s : State d} {η : MarkedEnvironment d} {B M j : ℕ}
    (hj : j ∈ opportunities s η B M) : opportunityRank (cappedOpportunity s B) η j <
      (opportunities s η B M).card := by
  unfold opportunityRank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hk'.1).trans (Finset.mem_range.mp hj'.1)), hk'.2⟩
  · intro he
    exact (Nat.lt_irrefl j) (Finset.mem_range.mp (Finset.mem_filter.mp (he ▸ hj)).1)

/-- Probability of two marked coordinate coincidences anywhere in the actual
capped exploration. The stopping rule counts distinct observed marks and
never queries beyond the first return. -/
theorem cappedCoincidences_le (s : State d) (B M : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | ∃ j k : ℕ, k < M ∧ j < k ∧
      η ∈ cappedOpportunity s B j ∧ η ∈ markAtNext s j ∧
      η ∈ cappedOpportunity s B k ∧ η ∈ markAtNext s k} ≤
      (((1 + 2*d*B) * (B+1) : ℕ) : ℝ≥0∞)^2 * (ENNReal.ofReal p)^2 := by
  let μ := markedEnvironmentLaw d p
  have hv : ∀ᵐ η ∂μ, ValidMarks η := validMarks_ae d p
  apply (MeasureTheory.measure_mono_ae (μ := μ) ?_).trans
    (cappedCoincidences_numbered_le s B M ((1 + 2*d*B) * (B+1)) hp)
  filter_upwards [hv] with η hη
  rintro ⟨j,k,hk,hjk,hj,hmj,hl,hmk⟩
  have hjM := hjk.trans hk
  have hbound := opportunities_card_le s η hη B M
  let i : Fin ((1 + 2*d*B)*(B+1)) :=
    ⟨opportunityRank (cappedOpportunity s B) η j,
      (rank_lt_opportunities (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjM,hj⟩)).trans_le hbound⟩
  let l : Fin ((1 + 2*d*B)*(B+1)) :=
    ⟨opportunityRank (cappedOpportunity s B) η k,
      (rank_lt_opportunities (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hl⟩)).trans_le hbound⟩
  exact ⟨i,l,rank_lt_of_eligible (cappedOpportunity s B) hj hjk,
    Set.mem_iUnion.mpr ⟨⟨j,hjM⟩,⟨hj,rfl⟩,hmj⟩,
    Set.mem_iUnion.mpr ⟨⟨k,hk⟩,⟨hl,rfl⟩,hmk⟩⟩

end

end LorentzMirror.Escape.Coefficient

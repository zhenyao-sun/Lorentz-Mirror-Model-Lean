import LorentzMirror.Escape.Coefficient.CapAsymptotics

namespace LorentzMirror.Retention

open MeasureTheory
open LorentzMirror.Escape.Coefficient
open scoped Classical ENNReal BigOperators

variable {d : ℕ}

/-- Full site answers in reverse chronological storage order. The
next site can be chosen from the entire earlier record. -/
def adaptiveMarkRecord (choose : List (MarkedSite d) → Site d) (η : MarkedEnvironment d) :
    ℕ → List (MarkedSite d)
  | 0 => []
  | n+1 => let past := adaptiveMarkRecord choose η n; η (choose past)::past

noncomputable def adaptiveMarkSites (choose : List (MarkedSite d) → Site d) :
    List (MarkedSite d) → Finset (Site d)
  | [] => ∅
  | _::h => insert (choose h) (adaptiveMarkSites choose h)

def adaptiveMarkConstraints (choose : List (MarkedSite d) → Site d) :
    List (MarkedSite d) → Site d → Set (MarkedSite d)
  | [], _ => Set.univ
  | a::h, x => adaptiveMarkConstraints choose h x ∩
      (if x = choose h then {a} else Set.univ)

private theorem adaptiveMarkConstraints_eq_univ_of_not_mem
    (choose : List (MarkedSite d) → Site d) (h : List (MarkedSite d)) (y : Site d)
    (hy : y ∉ adaptiveMarkSites choose h) :
    adaptiveMarkConstraints choose h y = Set.univ := by
  induction h with
  | nil => rfl
  | cons b tail ih =>
      change y ∉ insert (choose tail) (adaptiveMarkSites choose tail) at hy
      simp only [Finset.mem_insert,not_or] at hy
      simp [adaptiveMarkConstraints,hy.1,ih hy.2]

private theorem record_eq_iff_markCylinder (choose : List (MarkedSite d) → Site d)
    (η : MarkedEnvironment d) (h : List (MarkedSite d)) :
    adaptiveMarkRecord choose η h.length = h ↔
      η ∈ Set.pi (adaptiveMarkSites choose h : Set (Site d)) (adaptiveMarkConstraints choose h) := by
  induction h with
  | nil => simp [adaptiveMarkRecord,adaptiveMarkSites]
  | cons a h ih =>
      constructor
      · intro he
        have htail := (List.cons.inj (show η (choose (adaptiveMarkRecord choose η h.length)) ::
          adaptiveMarkRecord choose η h.length = a::h from he)).2
        have hhead : η (choose h) = a := by simpa only [htail] using
          (List.cons.inj (show η (choose (adaptiveMarkRecord choose η h.length)) ::
            adaptiveMarkRecord choose η h.length = a::h from he)).1
        intro x hx
        have hprev := ih.mp htail
        change x ∈ insert (choose h) (adaptiveMarkSites choose h) at hx
        refine ⟨?_,?_⟩
        · by_cases hx' : x ∈ adaptiveMarkSites choose h
          · exact hprev x (by simpa using hx')
          · rw [adaptiveMarkConstraints_eq_univ_of_not_mem choose h x hx']; trivial
        · by_cases hxe : x = choose h
          · subst x
            simp [hhead]
          · simp [hxe]
      · intro he
        have ht : adaptiveMarkRecord choose η h.length = h := ih.mpr fun x hx =>
          (he x (Finset.mem_insert_of_mem hx)).1
        have hh : η (choose h) = a := by
          simpa using (he (choose h) (Finset.mem_insert_self _ _)).2
        simp [adaptiveMarkRecord,ht,hh]

@[simp] private theorem adaptiveMarkRecord_length (choose : List (MarkedSite d) → Site d)
    (η : MarkedEnvironment d) (n : ℕ) : (adaptiveMarkRecord choose η n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [adaptiveMarkRecord,ih]

private theorem adaptiveMarkRecord_eq_earlier {choose : List (MarkedSite d) → Site d}
    {η ξ : MarkedEnvironment d} {n : ℕ} (he : adaptiveMarkRecord choose η n = adaptiveMarkRecord choose ξ n)
    (j : ℕ) (hj : j ≤ n) : adaptiveMarkRecord choose η j = adaptiveMarkRecord choose ξ j := by
  induction n with
  | zero => simpa [show j = 0 by omega]
  | succ n ih =>
      rcases eq_or_lt_of_le hj with h | h
      · rwa [h]
      · exact ih (List.cons.inj he).2 (by omega)

def adaptiveMarkFresh (choose : List (MarkedSite d) → Site d) (j : ℕ) : Set (MarkedEnvironment d) :=
  {η | choose (adaptiveMarkRecord choose η j) ∉ adaptiveMarkSites choose (adaptiveMarkRecord choose η j)}

def adaptiveMarkSuccess (choose : List (MarkedSite d) → Site d) (j : ℕ) : Set (MarkedEnvironment d) :=
  adaptiveMarkFresh choose j ∩ {η | (η (choose (adaptiveMarkRecord choose η j))).1 = true}

/-- On any event determined by the full adaptive record, the next
fresh query flag has its original Bernoulli probability. -/
theorem adaptiveMark_fresh_probability
    (choose : List (MarkedSite d) → Site d) (j : ℕ)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (A : Set (MarkedEnvironment d))
    (hA : ∀ {η ξ}, adaptiveMarkRecord choose η j = adaptiveMarkRecord choose ξ j → (η ∈ A ↔ ξ ∈ A))
    (hf : A ⊆ adaptiveMarkFresh choose j) :
    markedEnvironmentLaw d p (A ∩ {η | (η (choose (adaptiveMarkRecord choose η j))).1 = true}) =
      markedEnvironmentLaw d p A * ENNReal.ofReal p := by
  let Hist := {h : List (MarkedSite d) // ∃ η ∈ A, adaptiveMarkRecord choose η j = h}
  let sites := fun h : Hist => adaptiveMarkSites choose h.val
  let query := fun h : Hist => choose h.val
  let pins := fun h : Hist => adaptiveMarkConstraints choose h.val
  have hlen (h : Hist) : h.val.length = j := by
    obtain ⟨η,_,he⟩ := h.property
    rw [← he,adaptiveMarkRecord_length]
  have hiff (h : Hist) (η : MarkedEnvironment d) :
      η ∈ Set.pi (sites h : Set (Site d)) (pins h) ↔ adaptiveMarkRecord choose η j = h.val := by
    simpa only [hlen h] using (record_eq_iff_markCylinder choose η h.val).symm
  have hquery (h : Hist) : query h ∉ sites h := by
    obtain ⟨η,hη,he⟩ := h.property
    have hm := hf hη
    change choose (adaptiveMarkRecord choose η j) ∉ adaptiveMarkSites choose (adaptiveMarkRecord choose η j) at hm
    simpa only [he] using hm
  have hsub (h : Hist) (η : MarkedEnvironment d) (he : adaptiveMarkRecord choose η j = h.val) :
      η ∈ A := by
    obtain ⟨ξ,hξ,hξe⟩ := h.property
    exact (hA (he.trans hξe.symm)).mpr hξ
  have hdis : Pairwise fun h g : Hist => Disjoint (Set.pi (sites h : Set (Site d)) (pins h))
      (Set.pi (sites g : Set (Site d)) (pins g)) := by
    intro h g hne
    exact Set.disjoint_left.mpr fun η hη gη =>
      hne (Subtype.ext (((hiff h η).mp hη).symm.trans ((hiff g η).mp gη)))
  have hunion : (⋃ h : Hist, Set.pi (sites h : Set (Site d)) (pins h)) = A := by
    ext η
    constructor
    · intro he
      obtain ⟨h,hh⟩ := Set.mem_iUnion.mp he
      exact hsub h η ((hiff h η).mp hh)
    · intro he
      exact Set.mem_iUnion.mpr ⟨⟨adaptiveMarkRecord choose η j,η,he,rfl⟩,
        (hiff ⟨adaptiveMarkRecord choose η j,η,he,rfl⟩ η).mpr rfl⟩
  have hu : (⋃ h : Hist, (Set.pi (sites h : Set (Site d)) (pins h)) ∩
      {η | (η (query h)).1 = true}) =
      A ∩ {η | (η (choose (adaptiveMarkRecord choose η j))).1 = true} := by
    ext η
    constructor
    · intro he
      obtain ⟨h,hπ,hm⟩ := Set.mem_iUnion.mp he
      have hrec := (hiff h η).mp hπ
      refine ⟨hsub h η hrec,?_⟩
      change (η (choose (adaptiveMarkRecord choose η j))).1 = true
      rw [hrec]
      exact hm
    · rintro ⟨hη,hm⟩
      let h : Hist := ⟨adaptiveMarkRecord choose η j,η,hη,rfl⟩
      exact Set.mem_iUnion.mpr ⟨h,(hiff h η).mpr rfl,hm⟩
  rw [← hu,← hunion]
  exact fresh_mark_for_histories d hp sites query hquery pins (fun _ _ => MeasurableSet.of_discrete) hdis

private theorem adaptiveMark_jointSuccess_le (choose : List (MarkedSite d) → Site d)
    (T : Finset ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | ∀ t ∈ T, η ∈ adaptiveMarkSuccess choose t} ≤
      (ENNReal.ofReal p)^T.card := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert j T hT ih =>
      let A := {η | ∀ t ∈ T, η ∈ adaptiveMarkSuccess choose t} ∩ adaptiveMarkFresh choose j
      have hA {η ξ} (he : adaptiveMarkRecord choose η j = adaptiveMarkRecord choose ξ j) :
          η ∈ A ↔ ξ ∈ A := by
        have hsucc (k : ℕ) (hk : k < j) :
            η ∈ adaptiveMarkSuccess choose k ↔ ξ ∈ adaptiveMarkSuccess choose k := by
          have h₀ := adaptiveMarkRecord_eq_earlier he k hk.le
          have h₁ := List.cons.inj (adaptiveMarkRecord_eq_earlier he (k+1) hk)
          have hhead : (η (choose (adaptiveMarkRecord choose η k))).1 =
              (ξ (choose (adaptiveMarkRecord choose ξ k))).1 := congrArg Prod.fst h₁.1
          change (choose (adaptiveMarkRecord choose η k) ∉ adaptiveMarkSites choose (adaptiveMarkRecord choose η k) ∧
            (η (choose (adaptiveMarkRecord choose η k))).1 = true) ↔
            (choose (adaptiveMarkRecord choose ξ k) ∉ adaptiveMarkSites choose (adaptiveMarkRecord choose ξ k) ∧
              (ξ (choose (adaptiveMarkRecord choose ξ k))).1 = true)
          rw [hhead,h₀]
        change ((∀ t ∈ T, η ∈ adaptiveMarkSuccess choose t) ∧
          choose (adaptiveMarkRecord choose η j) ∉ adaptiveMarkSites choose (adaptiveMarkRecord choose η j)) ↔
          ((∀ t ∈ T, ξ ∈ adaptiveMarkSuccess choose t) ∧
          choose (adaptiveMarkRecord choose ξ j) ∉ adaptiveMarkSites choose (adaptiveMarkRecord choose ξ j))
        rw [he]
        exact and_congr_left' (forall_congr' fun t => forall_congr' fun ht => hsucc t (hT t ht))
      have he : {η | ∀ t ∈ insert j T, η ∈ adaptiveMarkSuccess choose t} =
          A ∩ {η | (η (choose (adaptiveMarkRecord choose η j))).1 = true} := by
        ext η
        simp [A,adaptiveMarkSuccess,Finset.forall_mem_insert,and_assoc,and_left_comm,and_comm]
      rw [he,adaptiveMark_fresh_probability choose j hp A hA Set.inter_subset_right,
        Finset.card_insert_of_notMem (fun hj => (Nat.lt_irrefl j) (hT j hj)),pow_succ]
      exact mul_le_mul' ((measure_mono Set.inter_subset_left).trans ih) le_rfl

/-- The exact binomial union bound for adaptive newly disclosed marks.
This retains the selected-size factor for a subsequent union over
deterministic exploration policies. -/
theorem adaptiveMark_count_binomial_le (choose : List (MarkedSite d) → Site d)
    (M k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    markedEnvironmentLaw d p {η | k ≤ ((Finset.range M).filter
      (fun j => η ∈ adaptiveMarkSuccess choose j)).card} ≤
      ENNReal.ofReal ((M.choose k : ℝ)*p^k) := by
  let U := (Finset.range M).powersetCard k
  have he : {η | k ≤ ((Finset.range M).filter (fun j => η ∈ adaptiveMarkSuccess choose j)).card} =
      ⋃ T : U, {η | ∀ j ∈ T.val, η ∈ adaptiveMarkSuccess choose j} := by
    ext η
    constructor
    · intro hη
      obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hη
      exact Set.mem_iUnion.mpr ⟨⟨T,Finset.mem_powersetCard.mpr
        ⟨hT.trans (Finset.filter_subset _ _),hc⟩⟩,fun j hj => (Finset.mem_filter.mp (hT hj)).2⟩
    · intro hη
      obtain ⟨⟨T,hT⟩,h⟩ := Set.mem_iUnion.mp hη
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hT
      rw [← hc]
      exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨hs hj,h j hj⟩)
  rw [he]
  calc
    _ ≤ ∑ T : U, markedEnvironmentLaw d p {η | ∀ j ∈ T.val, η ∈ adaptiveMarkSuccess choose j} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : U, (ENNReal.ofReal p)^k := Finset.sum_le_sum fun T _ => by
      have h := adaptiveMark_jointSuccess_le choose T.val hp
      rwa [(Finset.mem_powersetCard.mp T.property).2] at h
    _ = ENNReal.ofReal ((M.choose k : ℝ)*p^k) := by
      simp [U,Finset.card_powersetCard,nsmul_eq_mul,ENNReal.ofReal_mul,ENNReal.ofReal_pow,hp.1]
/-- Abort probability for the total newly disclosed marks across an
adaptive run of decisions. Revisiting a previously disclosed site
does not add another mark to the count. -/
theorem adaptiveMark_abort_mass_le (choose : List (MarkedSite d) → Site d)
    (M k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hk : 6*p*M ≤ k) :
    markedEnvironmentLaw d p {η | k ≤ ((Finset.range M).filter
      (fun j => η ∈ adaptiveMarkSuccess choose j)).card} ≤
      ENNReal.ofReal (Real.exp (-p*M)) :=
  (adaptiveMark_count_binomial_le choose M k hp).trans
    (ENNReal.ofReal_le_ofReal (binomial_mark_tail M k hp.1 hk))

/-- Marked sites actually disclosed by the adaptive experiment. -/
noncomputable def adaptiveDisclosedMarks (choose : List (MarkedSite d) → Site d)
    (η : MarkedEnvironment d) (n : ℕ) : Finset (Site d) :=
  (adaptiveMarkSites choose (adaptiveMarkRecord choose η n)).filter (fun x => (η x).1 = true)

theorem adaptiveDisclosedMarks_card (choose : List (MarkedSite d) → Site d)
    (η : MarkedEnvironment d) (M : ℕ) :
    (adaptiveDisclosedMarks choose η M).card =
      ((Finset.range M).filter (fun j => η ∈ adaptiveMarkSuccess choose j)).card := by
  induction M with
  | zero => simp [adaptiveDisclosedMarks,adaptiveMarkRecord,adaptiveMarkSites]
  | succ M ih =>
      let x := choose (adaptiveMarkRecord choose η M)
      let sites := adaptiveMarkSites choose (adaptiveMarkRecord choose η M)
      change ((insert x sites).filter fun y => (η y).1 = true).card = _
      rw [Finset.range_add_one,Finset.filter_insert,Finset.filter_insert]
      by_cases hmark : (η x).1 = true
      · by_cases hf : x ∈ sites
        · have hn : η ∉ adaptiveMarkSuccess choose M := fun he => he.1 hf
          have hx : x ∈ sites.filter (fun y => (η y).1 = true) := Finset.mem_filter.mpr ⟨hf,hmark⟩
          rw [ite_eq_left hmark,ite_eq_right hn,Finset.insert_eq_of_mem hx]
          exact ih
        · have hs : η ∈ adaptiveMarkSuccess choose M := ⟨hf,hmark⟩
          have hfirst : x ∉ sites.filter (fun y => (η y).1 = true) := fun hx => hf (Finset.mem_filter.mp hx).1
          have hlast : M ∉ (Finset.range M).filter (fun j => η ∈ adaptiveMarkSuccess choose j) :=
            fun hx => (Nat.lt_irrefl M) (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
          rw [ite_eq_left hmark,ite_eq_left hs,Finset.card_insert_of_notMem hfirst,Finset.card_insert_of_notMem hlast]
          exact congrArg (·+1) ih
      · have hs : η ∉ adaptiveMarkSuccess choose M := fun he => hmark he.2
        rw [ite_eq_right hmark,ite_eq_right hs]
        exact ih

theorem adaptiveDisclosedMarks_abort_le (choose : List (MarkedSite d) → Site d)
    (M k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (hk : 6*p*M ≤ k) :
    markedEnvironmentLaw d p {η | k ≤ (adaptiveDisclosedMarks choose η M).card} ≤
      ENNReal.ofReal (Real.exp (-p*M)) := by
  simp_rw [adaptiveDisclosedMarks_card]
  exact adaptiveMark_abort_mass_le choose M k hp hk

end LorentzMirror.Retention

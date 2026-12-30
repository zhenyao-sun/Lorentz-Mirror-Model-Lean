module

public import Lorentz.UniqueRay.ContactSelection
public import Lorentz.UniqueRay.GapExtraction
public import Lorentz.UniqueRay.TagTail

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

def meetsFuture (ω : Config) (e : Dart) (cut : ℤ) (x : Vertex) : Prop :=
  ∃ j ≥ cut, (orbit ω e j).tail = x

theorem measurableSet_meetsFuture (e : Dart) (cut : ℤ) (x : Vertex) :
    MeasurableSet {ω | meetsFuture ω e cut x} := by
  have he : {ω | meetsFuture ω e cut x} =
      ⋃ j : ℤ, ⋃ (_ : j ≥ cut), (fun ω ↦ (orbit ω e j).tail) ⁻¹' {x} := by
    ext ω
    simp [meetsFuture]
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    ((measurable_of_countable Dart.tail).comp (measurable_orbit e j)) (measurableSet_singleton x)

theorem measurableSet_flagsIn_eq (sites flags : Finset Vertex) :
    MeasurableSet {ω | flagsIn sites ω = flags} := by
  have he : {ω | flagsIn sites ω = flags} =
      ⋂ x : Vertex, {ω | x ∈ flagsIn sites ω ↔ x ∈ flags} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h x ↦ by rw [h], Finset.ext⟩
  rw [he]
  apply MeasurableSet.iInter
  intro x
  have h : MeasurableSet {ω : FlaggedConfig | x ∈ flagsIn sites ω} := by
    by_cases hx : x ∈ sites
    · simpa [flagsIn, hx] using
        measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply x)) measurable_const
    · simp [flagsIn, hx]
  by_cases hx : x ∈ flags
  · simpa [hx] using h
  · simpa only [hx, iff_false] using
      (show MeasurableSet {ω : FlaggedConfig | x ∉ flagsIn sites ω} from h.compl)

theorem measurableSet_windowVisits_eq (e : Dart) (lo hi : ℤ) (target : List Visit) :
    MeasurableSet {ω | windowVisits ω e lo hi = target} := by
  unfold windowVisits
  generalize (Finset.Icc lo hi).sort (· ≤ ·) = times
  induction times generalizing target with
  | nil => by_cases h : target = [] <;> simp [h]
  | cons t rest ih =>
    cases target with
    | nil => simp
    | cons a tail =>
      have hm : Measurable (fun ω : Config ↦ orbitVisit ω e t) :=
        measurable_const.prodMk ((measurable_of_countable Dart.tail).comp (measurable_orbit e t))
      simpa only [List.map_cons, List.cons.injEq, Set.ofPred_and] using
        (measurableSet_eq_fun hm measurable_const).inter (ih tail)

/-- Shared sites retained by erasing the physical past alone. Flags
outside the given window are absent from this finite contact test. -/
noncomputable def retainedPastContacts (sites : Finset Vertex) (e : Dart) (lo hi : ℤ)
    (ω : FlaggedConfig) : Finset Vertex :=
  sites.filter fun x ↦
    x ∈ (sparseErase (flagsIn sites ω) (windowVisits (flaggedPhysical ω) e lo hi)).map Prod.snd ∧
      x ≠ (orbit (flaggedPhysical ω) e hi).tail ∧ meetsFuture (flaggedPhysical ω) e (hi + 1) x

private theorem measurableSet_retainedPastContacts_eq (sites : Finset Vertex) (e : Dart)
    (lo hi : ℤ) (target : Finset Vertex) :
    MeasurableSet {ω | retainedPastContacts sites e lo hi ω = target} := by
  have he : {ω | retainedPastContacts sites e lo hi ω = target} =
      ⋃ flags : Finset Vertex, ⋃ visits : List Visit,
        {ω | flagsIn sites ω = flags} ∩
        {ω | windowVisits (flaggedPhysical ω) e lo hi = visits} ∩
        ⋂ x : Vertex, {ω | (x ∈ sites ∧ x ∈ (sparseErase flags visits).map Prod.snd ∧
          x ≠ (orbit (flaggedPhysical ω) e hi).tail ∧
          meetsFuture (flaggedPhysical ω) e (hi + 1) x) ↔ x ∈ target} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨flagsIn sites ω, windowVisits (flaggedPhysical ω) e lo hi, ⟨rfl, rfl⟩, ?_⟩
      simpa only [retainedPastContacts, Finset.ext_iff, Finset.mem_filter] using h
    · rintro ⟨flags, visits, ⟨rfl, rfl⟩, hx⟩
      exact Finset.ext fun x ↦ by simpa only [retainedPastContacts, Finset.mem_filter] using hx x
  rw [he]
  refine MeasurableSet.iUnion fun flags ↦ MeasurableSet.iUnion fun visits ↦
    ((measurableSet_flagsIn_eq sites flags).inter
      ((measurableSet_windowVisits_eq e lo hi visits).preimage measurable_flaggedPhysical)).inter
        (MeasurableSet.iInter fun x ↦ ?_)
  have hFuture := (measurableSet_meetsFuture e (hi + 1) x).preimage measurable_flaggedPhysical
  have hne : MeasurableSet {ω : FlaggedConfig | x ≠ (orbit (flaggedPhysical ω) e hi).tail} :=
    (measurableSet_eq_fun measurable_const ((measurable_of_countable Dart.tail).comp
      ((measurable_orbit e hi).comp measurable_flaggedPhysical))).compl
  have h : MeasurableSet {ω : FlaggedConfig | x ≠ (orbit (flaggedPhysical ω) e hi).tail ∧
      meetsFuture (flaggedPhysical ω) e (hi + 1) x} := hne.inter hFuture
  by_cases hx : x ∈ sites <;> by_cases hv : x ∈ (sparseErase flags visits).map Prod.snd <;>
    by_cases ht : x ∈ target <;>
      simp only [hx, hv, ht, true_and, false_and, iff_true, iff_false]
  all_goals first
    | exact h
    | exact h.compl
    | exact MeasurableSet.univ
    | exact MeasurableSet.empty

theorem retainedPastContacts_agree {sites : Finset Vertex} {e : Dart} {lo hi : ℤ}
    {ω ω' : FlaggedConfig}
    (he : ¬ Periodic (flaggedPhysical ω) e) (hphysical : flaggedPhysical ω = flaggedPhysical ω')
    (hout : ∀ x ∉ retainedPastContacts sites e lo hi ω, ω x = ω' x) :
    retainedPastContacts sites e lo hi ω = retainedPastContacts sites e lo hi ω' := by
  let physical := flaggedPhysical ω
  let times := (Finset.Icc lo hi).sort (· ≤ ·)
  have hflags (x : Vertex) (hx : ∀ j ≥ hi + 1, (orbit physical e j).tail ≠ x) :
      x ∈ flagsIn sites ω ↔ x ∈ flagsIn sites ω' := by
    have hnot : x ∉ retainedPastContacts sites e lo hi ω := by
      intro h
      obtain ⟨j, hj, hEq⟩ := (Finset.mem_filter.mp h).2.2.2
      exact hx j hj hEq
    simp [flagsIn, hout x hnot]
  have heq := sparseErase_past_ignore_opposite_flags he (hi + 1) times
    (fun j hj ↦ by
      have hj' := (Finset.mem_Icc.mp ((Finset.mem_sort _).mp hj)).2
      omega)
    (flagsIn sites ω) (flagsIn sites ω') hflags
  change sparseErase (flagsIn sites ω) (windowVisits (flaggedPhysical ω) e lo hi) =
    sparseErase (flagsIn sites ω') (windowVisits (flaggedPhysical ω) e lo hi) at heq
  simp only [retainedPastContacts, ← hphysical, heq]


/-- The probability of at least `k` shared contacts in the erased past
with all their flags off has the manuscript's product bound. The chosen
contacts may depend on the whole physical future. -/
theorem flaggedLaw_retainedPastContacts_allOff_le
    (q rate : ℝ) (sites : Finset Vertex) (hq : 0 < q ∧ q < 1)
    (hrate : 0 ≤ rate) (hrateUpper : rate / 3 ≤ 1)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (e : Dart) (lo hi : ℤ) (k : ℕ) :
    flaggedLaw q rate sites hq hrate hsmall
      {ω | ¬ Periodic (flaggedPhysical ω) e ∧
        k ≤ (retainedPastContacts sites e lo hi ω).card ∧
        ∀ x ∈ retainedPastContacts sites e lo hi ω, (ω x).2 = false} ≤
      ENNReal.ofReal ((1 - rate / 3) ^ k) := by
  let C := retainedPastContacts sites e lo hi
  let select (ω : FlaggedConfig) : Option (Finset Vertex) :=
    if ¬ Periodic (flaggedPhysical ω) e ∧ k ≤ (C ω).card then some (C ω) else none
  have hsel (ω : FlaggedConfig) (read : Finset Vertex) : select ω = some read ↔
      ¬ Periodic (flaggedPhysical ω) e ∧ k ≤ read.card ∧ C ω = read := by
    dsimp only [select]
    split
    · rename_i h
      exact ⟨fun hw ↦ ⟨h.1, Option.some.inj hw ▸ h.2, Option.some.inj hw⟩,
        fun hw ↦ congrArg some hw.2.2⟩
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      exact fun hw ↦ h ⟨hw.1, hw.2.2.symm ▸ hw.2.1⟩
  have hm (read : Finset Vertex) : MeasurableSet {ω | select ω = some read} := by
    have hEq : {ω | select ω = some read} = {ω | ¬ Periodic (flaggedPhysical ω) e} ∩
        ({ω : FlaggedConfig | k ≤ read.card} ∩ {ω | C ω = read}) := by
      ext ω
      simpa only [Set.mem_ofPred_eq, Set.mem_inter_iff] using hsel ω read
    rw [hEq]
    exact ((measurableSet_periodic e).compl.preimage measurable_flaggedPhysical).inter
      ((by by_cases h : k ≤ read.card <;> simp [h] : MeasurableSet {ω : FlaggedConfig | k ≤ read.card}).inter
        (measurableSet_retainedPastContacts_eq sites e lo hi read))
  have hs (ω : FlaggedConfig) (read : Finset Vertex) (h : select ω = some read) :
      read ⊆ sites ∧ k ≤ read.card := by
    obtain ⟨_, hk, hEq⟩ := (hsel ω read).mp h
    exact ⟨hEq ▸ Finset.filter_subset _ _, hk⟩
  have hstable (ω ω' : FlaggedConfig) (read : Finset Vertex) (h : select ω = some read)
      (hInside : ∀ x ∈ read, (ω x).1 = (ω' x).1)
      (hOutside : ∀ x ∉ read, ω x = ω' x) : select ω' = some read := by
    obtain ⟨he, hk, hEq⟩ := (hsel ω read).mp h
    have hphysical : flaggedPhysical ω = flaggedPhysical ω' := by
      funext x
      by_cases hx : x ∈ read
      · exact hInside x hx
      · exact congrArg Prod.fst (hOutside x hx)
    have ha := retainedPastContacts_agree he hphysical (sites := sites) (lo := lo) (hi := hi)
      (e := e) (fun x hx ↦ hOutside x (hEq ▸ hx))
    exact (hsel ω' read).mpr ⟨hphysical ▸ he, hk, ha.symm.trans hEq⟩
  apply le_trans (measure_mono ?_)
    (flaggedLaw_selected_all_off_le q rate sites hq hrate hrateUpper hsmall select hm k hs hstable)
  rintro ω ⟨he, hk, hoff⟩
  exact ⟨C ω, (hsel ω (C ω)).mpr ⟨he, hk, rfl⟩, hoff⟩


theorem mark_survives_past_stack_head {ω : Config} {e : Dart} {flags : Finset Vertex}
    {lo cut hi : ℤ} (hlo : lo ≤ cut) (hhi : cut ≤ hi)
    (hs : orbitVisit ω e cut ∈ sparseErase flags (windowVisits ω e lo hi)) :
    ∃ older, Surgery.eraseFrom (flagKey flags) [] (windowVisits ω e lo cut) =
      orbitVisit ω e cut :: older := by
  let mark := orbitVisit ω e cut
  let earlier := windowVisits ω e lo (cut - 1)
  let later := windowVisits ω e (cut + 1) hi
  have hsplit : windowVisits ω e lo cut = earlier ++ [mark] := by
    rw [windowVisits_split ω e lo (cut - 1) cut (by omega) (by omega),
      sub_add_cancel]
    simp [earlier, mark, windowVisits]
  have hnot₁ : mark ∉ earlier := fun h ↦ by
    have h' := (mem_windowVisits.mp h).2.1
    change cut ≤ cut - 1 at h'
    omega
  have hnot₂ : mark ∉ later := fun h ↦ by
    have h' := (mem_windowVisits.mp h).1
    change cut + 1 ≤ cut at h'
    omega
  have hstack : mark ∉ Surgery.eraseFrom (flagKey flags) [] earlier :=
    Surgery.not_mem_eraseFrom _ (by simp) hnot₁
  have hkey : flagKey flags mark ∉
      (Surgery.eraseFrom (flagKey flags) [] earlier).map (flagKey flags) := by
    intro h
    have hstep : mark ∉ Surgery.eraseStep (flagKey flags)
        (Surgery.eraseFrom (flagKey flags) [] earlier) mark := by
      rw [Surgery.eraseStep, ite_eq_left h]
      exact fun h' ↦ hstack ((List.dropWhile_sublist _).subset h')
    apply Surgery.not_mem_eraseFrom (flagKey flags) hstep hnot₂
    change mark ∈ sparseErase flags (windowVisits ω e lo hi) at hs
    rw [windowVisits_split ω e lo cut hi (by omega) hhi, hsplit] at hs
    simp only [sparseErase, Surgery.erase, List.mem_reverse, Surgery.eraseFrom_append,
      Surgery.eraseFrom_cons, Surgery.eraseFrom_nil] at hs
    exact hs
  exact ⟨Surgery.eraseFrom (flagKey flags) [] earlier, by
    rw [hsplit, Surgery.eraseFrom_append, Surgery.eraseFrom_cons, Surgery.eraseFrom_nil,
      Surgery.eraseStep_of_fresh _ _ _ hkey]⟩

/-- Survival of the marked arrival forces all retained contacts off, as
long as the exploration includes the future visits to the flag window. -/
theorem retainedPastContacts_allOff_of_mark_survives
    (sites : Finset Vertex) (e : Dart) (ω : FlaggedConfig) {lo cut hi : ℤ}
    (hlo : lo ≤ cut) (hhi : cut ≤ hi)
    (hwindow : ∀ j, (orbit (flaggedPhysical ω) e j).tail ∈ sites → j ≤ hi)
    (hs : orbitVisit (flaggedPhysical ω) e cut ∈
      sparseErase (flagsIn sites ω) (windowVisits (flaggedPhysical ω) e lo hi)) :
    ∀ x ∈ retainedPastContacts sites e lo cut ω, (ω x).2 = false := by
  let φ := flaggedPhysical ω
  let flags := flagsIn sites ω
  let past := windowVisits φ e lo cut
  let future := windowVisits φ e (cut + 1) hi
  let mark := orbitVisit φ e cut
  have hnot : mark ∉ future := fun h ↦ by
    have h' := (mem_windowVisits.mp h).1
    change cut + 1 ≤ cut at h'
    omega
  obtain ⟨older, hstack⟩ := mark_survives_past_stack_head hlo hhi hs
  change Surgery.eraseFrom (flagKey flags) [] past = mark :: older at hstack
  intro x hx
  obtain ⟨hxS, hxPast, hxNe, j, hj, htail⟩ := Finset.mem_filter.mp hx
  have hxStack : x ∈ (mark :: older).reverse.map Prod.snd := by
    change x ∈ (sparseErase flags past).map Prod.snd at hxPast
    simp only [sparseErase, Surgery.erase, hstack] at hxPast
    exact hxPast
  obtain ⟨a, ha, hax⟩ := List.mem_map.mp hxStack
  rw [List.mem_reverse] at ha
  have ha' := (List.mem_cons.mp ha).resolve_left (fun h ↦ hxNe (hax.symm.trans (congrArg Prod.snd h)))
  let b := orbitVisit φ e j
  have hb : b ∈ future := mem_windowVisits.mpr ⟨hj, hwindow j (htail.symm ▸ hxS), rfl⟩
  have hcast : mark ∈ sparseErase flags (past ++ future) := by
    change mark ∈ sparseErase flags
      (windowVisits φ e lo cut ++ windowVisits φ e (cut + 1) hi)
    rw [← windowVisits_split φ e lo cut hi (by omega) hhi]
    exact hs
  have hOff := unflagged_of_surviving_cut flags past future mark hnot hcast older hstack
    a ha' b hb (hax.trans htail.symm)
  rw [hax] at hOff
  cases h : (ω x).2
  · rfl
  · exact (hOff (Finset.mem_filter.mpr ⟨hxS, h⟩)).elim

/-- A surviving root with many retained contacts is exponentially unlikely
in the number of such contacts. The upper end of the finite exploration
may depend on the physical field. -/
theorem flaggedLaw_survivingPast_many_contacts_le
    (q rate : ℝ) (sites : Finset Vertex) (hq : 0 < q ∧ q < 1)
    (hrate : 0 ≤ rate) (hrateUpper : rate / 3 ≤ 1)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (e : Dart) {lo cut : ℤ} (hlo : lo ≤ cut) (k : ℕ) :
    flaggedLaw q rate sites hq hrate hsmall
      {ω | ¬ Periodic (flaggedPhysical ω) e ∧
        k ≤ (retainedPastContacts sites e lo cut ω).card ∧
        ∃ hi ≥ cut,
          (∀ j, (orbit (flaggedPhysical ω) e j).tail ∈ sites → j ≤ hi) ∧
          orbitVisit (flaggedPhysical ω) e cut ∈
            sparseErase (flagsIn sites ω) (windowVisits (flaggedPhysical ω) e lo hi)} ≤
      ENNReal.ofReal ((1 - rate / 3) ^ k) := by
  apply le_trans (measure_mono ?_)
    (flaggedLaw_retainedPastContacts_allOff_le q rate sites hq hrate hrateUpper hsmall e lo cut k)
  rintro ω ⟨he, hk, hi, hhi, hwindow, hs⟩
  exact ⟨he, hk, retainedPastContacts_allOff_of_mark_survives sites e ω hlo hhi hwindow hs⟩

end Lorentz.UniqueRay

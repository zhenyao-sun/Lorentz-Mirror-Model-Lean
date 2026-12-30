import LorentzMirror.Affine.RawMidpointHits
import LorentzMirror.Affine.RawTermination
import LorentzMirror.Affine.ExteriorDefectCharge

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

theorem PhysicalReport.eq_history {ask : Adaptive.Query (Site d)} {field : Site d → Bool}
    {h : List Bool} (hh : PhysicalReport ask field h) :
    Adaptive.physicalHistory ask field h.length = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h b ih =>
    have he := hh h.length (by simp)
    have hx : field (ask h) = b := by
      simpa [List.take_append_of_le_length le_rfl, List.getElem_append_right le_rfl] using he
    simp only [List.length_append, List.length_singleton, Adaptive.physicalHistory]
    rw [ih hh.prefix, hx]

theorem PhysicalReport.congr_footprint {cutoff : ℕ} {s : SearchState d} {h : List Bool}
    {field field' : Site d → Bool} (hr : PhysicalReport (query cutoff s) field h)
    (he : ∀ x ∈ transcriptFootprint cutoff s h, field' x = field x) :
    PhysicalReport (query cutoff s) field' h := by
  intro j hj
  rw [he _ (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr hj, rfl⟩))]
  exact hr j hj

theorem physical_stops (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (hc : 1 < cutoff) (f : Site d → Bool) :
    let s := initial lo₁ lo₂ normal K
    ∃ n, (replay cutoff s (Adaptive.physicalHistory (query cutoff s) f n)).pending = [] := by
  let s := initial lo₁ lo₂ normal K
  let T := cutoff * (4 * searchBudget d K)
  refine ⟨T, two_window_terminates cutoff lo₁ lo₂ normal K hc _ ?_⟩
  rw [physicalHistory_length]

/-- Stop the finite physical transcript at the first empty queue. Dummy
queries after a stop never enter its footprint or any exterior report. -/
noncomputable def stoppedTranscript (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (field : Site d → Bool) : List Bool := by
  classical
  exact Adaptive.physicalHistory (query cutoff (initial lo₁ lo₂ normal K)) field
    (Nat.find (physical_stops cutoff lo₁ lo₂ normal K hc field))

theorem stoppedTranscript_report (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (field : Site d → Bool) :
    PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) field
      (stoppedTranscript cutoff lo₁ lo₂ normal K hc field) := physicalHistory_report _ _ _

theorem stoppedTranscript_stops (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (field : Site d → Bool) :
    (replay cutoff (initial lo₁ lo₂ normal K)
      (stoppedTranscript cutoff lo₁ lo₂ normal K hc field)).pending = [] :=
  Nat.find_spec (physical_stops cutoff lo₁ lo₂ normal K hc field)

theorem stoppedTranscript_no_dummy (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (field : Site d → Bool) (j : ℕ)
    (hj : j < (stoppedTranscript cutoff lo₁ lo₂ normal K hc field).length) :
    (replay cutoff (initial lo₁ lo₂ normal K)
      ((stoppedTranscript cutoff lo₁ lo₂ normal K hc field).take j)).pending ≠ [] := by
  classical
  unfold stoppedTranscript at hj ⊢
  rw [physicalHistory_length] at hj
  exact fun h => Nat.find_min (physical_stops cutoff lo₁ lo₂ normal K hc field) hj
    (by rwa [physicalHistory_take _ _ hj.le] at h)

/-- Matching the flags read by the stopped transcript determines it
exactly, including its stopping index. -/
theorem stoppedTranscript_congr {cutoff : ℕ} {lo₁ lo₂ : Site d} {normal : Fin d}
    {K : ℕ} {hc : 1 < cutoff} {f f' : Site d → Bool}
    (he : ∀ x ∈ transcriptFootprint cutoff (initial lo₁ lo₂ normal K)
      (stoppedTranscript cutoff lo₁ lo₂ normal K hc f), f' x = f x) :
    stoppedTranscript cutoff lo₁ lo₂ normal K hc f' =
      stoppedTranscript cutoff lo₁ lo₂ normal K hc f := by
  classical
  let s := initial lo₁ lo₂ normal K
  let h := stoppedTranscript cutoff lo₁ lo₂ normal K hc f
  let n := Nat.find (physical_stops cutoff lo₁ lo₂ normal K hc f')
  have hh := (PhysicalReport.congr_footprint (stoppedTranscript_report cutoff lo₁ lo₂ normal K hc f) he).eq_history
  change Adaptive.physicalHistory (query cutoff s) f' h.length = h at hh
  have hn : n ≤ h.length := Nat.find_min' (physical_stops cutoff lo₁ lo₂ normal K hc f')
    (by rw [hh]; exact stoppedTranscript_stops cutoff lo₁ lo₂ normal K hc f)
  have hnot : ¬n < h.length := by
    intro hlt
    apply stoppedTranscript_no_dummy cutoff lo₁ lo₂ normal K hc f n hlt
    have heq : Adaptive.physicalHistory (query cutoff s) f' n = h.take n :=
      (physicalHistory_take _ _ hn).symm.trans (congrArg (List.take n) hh)
    rw [← heq]
    exact stoppedTranscript_stops cutoff lo₁ lo₂ normal K hc f'
  have hlen : n = h.length := le_antisymm hn (Nat.le_of_not_gt hnot)
  change Adaptive.physicalHistory (query cutoff s) f' n = h
  rwa [hlen]

/-- A common finite type for adaptive reports. Entries at erased sites
are filled with a fixed straight matching. Their flags remain visible. -/
abbrev AdaptiveShape (V : CutVolume d) := (V.sites → Bool) × (V.sites → Matching d)

def extendFlags (V : CutVolume d) (f : V.sites → Bool) : Site d → Bool :=
  fun x => if h : x ∈ V.sites then f ⟨x, h⟩ else false

noncomputable def adaptiveErased (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (f : V.sites → Bool) : Finset (Site d) :=
  transcriptErased cutoff (initial lo₁ lo₂ normal K)
    (stoppedTranscript cutoff lo₁ lo₂ normal K hc (extendFlags V f))

noncomputable def adaptiveExterior (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (η : Site d → Bool × Matching d) : AdaptiveShape V := by
  classical
  let f : V.sites → Bool := fun x => (η x.val).1
  exact (f, fun x => if x.val ∈ adaptiveErased V cutoff lo₁ lo₂ normal K hc f
    then Matching.straight d else (η x.val).2)

theorem adaptiveExterior_measurable (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) :
    Measurable (adaptiveExterior V cutoff lo₁ lo₂ normal K hc) := by
  classical
  let mask (a : V.sites → Bool × Matching d) : AdaptiveShape V :=
    (fun x => (a x).1, fun x =>
      if x.val ∈ adaptiveErased V cutoff lo₁ lo₂ normal K hc (fun x => (a x).1)
        then Matching.straight d else (a x).2)
  have hm : Measurable mask := fun T _ => (mask ⁻¹' T).to_countable.measurableSet
  exact hm.comp V.sites.measurable_restrict

/-- For a good physical sample whose queries are in the volume, the
adaptive mask is exactly the erased set of its actual stopped transcript. -/
theorem adaptiveErased_eq_physical (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (η : Site d → Bool × Matching d)
    (hfit : transcriptFootprint cutoff (initial lo₁ lo₂ normal K)
      (stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)) ⊆ V.sites) :
    adaptiveErased V cutoff lo₁ lo₂ normal K hc (fun x => (η x.val).1) =
      transcriptErased cutoff (initial lo₁ lo₂ normal K)
        (stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)) := by
  unfold adaptiveErased
  rw [stoppedTranscript_congr (f := fun x => (η x).1)]
  intro x hx
  simp [extendFlags, hfit hx]

/-- Each adaptive exterior fiber at a realized report is the fixed
flag-and-exterior-matching fiber for the erased set encoded by its flags.
The entire finite collection is disjoint even when the erased sets vary. -/
theorem adaptiveExterior_fibre (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (η : Site d → Bool × Matching d) :
    adaptiveExterior V cutoff lo₁ lo₂ normal K hc ⁻¹'
      {adaptiveExterior V cutoff lo₁ lo₂ normal K hc η} =
    shapeFibre V (adaptiveErased V cutoff lo₁ lo₂ normal K hc (fun x => (η x.val).1))
      (fun x => (η x).1) (fun x => (η x).2) := by
  classical
  let erased := adaptiveErased V cutoff lo₁ lo₂ normal K hc (fun x => (η x.val).1)
  ext ζ
  constructor
  · intro h
    have hζ : adaptiveExterior V cutoff lo₁ lo₂ normal K hc ζ =
        adaptiveExterior V cutoff lo₁ lo₂ normal K hc η := h
    have hf : (fun (x : V.sites) => (ζ x.val).1) = fun x => (η x.val).1 :=
      (Prod.mk.inj hζ).1
    refine ⟨fun x hx => congrFun hf ⟨x, hx⟩, fun x hx he => ?_⟩
    have hm := congrFun (Prod.mk.inj hζ).2 ⟨x, hx⟩
    change (if x ∈ adaptiveErased V cutoff lo₁ lo₂ normal K hc _ then _ else _) =
      (if x ∈ erased then _ else _) at hm
    rwa [hf, if_neg he, if_neg he] at hm
  · rintro ⟨hf, hm⟩
    change adaptiveExterior V cutoff lo₁ lo₂ normal K hc ζ =
      adaptiveExterior V cutoff lo₁ lo₂ normal K hc η
    have he : (fun (x : V.sites) => (ζ x.val).1) = fun x => (η x.val).1 :=
      funext fun x => hf x.val x.property
    apply Prod.ext he
    funext x
    change (if x.val ∈ adaptiveErased V cutoff lo₁ lo₂ normal K hc _ then _ else _) =
      (if x.val ∈ erased then _ else _)
    rw [he]
    by_cases hx : x.val ∈ erased
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx]
      exact hm _ x.property hx

/-- A physical sample is chargeable if its actual stopped transcript fits
in the volume and exposes a bounded forcing circuit. No choices made
after reading interior matchings enter the adaptive report. -/
def adaptiveForceable (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (window : Finset (Site d)) (L : ℕ) :
    Set (Site d → Bool × Matching d) :=
  {η |
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let E := transcriptErased cutoff s flags
    transcriptFootprint cutoff s flags ⊆ V.sites ∧
      (∀ x ∈ E, (η x).1 = true) ∧
      ∃ n ≤ L, ∃ C : ExteriorCircuit V (fun x => (η x).2) E n, ∃ i : Fin n,
        (C.sites i).val ∈ window}

noncomputable def adaptiveForceableReports (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (window : Finset (Site d)) (L : ℕ) :
    Finset (AdaptiveShape V) := by
  classical
  exact Finset.univ.filter fun a => ∃ η ∈ adaptiveForceable V cutoff lo₁ lo₂ normal K hc window L,
    adaptiveExterior V cutoff lo₁ lo₂ normal K hc η = a

/-- Charge the entire adaptive event using a single finite report map.
In particular it is unnecessary to sum the bounds for all possible
erased sets separately. -/
theorem adaptiveForceable_charge (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (window : Finset (Site d)) (L : ℕ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (adaptiveForceable V cutoff lo₁ lo₂ normal K hc window L) ≤ μ (windowDefect V window) := by
  classical
  dsimp only
  let μ := Retention.markedEnvironmentLaw d p
  letI : IsFiniteMeasure μ := by unfold μ Retention.markedEnvironmentLaw; infer_instance
  let reports := adaptiveForceableReports V cutoff lo₁ lo₂ normal K hc window L
  let report := adaptiveExterior V cutoff lo₁ lo₂ normal K hc
  let event := ⋃ a ∈ reports, report ⁻¹' {a}
  let c : ℝ := 1 / (2 * (d : ℝ) - 1)
  have hsub : adaptiveForceable V cutoff lo₁ lo₂ normal K hc window L ⊆ event := by
    intro η hη
    exact Set.mem_iUnion.mpr ⟨report η, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, η, hη, rfl⟩, rfl⟩⟩
  refine (mul_le_mul' (show ENNReal.ofReal (c ^ L) ≤ ENNReal.ofReal (c ^ L) from le_rfl) (measure_mono hsub)).trans ?_
  apply exterior_charge report (adaptiveExterior_measurable V cutoff lo₁ lo₂ normal K hc)
    reports (windowDefect V window) (windowDefect_measurable V window)
  intro a ha hpos
  obtain ⟨η, hgood, hrep⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hfit, hmarked, n, hn, C, i, hi⟩ := hgood
  rw [← hrep, adaptiveExterior_fibre,
    adaptiveErased_eq_physical V cutoff lo₁ lo₂ normal K hc η hfit] at hpos ⊢
  let s := initial lo₁ lo₂ normal K
  let E := transcriptErased cutoff s (stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1))
  let fibre := shapeFibre V E (fun x => (η x).1) (fun x => (η x).2)
  let ν := cond μ fibre
  let inactive : Set (Site d → Bool × Matching d) :=
    {ζ | ¬V.Active (fun x => (ζ x).2) (.inl (C.sites i, C.leave i))}
  have hcost : c ^ n ≤ (ν inactive).toReal := C.inactive_on_shapeFibre _ hmarked hp hp1 hpos i
  have hmono : ν inactive ≤ ν (windowDefect V window) := by
    apply measure_mono_ae
    filter_upwards [ae_cond_mem (μ := μ) (shapeFibre_measurable V E _ _)] with ζ hf hz
    have hmf := hmarked _ (C.forcedSites_erased (C.forcedSite i).property)
    exact ⟨(C.sites i, C.leave i), hi, (hf.1 _ (C.sites i).property).trans hmf, hz⟩
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt normal.isLt))
  have hnonneg : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hone : c ≤ 1 := (div_le_one (by linarith : 0 < 2 * (d : ℝ) - 1)).mpr (by linarith)
  change ENNReal.ofReal (c ^ L) ≤ ν (windowDefect V window)
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hnonneg hone hn)).trans
    ((ENNReal.ofReal_le_ofReal hcost).trans (ENNReal.ofReal_toReal_le.trans hmono))

end LorentzMirror.Affine.Raw

import LorentzMirror.Affine.AdaptiveFaceMultiplicity

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The windows in the forcing charge may follow the marks in the
report. Their selection is determined by the visible finite flags. -/
def flagWindowDefect (V : CutVolume d) (window : (V.sites → Bool) → Finset (Site d)) :
    Set (Site d → Bool × Matching d) :=
  {η | η ∈ windowDefect V (window (fun x => (η x.val).1))}

theorem flagWindowDefect_measurable (V : CutVolume d)
    (window : (V.sites → Bool) → Finset (Site d)) : MeasurableSet (flagWindowDefect V window) := by
  let f (η : Site d → Bool × Matching d) (x : V.sites) := (η x.val).1
  have hf : Measurable f := measurable_pi_iff.2 fun x => measurable_fst.comp (measurable_pi_apply x.val)
  have he : flagWindowDefect V window = ⋃ u, f ⁻¹' {u} ∩ windowDefect V (window u) := by
    ext η
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨f η,rfl,h⟩
    · intro h
      obtain ⟨u,hu,hm⟩ := Set.mem_iUnion.mp h
      change f η = u at hu
      simpa [flagWindowDefect, f, ← hu] using hm
  rw [he]
  exact MeasurableSet.iUnion fun u => (hf (measurableSet_singleton _)).inter (windowDefect_measurable V _)

/-- The adaptive exterior circuit remains chargeable when its
witness must lie in a window selected by the flags. -/
def flagWindowForceable (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (window : (V.sites → Bool) → Finset (Site d))
    (L : ℕ) : Set (Site d → Bool × Matching d) :=
  {η | η ∈ adaptiveForceable V cutoff lo₁ lo₂ normal K hc (window (fun x => (η x.val).1)) L}

theorem flagWindowForceable_charge (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (window : (V.sites → Bool) → Finset (Site d))
    (L : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (flagWindowForceable V cutoff lo₁ lo₂ normal K hc window L) ≤ μ (flagWindowDefect V window) := by
  intro μ
  let : IsFiniteMeasure μ := by dsimp [μ,Retention.markedEnvironmentLaw]; infer_instance
  let report := adaptiveExterior V cutoff lo₁ lo₂ normal K hc
  let good := flagWindowForceable V cutoff lo₁ lo₂ normal K hc window L
  let reports := (Finset.univ : Finset (AdaptiveShape V)).filter fun a => ∃ η ∈ good, report η = a
  let event := ⋃ a ∈ reports, report ⁻¹' {a}
  let c : ℝ := 1 / (2 * (d : ℝ) - 1)
  have hsub : good ⊆ event := by
    intro η hη
    exact Set.mem_iUnion₂.mpr ⟨report η,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨η,hη,rfl⟩⟩,rfl⟩
  refine (mul_le_mul' (show ENNReal.ofReal (c^L) ≤ ENNReal.ofReal (c^L) from le_rfl)
    (measure_mono hsub)).trans ?_
  apply exterior_charge report (adaptiveExterior_measurable V cutoff lo₁ lo₂ normal K hc)
    reports (flagWindowDefect V window) (flagWindowDefect_measurable V window)
  intro a ha hpos
  obtain ⟨η, ⟨hfit,hmarked,n,hn,C,i,hi⟩, hrep⟩ := (Finset.mem_filter.mp ha).2
  rw [← hrep, adaptiveExterior_fibre,
    adaptiveErased_eq_physical V cutoff lo₁ lo₂ normal K hc η hfit] at hpos ⊢
  let s := initial lo₁ lo₂ normal K
  let E := transcriptErased cutoff s (stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1))
  let fibre := shapeFibre V E (fun x => (η x).1) (fun x => (η x).2)
  let ν := cond μ fibre
  let inactive : Set (Site d → Bool × Matching d) :=
    {ζ | ¬V.Active (fun x => (ζ x).2) (.inl (C.sites i, C.leave i))}
  have hcost : c ^ n ≤ (ν inactive).toReal := C.inactive_on_shapeFibre _ hmarked hp hp1 hpos i
  have hmono : ν inactive ≤ ν (flagWindowDefect V window) := by
    apply measure_mono_ae
    filter_upwards [ae_cond_mem (μ := μ) (shapeFibre_measurable V E _ _)] with ζ hf hz
    have he : (fun x : V.sites => (ζ x.val).1) = fun x => (η x.val).1 :=
      funext fun x => hf.1 x.val x.property
    have hm := hmarked _ (C.forcedSites_erased (C.forcedSite i).property)
    exact ⟨(C.sites i,C.leave i),he.symm ▸ hi,(hf.1 _ (C.sites i).property).trans hm,hz⟩
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt normal.isLt))
  have hnonneg : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hone : c ≤ 1 := (div_le_one (by linarith : 0 < 2*(d : ℝ)-1)).mpr (by linarith)
  change ENNReal.ofReal (c^L) ≤ ν (flagWindowDefect V window)
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hnonneg hone hn)).trans
    ((ENNReal.ofReal_le_ofReal hcost).trans (ENNReal.ofReal_toReal_le.trans hmono))

/-- Removing all marks outside the box preserves every realised gap
whose two marked endpoints are inside the box. -/
theorem gapReaches_restrict_flags {V : CutVolume d} {f : Site d → Bool}
    {axis : Fin d} {K : ℕ} {lo : Site d} {x : VolumeSite V}
    (h : GapReaches V f axis K lo x) :
    GapReaches V (extendFlags V fun a => f a.val) axis K lo x := by
  have ha {a b : VolumeSite V} :
      (markGapGraph V f).Adj a b → (markGapGraph V (extendFlags V fun a => f a.val)).Adj a b := by
    rintro ⟨v,hx,hy,n,hn,hend,hblank⟩
    refine ⟨v,by simpa [extendFlags,a.property] using hx,
      by simpa [extendFlags,b.property] using hy,n,hn,hend,?_⟩
    intro i hi hn'
    by_cases hm : raySite a.val v i ∈ V.sites <;> simp [extendFlags,hm,hblank i hi hn']
  have hball (j : ℕ) : markGapBall V f x j ⊆ markGapBall V (extendFlags V fun a => f a.val) x j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      intro a ha'
      obtain ⟨b,hb,hab⟩ := Finset.mem_biUnion.mp ha'
      refine Finset.mem_biUnion.mpr ⟨b,ih hb,?_⟩
      rcases Finset.mem_insert.mp hab with rfl | hn
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ha (Finset.mem_filter.mp hn).2⟩)
  obtain ⟨y,hy,hlo⟩ := h
  exact ⟨y,hball K hy,hlo⟩

/-- The charged sites must be in the common face envelope and have a
booked root reachable through actual mark gaps. -/
noncomputable def faceGapWindow (V : CutVolume d) (region : Finset (Site d))
    (normal : Fin d) (K : ℕ) (lo₁ lo₂ : Site d) (f : V.sites → Bool) : Finset (Site d) :=
  region.filter fun x => ∃ hx : x ∈ V.sites,
    GapReaches V (extendFlags V f) normal K lo₁ ⟨x,hx⟩ ∨
    GapReaches V (extendFlags V f) normal K lo₂ ⟨x,hx⟩

/-- The witness chosen by the actual same-midpoint selector stays
reachable from one of the two booked roots when its matching is
forced. This is the localized self-link charge used for annealing. -/
theorem midpointSelectedSameRoot_gap_charge (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (region : Finset (Site d)) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ)-1))^(2*K+2)) *
      μ (midpointSelectedSameRoot V cutoff lo₁ lo₂ normal K hc region) ≤
      μ (flagWindowDefect V (faceGapWindow V region normal K lo₁ lo₂)) := by
  intro μ
  refine (mul_le_mul' le_rfl (measure_mono ?_)).trans
    (flagWindowForceable_charge V cutoff lo₁ lo₂ normal K hc
      (faceGapWindow V region normal K lo₁ lo₂) (2*K+2) hp hp1)
  intro η hη
  obtain ⟨hfield,hintact,h,hfit,i,j,u,v,second,a,b,hi,hj,hsel,hy⟩ := hη
  let s := initial lo₁ lo₂ normal K
  let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
  let edge := midpointForestEdge cutoff lo₁ lo₂ normal K flags h
  let core := transcriptErased cutoff s flags
  let reg := stageRegistration E edge
  let ω := fun x => (η x).2
  let x := (E (discoveryLabel s i,u)).val
  let y := (E (discoveryLabel s j,v)).val
  have hreport := stoppedTranscript_report cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  have hcert := midpointForestEdge_route V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit
  obtain ⟨w,hw⟩ := midpointStage_short_physical_walk V cutoff lo₁ lo₂ normal K flags h hfit
    ω hcert second a b i j hi hj u v
  have hsym : ∀ a b, reg a b → reg b a := by
    rintro _ _ ⟨a,b,rfl,rfl,he⟩
    exact ⟨b,a,rfl,rfl,he.symm⟩
  have hrc : ∀ a b, reg a b → ErasedRoute V ω core a b :=
    stageRegistration_route E edge ω hcert
  have hsel' : selectedExteriorPorts V ω core (fun a b => True ∧ ¬reg a b) = some (x,y) := by
    simpa only [true_and] using hsel
  obtain ⟨n,hn,C,l,hl⟩ := portExterior_circuit_of_tree_walk V ω core reg (fun _ _ => True) hsym hrc hsel' w
  have hg := gapReaches_restrict_flags
    (midpointStage_gapReaches V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h hfit j v second b hj)
  have hy' : y.1.val ∈ faceGapWindow V region normal K lo₁ lo₂ (fun i => (η i.val).1) := by
    apply Finset.mem_filter.mpr
    refine ⟨hy,y.1.property,?_⟩
    cases second
    · exact Or.inl hg
    · exact Or.inr hg
  exact ⟨fun z hz => (hintact z hz).choose,
    erased_marks_of_physical (by simp [s,initial]) hreport,n,by omega,C,l,
    (congrArg (fun q : V.PortAt => q.1.val) hl).symm ▸ hy'⟩

end LorentzMirror.Affine.Raw

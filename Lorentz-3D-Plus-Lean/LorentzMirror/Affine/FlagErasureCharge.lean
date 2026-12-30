import LorentzMirror.Affine.FlagWindowExteriorCharge

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- Freeze the physical flags and the matching field outside the set
erased by those flags. -/
noncomputable def flagErasureReport (V : CutVolume d) (erased : (V.sites → Bool) → Finset (Site d))
    (η : Site d → Bool × Matching d) : AdaptiveShape V :=
  (fun x => (η x.val).1, fun x => if x.val ∈ erased (fun y => (η y.val).1)
    then Matching.straight d else (η x.val).2)

theorem flagErasureReport_measurable (V : CutVolume d) (erased : (V.sites → Bool) → Finset (Site d)) :
    Measurable (flagErasureReport V erased) := by
  let map (u : V.sites → Bool × Matching d) : AdaptiveShape V :=
    (fun x => (u x).1, fun x => if x.val ∈ erased (fun y => (u y).1)
      then Matching.straight d else (u x).2)
  exact (measurable_of_countable map).comp V.sites.measurable_restrict

theorem flagErasureReport_fibre (V : CutVolume d) (erased : (V.sites → Bool) → Finset (Site d))
    (η : Site d → Bool × Matching d) :
    flagErasureReport V erased ⁻¹' {flagErasureReport V erased η} =
      shapeFibre V (erased (fun x => (η x.val).1)) (fun x => (η x).1) (fun x => (η x).2) := by
  ext ζ
  change flagErasureReport V erased ζ = flagErasureReport V erased η ↔ _
  constructor
  · intro h
    have hf : (fun (x : V.sites) => (ζ x.val).1) = fun x => (η x.val).1 := (Prod.mk.inj h).1
    refine ⟨fun x hx => congrFun hf ⟨x,hx⟩, fun x hx hn => ?_⟩
    have hm := congrFun (Prod.mk.inj h).2 (⟨x,hx⟩ : V.sites)
    change (if x ∈ erased (fun y => (ζ y.val).1) then _ else _) =
      (if x ∈ erased (fun y => (η y.val).1) then _ else _) at hm
    rwa [hf,if_neg hn,if_neg hn] at hm
  · rintro ⟨hf,hm⟩
    have he : (fun (x : V.sites) => (ζ x.val).1) = fun x => (η x.val).1 :=
      funext fun x => hf x.val x.property
    apply Prod.ext he
    funext x
    change (if x.val ∈ erased (fun y => (ζ y.val).1) then _ else _) =
      (if x.val ∈ erased (fun y => (η y.val).1) then _ else _)
    rw [he]
    by_cases hx : x.val ∈ erased (fun y => (η y.val).1)
    · simp [hx]
    · simpa only [if_neg hx] using hm x.val x.property hx

/-- A physical forcing circuit with its charged endpoint in the same
flag-defined window survives averaging over the actual finite reports. -/
def flagErasureForceable (V : CutVolume d) (erased window : (V.sites → Bool) → Finset (Site d))
    (L : ℕ) : Set (Site d → Bool × Matching d) :=
  {η |
    let f := fun x : V.sites => (η x.val).1
    (∀ x ∈ erased f, (η x).1 = true) ∧
      ∃ n ≤ L, ∃ C : ExteriorCircuit V (fun x => (η x).2) (erased f) n, ∃ i : Fin n,
        (C.sites i).val ∈ window f}

theorem flagErasureForceable_charge (V : CutVolume d)
    (erased window : (V.sites → Bool) → Finset (Site d)) (L : ℕ)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 < d) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (flagErasureForceable V erased window L) ≤ μ (flagWindowDefect V window) := by
  intro μ
  let : IsFiniteMeasure μ := by dsimp [μ,Retention.markedEnvironmentLaw]; infer_instance
  let report := flagErasureReport V erased
  let good := flagErasureForceable V erased window L
  let reports := (Finset.univ : Finset (AdaptiveShape V)).filter fun a => ∃ η ∈ good, report η = a
  let event := ⋃ a ∈ reports, report ⁻¹' {a}
  let c : ℝ := 1 / (2 * (d : ℝ) - 1)
  have hsub : good ⊆ event := by
    intro η hη
    exact Set.mem_iUnion₂.mpr ⟨report η,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨η,hη,rfl⟩⟩,rfl⟩
  refine (mul_le_mul' (show ENNReal.ofReal (c^L) ≤ ENNReal.ofReal (c^L) from le_rfl)
    (measure_mono hsub)).trans ?_
  apply exterior_charge report (flagErasureReport_measurable V erased)
    reports (flagWindowDefect V window) (flagWindowDefect_measurable V window)
  intro a ha hpos
  obtain ⟨η,⟨hmarked,n,hn,C,i,hi⟩,hrep⟩ := (Finset.mem_filter.mp ha).2
  rw [← hrep,flagErasureReport_fibre] at hpos ⊢
  let E := erased (fun x : V.sites => (η x.val).1)
  let fibre := shapeFibre V E (fun x => (η x).1) (fun x => (η x).2)
  let ν := cond μ fibre
  let inactive : Set (Site d → Bool × Matching d) :=
    {ζ | ¬V.Active (fun x => (ζ x).2) (.inl (C.sites i,C.leave i))}
  have hcost : c^n ≤ (ν inactive).toReal := C.inactive_on_shapeFibre _ hmarked hp hp1 hpos i
  have hmono : ν inactive ≤ ν (flagWindowDefect V window) := by
    apply measure_mono_ae
    filter_upwards [ae_cond_mem (μ := μ) (shapeFibre_measurable V E _ _)] with ζ hf hz
    have he : (fun x : V.sites => (ζ x.val).1) = fun x => (η x.val).1 :=
      funext fun x => hf.1 x.val x.property
    have hm := hmarked _ (C.forcedSites_erased (C.forcedSite i).property)
    exact ⟨(C.sites i,C.leave i),he.symm ▸ hi,(hf.1 _ (C.sites i).property).trans hm,hz⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnonneg : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have hone : c ≤ 1 := (div_le_one (by linarith : 0 < 2*(d : ℝ)-1)).mpr (by linarith)
  change ENNReal.ofReal (c^L) ≤ ν (flagWindowDefect V window)
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hnonneg hone hn)).trans
    ((ENNReal.ofReal_le_ofReal hcost).trans (ENNReal.ofReal_toReal_le.trans hmono))

end LorentzMirror.Affine.Raw

import LorentzMirror.Moments.OldStraightMeanRepresenter
import LorentzMirror.Moments.OldMeanResolvent

namespace LorentzMirror.Moments

open MeasureTheory
open scoped BigOperators Classical unitInterval

variable {d B : ℕ}

/-- The finite cut field is exactly the restriction of the lattice
Bernoulli field to the physically internal bonds. -/
theorem latticeCutLaw_map_internal (sites : Finset (Site d)) (rate : I) :
    (latticeCutLaw d rate).map (fun cut (e : internalBonds sites) => cut e.val) =
      cutLaw sites rate := by
  exact latticeCutLaw_map_injective rate Subtype.val Subtype.val_injective

/-- The expectation bound for fixed pre-cut representers under the
finite cut law used by the actual sampled terminal paths. -/
theorem integral_groundingBudget_cutLaw_le {F E : Type*} [Fintype F] [Fintype E]
    (sites : Finset (Site d)) (rate : I) (hr : 0 < (rate : ℝ))
    (bond : F → internalBonds sites) (hinj : Function.Injective bond)
    (mass : F → ℝ) (r : F → E → ℝ) (K R : ℝ) (hR : ∀ i, ∑ e, (r i e)^2 ≤ R) :
    (∫ cut, groundingBudget rate mass r (fun i => cut (bond i)) K ∂cutLaw sites rate) ≤
      (8 * max R 0 + 2 * K) * (∑ i, (mass i)^2) / rate := by
  let restrict (cut : PhysicalBond d → Bool) (e : internalBonds sites) := cut e.val
  have hrestrict : Measurable restrict := Measurable.of_eval fun e => measurable_pi_apply e.val
  let budget (cut : CutSample sites) := groundingBudget rate mass r (fun i => cut (bond i)) K
  change (∫ cut, budget cut ∂cutLaw sites rate) ≤ _
  rw [← latticeCutLaw_map_internal sites rate,
    integral_map hrestrict.aemeasurable (measurable_of_countable budget).aestronglyMeasurable]
  exact integral_groundingBudget_lattice_le rate hr (Subtype.val ∘ bond)
    (Subtype.val_injective.comp hinj) mass r K R hR

/-- Average the all-ones resolvent over the actual finite cut field.
The old-cell mass majorant and its representers are fixed before
cuts, while the core, orientation, transfer error and potential can
all depend on the entire cut configuration. -/
theorem integral_grounded_ones_cutLaw_le {F E : Type*} [Fintype F] [Fintype E]
    (sites : Finset (Site d)) (rate : I) (hr : 0 < (rate : ℝ))
    (bond : F → internalBonds sites) (hinj : Function.Injective bond)
    (fixed : F → ℝ) (r : F → E → ℝ) (K R : ℝ) (hR : ∀ i, ∑ e, (r i e)^2 ≤ R)
    (ω : Environment d) (core : CutSample sites → Finset (Site d))
    (O : ∀ cut, (sampleVolume sites cut).Orientation ω (core cut))
    (ground : ∀ cut, ((sampleVolume sites cut).directed ω (core cut) (O cut)).ReachesGround)
    (oldMean : ∀ cut, ((sampleVolume sites cut).Interior ω (core cut) → ℝ) → F → ℝ)
    (actual : CutSample sites → F → ℝ) (hle : ∀ cut i, actual cut i ≤ fixed i)
    (hmean : ∀ cut u, (∀ x, 0 ≤ u x) → ∀ i, 0 ≤ oldMean cut u i)
    (transfer : CutSample sites → ℝ)
    (htransfer : ∀ cut u, ((∑ x, u x) - ∑ i, actual cut i * oldMean cut u i)^2 ≤
      transfer cut * ((sampleVolume sites cut).directed ω (core cut) (O cut)).energy u)
    (hbudget : ∀ cut u, (∑ i, fixed i * oldMean cut u i)^2 ≤
      groundingBudget rate fixed r (fun i => cut (bond i)) K *
        ((sampleVolume sites cut).directed ω (core cut) (O cut)).energy u)
    (hcost : ∀ cut, 0 ≤ transfer cut + groundingBudget rate fixed r (fun i => cut (bond i)) K) :
    let solution := fun cut => (((sampleVolume sites cut).directed ω (core cut) (O cut)).grounded_existsUnique
      (ground cut) (fun _ => 1)).exists.choose
    (∫ cut, ∑ x, solution cut x ∂cutLaw sites rate) ≤
      2 * ((∫ cut, transfer cut ∂cutLaw sites rate) +
        (8 * max R 0 + 2 * K) * (∑ i, (fixed i)^2) / rate) := by
  intro solution
  let pay (cut : CutSample sites) := groundingBudget rate fixed r (fun i => cut (bond i)) K
  have hpoint (cut : CutSample sites) : (∑ x, solution cut x) ≤ 2 * (transfer cut + pay cut) := by
    apply ((sampleVolume sites cut).directed ω (core cut) (O cut)).grounded_ones_le_oldMean_transfer
      (ground cut) (oldMean cut) (actual cut) fixed (hle cut) (hmean cut) (transfer cut) (pay cut)
      (htransfer cut) (hbudget cut) ?_ (hcost cut)
    exact (((sampleVolume sites cut).directed ω (core cut) (O cut)).grounded_existsUnique
      (ground cut) (fun _ => 1)).exists.choose_spec
  calc
    _ ≤ ∫ cut, 2 * (transfer cut + pay cut) ∂cutLaw sites rate :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = 2 * ((∫ cut, transfer cut ∂cutLaw sites rate) + ∫ cut, pay cut ∂cutLaw sites rate) := by
      rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (integral_groundingBudget_cutLaw_le sites rate hr bond hinj fixed r K R hR)) (by norm_num)

namespace CutVolume.PhysicalCellMeans

/-- The same chosen first-mark bonds in the old physical grounding
argument are indices of the actual finite internal cut field. -/
theorem firstMarkBond_mem_internal [NeZero B] {V : CutVolume d} {ω : Environment d}
    {mark : Site d → Bool} {real : Finset (Site d)}
    (X : PhysicalCellMeans V ω mark B real)
    (i : real) (line : X.Lines i) (many : 0 < X.markCount i line.val line.property) :
    let pick := (⟨0, Nat.zero_lt_succ _⟩ : Fin (X.markCount i line.val line.property + 1))
    markedLineGroundBond (corner := X.corner i) line.val (X.point line pick) ∈ internalBonds V.sites := by
  classical
  intro pick
  let k := X.point line pick
  let x := line.val.site (X.corner i) k
  have hx := X.inside i (line.val.site_mem_cell (X.corner i) k)
  have hn : x + Port.displacement (line.val.axis,true) ∈ V.sites := by
    obtain ⟨_, _, _, hs⟩ := markedLineGroundBond_exists (corner := X.corner i) line.val mark many
      (X.marks i line.val line.property)
    exact X.inside i hs
  apply Finset.mem_image.mpr
  exact ⟨(⟨x,hx⟩,(line.val.axis,true)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩

end CutVolume.PhysicalCellMeans
end LorentzMirror.Moments

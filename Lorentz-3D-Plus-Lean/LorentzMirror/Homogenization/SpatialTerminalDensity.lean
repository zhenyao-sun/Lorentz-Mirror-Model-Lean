import LorentzMirror.Homogenization.BoxRestriction
import LorentzMirror.Homogenization.GridRootCoupling
import LorentzMirror.Affine.CubeTerminalDensity

open MeasureTheory
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- Restricting the lattice cut flags to internal bonds preserves the
literal finite terminal count, including the deterministic exterior. -/
theorem lattice_terminalCount_eq_restrict (sites : Finset (Site d)) (cut : PhysicalBond d → Bool) :
    let V : CutVolume d := ⟨sites,cut⟩
    @Fintype.card V.Terminal V.instFintypeTerminal =
      Fintype.card (sampleVolume sites ((internalBonds sites).restrict cut)).Terminal := by
  dsimp only
  refine @Fintype.card_congr _ _ ?_ ?_ ?_
  apply Equiv.subtypeEquiv (Equiv.refl (sites × Port d))
  intro a
  let V : CutVolume d := ⟨sites,cut⟩
  let U := sampleVolume sites ((internalBonds sites).restrict cut)
  let q : V.PortAt := a
  change V.IsTerminated q ↔ U.IsTerminated q
  by_cases ha : q.neighbor ∈ sites
  · have hbond : physicalBond q.state ∈ internalBonds sites :=
      (physicalBond_mem_internalBonds sites q.state).mpr ⟨a.1.property,ha⟩
    have he : U.cut (physicalBond q.state) = cut (physicalBond q.state) := by
      change (if h : physicalBond q.state ∈ internalBonds sites then cut (physicalBond q.state) else false) = _
      exact dite_eq_left hbond
    change (q.neighbor ∉ sites ∨ cut (physicalBond q.state) = true) ↔
      (q.neighbor ∉ sites ∨ U.cut (physicalBond q.state) = true)
    rw [he]
  · exact iff_of_true (Or.inl ha) (Or.inl ha)

noncomputable def latticeTerminalDensity (sites : Finset (Site d)) (cut : PhysicalBond d → Bool) : ℝ :=
  let V : CutVolume d := ⟨sites,cut⟩
  (@Fintype.card V.Terminal V.instFintypeTerminal : ℝ) / sites.card

theorem integrable_latticeTerminalDensity (sites : Finset (Site d)) (rate : I) :
    Integrable (latticeTerminalDensity sites) (latticeCutLaw d rate) := by
  let F (c : CutSample sites) := (Fintype.card (sampleVolume sites c).Terminal : ℝ) / sites.card
  have hm : (latticeCutLaw d rate).map (internalBonds sites).restrict = cutLaw sites rate :=
    Measure.infinitePi_map_restrict _
  have h : Integrable F ((latticeCutLaw d rate).map (internalBonds sites).restrict) := by
    rw [hm]
    exact (SimpleFunc.ofFinite F).integrable_of_isFiniteMeasure
  have hi := (integrable_map_measure (measurable_of_countable F).aestronglyMeasurable
    (internalBonds sites).measurable_restrict.aemeasurable).mp h
  convert hi using 1
  funext cut
  simp only [latticeTerminalDensity,F,Function.comp_apply,lattice_terminalCount_eq_restrict]

theorem latticeTerminalDensity_integral_eq (sites : Finset (Site d)) (rate : I) :
    (∫ cut, latticeTerminalDensity sites cut ∂latticeCutLaw d rate) =
      (∫ c : CutSample sites, (Fintype.card (sampleVolume sites c).Terminal : ℝ) ∂cutLaw sites rate) /
        sites.card := by
  let F (c : CutSample sites) := (Fintype.card (sampleVolume sites c).Terminal : ℝ) / sites.card
  have hm : (latticeCutLaw d rate).map (internalBonds sites).restrict = cutLaw sites rate :=
    Measure.infinitePi_map_restrict _
  have he : latticeTerminalDensity sites = F ∘ (internalBonds sites).restrict := by
    funext cut
    simp only [latticeTerminalDensity,F,Function.comp_apply,lattice_terminalCount_eq_restrict]
  rw [he]
  calc
    _ = ∫ c, F c ∂(latticeCutLaw d rate).map (internalBonds sites).restrict :=
      (integral_map (internalBonds sites).measurable_restrict.aemeasurable
        (measurable_of_countable F).aestronglyMeasurable).symm
    _ = _ := by
      rw [hm]
      exact integral_div _ _

theorem latticeTerminalDensity_cube_integral_le (d n : ℕ) (rate : I) :
    (∫ cut, latticeTerminalDensity (cube d n) cut ∂latticeCutLaw d rate) ≤
      (LorentzMirror.Affine.exteriorPortCount (cube d n) : ℝ) / (cube d n).card +
        ((2*d : ℕ) : ℝ) * (rate : ℝ) := by
  rw [latticeTerminalDensity_integral_eq]
  exact LorentzMirror.Affine.cube_expected_terminal_density_le d n rate

end LorentzMirror.Homogenization

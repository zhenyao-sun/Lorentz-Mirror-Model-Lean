import LorentzMirror.Homogenization.TerminalObservables

open Filter MeasureTheory Set

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d : ℕ}

/-- The actual restricted sample of the common infinite frozen and cut
fields on a finite box. -/
def restrictCutSample (V : Finset (Site d)) : CutSampleSpace d → FiniteSample V :=
  Prod.map V.restrict (internalBonds V).restrict

theorem measurable_restrictCutSample (V : Finset (Site d)) :
    Measurable (restrictCutSample V) := by
  unfold restrictCutSample
  exact (by fun_prop : Measurable
    (Prod.map V.restrict (internalBonds V).restrict : CutSampleSpace d → FiniteSample V))

/-- The coupled restriction has the finite law used in the actual
terminal moment observable. -/
theorem restrictCutSample_map (V : Finset (Site d)) (p : ℝ) (rate : unitInterval) :
    (cutSampleLaw d p rate).map (restrictCutSample V) = finiteLaw V p rate := by
  unfold cutSampleLaw restrictCutSample
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    environmentLaw_map_restrict]
  unfold latticeCutLaw finiteLaw cutLaw
  rw [Measure.infinitePi_map_restrict]

/-- An internal physical lattice bond is precisely a bond whose two
physical endpoints belong to the box. -/
theorem physicalBond_mem_internalBonds (V : Finset (Site d)) (a : State d) :
    physicalBond a ∈ internalBonds V ↔ a.1 ∈ V ∧ (reverseState a).1 ∈ V := by
  classical
  unfold internalBonds
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have hx' := (Finset.mem_filter.mp hx).2
    rcases physicalBond_eq_iff.mp he with h | h
    · rw [h]
      exact ⟨x.1.property, hx'⟩
    · rw [h, reverseState_reverseState]
      exact ⟨hx', x.1.property⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.mpr
      ⟨(⟨a.1, h1⟩, a.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩

/-- Flags erased by restriction to internal bonds cannot change the
box's kept set or its physical boundary. -/
theorem keptBonds_restrictCutSample (V : Finset (Site d)) (z : CutSampleSpace d) :
    keptBonds V (sampleVolume V ((restrictCutSample V) z).2).cuts =
      keptBonds V (cutSet z.2) := by
  ext b
  constructor <;> rintro ⟨⟨a, rfl⟩, hcut, hV⟩
  · have hi := physicalBond_mem_internalBonds V a |>.mpr
      ⟨hV _ (Sym2.mem_mk_left _ _), hV _ (Sym2.mem_mk_right _ _)⟩
    refine ⟨⟨a, rfl⟩, ?_, hV⟩
    simpa [sampleVolume, restrictCutSample, CutVolume.cuts, cutSet, hi] using hcut
  · have hi := physicalBond_mem_internalBonds V a |>.mpr
      ⟨hV _ (Sym2.mem_mk_left _ _), hV _ (Sym2.mem_mk_right _ _)⟩
    refine ⟨⟨a, rfl⟩, ?_, hV⟩
    simpa [sampleVolume, restrictCutSample, CutVolume.cuts, cutSet, hi] using hcut

end LorentzMirror.Homogenization

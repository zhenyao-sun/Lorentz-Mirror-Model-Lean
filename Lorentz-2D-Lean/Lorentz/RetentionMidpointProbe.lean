module

public import Lorentz.RetentionVisitCorrection

@[expose] public section

namespace Lorentz.Geometry

open Function

/-- At the marked cut only, the future half starts at the midpoint.
Its marked bond can contribute at the future endpoint, but cannot
give a transverse future passage at the past endpoint. -/
def wrongCutEndpoint (cut : Dart) (p : ℕ → Dart) (n : ℕ) : Prop :=
  (p (n+1)).tail = cut.tail ∧
    (⟨(p (n+1)).tail,(p n).direction.quarterTurn⟩ : Dart).bond = cut.bond

noncomputable def midpointCrossingProbe (cut : Dart) (p : ℕ → Dart)
    (B : Set (Finset Dart)) (n : ℕ) : ZMod 2 := by
  classical
  exact if wrongCutEndpoint cut p n then 0 else crossingProbe p B n

private noncomputable def excludedCutProbe (cut : Dart) (p : ℕ → Dart) (n : ℕ) : ZMod 2 := by
  classical
  exact if wrongCutEndpoint cut p n ∧ (p (n+1)).direction = (p n).direction then 1 else 0

private theorem crossingProbe_eq_midpoint_add (cut : Dart) (p : ℕ → Dart)
    (B : Set (Finset Dart)) (hcut : cut.bond ∈ B) (n : ℕ) :
    crossingProbe p B n = midpointCrossingProbe cut p B n + excludedCutProbe cut p n := by
  classical
  by_cases h : wrongCutEndpoint cut p n
  · have hb : (⟨(p (n+1)).tail,(p n).direction.quarterTurn⟩ : Dart).bond ∈ B := h.2.symm ▸ hcut
    by_cases hs : (p (n+1)).direction = (p n).direction <;>
      simp [midpointCrossingProbe, excludedCutProbe, crossingProbe, h, hs, hb]
  · simp [midpointCrossingProbe, excludedCutProbe, h]

private theorem PastRetention.cut_bond_mem_kept {ω : Config} {e : Dart} (P : PastRetention ω e) :
    e.bond ∈ P.keptBonds := by
  refine ⟨0, ?_⟩
  simp [P.zero, orbit]

private theorem crossingProbe_finsum_eq_midpoint_add (cut : Dart) (p : ℕ → Dart)
    (B : Set (Finset Dart)) (hc : cut.bond ∈ B)
    (hf : (support (crossingProbe p B)).Finite) :
    (∑ᶠ n, crossingProbe p B n) =
      (∑ᶠ n, midpointCrossingProbe cut p B n) + ∑ᶠ n, excludedCutProbe cut p n := by
  classical
  have hm : (support (midpointCrossingProbe cut p B)).Finite := hf.subset (by
    intro n hn
    by_contra h
    exact hn (by simp [midpointCrossingProbe, notMem_support.mp h]))
  have he : (support (excludedCutProbe cut p)).Finite := hf.subset (by
    intro n hn
    by_contra h
    apply hn
    have hzero := notMem_support.mp h
    by_cases hw : wrongCutEndpoint cut p n
    · have hh := crossingProbe_eq_midpoint_add cut p B hc n
      simpa [hzero, midpointCrossingProbe, hw] using hh.symm
    · simp [excludedCutProbe, hw])
  rw [← finsum_add_distrib hm he]
  exact congrArg finsum (funext (crossingProbe_eq_midpoint_add cut p B hc))

private theorem PastRetention.finite_probe_kept {ω : Config} {cut : Dart}
    (P : PastRetention ω cut) (Q : PastRetention ω cut.reverse) (contacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω cut j).tail ∈ sites}.Finite)
    (hcontacts : ∀ j, (P.outward j).tail ∈ fullHalfVertices ω cut.reverse →
      (P.outward j).tail ∈ contacts) :
    (support (crossingProbe P.outward Q.keptBonds)).Finite := by
  classical
  obtain ⟨N,hN⟩ := P.probe_support_bounded contacts hvisits hcontacts
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra! h
  apply hn
  have hz := hN n h
  unfold crossingProbe at *
  split
  · rename_i hbad
    have hp := Q.keptBonds_subset hbad.2
    simp [hbad.1,hp] at hz
  · rfl

/-- Corrected one-sided independence at the midpoint cut. The
excluded probe is a fixed term because both future selections retain
the marked bond. -/
theorem PastRetention.future_replacement_midpoint {ω : Config} {cut : Dart}
    (P : PastRetention ω cut) (Q Q' : PastRetention ω cut.reverse)
    (hb : Injective fun i : ℤ => (orbit ω cut i).bond) (contacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω cut j).tail ∈ sites}.Finite)
    (hcontacts : ∀ j, (P.outward j).tail ∈ fullHalfVertices ω cut.reverse →
      (P.outward j).tail ∈ contacts) :
    (∑ᶠ n, midpointCrossingProbe cut P.outward Q.keptBonds n) +
      Q.omittedIndex (CutRetentions.reverse_orbit_bond_injective hb) (leftDualFace cut) =
    (∑ᶠ n, midpointCrossingProbe cut P.outward Q'.keptBonds n) +
      Q'.omittedIndex (CutRetentions.reverse_orbit_bond_injective hb) (leftDualFace cut) := by
  have hc : cut.bond ∈ Q.keptBonds := by simpa using Q.cut_bond_mem_kept
  have hc' : cut.bond ∈ Q'.keptBonds := by simpa using Q'.cut_bond_mem_kept
  have h := P.future_replacement Q Q' hb contacts hvisits hcontacts
  rw [crossingProbe_finsum_eq_midpoint_add cut P.outward _ hc
      (P.finite_probe_kept Q contacts hvisits hcontacts),
    crossingProbe_finsum_eq_midpoint_add cut P.outward _ hc'
      (P.finite_probe_kept Q' contacts hvisits hcontacts)] at h
  apply add_right_cancel (b := ∑ᶠ n, excludedCutProbe cut P.outward n)
  rw [add_right_comm _ _ (∑ᶠ n, excludedCutProbe cut P.outward n),
    add_right_comm _ _ (∑ᶠ n, excludedCutProbe cut P.outward n)]
  exact h

end Lorentz.Geometry

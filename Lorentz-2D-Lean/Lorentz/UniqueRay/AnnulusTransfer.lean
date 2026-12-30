module

public import Lorentz.UniqueRay.ContactLikelihood
public import Lorentz.UniqueRay.EnclosureMass
public import Lorentz.UniqueRay.TagLoss

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped Classical ENNReal

/-- The root survives physically and a finite odd-index circuit occurs in
the annulus. Both ordered erasures retain the root's bond. -/
def annulusKeptTag (e : Dart) (f : Vertex) (r R : ℕ) : Set FlaggedConfig :=
  (flaggedPhysical ⁻¹' ({ω | Periodic ω e}ᶜ ∩ AnnularOddCircuit f r R)) \
    ((flaggedLostTag (square 0 R) e false) ∪ (flaggedLostTag (square 0 R) e true))

theorem measurableSet_annulusKeptTag (e : Dart) (f : Vertex) (r R : ℕ) :
    MeasurableSet (annulusKeptTag e f r R) :=
  (((measurableSet_periodic _).compl.inter (measurableSet_annularOddCircuit f r R)).preimage
    measurable_flaggedPhysical).diff
      ((measurableSet_flaggedLostTag _ _ false).union (measurableSet_flaggedLostTag _ _ true))

/-- Precise finite-section input for the remaining annulus surgery.
The record is the complete joint exterior of the outer square. The
map must insert an enclosing circuit by changing at most one flag and
changing other physical pairings only at flags that stay on. Its inverse
cap is uniform in both radii. -/
def AnnulusInsertionMap (e : Dart) (f : Vertex) (r R cap : ℕ)
    (outside : OutsideFlags (square 0 R)) : Prop :=
  let sites := square 0 R
  let A := annulusKeptTag e f r R
  let B := flaggedPhysical ⁻¹' RemoteOddInterval e f r
  ∃ output : InsideFlags sites → InsideFlags sites,
    (∀ p, joinFlags sites (outside, p) ∈ A →
      joinFlags sites (outside, output p) ∈ B ∧
      ∃ x : ↥sites, (output p x).2 = true ∧
        ∀ y : ↥sites, y ≠ x → p y = output p y ∨ ((p y).2 = true ∧ (output p y).2 = true)) ∧
    ∀ p', joinFlags sites (outside, p') ∈ B →
      (Finset.univ.filter fun p : InsideFlags sites ↦
        joinFlags sites (outside, p) ∈ A ∧ output p = p').card ≤ cap

/-- The output itself and two decoded predecessors, indexed by the old
test flag, suffice for the uniform annulus multiplicity bound. -/
theorem annulusInsertionMap_of_decode (e : Dart) (f : Vertex) (r R : ℕ)
    (out : OutsideFlags (square 0 R))
    (insertCircuit : InsideFlags (square 0 R) → InsideFlags (square 0 R))
    (decode : InsideFlags (square 0 R) → Bool → InsideFlags (square 0 R))
    (hforward : ∀ p, joinFlags (square 0 R) (out, p) ∈ annulusKeptTag e f r R →
      joinFlags (square 0 R) (out, insertCircuit p) ∈ flaggedPhysical ⁻¹' RemoteOddInterval e f r ∧
        ∃ x : ↥(square 0 R), (insertCircuit p x).2 = true ∧
          ∀ y : ↥(square 0 R), y ≠ x →
            p y = insertCircuit p y ∨ ((p y).2 = true ∧ (insertCircuit p y).2 = true))
    (hinverse : ∀ p, joinFlags (square 0 R) (out, p) ∈ annulusKeptTag e f r R →
      p = insertCircuit p ∨ ∃ old : Bool, decode (insertCircuit p) old = p) :
    AnnulusInsertionMap e f r R 3 out := by
  classical
  refine ⟨insertCircuit, hforward, fun p' _ ↦ ?_⟩
  let candidates : Finset (InsideFlags (square 0 R)) := {p', decode p' false, decode p' true}
  have hsub : (Finset.univ.filter fun p : InsideFlags (square 0 R) ↦
      joinFlags (square 0 R) (out, p) ∈ annulusKeptTag e f r R ∧ insertCircuit p = p') ⊆
      candidates := by
    intro p hp
    obtain ⟨ha, he⟩ := (Finset.mem_filter.mp hp).2
    rcases hinverse p ha with hid | ⟨flag, hdecode⟩
    · have hpp : p = p' := hid.trans he
      simp [candidates, hpp]
    · rw [he] at hdecode
      cases flag with
      | false => simp [candidates, ← hdecode]
      | true => simp [candidates, ← hdecode]
  exact (Finset.card_le_card hsub).trans (by
    calc
      candidates.card ≤ ({decode p' false, decode p' true} :
          Finset (InsideFlags (square 0 R))).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by
        have hb := Finset.card_insert_le (a := decode p' false) {decode p' true}
        simp only [Finset.card_singleton] at hb
        omega)


/-- The checked tag-loss bound handles discarding orientations in which
the root is erased. A uniform finite-section contact insertion would
therefore imply almost-sure finiteness of odd-index physical enclosures. -/
theorem LastRayHypotheses.ae_no_unbounded_enclosingCircuits_of_contact_maps {q : ℝ}
    {hq : 0 < q ∧ q < 1} (h : LastRayHypotheses q hq) (e : Dart) (f : Vertex)
    (hInsert : ∀ rate : ℝ, ∀ hRate : 0 < rate,
      ∀ hSmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal,
        ∃ rMin cap : ℕ, ∀ r ≥ rMin, ∀ R : ℕ,
          ∀ᵐ out ∂(flaggedLaw q rate (square 0 R) hq hRate.le hSmall).map
            (outsideFlags (square 0 R)), AnnulusInsertionMap e f r R cap out) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r := by
  apply h.ae_no_unbounded_enclosingCircuits_of_insertion e f
  intro ε hε
  obtain ⟨limit₀, h₀, hLoss₀⟩ := h.flaggedLaw_lostTag_uniform_small e
    (show 0 < ε / 2 by positivity) false
  obtain ⟨limit₁, h₁, hLoss₁⟩ := h.flaggedLaw_lostTag_uniform_small e
    (show 0 < ε / 2 by positivity) true
  let rate := min (min limit₀ limit₁) (min q (1 - q))
  have hrate : 0 < rate := lt_min (lt_min h₀ h₁) (lt_min hq.1 (sub_pos.mpr hq.2))
  have hq2 : 0 ≤ q / 2 := by linarith [hq.1]
  have hrq : rate ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have hrs : rate ≤ 1 - q := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall (b : Pairing) : rate / 3 ≤ (pairingWeight q b).toReal := by
    cases b <;> simp [pairingWeight, ENNReal.toReal_ofReal, hq2, sub_nonneg.mpr hq.2.le] <;>
      linarith
  obtain ⟨rMin, cap, hcap⟩ := hInsert rate hrate hsmall
  let C := (cap : ℝ≥0∞) * ENNReal.ofReal (3 / rate)
  refine ⟨C, rMin, by dsimp [C]; finiteness, fun r hrMin R ↦ ?_⟩
  let sites := square 0 R
  let μ := flaggedLaw q rate sites hq hrate.le hsmall
  let E := {ω | Periodic ω e}ᶜ ∩ AnnularOddCircuit f r R
  let F := RemoteOddInterval e f r
  have hm : μ.map flaggedPhysical = iidLaw q hq :=
    flaggedLaw_physical_marginal q rate sites hq hrate.le hsmall
  have hE : MeasurableSet E :=
    (measurableSet_periodic e).compl.inter (measurableSet_annularOddCircuit f r R)
  have hE' : iidLaw q hq E = μ (flaggedPhysical ⁻¹' E) := by
    rw [← hm, Measure.map_apply measurable_flaggedPhysical hE]
  have hF' : μ (flaggedPhysical ⁻¹' F) = iidLaw q hq F := by
    rw [← hm, Measure.map_apply measurable_flaggedPhysical (measurableSet_remoteOddInterval e f r)]
  have hsub : flaggedPhysical ⁻¹' E ⊆
      (flaggedLostTag sites e false ∪ flaggedLostTag sites e true) ∪ annulusKeptTag e f r R := by
    intro ω hω
    by_cases hp : ω ∈ flaggedLostTag sites e false ∪ flaggedLostTag sites e true
    · exact Or.inl hp
    · exact Or.inr ⟨hω, hp⟩
  have hLoss₀' := hLoss₀ rate sites hrate.le hsmall ((min_le_left _ _).trans (min_le_left _ _))
  have hLoss₁' := hLoss₁ rate sites hrate.le hsmall ((min_le_left _ _).trans (min_le_right _ _))
  have hAnn : μ (annulusKeptTag e f r R) ≤ C * iidLaw q hq F := by
    rw [← hF']
    exact flaggedLaw_one_contact_insert_le q rate sites hq hrate hsmall
      (measurableSet_annulusKeptTag e f r R)
      ((measurableSet_remoteOddInterval e f r).preimage measurable_flaggedPhysical)
      cap (hcap r hrMin R)
  change iidLaw q hq E ≤ _
  rw [hE']
  calc
    _ ≤ μ (flaggedLostTag sites e false) + μ (flaggedLostTag sites e true) +
        μ (annulusKeptTag e f r R) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) + C * iidLaw q hq F :=
      add_le_add (add_le_add hLoss₀' hLoss₁') hAnn
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      ring

end Lorentz.UniqueRay

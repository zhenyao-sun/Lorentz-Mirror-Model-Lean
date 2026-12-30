module

public import Lorentz.UniqueRay.AnnulusDecode

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function MeasureTheory
open scoped Classical ENNReal

theorem GoodFlagExterior.unique_joinFlags {sites : Finset Vertex} {out : OutsideFlags sites}
    (h : GoodFlagExterior sites out) (p : InsideFlags sites) :
    HasUniqueDoubleRay (flaggedPhysical (joinFlags sites (out, p))) := by
  have hEq : flaggedPhysical (joinFlags sites (out, p)) =
      fill sites (fun x ↦ (p x).1) (fun x ↦ (out x).1) := by
    funext x
    by_cases hx : x ∈ sites <;> simp [flaggedPhysical, joinFlags, fill, hx]
  rw [hEq]
  exact h _

theorem annularOddCircuit_radius_le {ω : Config} {f : Vertex} {r R : ℕ}
    (h : ω ∈ AnnularOddCircuit f r R) : r ≤ R := by
  obtain ⟨d, hd, hdis, hsq, _⟩ := annularOddCircuit_has_leastPeriod ω f r R h
  have hp : d.tail ∈ (ClosedBondTrail.ofPeriodic ω d hd).vertices := by
    apply List.mem_toFinset.mpr
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨d, (ClosedBondTrail.mem_ofPeriodic_iff ω d d hd).mpr ⟨0, rfl⟩, rfl⟩)
  by_contra! hn
  have hR := hsq hp
  have hrad := (supRadius_le_iff_mem_square 0 d.tail R).mpr hR
  have hr : d.tail ∈ square 0 r := (supRadius_le_iff_mem_square 0 d.tail r).mp (by omega)
  exact Finset.disjoint_left.mp hdis hp hr

/-- If a residual circuit was on the original double ray, its omitted
block was based at an actual flag, which also pays for the identity
branch of the annulus insertion map. -/
theorem OrientedFlagWindow.flag_of_new_circuit {ω : Config} {e d : Dart} {sites flags : Finset Vertex}
    (W : OrientedFlagWindow ω e sites) (hu : HasUniqueDoubleRay ω) (he : ¬ Periodic ω e)
    (hd : Periodic (W.omitted flags).field d) (hdold : ¬ Periodic ω d) :
    flags.Nonempty := by
  obtain ⟨k, hk | hk⟩ := hu.sameRay he hdold
  · have hp : Periodic (W.omitted flags).field (orbit ω e k) := hk.symm ▸ hd
    obtain ⟨p, _, _⟩ := ((W.omitted flags).periodic_iff_removed he k).mp hp
    exact ⟨_, (extractedGapPairs_closed p.property).1⟩
  · have hp : Periodic (W.omitted flags).field (orbit ω e k) :=
      hk.symm ▸ (periodic_reverse _ d).mpr hd
    obtain ⟨p, _, _⟩ := ((W.omitted flags).periodic_iff_removed he k).mp hp
    exact ⟨_, (extractedGapPairs_closed p.property).1⟩

private theorem joinFlags_on_of_mem_flagsIn {sites : Finset Vertex}
    {out : OutsideFlags sites} {p : InsideFlags sites} {x : Vertex}
    (hx : x ∈ flagsIn sites (joinFlags sites (out, p))) :
    ∃ x' : ↥sites, x'.val = x ∧ (p x').2 = true := by
  obtain ⟨hx₀, hx₁⟩ := Finset.mem_filter.mp hx
  exact ⟨⟨x, hx₀⟩, rfl, by simpa [joinFlags, hx₀] using hx₁⟩

private def SectionContactResult (e : Dart) (f : Vertex) (r R : ℕ)
    (out : OutsideFlags (square 0 R)) (p p' : InsideFlags (square 0 R)) : Prop :=
  joinFlags (square 0 R) (out, p') ∈ flaggedPhysical ⁻¹' RemoteOddInterval e f r ∧
  (∃ x : ↥(square 0 R), (p' x).2 = true ∧ ∀ y : ↥(square 0 R), y ≠ x →
      p y = p' y ∨ ((p y).2 = true ∧ (p' y).2 = true)) ∧
  (p = p' ∨ ∃ old : Bool, annulusDecode e f r R out p' old = p)

private theorem OrientedFlagWindow.transport_config_field {ω ω' : Config} {e : Dart}
    {sites : Finset Vertex} (h : ω = ω') (W : OrientedFlagWindow ω e sites) (flags : Finset Vertex) :
    ((h ▸ W : OrientedFlagWindow ω' e sites).omitted flags).field = (W.omitted flags).field := by
  cases h
  rfl

private theorem canonicalFlagField_eq_of_physical {F : FlaggedConfig}
    {ω : Config} {e : Dart} {sites : Finset Vertex}
    (h : flaggedPhysical F = ω) (W : OrientedFlagWindow ω e sites) :
    canonicalFlagField F e sites = some ((W.omitted (flagsIn sites F)).field) := by
  rw [canonicalFlagField_eq (h.symm ▸ W)]
  exact congrArg some (OrientedFlagWindow.transport_config_field h.symm W _)

set_option maxHeartbeats 350000 in
private theorem exists_sectionContactResult (e : Dart) (f : Vertex) (r R : ℕ)
    (hf : f ∈ square 0 r) (heIn : e.tail ∈ square 0 r)
    (out : OutsideFlags (square 0 R)) (hgood : GoodFlagExterior (square 0 R) out)
    (p : InsideFlags (square 0 R)) (hp : joinFlags (square 0 R) (out, p) ∈ annulusKeptTag e f r R) :
    ∃ p', SectionContactResult e f r R out p p' := by
  let sites := square 0 R
  let F := joinFlags sites (out, p)
  let ω := flaggedPhysical F
  let flags := flagsIn sites F
  have hflags : flags ⊆ sites := Finset.filter_subset _ _
  have he : ¬ Periodic ω e := hp.1.1
  have hAnn : ω ∈ AnnularOddCircuit f r R := hp.1.2
  have hR := annularOddCircuit_radius_le hAnn
  have hOut : e.tail ∈ sites := (supRadius_le_iff_mem_square 0 e.tail R).mp (by
    have hh := (supRadius_le_iff_mem_square 0 e.tail r).mpr heIn
    omega)
  obtain ⟨W⟩ := OrientedFlagWindow.exists_window he ⟨0, by simpa [orbit] using hOut⟩
  have hkeep : ¬ (W.omitted flags).Removed 0 := by
    apply W.tag_kept_of_not_lost he
    exact hp.2
  let τ := (W.omitted flags).field
  have hSurv : ¬ Periodic τ e := by
    have h0 := (W.omitted flags).nonperiodic_of_kept he hkeep
    simpa only [show orbit ω e 0 = e by simp [orbit]] using h0
  obtain ⟨C, hC⟩ := selectedAnnulusContact_exists
    (AnnulusContact.exists_contact hSurv hf heIn ((W.omitted flags).annularOddCircuit_preserved he hAnn))
  by_cases hSeparate : Periodic ω C.circuit
  · let test : ↥sites := ⟨C.test, C.test_mem_square⟩
    obtain ⟨B⟩ := C.exists_earliest hSurv (insert C.test flags) (Finset.mem_insert_self _ _)
    let x := (orbit τ e B.time).head
    obtain ⟨pairing, hx, hold, hRemote, W', hStable⟩ :=
      W.exists_annulus_edit flags he hflags hkeep C B hSeparate
    let base : ↥sites := ⟨x, hx⟩
    let p' := editInside p test base pairing true
    have hPhys : flaggedPhysical (joinFlags sites (out, p')) = Surgery.switch ω x pairing :=
      flaggedPhysical_joinFlags_editInside p out test base pairing true
    have hFlags : flagsIn sites (joinFlags sites (out, p')) = insert C.test flags :=
      flagsIn_joinFlags_editInside_on p out test base pairing
    have hCanon : canonicalFlagField (joinFlags sites (out, p')) e sites = some τ := by
      rw [canonicalFlagField_eq_of_physical hPhys W', hFlags]
      exact congrArg some hStable
    have hKey : annulusContactKey τ e f r R (flagsIn sites (joinFlags sites (out, p'))) =
        some (test.val, base.val) := by
      rw [hFlags, annulusContactKey_insert_test_eq hC]
      exact annulusContactKey_eq hC B
    have hPair : τ base = (p base).1 := by
      have heval : ω x = (p base).1 := by
        change (joinFlags sites (out, p) x).1 = (p base).1
        rw [joinFlags, dite_eq_left hx]
      exact hold.symm.trans heval
    refine ⟨p', ?_, ⟨test, by simp [p', editInside], ?_⟩,
      Or.inr ⟨(p test).2, annulusDecode_edit out p test base pairing τ hCanon hKey hPair⟩⟩
    · change flaggedPhysical (joinFlags sites (out, p')) ∈ RemoteOddInterval e f r
      rw [hPhys]
      exact hRemote
    · intro y hy
      by_cases hb : y = base
      · subst y
        have hbOld : (p base).2 = true := by
          have hbflag : x ∈ flags := (Finset.mem_insert.mp B.flagged).resolve_left
            (fun heq ↦ hy (Subtype.ext heq))
          obtain ⟨b, hb, hbon⟩ := joinFlags_on_of_mem_flagsIn (out := out) (p := p) hbflag
          have heq : b = base := Subtype.ext hb
          exact heq ▸ hbon
        exact Or.inr ⟨hbOld, by simp [p', editInside, hy, hbOld]⟩
      · exact Or.inl (by simp [p', editInside, hb, hy])
  · have hodd := (W.omitted flags).remoteInterval_of_new_circuit (hgood.unique_joinFlags p)
      he C.periodic hSeparate f r C.away C.odd_index
    obtain ⟨x, hx⟩ := W.flag_of_new_circuit (hgood.unique_joinFlags p) he C.periodic hSeparate
    obtain ⟨test, _, ht⟩ := joinFlags_on_of_mem_flagsIn hx
    exact ⟨p, hodd, ⟨test, ht, fun y _ ↦ Or.inl rfl⟩, Or.inl rfl⟩

/-- The actual finite-section annulus edit changes at most one flag,
preserves the joint exterior, and has at most three inverse images. -/
theorem actualAnnulusInsertionMap (e : Dart) (f : Vertex) (r R : ℕ)
    (hf : f ∈ square 0 r) (he : e.tail ∈ square 0 r)
    (out : OutsideFlags (square 0 R)) (hgood : GoodFlagExterior (square 0 R) out) :
    AnnulusInsertionMap e f r R 3 out := by
  let A := annulusKeptTag e f r R
  let send (p : InsideFlags (square 0 R)) : InsideFlags (square 0 R) :=
    if hp : joinFlags (square 0 R) (out, p) ∈ A then
      Classical.choose (exists_sectionContactResult e f r R hf he out hgood p hp)
    else p
  have hMap (p : InsideFlags (square 0 R)) (hp : joinFlags (square 0 R) (out, p) ∈ A) :
      SectionContactResult e f r R out p (send p) := by
    change SectionContactResult e f r R out p
      (if hg : joinFlags (square 0 R) (out, p) ∈ A then
        Classical.choose (exists_sectionContactResult e f r R hf he out hgood p hg) else p)
    rw [dite_eq_left hp]
    exact Classical.choose_spec (exists_sectionContactResult e f r R hf he out hgood p hp)
  exact annulusInsertionMap_of_decode e f r R out send (annulusDecode e f r R out)
    (fun p hp ↦ ⟨(hMap p hp).1, (hMap p hp).2.1⟩) (fun p hp ↦ (hMap p hp).2.2)

/-- The actual annular insertion gives physical enclosure finiteness
under precisely the last-ray hypotheses and the iid flags. -/
theorem LastRayHypotheses.ae_no_unbounded_enclosingCircuits {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) (f : Vertex) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r := by
  apply h.ae_no_unbounded_enclosingCircuits_of_contact_maps e f
  intro rate hRate hSmall
  let rMin := max (supRadius 0 f).toNat (supRadius 0 e.tail).toNat
  refine ⟨rMin, 3, fun r hr R ↦ ?_⟩
  have hf : f ∈ square 0 r := by
    have hf' := (le_max_left (supRadius 0 f).toNat (supRadius 0 e.tail).toNat).trans hr
    exact (supRadius_le_iff_mem_square 0 f r).mp (by omega)
  have he : e.tail ∈ square 0 r := by
    have he' := (le_max_right (supRadius 0 f).toNat (supRadius 0 e.tail).toNat).trans hr
    exact (supRadius_le_iff_mem_square 0 e.tail r).mp (by omega)
  filter_upwards [h.ae_goodFlagExterior rate (square 0 R) hRate.le hSmall]
    with out hgood
  exact actualAnnulusInsertionMap e f r R hf he out hgood


end Lorentz.UniqueRay

module

public import Lorentz.NominatedSwitchLaw

@[expose] public section

namespace Lorentz.ArmCollisionSums

open Exposure MeasureTheory Function Lorentz.LocalCounts
open scoped ENNReal

def restrictPaddedFilling {sites padded : Finset Vertex} (h : sites ⊆ padded)
    (f : padded → Pairing) : sites → Pairing :=
  fun x ↦ f ⟨x.val, h x.property⟩

/-- On a tile whose sites agree, the sampled nomination has the same
mass for every outcome, including an empty nomination. -/
theorem nominatedTile_mass_eq_of_agree (T : NominationTile) (q : ℝ) (mass : ℝ≥0∞)
    {ω Ω : Config} (h : ∀ x ∈ T.sites, ω x = Ω x) (nom : Option Vertex) :
    T.mass q mass ω nom = T.mass q mass Ω nom := by
  classical
  have hChoices := T.choices_congr h
  have hMass (x : Vertex) : T.siteMass q mass ω x = T.siteMass q mass Ω x := by
    unfold NominationTile.siteMass
    rw [← hChoices]
    split
    · rename_i hx
      rw [h x (T.choices_subset _ hx)]
    · rfl
  cases nom <;> simp [NominationTile.mass, NominationTile.emptyMass, hMass]

/-- Padding a finite iid exposure to include the support templates
preserves the exact joint law upon restriction to the original sites.
The nomination outcomes and clocks are retained. -/
theorem finiteExposureLaw_restrict_padded {ι : Type*} [Fintype ι] {sites padded : Finset Vertex}
    (h : sites ⊆ padded)
    (exterior : Config) (tile : ι → NominationTile) (hTile : ∀ i, (tile i).sites ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hp : ∀ (f : padded → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill padded exterior f) y) ≤ 1)
    (hs : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1) :
    (finiteExposureLaw padded exterior tile q hq mass hp).map
      (Prod.map (restrictPaddedFilling h) (id : ((ι → Option Vertex) × (ι ⊕ ι → ℝ)) → _)) =
        finiteExposureLaw sites exterior tile q hq mass hs := by
  classical
  let G := restrictPaddedFilling h
  let P := Measure.pi fun _ : padded ↦ pairingLaw q hq
  let M := Measure.pi fun _ : sites ↦ pairingLaw q hq
  have hMeas : Measurable G := measurable_of_finite _
  have hPM : P.map G = M := by
    have he : G ∘ padded.restrict = (sites.restrict : Config → _) := rfl
    rw [show P = (iidLaw q hq).map padded.restrict by
      rw [iidLaw, Measure.infinitePi_map_restrict],
      Measure.map_map hMeas (Finset.measurable_restrict padded), he,
      iidLaw, Measure.infinitePi_map_restrict]
  have hlaw (f : padded → Pairing) :
      nominationsLaw tile q mass (fill padded exterior f) (hp f) =
        nominationsLaw tile q mass (fill sites exterior (G f)) (hs (G f)) := by
    unfold nominationsLaw
    congr 1
    funext i
    apply congrArg PMF.toMeasure
    ext x
    rw [NominationTile.law_apply, NominationTile.law_apply]
    apply nominatedTile_mass_eq_of_agree
    intro y hy
    have ht := hTile i hy
    simp [fill, G, restrictPaddedFilling, ht, h ht]
  unfold finiteExposureLaw
  rw [Measure.map_bind (measurable_of_finite _).aemeasurable
    (hMeas.prodMap measurable_id).aemeasurable]
  change P.bind _ = M.bind _
  rw [← hPM, Measure.bind_map hMeas.aemeasurable (measurable_of_finite _).aemeasurable]
  congr 1
  funext f
  rw [← Measure.map_prod_map _ _ hMeas measurable_id, Measure.map_dirac' hMeas,
    Measure.map_id, hlaw f]

theorem nominated_padded_agree {sites padded : Finset Vertex} (h : sites ⊆ padded)
    (exterior : Config) (f : padded → Pairing) (x : Vertex) (hx : x ∈ sites) :
    fill padded exterior f x = fill sites exterior (restrictPaddedFilling h f) x := by
  simp [fill, restrictPaddedFilling, hx, h hx]

/-- The canonical terminal representatives and their physical traces
are determined by the observed cut's sites. -/
theorem nominated_terminals_eq_of_agree {inside : Finset Vertex} {ω Ω : Config}
    (h : ∀ x ∈ inside, ω x = Ω x) : terminals inside ω = terminals inside Ω := by
  classical
  unfold terminals
  apply Finset.filter_congr
  intro a _
  have hExit := a.exitIndex_eq_of_agree_on_reads (fun x hx ↦ h x (a.readSites_subset ω hx))
  have hIter := a.iterate_eq_of_agree_along (ω := ω) (ω' := Ω)
    (fun n hn ↦ h _ (a.head_before_exitIndex ω hn)) (a.exitIndex ω) le_rfl
  have he : otherEnd a ω = otherEnd a Ω := by
    apply stub_eq_of_dart_eq
    dsimp [otherEnd]
    rw [← hExit, hIter]
  rw [he]

/-- The exact collision event is the same after padding an exposure
around its observed cut. This applies even if the support switches use
sites beyond the observed cut. -/
theorem collisionEvent_preimage_restrict_padded {ι : Type*} {sites padded : Finset Vertex}
    (h : sites ⊆ padded) (exterior : Config) (inside core : Finset Vertex) (hcut : inside ⊆ sites)
    (i j : ι) :
    (Prod.map (restrictPaddedFilling h) (id : ((ι → Option Vertex) × (ι ⊕ ι → ℝ)) → _)) ⁻¹'
      collisionEvent exterior inside core i j =
        collisionEvent (sites := padded) exterior inside core i j := by
  ext z
  let ω := fill padded exterior z.1
  let Ω := fill sites exterior (restrictPaddedFilling h z.1)
  have ha : ∀ x ∈ inside, ω x = Ω x := fun x hx ↦
    nominated_padded_agree h exterior z.1 x (hcut hx)
  change (∃ a ∈ terminals inside Ω, terminalUsesNominee core Ω a (z.2.1 i) ∧
      terminalUsesNominee core Ω a (z.2.1 j)) ↔
    (∃ a ∈ terminals inside ω, terminalUsesNominee core ω a (z.2.1 i) ∧
      terminalUsesNominee core ω a (z.2.1 j))
  rw [nominated_terminals_eq_of_agree ha]
  have he (a : CutStub inside) (x : Option Vertex) :
      terminalUsesNominee core ω a x ↔ terminalUsesNominee core Ω a x := by
    unfold terminalUsesNominee
    rw [a.trace_eq_of_agree ha]
  simp only [he]

/-- Padding also preserves the nominated four-arm probabilities if
the test squares of the tile nominees fit in the original sampling cut. -/
theorem armEvent_measure_restrict_padded {ι : Type*} [Fintype ι] {sites padded : Finset Vertex}
    (h : sites ⊆ padded) (exterior : Config) (tile : ι → NominationTile)
    (hTile : ∀ i, (tile i).sites ⊆ sites)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (mass : ℝ≥0∞)
    (hp : ∀ (f : padded → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill padded exterior f) y) ≤ 1)
    (hs : ∀ (f : sites → Pairing) i,
      (∑ y ∈ (tile i).sites, (tile i).siteMass q mass (fill sites exterior f) y) ≤ 1)
    (i : ι) (v : ℕ) (hSquare : ∀ x ∈ (tile i).sites, square x (2 ^ v) ⊆ sites) :
    (finiteExposureLaw padded exterior tile q hq mass hp) (armEvent exterior i v) =
      (finiteExposureLaw sites exterior tile q hq mass hs) (armEvent exterior i v) := by
  let f : ExposureOutcome ι padded → ExposureOutcome ι sites :=
    Prod.map (restrictPaddedFilling h) id
  have hm : Measurable f :=
    (measurable_of_finite (restrictPaddedFilling h)).prodMap measurable_id
  rw [← finiteExposureLaw_restrict_padded h exterior tile hTile q hq mass hp hs,
    Measure.map_apply hm (measurableSet_armEvent exterior i v)]
  apply measure_congr
  filter_upwards [ae_nomination_mem_tile exterior tile q hq mass hp i] with z hz
  let ω := fill padded exterior z.1
  let Ω := fill sites exterior (restrictPaddedFilling h z.1)
  have he (x : Vertex) (hx : z.2.1 i = some x) :
      blankReturn ω x v ↔ blankReturn Ω x v :=
    ReturnWithin.congr (fun y hy _ ↦ nominated_padded_agree h exterior z.1 y
      (hSquare x (hz x hx) hy))
  apply propext
  change (∃ x, z.2.1 i = some x ∧ ¬ blankReturn ω x v) ↔
    (∃ x, z.2.1 i = some x ∧ ¬ blankReturn Ω x v)
  exact ⟨fun ⟨x,hx,hn⟩ ↦ ⟨x,hx,hn ∘ (he x hx).mpr⟩,
    fun ⟨x,hx,hn⟩ ↦ ⟨x,hx,hn ∘ (he x hx).mp⟩⟩

end Lorentz.ArmCollisionSums

module

public import Lorentz.NominationCrossings
public import Lorentz.MarkedSupportInterval

@[expose] public section

namespace Lorentz.Exposure

open Lorentz.Surgery
open scoped ENNReal

/-- The probability of recording exactly these choices after viewing the
physical field. Other tiles have already been marginalized. -/
noncomputable def routeNominationMass {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞)
    (ω : Config) (record : ι → Option Vertex) : ℝ≥0∞ :=
  ∏ i, (tile i).mass q c ω (record i)

private theorem tile_mass_congr (tile : NominationTile) (q : ℝ) (c : ℝ≥0∞)
    {ω ω' : Config} (h : ∀ x ∈ tile.sites, ω x = ω' x) (record : Option Vertex) :
    tile.mass q c ω record = tile.mass q c ω' record := by
  have hs (x : Vertex) : tile.siteMass q c ω x = tile.siteMass q c ω' x := by
    unfold NominationTile.siteMass
    rw [← tile.choices_congr h]
    by_cases hx : x ∈ tile.choices ω
    · simp only [hx, ite_true, h x (tile.choices_subset ω hx)]
    · simp only [hx, ite_false]
  cases record
  · simp only [NominationTile.mass, NominationTile.emptyMass,hs]
  · exact hs _

/-- A simultaneous physical change outside the observed tiles preserves the
nomination factor, including for an empty nomination. -/
theorem routeNominationMass_congr {ι : Type*} [Fintype ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞)
    {ω ω' : Config} (h : ∀ i x, x ∈ (tile i).sites → ω x = ω' x)
    (record : ι → Option Vertex) :
    routeNominationMass tile q c ω record = routeNominationMass tile q c ω' record := by
  exact Finset.prod_congr rfl (fun i _ ↦ tile_mass_congr (tile i) q c (h i) (record i))

/-- Summing the retained choices costs at most unit mass, so a bounded
fiber for a fixed recorded location can be integrated over all locations.
Only the tiles whose nominations are being tracked appear in the record. -/
theorem sum_routeNominationMass_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tile : ι → NominationTile) (q : ℝ) (c : ℝ≥0∞) (ω : Config)
    (hcap : ∀ i, (∑ x ∈ (tile i).sites, (tile i).siteMass q c ω x) ≤ 1)
    (locations : Finset (Option Vertex))
    (hSub : ∀ i, insert none ((tile i).sites.image some) ⊆ locations) :
    ∑ record ∈ Fintype.piFinset (fun _ : ι ↦ locations), routeNominationMass tile q c ω record = 1 := by
  classical
  unfold routeNominationMass
  rw [Finset.sum_prod_piFinset]
  apply Finset.prod_eq_one
  intro i _
  rw [← (tile i).sum_mass q c ω (hcap i)]
  symm
  apply Finset.sum_subset (hSub i)
  intro n _ hn
  cases n with
  | none => exact False.elim (hn (by simp))
  | some x =>
    have hx : x ∉ (tile i).sites := fun h ↦ hn (by simp [h])
    have h : x ∉ (tile i).choices ω := fun h ↦ hx ((tile i).choices_subset ω h)
    simp only [NominationTile.mass, NominationTile.siteMass,h,ite_false]

/-- Finite-energy counting for a surgery which preserves the recorded
nominations. The fiber cap is on an output with its record attached. -/
theorem nominated_route_sum_le {ι I O : Type*} [Fintype ι] [DecidableEq O]
    (tile : ι → NominationTile) (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (sites : Finset Vertex) (inputs : Finset I) (outputs : Finset O) (output : I → O)
    (old : I → Config) (new : O → Config) (changed : I → sites)
    (recordIn : I → ι → Option Vertex) (recordOut : O → ι → Option Vertex)
    (cap : ℕ)
    (houtput : ∀ i ∈ inputs, output i ∈ outputs)
    (hrecord : ∀ i ∈ inputs, recordIn i = recordOut (output i))
    (havoids : ∀ i ∈ inputs, ∀ k, (changed i).val ∉ (tile k).sites)
    (hagree : ∀ i ∈ inputs, ∀ x ≠ (changed i).val, old i x = new (output i) x)
    (hfiber : ∀ o ∈ outputs, (inputs.filter fun i ↦ output i = o).card ≤ cap) :
    ∑ i ∈ inputs, iidLaw q hq (patternCylinder sites (old i)) *
        routeNominationMass tile q c (old i) (recordIn i) ≤
      (cap : ℝ≥0∞) * finiteEnergy q * ∑ o ∈ outputs,
        iidLaw q hq (patternCylinder sites (new o)) *
          routeNominationMass tile q c (new o) (recordOut o) := by
  apply sum_le_of_bounded_preimages inputs outputs output _ _ _ _ houtput _ hfiber
  intro i hi
  have hm : routeNominationMass tile q c (old i) (recordIn i) =
      routeNominationMass tile q c (new (output i)) (recordOut (output i)) := by
    rw [hrecord i hi]
    exact routeNominationMass_congr tile q c
      (fun k x hx ↦ hagree i hi x (fun he ↦ havoids i hi k (he ▸ hx))) _
  have hp := patternCylinder_le_finiteEnergy q hq sites {(changed i).val} (old i) (new (output i))
    (fun x hx ↦ hagree i hi x (by simpa using hx))
    (Finset.singleton_subset_iff.mpr (changed i).property)
  rw [Finset.card_singleton,pow_one] at hp
  rw [hm,← mul_assoc]
  exact mul_le_mul' hp le_rfl

end Lorentz.Exposure

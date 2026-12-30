module

public import Lorentz.RankedRepresentatives
public import Lorentz.SupportingMultiplicity

@[expose] public section

namespace Lorentz.Geometry

open MeasureTheory Lorentz.Surgery Lorentz.Adaptive
open scoped ENNReal BigOperators

private theorem extendFilling_update (sites : Finset Vertex) (f : sites → Pairing)
    (x : sites) (p : Pairing) :
    extendFilling sites (Function.update f x p) = switch (extendFilling sites f) x.val p := by
  classical
  funext v
  by_cases he : v = x.val
  · rw [he, switch_at, extendFilling_apply, Function.update_self]
  · rw [switch_eq_of_ne _ _ _ _ he]
    by_cases hv : v ∈ sites
    · have hne : (⟨v,hv⟩ : sites) ≠ x := fun hh ↦ he (congrArg Subtype.val hh)
      simp [extendFilling, hv, Function.update_of_ne hne]
    · simp [extendFilling, hv]

private theorem extendFilling_injective (sites : Finset Vertex) :
    Function.Injective (extendFilling sites) := by
  intro f g h
  funext x
  have he := congrArg (fun f : Config ↦ f x.val) h
  simpa only [extendFilling_apply] using he

private theorem cylinder_sum_full (q : ℝ) (hq : 0 < q ∧ q < 1) (sites : Finset Vertex) :
    (∑ f : sites → Pairing, iidLaw q hq (patternCylinder sites (extendFilling sites f))) = 1 := by
  calc
    _ = ∑ f : sites → Pairing, ENNReal.ofReal ((fillingLaw q hq sites).mass f) := by
      refine Finset.sum_congr rfl (fun f _ ↦ ?_)
      rw [fillingLaw_mass_eq_iid_cylinder, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ = ENNReal.ofReal (∑ f : sites → Pairing, (fillingLaw q hq sites).mass f) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg (fun f _ ↦ (fillingLaw q hq sites).nonneg f)
    _ = 1 := by rw [(fillingLaw q hq sites).sum_mass, ENNReal.ofReal_one]

/-- For a prescribed small-square tag rank, the output field and line
determine a predecessor list of at most four configurations. -/
noncomputable def rankedCircuitPreimages (cut small : Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (rank : ℕ) (out : Config) :
    Finset Config :=
  match rankedCrossingTag small smallTest cap central out rank with
  | none => ∅
  | some tag => circuitCandidatesAtLine cut out tag

theorem rankedCircuitPreimages_card_le (cut small : Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (rank : ℕ) (out : Config) :
    (rankedCircuitPreimages cut small smallTest cap central rank out).card ≤ 4 := by
  unfold rankedCircuitPreimages
  split
  · simp
  · exact circuitCandidatesAtLine_card_le _ _ _

/-- Count one-site switches against the concrete predecessor list for an
output field and a supporting line. Distinct contacts at one input change
different sites, so they do not multiply a fixed inverse field. -/
theorem switch_weight_with_line_candidates {Line : Type*} [Fintype Line]
    (sites : Finset Vertex) (preimages : Line → Config → Finset Config) (maxInv : ℕ)
    (hinvCard : ∀ L out, (preimages L out).card ≤ maxInv)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (contacts : (sites → Pairing) → Finset sites)
    (line : (sites → Pairing) → sites → Line) (pairing : (sites → Pairing) → sites → Pairing)
    (hmany : ∀ f ∈ event, minimumContacts ≤ (contacts f).card)
    (hchange : ∀ f ∈ event, ∀ x ∈ contacts f, pairing f x ≠ f x)
    (hback : ∀ f ∈ event, ∀ x ∈ contacts f, extendFilling sites f ∈ preimages (line f x)
      (switch (extendFilling sites f) x.val (pairing f x))) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      (maxInv : ℝ≥0∞) * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let fill (f : sites → Pairing) := extendFilling sites f
  let weight (f : sites → Pairing) := iidLaw q hq (patternCylinder sites (fill f))
  let W := event.sigma contacts
  let O (r : Σ _ : sites → Pairing, sites) :=
    (Function.update r.1 r.2 (pairing r.1 r.2), line r.1 r.2)
  let outputs := (Finset.univ : Finset ((sites → Pairing) × Line))
  have hmem (r : Σ _ : sites → Pairing, sites) (hr : r ∈ W) :
      fill r.1 ∈ preimages (O r).2 (fill (O r).1) := by
    obtain ⟨hE, hx⟩ := Finset.mem_sigma.mp hr
    rw [show fill (O r).1 = switch (fill r.1) r.2.val (pairing r.1 r.2) from
      extendFilling_update sites r.1 r.2 _]
    exact hback r.1 hE r.2 hx
  have hfiber (o : (sites → Pairing) × Line) (_ : o ∈ outputs) :
      (W.filter fun r ↦ O r = o).card ≤ maxInv := by
    let candidates := preimages o.2 (fill o.1)
    refine (Finset.card_le_card_of_injOn (fun r ↦ fill r.1)
      (t := candidates) ?_ ?_).trans (hinvCard _ _)
    · intro r hr
      obtain ⟨hW, he⟩ := Finset.mem_filter.mp hr
      change fill r.1 ∈ preimages o.2 (fill o.1)
      rw [← he]
      exact hmem r hW
    · intro r hr t ht he
      have hef := extendFilling_injective sites he
      obtain ⟨hW, e₁⟩ := Finset.mem_filter.mp hr
      obtain ⟨_, e₂⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf, hx⟩ := Finset.mem_sigma.mp hW
      have ho : (O r).1 = (O t).1 := congrArg Prod.fst (e₁.trans e₂.symm)
      have hs : r.2 = t.2 := by
        by_contra hn
        have hval := congrFun ho r.2
        change Function.update r.1 r.2 (pairing r.1 r.2) r.2 =
          Function.update t.1 t.2 (pairing t.1 t.2) r.2 at hval
        rw [Function.update_self, Function.update_of_ne hn, ← hef] at hval
        exact hchange _ hf _ hx hval
      cases r
      cases t
      cases hef
      cases hs
      rfl
  have hcount := sum_patternCylinder_le_of_bounded_preimages q hq sites
    (fun r ↦ {r.2.val}) W outputs O (fun r ↦ fill r.1) (fun o ↦ fill o.1) 1 maxInv
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r _ x hx ↦ Finset.mem_singleton.mp hx ▸ r.2.property)
    (fun _ _ ↦ (Finset.card_singleton _).le)
    (fun r _ x hx ↦ by
      change fill r.1 x = fill (O r).1 x
      rw [show fill (O r).1 = switch (fill r.1) r.2.val (pairing r.1 r.2) from
        extendFilling_update sites r.1 r.2 _,
        switch_eq_of_ne _ _ _ _ (fun he ↦ hx (Finset.mem_singleton.mpr he))])
    hfiber
  have hleft : (minimumContacts : ℝ≥0∞) * ∑ f ∈ event, weight f ≤ ∑ r ∈ W, weight r.1 := by
    change (minimumContacts : ℝ≥0∞) * ∑ f ∈ event, weight f ≤
      ∑ r ∈ event.sigma contacts, weight r.1
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    change (minimumContacts : ℝ≥0∞) * weight f ≤ ∑ _x ∈ contacts f, weight f
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul' (Nat.cast_le.mpr (hmany f hf)) le_rfl
  have hright : (∑ o ∈ outputs, weight o.1) = (Fintype.card Line : ℝ≥0∞) := by
    change (∑ o : (sites → Pairing) × Line, weight o.1) = (Fintype.card Line : ℝ≥0∞)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, weight, fill,
      cylinder_sum_full, mul_one]
  have hEvent : iidLaw q hq ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) =
      ∑ f ∈ event, weight f := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
      exact ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _)).mp
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    change (iidLaw q hq).real ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹'
      (event : Set (sites → Pairing))) = ∑ f ∈ event, (weight f).toReal
    rw [← fillingLaw_eventMass_eq_iid]
    exact Finset.sum_congr rfl (fun f _ ↦ fillingLaw_mass_eq_iid_cylinder q hq sites f)
  rw [hEvent]
  exact hleft.trans (by
    change (∑ r ∈ W, weight r.1) ≤ _
    simpa only [show (∑ o ∈ outputs, iidLaw q hq (patternCylinder sites (fill o.1))) =
      (Fintype.card Line : ℝ≥0∞) from hright, pow_one] using hcount)


/-- The circuit-loss weight count works for any fixed rank reader that only
changes when a site in the small cut changes. -/
theorem circuit_loss_weight_of_tagReader {Line : Type*} [Fintype Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex) (readTag : Config → Option Dart)
    (hstable : ∀ ω x p, x ∉ small → readTag (switch ω x p) = readTag ω)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (contacts : (sites → Pairing) → Finset sites)
    (line : (sites → Pairing) → sites → Line) (pairing : (sites → Pairing) → sites → Pairing)
    (hmany : ∀ f ∈ event, minimumContacts ≤ (contacts f).card)
    (houtside : ∀ f ∈ event, ∀ x ∈ contacts f, x.val ∉ small)
    (hchange : ∀ f ∈ event, ∀ x ∈ contacts f, pairing f x ≠ f x)
    (hback : ∀ f ∈ event, ∀ x ∈ contacts f, ∃ tag,
      readTag (extendFilling sites f) = some tag ∧
      extendFilling sites f ∈ circuitCandidatesAtLine (cut (line f x))
        (switch (extendFilling sites f) x.val (pairing f x)) tag) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      4 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  classical
  let preimages (L : Line) (out : Config) :=
    match readTag out with
    | none => ∅
    | some tag => circuitCandidatesAtLine (cut L) out tag
  have hcap (L : Line) (out : Config) : (preimages L out).card ≤ 4 := by
    unfold preimages
    split
    · simp
    · exact circuitCandidatesAtLine_card_le _ _ _
  have h := switch_weight_with_line_candidates sites preimages 4 hcap q hq event minimumContacts
    contacts line pairing hmany hchange (by
      intro f hf x hx
      obtain ⟨tag, htag, hinv⟩ := hback f hf x hx
      unfold preimages
      rw [hstable _ _ _ (houtside _ hf _ hx), htag]
      exact hinv)
  simpa only [Nat.cast_ofNat] using h

/-- Per-rank finite-energy estimate for circuit loss with a catalog of
supporting lines. Every certified contact is a distinct switch site, and
the output rank determines the mark without retaining a return identity. -/
theorem ranked_circuit_loss_weight {Line : Type*} [Fintype Line]
    (sites small : Finset Vertex) (cut : Line → Finset Vertex)
    (smallTest : List Dart → Prop) (cap : ℕ) (central : ℤ) (rank : ℕ)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (event : Finset (sites → Pairing)) (minimumContacts : ℕ)
    (contacts : (sites → Pairing) → Finset sites)
    (line : (sites → Pairing) → sites → Line) (pairing : (sites → Pairing) → sites → Pairing)
    (hmany : ∀ f ∈ event, minimumContacts ≤ (contacts f).card)
    (houtside : ∀ f ∈ event, ∀ x ∈ contacts f, x.val ∉ small)
    (hchange : ∀ f ∈ event, ∀ x ∈ contacts f, pairing f x ≠ f x)
    (hback : ∀ f ∈ event, ∀ x ∈ contacts f, ∃ tag,
      rankedCrossingTag small smallTest cap central (extendFilling sites f) rank = some tag ∧
      extendFilling sites f ∈ circuitCandidatesAtLine (cut (line f x))
        (switch (extendFilling sites f) x.val (pairing f x)) tag) :
    (minimumContacts : ℝ≥0∞) *
      (iidLaw q hq) ((fun (ω : Config) (x : sites) ↦ ω x) ⁻¹' (event : Set (sites → Pairing))) ≤
      4 * finiteEnergy q * (Fintype.card Line : ℝ≥0∞) := by
  exact circuit_loss_weight_of_tagReader sites small cut
    (fun ω ↦ rankedCrossingTag small smallTest cap central ω rank)
    (rankedCrossingTag_switch_outside small smallTest cap central rank)
    q hq event minimumContacts contacts line pairing hmany houtside hchange hback

end Lorentz.Geometry

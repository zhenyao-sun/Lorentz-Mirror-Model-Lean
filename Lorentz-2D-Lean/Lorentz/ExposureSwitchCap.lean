module

public import Lorentz.NominationSquare

@[expose] public section

namespace Lorentz.Exposure

open Function LocalCounts

/-- The four arriving directions at a switched site can affect at most
four oriented terminal traces in the same filled square. -/
theorem affectedTerminalStarts_card_le {inside : Finset Vertex}
    (ω : Config) (x : Vertex) :
    ((Finset.univ : Finset (CutStub inside)).filter (fun a ↦ x ∈ a.readSites ω)).card ≤ 4 := by
  classical
  by_cases hx : x ∈ inside
  · let filling : inside → Pairing := fun y ↦ ω y
    have hb := Adaptive.traceQuery_multiplicity_le_four (sites := inside) (inside := inside)
      le_rfl (id : CutStub inside → CutStub inside) Function.injective_id filling ⟨x, hx⟩
    unfold Adaptive.multiplicity at hb
    convert hb using 1
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro a _
    rw [Adaptive.mem_traceQuery_sites]
    change x ∈ a.readSites ω ↔ x ∈ a.readSites (Adaptive.extendFilling inside filling)
    have he : a.readSites ω = a.readSites (Adaptive.extendFilling inside filling) := by
      apply a.readSites_eq_of_agree_on_reads
      intro y hy
      simp [Adaptive.extendFilling, a.readSites_subset ω hy, filling]
    rw [he]
  · have hnone (a : CutStub inside) : x ∉ a.readSites ω :=
      fun h ↦ hx (a.readSites_subset ω h)
    simp [hnone]

/-- A switch adds at most two unoriented long terminal paths. Every newly
long orientation must read the switched site in the modified field. -/
theorem longCount_update_le_add_two (inside : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω : Config) (x : Vertex) (p : Pairing) :
    longCount inside region span (update ω x p) ≤ longCount inside region span ω + 2 := by
  classical
  let old := Finset.univ.filter fun a : CutStub inside ↦ spanTest region span (a.trace ω)
  let new := Finset.univ.filter fun a : CutStub inside ↦ spanTest region span (a.trace (update ω x p))
  let affected := Finset.univ.filter fun a : CutStub inside ↦ x ∈ a.readSites (update ω x p)
  have hsub : new ⊆ old ∪ affected := by
    intro a ha
    obtain ⟨_, hlong⟩ := Finset.mem_filter.mp ha
    by_cases h : x ∈ a.readSites (update ω x p)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
    · have ho : x ∉ a.readSites ω :=
        fun hh ↦ h ((readSites_update_mem_iff a ω x p).mpr hh)
      have he : a.trace ω = a.trace (update ω x p) :=
        a.trace_eq_of_agree_on_reads fun y hy ↦
          (Function.update_of_ne (fun hne ↦ by subst y; exact ho hy) p ω).symm
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, he ▸ hlong⟩)
  have hb := (Finset.card_le_card hsub).trans (Finset.card_union_le old affected)
  have hcard := affectedTerminalStarts_card_le (inside := inside) (update ω x p) x
  change affected.card ≤ 4 at hcard
  have hold : old.card = 2 * longCount inside region span ω :=
    orientedLongCount_eq inside region span ω
  have hnew : new.card = 2 * longCount inside region span (update ω x p) :=
    orientedLongCount_eq inside region span (update ω x p)
  omega

/-- The one- and two-switch records remain in a long-path list whose cap is
the original cap plus four. -/
theorem longCount_twoUpdates_le_add_four (inside : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω : Config) (x y : Vertex) (p q : Pairing) :
    longCount inside region span (update (update ω x p) y q) ≤ longCount inside region span ω + 4 := by
  have h₁ := longCount_update_le_add_two inside region span ω x p
  have h₂ := longCount_update_le_add_two inside region span (update ω x p) y q
  omega

/-- The oriented decoder can publish the changed set independently of
the order of the switches. The long-path cap depends only on that set. -/
theorem longCount_change_le (inside : Finset Vertex) (region : Set Point) (span : ℝ)
    (changes : Finset Vertex) (old output : Config) (h : ∀ x ∉ changes, output x = old x) :
    longCount inside region span output ≤ longCount inside region span old + 2 * changes.card := by
  classical
  induction changes using Finset.induction_on generalizing old with
  | empty =>
    have he : output = old := funext fun x ↦ h x (by simp)
    simp [he]
  | @insert x xs hx ih =>
    let next := update old x (output x)
    have hagree (y : Vertex) (hy : y ∉ xs) : output y = next y := by
      by_cases he : y = x
      · subst y
        simp [next]
      · rw [show next y = old y from Function.update_of_ne he _ _]
        exact h y (by simp [he, hy])
    have hnext := longCount_update_le_add_two inside region span old x (output x)
    have hfinal := ih next hagree
    rw [Finset.card_insert_of_notMem hx]
    dsimp [next] at hfinal
    omega

end Lorentz.Exposure

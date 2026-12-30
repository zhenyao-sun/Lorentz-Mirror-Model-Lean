import LorentzMirror.Foundation.Model
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace LorentzMirror.Retention

open scoped Classical

/-- Local pairings on a subset of the labelled ports. -/
def PortPairing (S : Set (Port d)) :=
  {f : S → S // Function.Involutive f ∧ ∀ x, f x ≠ x}

noncomputable instance {S : Set (Port d)} : Fintype (PortPairing S) := by
  classical
  unfold PortPairing
  infer_instance

/-- A full matching is compatible with an active-port partition if it pairs
active ports to active ports and inactive ports to inactive ports. -/
abbrev CompatibleMatching (S : Set (Port d)) :=
  {m : Matching d // ∀ v, m v ∈ S ↔ v ∈ S}

private def restrictPairing {S : Set (Port d)} (m : CompatibleMatching S) : PortPairing S :=
  ⟨fun x => ⟨m.val x.val, (m.property x.val).mpr x.property⟩,
    fun x => Subtype.ext (m.val.apply_apply x.val),
    fun x h => m.val.apply_ne x.val (congrArg Subtype.val h)⟩

private def complementCompatible {S : Set (Port d)} (m : CompatibleMatching S) :
    CompatibleMatching Sᶜ :=
  ⟨m.val, fun x => not_congr (m.property x)⟩

private noncomputable def glueRaw {S : Set (Port d)}
    (a : PortPairing S) (b : PortPairing Sᶜ) (x : Port d) : Port d :=
  if hx : x ∈ S then (a.val ⟨x, hx⟩).val else (b.val ⟨x, hx⟩).val

private theorem glueRaw_mem {S : Set (Port d)} (a : PortPairing S) (b : PortPairing Sᶜ)
    (x : Port d) : glueRaw a b x ∈ S ↔ x ∈ S := by
  unfold glueRaw
  split_ifs with hx
  · exact iff_of_true (a.val ⟨x, hx⟩).property hx
  · exact iff_of_false (b.val ⟨x, hx⟩).property hx

private noncomputable def gluePairings {S : Set (Port d)} (a : PortPairing S) (b : PortPairing Sᶜ) :
    CompatibleMatching S := by
  refine ⟨⟨glueRaw a b, ?_, ?_⟩, glueRaw_mem a b⟩
  · intro x
    by_cases hx : x ∈ S
    · simp only [glueRaw, dif_pos hx, dif_pos (a.val ⟨x, hx⟩).property]
      exact congrArg Subtype.val (a.property.1 ⟨x, hx⟩)
    · simp only [glueRaw, dif_neg hx, dif_neg (b.val ⟨x, hx⟩).property]
      exact congrArg Subtype.val (b.property.1 ⟨x, hx⟩)
  · intro x h
    by_cases hx : x ∈ S
    · apply a.property.2 ⟨x, hx⟩
      exact Subtype.ext (by simpa [glueRaw, hx] using h)
    · apply b.property.2 ⟨x, hx⟩
      exact Subtype.ext (by simpa [glueRaw, hx] using h)

/-- The restrictions to active and inactive ports are independent combinatorial
choices. Gluing them gives exactly the full matchings compatible with the
partition. -/
noncomputable def compatibleMatchingEquiv (S : Set (Port d)) :
    CompatibleMatching S ≃ PortPairing S × PortPairing Sᶜ where
  toFun m := (restrictPairing m, restrictPairing (complementCompatible m))
  invFun p := gluePairings p.1 p.2
  left_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change glueRaw (restrictPairing m) (restrictPairing (complementCompatible m)) x = m.val x
    by_cases hx : x ∈ S <;> simp [glueRaw, hx, restrictPairing, complementCompatible]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · change (⟨glueRaw p.1 p.2 x.val, _⟩ : S) = p.1.val x
      exact Subtype.ext (by simp [glueRaw, x.property])
    · change (⟨glueRaw p.1 p.2 x.val, _⟩ : ↥(Sᶜ : Set (Port d))) = p.2.val x
      exact Subtype.ext (by simp [glueRaw, show x.val ∉ S from x.property])

/-- Evaluating a compatible matching at an active port is evaluation of
its active restriction at that port. -/
theorem compatibleMatching_active_apply {S : Set (Port d)}
    (m : CompatibleMatching S) (v : S) :
    (((compatibleMatchingEquiv S m).1).val v).val = m.val v.val := rfl

theorem compatibleMatching_inactive_apply {S : Set (Port d)}
    (m : CompatibleMatching S) (v : ↥(Sᶜ : Set (Port d))) :
    (((compatibleMatchingEquiv S m).2).val v).val = m.val v.val := rfl

/-- For any fixed active restriction, its compatible completions correspond
exactly to all pairings of the inactive ports. -/
noncomputable def matchingCompletionsEquiv {S : Set (Port d)} (a : PortPairing S) :
    {m : CompatibleMatching S // (compatibleMatchingEquiv S m).1 = a} ≃ PortPairing Sᶜ where
  toFun m := (compatibleMatchingEquiv S m.val).2
  invFun b := ⟨(compatibleMatchingEquiv S).symm (a, b), by simp⟩
  left_inv m := by
    apply Subtype.ext
    apply (compatibleMatchingEquiv S).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext m.property.symm rfl
  right_inv b := by simp

/-- The number of inactive completions is constant over the compatible active
restrictions. This is the local counting fact used when conditioning only on
the unsigned activity partition. -/
theorem card_matchingCompletions {S : Set (Port d)} (a : PortPairing S) :
    Fintype.card {m : CompatibleMatching S // (compatibleMatchingEquiv S m).1 = a} =
      Fintype.card (PortPairing Sᶜ) := Fintype.card_congr (matchingCompletionsEquiv a)

variable {ι : Type*} (mask : ι → Set (Port d))

/-- Restriction identifies a whole compatible field with a pair of whole
active and inactive fields, without mixing labels or sites. -/
noncomputable def compatibleFieldEquiv :
    (∀ i, CompatibleMatching (mask i)) ≃
      ((∀ i, PortPairing (mask i)) × (∀ i, PortPairing (mask i)ᶜ)) where
  toFun m := (fun i => (compatibleMatchingEquiv (mask i) (m i)).1,
    fun i => (compatibleMatchingEquiv (mask i) (m i)).2)
  invFun pair i := (compatibleMatchingEquiv (mask i)).symm (pair.1 i, pair.2 i)
  left_inv m := by
    funext i
    exact (compatibleMatchingEquiv (mask i)).symm_apply_apply _
  right_inv pair := by
    apply Prod.ext <;> funext i <;> simp

/-- Any separate constraint on inactive pairings, including fixing the whole
inactive field, gives the same completion type for every feasible active
field. -/
noncomputable def compatibleFieldCompletionsEquiv
    (active : ∀ i, PortPairing (mask i)) (inactiveOK : (∀ i, PortPairing (mask i)ᶜ) → Prop) :
    {m : ∀ i, CompatibleMatching (mask i) //
      (compatibleFieldEquiv mask m).1 = active ∧ inactiveOK (compatibleFieldEquiv mask m).2} ≃
        {b // inactiveOK b} where
  toFun m := ⟨(compatibleFieldEquiv mask m.val).2, m.property.2⟩
  invFun b := ⟨(compatibleFieldEquiv mask).symm (active, b.val), by simp [b.property]⟩
  left_inv m := by
    apply Subtype.ext
    apply (compatibleFieldEquiv mask).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext m.property.1.symm rfl
  right_inv b := by simp

/-- Allowing arbitrary separate constraints on both fields preserves the
product decomposition of the exposure. -/
noncomputable def compatibleFieldExposureEquiv
    (activeOK : (∀ i, PortPairing (mask i)) → Prop)
    (inactiveOK : (∀ i, PortPairing (mask i)ᶜ) → Prop) :
    {m : ∀ i, CompatibleMatching (mask i) //
      activeOK (compatibleFieldEquiv mask m).1 ∧ inactiveOK (compatibleFieldEquiv mask m).2} ≃
        ({a // activeOK a} × {b // inactiveOK b}) where
  toFun m := (⟨(compatibleFieldEquiv mask m.val).1, m.property.1⟩,
    ⟨(compatibleFieldEquiv mask m.val).2, m.property.2⟩)
  invFun pair := ⟨(compatibleFieldEquiv mask).symm (pair.1.val, pair.2.val), by
    simp [pair.1.property, pair.2.property]⟩
  left_inv m := by
    apply Subtype.ext
    exact (compatibleFieldEquiv mask).symm_apply_apply _
  right_inv pair := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

end LorentzMirror.Retention

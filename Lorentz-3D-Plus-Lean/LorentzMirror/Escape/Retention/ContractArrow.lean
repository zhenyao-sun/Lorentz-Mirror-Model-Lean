import LorentzMirror.Escape.Retention.LastExit

namespace LorentzMirror.Retention

theorem reachesSink_of_decreasing_rank {V : Type*} (next : V → Option V)
    (rank : V → ℕ) (hrank : ∀ a b, next a = some b → rank b < rank a) :
    ∀ a, ReachesSink next a := by
  suffices h : ∀ n a, rank a = n → ReachesSink next a from fun a => h _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha
    cases he : next a with
    | none => exact reachesSink_of_exit he
    | some b => exact (reachesSink_iff_next he).mpr (ih _ (ha ▸ hrank a b he) b rfl)

variable {E : Type*} [DecidableEq E]

/-- Keep an option-valued successor if it avoids the removed arrow. -/
def keepArrow (s : E) : Option E → Option {a : E // a ≠ s}
  | none => none
  | some a => if h : a ≠ s then some ⟨a,h⟩ else none

@[simp] theorem keepArrow_some {s a : E} (ha : a ≠ s) :
    keepArrow s (some a) = some ⟨a, ha⟩ := by simp [keepArrow, ha]

theorem eq_of_keepArrow_eq_some {s : E} {x : Option E} {a : {b : E // b ≠ s}}
    (h : keepArrow s x = some a) : x = some a.val := by
  cases x with
  | none => contradiction
  | some b =>
    by_cases hb : b = s
    · simp [keepArrow, hb] at h
    · rw [keepArrow_some hb] at h
      exact congrArg (fun z : {b : E // b ≠ s} => some z.val) (Option.some.inj h)

/-- Remove the arrow whose only predecessor is the splice arrow, skipping
directly from that predecessor to the removed arrow's successor. -/
def contractArrow (next : E → Option E) (s : E) (a : {a : E // a ≠ s}) :
    Option {b : E // b ≠ s} :=
  if next a.val = some s then keepArrow s (next s) else keepArrow s (next a.val)

/-- Contracting a splice preserves acyclicity when the removed arrow has one
predecessor and is not its own successor. -/
theorem contractArrow_acyclic_iff {next : E → Option E} {s t : E}
    (hst : t ≠ s) (ht : next t = some s) (hun : ∀ a, next a = some s → a = t) :
    (∀ a, ReachesSink (contractArrow next s) a) ↔ ∀ a, ReachesSink next a := by
  let t' : {a : E // a ≠ s} := ⟨t, hst⟩
  constructor
  · intro h
    let alt (a : {a : E // a ≠ s}) := Nat.find (h a)
    let rank (a : E) := if h : a = s then 2 * alt t' else 2 * alt ⟨a, h⟩ + 1
    refine reachesSink_of_decreasing_rank next rank ?_
    intro a b hab
    by_cases ha : a = s
    · subst a
      have hb : b ≠ s := fun he => hst (hun s (he ▸ hab)).symm
      have he : contractArrow next s t' = some (⟨b, hb⟩ : {a : E // a ≠ s}) := by
        simp [contractArrow, t', ht, hab, hb]
      have hl : alt ⟨b, hb⟩ < alt t' := sinkHeight_lt h he
      simp only [rank, dite_eq_left rfl, dite_eq_right hb]
      omega
    · by_cases hb : b = s
      · subst b
        have he : a = t := hun a hab
        subst a
        simp [rank, t', hst]
      · have he : contractArrow next s ⟨a, ha⟩ = some (⟨b, hb⟩ : {a : E // a ≠ s}) := by
          simp [contractArrow, hab, hb]
        have hl : alt ⟨b, hb⟩ < alt ⟨a, ha⟩ := sinkHeight_lt h he
        simp only [rank, dite_eq_right ha, dite_eq_right hb]
        omega
  · intro h
    refine reachesSink_of_decreasing_rank _ (fun a => Nat.find (h a.val)) ?_
    intro a b hab
    unfold contractArrow at hab
    split at hab
    · rename_i he
      exact (sinkHeight_lt h (eq_of_keepArrow_eq_some hab)).trans (sinkHeight_lt h he)
    · exact sinkHeight_lt h (eq_of_keepArrow_eq_some hab)

end LorentzMirror.Retention

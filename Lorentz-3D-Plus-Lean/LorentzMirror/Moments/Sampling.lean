import LorentzMirror.Moments.Balance
import LorentzMirror.Moments.FiniteMoments

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators unitInterval

namespace LorentzMirror.Moments

noncomputable section

variable {d : ℕ}

/-- With the physical field held fixed, prescribed flags on distinct bonds
have the product of their one-bond probabilities. -/
theorem cut_cylinder (sites : Finset (Site d)) (rate : I)
    (bonds : Finset (internalBonds sites)) (flags : internalBonds sites → Bool) :
    cutLaw sites rate {c | ∀ e ∈ bonds, c e = flags e} =
      ∏ e ∈ bonds, bernoulliMeasure true false rate {flags e} := by
  change cutLaw sites rate ((bonds : Set (internalBonds sites)).pi (fun e => {flags e})) = _
  rw [cutLaw, Measure.pi_pi_finset]

theorem cut_survival (sites : Finset (Site d)) (rate : I)
    (bonds : Finset (internalBonds sites)) :
    cutLaw sites rate {c | ∀ e ∈ bonds, c e = false} =
      (bernoulliMeasure true false rate {false}) ^ bonds.card := by
  rw [cut_cylinder]
  simp

namespace CutVolume

variable (V : CutVolume d) (ω : Environment d)

private noncomputable def code (e : V.Jump ω ∅) : ℕ :=
  (Fintype.equivFin (V.Jump ω ∅) e).val

private theorem code_ne_reverse (e : V.Jump ω ∅) :
    V.code ω e ≠ V.code ω (V.reverseJump ω ∅ e) := by
  intro h
  apply V.reverseJump_ne ω ∅ e
  apply (Fintype.equivFin (V.Jump ω ∅)).injective
  exact Fin.ext h.symm

/-- One fixed label in each two-element terminal path class. Reference
choices depend only on the frozen sample and its cuts. -/
def IsRepresentative (e : V.Jump ω ∅) : Prop :=
  V.code ω e < V.code ω (V.reverseJump ω ∅ e)

theorem representative_reverse_iff (e : V.Jump ω ∅) :
    V.IsRepresentative ω (V.reverseJump ω ∅ e) ↔ ¬ V.IsRepresentative ω e := by
  unfold IsRepresentative
  rw [V.reverseJump_reverseJump]
  have := V.code_ne_reverse ω e
  omega

abbrev PathRepresentative := {e : V.Jump ω ∅ // V.IsRepresentative ω e}

instance : Fintype (V.PathRepresentative ω) := Fintype.ofFinite _

abbrev PathCoins := (e : V.PathRepresentative ω) → Bool

/-- Conditional on the fully paired physical sample, assign one fair coin
to each terminal path. The reverse label uses its negation. -/
def pathCoinLaw : Measure (V.PathCoins ω) :=
  Measure.pi fun _ => bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : I)

instance : IsProbabilityMeasure (V.pathCoinLaw ω) := by
  unfold pathCoinLaw
  infer_instance

theorem independent_pathCoins :
    iIndepFun (fun e (c : V.PathCoins ω) => c e) (V.pathCoinLaw ω) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

def signsOfCoins (c : V.PathCoins ω) : V.PathSigns ω := by
  classical
  let sign : V.Jump ω ∅ → Bool := fun e =>
    if he : V.IsRepresentative ω e then c ⟨e, he⟩
    else !c ⟨V.reverseJump ω ∅ e, (V.representative_reverse_iff ω e).2 he⟩
  refine ⟨sign, fun e => ?_⟩
  by_cases he : V.IsRepresentative ω e
  · have hr : ¬ V.IsRepresentative ω (V.reverseJump ω ∅ e) :=
      fun h => (V.representative_reverse_iff ω e).1 h he
    unfold sign
    rw [dite_eq_right hr, dite_eq_left he]
    have hkey :
        (⟨V.reverseJump ω ∅ (V.reverseJump ω ∅ e),
          (V.representative_reverse_iff ω (V.reverseJump ω ∅ e)).2 hr⟩ :
          V.PathRepresentative ω) = ⟨e, he⟩ :=
      Subtype.ext (V.reverseJump_reverseJump ω ∅ e)
    rw [hkey]
  · have hr := (V.representative_reverse_iff ω e).2 he
    simp [sign, he, hr]

/-- The orientations sampled by independent whole-path coins are balanced
for every frozen matching field and every cut configuration. -/
theorem signed_network_balanced (core : Finset (Site d)) (c : V.PathCoins ω) :
    (V.directed ω core (V.orientationFromSigns ω core (V.signsOfCoins ω c))).Balanced :=
  V.orientationFromSigns_balanced ω core (V.signsOfCoins ω c)

end CutVolume
end
end LorentzMirror.Moments

module

public import Lorentz.Adaptive.Entropy
public import Lorentz.Adaptive.StoppedSet

@[expose] public section

namespace Lorentz.Adaptive

open scoped BigOperators
open Classical

variable {Ω Δ : Type*} [Fintype Ω] [Fintype Δ]

namespace FiniteLaw

/-- The law of a finite observation. -/
noncomputable def map (p : FiniteLaw Ω) (g : Ω → Δ) : FiniteLaw Δ := by
  classical
  refine ⟨fun d => ∑ x ∈ Finset.univ.filter (fun x => g x = d), p.mass x, ?_, ?_⟩
  · intro d
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  · exact (Finset.sum_fiberwise Finset.univ g p.mass).trans p.sum_mass

theorem map_mass (p : FiniteLaw Ω) (g : Ω → Δ) [DecidableEq Δ] (d : Δ) :
    (p.map g).mass d = ∑ x ∈ Finset.univ.filter (fun x => g x = d), p.mass x := by
  classical
  simp only [map]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem map_dominated {p q : FiniteLaw Ω} (hpq : p.Dominated q) (g : Ω → Δ) :
    (p.map g).Dominated (q.map g) := by
  classical
  intro d hd
  rw [map_mass] at hd ⊢
  have hex : ∃ x ∈ Finset.univ.filter (fun x => g x = d), 0 < p.mass x := by
    by_contra! h
    exact hd.not_ge (Finset.sum_nonpos h)
  obtain ⟨x, hx, hpos⟩ := hex
  exact (hpq hpos).trans_le (Finset.single_le_sum (fun y _ => q.nonneg y) hx)

theorem map_mean (p : FiniteLaw Ω) (g : Ω → Δ) (f : Δ → ℝ) :
    (p.map g).mean f = p.mean (f ∘ g) := by
  classical
  unfold mean
  simp only [map_mass, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => p.mass x * (f ∘ g) x)]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x hx => by
    rw [Function.comp_apply, (Finset.mem_filter.mp hx).2]

theorem mean_sum {σ : Type*} [Fintype σ] (p : FiniteLaw Ω) (f : σ → Ω → ℝ) :
    p.mean (fun x => ∑ s, f s x) = ∑ s, p.mean (f s) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

end FiniteLaw

namespace StoppedSet

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- The quotient representing the inspected sites and their values. -/
def observationSetoid (S : StoppedSet A) : Setoid (∀ i, A i) :=
  ⟨S.SameObservation, S.observation_equivalence⟩

abbrev Observation (S : StoppedSet A) := Quotient S.observationSetoid

noncomputable instance (S : StoppedSet A) : Fintype S.Observation := by
  classical
  exact Quotient.fintype S.observationSetoid

/-- Record the observation made on a configuration. -/
def observe (S : StoppedSet A) (x : ∀ i, A i) : S.Observation :=
  Quotient.mk _ x

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
theorem observe_eq_iff (S : StoppedSet A) (x y : ∀ i, A i) :
    S.observe x = S.observe y ↔ S.SameObservation x y :=
  Quotient.eq

/-- A real-valued observable factors through the observation exactly when the inspected
values determine it. -/
def lift (S : StoppedSet A) {B : Type*} {f : (∀ i, A i) → B} (hf : S.Determines f) :
    S.Observation → B :=
  Quotient.lift f fun _ _ h => hf h

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
@[simp]
theorem lift_observe (S : StoppedSet A) {B : Type*} {f : (∀ i, A i) → B} (hf : S.Determines f)
    (x : ∀ i, A i) : S.lift hf (S.observe x) = f x := rfl

noncomputable def observedEntropy (S : StoppedSet A) (p q : FiniteLaw (∀ i, A i)) : ℝ :=
  (p.map S.observe).entropy (q.map S.observe)

theorem observedEntropy_nonneg (S : StoppedSet A) {p q : FiniteLaw (∀ i, A i)}
    (hpq : p.Dominated q) : 0 ≤ S.observedEntropy p q :=
  FiniteLaw.entropy_nonneg (FiniteLaw.map_dominated hpq S.observe)

theorem scaled_mean_le_observedEntropy_add (S : StoppedSet A)
    {p q : FiniteLaw (∀ i, A i)} (hpq : p.Dominated q)
    (f : (∀ i, A i) → ℝ) (hf : S.Determines f)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (β : ℝ) :
    β * p.mean f ≤ S.observedEntropy p q + (Real.exp β - 1) * q.mean f := by
  have h := FiniteLaw.scaled_mean_le_entropy_add (FiniteLaw.map_dominated hpq S.observe)
    (S.lift hf) (by rintro ⟨x⟩; exact hf₀ x) (by rintro ⟨x⟩; exact hf₁ x) β
  simpa only [FiniteLaw.map_mean, Function.comp_def, lift_observe, observedEntropy] using h

end StoppedSet

end Lorentz.Adaptive

module

public import Lorentz.NetworkScore
public import Lorentz.Adaptive.StoppedSet

@[expose] public section

namespace Lorentz.Network

open Lorentz.Adaptive

variable {V : Type*}

def recolor [DecidableEq V] (site : (V → Fin 3) → Option V)
    (σ : Fin 3 ≃ Fin 3) (ω : V → Fin 3) : V → Fin 3 :=
  match site ω with
  | none => ω
  | some i => Function.update ω i (σ (ω i))

theorem recolor_sameObservation [DecidableEq V]
    (S : StoppedSet (fun _ : V => Fin 3)) (site : (V → Fin 3) → Option V)
    (hfresh : ∀ ω i, site ω = some i → i ∉ S.sites ω)
    (σ : Fin 3 ≃ Fin 3) (ω : V → Fin 3) :
    S.SameObservation ω (recolor site σ ω) := by
  intro j hj
  cases h : site ω with
  | none => simp [recolor, h]
  | some i =>
    have hne : j ≠ i := fun he => hfresh ω i h (he ▸ hj)
    simp [recolor, h, Function.update_of_ne hne]

theorem recolor_inverse [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (site : (V → Fin 3) → Option V) (hsite : S.Determines site)
    (hfresh : ∀ ω i, site ω = some i → i ∉ S.sites ω)
    (σ : Fin 3 ≃ Fin 3) (ω : V → Fin 3) :
    recolor site σ.symm (recolor site σ ω) = ω := by
  have h : site (recolor site σ ω) = site ω := (hsite (recolor_sameObservation S site hfresh σ ω)).symm
  cases hs : site ω with
  | none =>
    have hr : recolor site σ ω = ω := by simp [recolor, hs]
    rw [hr]
    simp [recolor, hs]
  | some i =>
    have hr : recolor site σ ω = Function.update ω i (σ (ω i)) := by simp [recolor, hs]
    rw [hr, hs] at h
    rw [hr]
    simp [recolor, h, Function.update_idem]

/-- Relabeling only the chosen, unread coordinate is a permutation of
the completions. A stopped exploration leaves the whole completion as is. -/
def recolorEquiv [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (site : (V → Fin 3) → Option V) (hsite : S.Determines site)
    (hfresh : ∀ ω i, site ω = some i → i ∉ S.sites ω)
    (σ : Fin 3 ≃ Fin 3) : (V → Fin 3) ≃ (V → Fin 3) where
  toFun := recolor site σ
  invFun := recolor site σ.symm
  left_inv := recolor_inverse S site hsite hfresh σ
  right_inv := recolor_inverse S site hsite hfresh σ.symm

def chosenColor (site : (V → Fin 3) → Option V) (ω : V → Fin 3) : Fin 3 :=
  (site ω).elim 0 (fun i => ω i)

/-- Exact one-step uniform average, including padding after stopping.
The history and the scalar test may be chosen adaptively. -/
theorem weighted_fresh_average [Fintype V] [DecidableEq V]
    (S : StoppedSet (fun _ : V => Fin 3)) (site : (V → Fin 3) → Option V)
    (hsite : S.Determines site) (hfresh : ∀ ω i, site ω = some i → i ∉ S.sites ω)
    (mass : (V → Fin 3) → ℝ) (hmass : S.Determines mass)
    (score : (V → Fin 3) → Fin 3 → ℝ) (hscore : S.Determines score)
    (hstop : ∀ ω, site ω = none → ∀ c, score ω c = score ω 0) :
    weightedMean mass (fun ω => score ω (chosenColor site ω)) =
      weightedMean mass (fun ω => (∑ c, score ω c) / 3) := by
  have hshift (c : Fin 3) :
      (∑ ω, mass ω * score ω (chosenColor site ω + c)) =
        ∑ ω, mass ω * score ω (chosenColor site ω) := by
    let σ := Equiv.addRight c
    let e := recolorEquiv S site hsite hfresh σ
    rw [← e.sum_comp (fun ω => mass ω * score ω (chosenColor site ω))]
    apply Finset.sum_congr rfl
    intro ω _
    have ho := recolor_sameObservation S site hfresh σ ω
    have hme : mass (e ω) = mass ω := (hmass ho).symm
    have hse : score (e ω) = score ω := (hscore ho).symm
    have hs : site (e ω) = site ω := (hsite ho).symm
    rw [hme, hse]
    cases hx : site ω with
    | none => simp [chosenColor, hx, hs, hstop ω hx]
    | some i =>
      have he : e ω i = ω i + c := by
        change recolor site σ ω i = _
        simp [recolor, hx, σ]
      simp [chosenColor, hx, hs, he]
  unfold weightedMean
  have hswap : (∑ ω, mass ω * ((∑ c, score ω c) / 3)) =
      (∑ c : Fin 3, ∑ ω, mass ω * score ω (chosenColor site ω + c)) / 3 := by
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    apply Finset.sum_congr rfl
    intro ω _
    simpa only [← Finset.mul_sum, Equiv.coe_addLeft] using congrArg (fun x : ℝ => mass ω * x)
      (Equiv.sum_comp (Equiv.addLeft (chosenColor site ω)) (score ω)).symm
  rw [hswap]
  simp_rw [hshift]
  simp [nsmul_eq_mul]


/-- The finite set of completions of one fixed revealed record. -/
noncomputable def recordFiber [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (ref : V → Fin 3) : Finset (V → Fin 3) := by
  classical
  exact Finset.univ.filter (S.SameObservation ref)

theorem mem_recordFiber [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (ref ω : V → Fin 3) : ω ∈ recordFiber S ref ↔ S.SameObservation ref ω := by
  classical
  simp [recordFiber]

noncomputable def recordMass [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (ref ω : V → Fin 3) : ℝ := by
  classical
  exact if ω ∈ recordFiber S ref then 1 / ((recordFiber S ref).card : ℝ) else 0

theorem weightedMean_recordMass [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (ref : V → Fin 3) (score : (V → Fin 3) → ℝ) :
    weightedMean (recordMass S ref) score =
      (∑ ω ∈ recordFiber S ref, score ω) / ((recordFiber S ref).card : ℝ) := by
  classical
  unfold weightedMean recordMass
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  rw [show (Finset.univ.filter (fun ω => ω ∈ recordFiber S ref)) = recordFiber S ref by simp,
    ← Finset.mul_sum]
  ring

theorem recordMass_nonneg [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (ref ω : V → Fin 3) : 0 ≤ recordMass S ref ω := by
  classical
  unfold recordMass
  split <;> positivity

theorem recordMass_sum [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (ref : V → Fin 3) : ∑ ω, recordMass S ref ω = 1 := by
  have h : 0 < (recordFiber S ref).card :=
    Finset.card_pos.mpr ⟨ref, (mem_recordFiber S ref ref).2 ((S.observation_equivalence).refl ref)⟩
  have hh := weightedMean_recordMass S ref (fun _ => 1)
  simp only [weightedMean, mul_one, Finset.sum_const, nsmul_eq_mul] at hh
  rw [div_self (show ((recordFiber S ref).card : ℝ) ≠ 0 by exact_mod_cast h.ne')] at hh
  exact hh

/-- The conditional mass on a fixed previous fiber is still determined
by any subsequent observation that keeps the recorded sites. -/
theorem recordMass_determined [Fintype V] [DecidableEq V] (S T : StoppedSet (fun _ : V => Fin 3))
    (ref : V → Fin 3) (hkeep : ∀ ω, S.sites ref ⊆ T.sites ω) :
    T.Determines (recordMass S ref) := by
  classical
  intro ω ω' h
  have h' : AgreeOn (S.sites ref) ω ω' := h.mono (hkeep ω)
  have hm : ω ∈ recordFiber S ref ↔ ω' ∈ recordFiber S ref := by
    rw [mem_recordFiber, mem_recordFiber]
    exact ⟨fun h => h.trans h', fun h => h.trans h'.symm⟩
  unfold recordMass
  by_cases hi : ω ∈ recordFiber S ref
  · rw [ite_eq_left hi, ite_eq_left (hm.mp hi)]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi (hm.mpr h))]

/-- Recombine fixed-record bounds by partitioning into the finite stopped
observation fibers. No random-mask clock law is used. -/
theorem sum_le_of_recordMean_le [Fintype V] [DecidableEq V] (S : StoppedSet (fun _ : V => Fin 3))
    (f g : (V → Fin 3) → ℝ) (hg : S.Determines g)
    (h : ∀ ref, weightedMean (recordMass S ref) f ≤ g ref) :
    (∑ ω, f ω) ≤ ∑ ω, g ω := by
  classical
  let s : Setoid (V → Fin 3) := ⟨S.SameObservation, S.observation_equivalence⟩
  let cls := Quotient.mk s
  let classes := Finset.univ.image cls
  rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := classes)
    (fun _ h => Finset.mem_image_of_mem _ h) f,
    ← Finset.sum_fiberwise_of_maps_to (g := cls) (t := classes)
    (fun _ h => Finset.mem_image_of_mem _ h) g]
  apply Finset.sum_le_sum
  intro c hc
  obtain ⟨ref, _, rfl⟩ := Finset.mem_image.mp hc
  have hfiber : Finset.univ.filter (fun x => cls x = cls ref) = recordFiber S ref := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_recordFiber]
    exact ⟨fun he => Quotient.exact he.symm, fun he => (Quotient.sound he).symm⟩
  rw [hfiber]
  have hs : (∑ y ∈ recordFiber S ref, g y) = ((recordFiber S ref).card : ℝ) * g ref := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun ω hω => (hg ((mem_recordFiber S ref ω).1 hω)).symm
  rw [hs, mul_comm]
  have hh := h ref
  rw [weightedMean_recordMass] at hh
  have hcard : 0 < (recordFiber S ref).card :=
    Finset.card_pos.mpr ⟨ref, (mem_recordFiber S ref ref).2 ((S.observation_equivalence).refl ref)⟩
  exact (div_le_iff₀ (by exact_mod_cast hcard)).mp hh

/-- A density determined by the current observation can be pulled
out of the conditional expectation on any one of its fibers. -/
theorem weightedMean_recordMass_mul [Fintype V] [DecidableEq V]
    (S : StoppedSet (fun _ : V => Fin 3)) (ref : V → Fin 3)
    (m g : (V → Fin 3) → ℝ) (hm : S.Determines m) :
    weightedMean (recordMass S ref) (fun ω => m ω * g ω) =
      m ref * weightedMean (recordMass S ref) g := by
  rw [weightedMean_recordMass, weightedMean_recordMass, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω hω
  rw [← hm ((mem_recordFiber S ref ω).1 hω)]

end Lorentz.Network

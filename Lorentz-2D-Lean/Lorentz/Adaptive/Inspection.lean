module

public import Lorentz.Adaptive.Conditional

@[expose] public section

/-! Stopped observations refined by revealing a fixed prefix of coordinates. -/

namespace Lorentz.Adaptive

open scoped BigOperators
open Classical

variable {ι : Type*} {A : ι → Type*} [DecidableEq ι]

namespace StoppedSet

/-- Reveal an additional fixed set of sites along with the stopped query. -/
def addSites (S : StoppedSet A) (I : Finset ι) : StoppedSet A where
  sites x := S.sites x ∪ I
  stable h := by
    rw [S.stable (h.mono Finset.subset_union_left)]

@[simp] theorem addSites_sites (S : StoppedSet A) (I : Finset ι) (x : ∀ i, A i) :
    (S.addSites I).sites x = S.sites x ∪ I := rfl

theorem sameObservation_addSites_iff (S : StoppedSet A) (I : Finset ι) (x y : ∀ i, A i) :
    (S.addSites I).SameObservation x y ↔ S.SameObservation x y ∧ AgreeOn I x y := by
  change AgreeOn (S.sites x ∪ I) x y ↔ _
  constructor
  · intro h
    exact ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right⟩
  · rintro ⟨hS, hI⟩ i hi
    exact (Finset.mem_union.mp hi).elim (hS i) (hI i)

theorem sameObservation_addSites_insert_iff (S : StoppedSet A) (I : Finset ι) (i : ι)
    (x y : ∀ j, A j) :
    (S.addSites (insert i I)).SameObservation x y ↔
      (S.addSites I).SameObservation x y ∧ x i = y i := by
  rw [sameObservation_addSites_iff, sameObservation_addSites_iff]
  constructor
  · rintro ⟨hS, hI⟩
    exact ⟨⟨hS, fun j hj => hI j (Finset.mem_insert_of_mem hj)⟩,
      hI i (Finset.mem_insert_self _ _)⟩
  · rintro ⟨⟨hS, hI⟩, hi⟩
    refine ⟨hS, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hI _ hj

variable [Fintype ι] [∀ i, Fintype (A i)]

theorem observed_mass_eq_fiber (S : StoppedSet A) (p : FiniteLaw (∀ i, A i)) (x : ∀ i, A i) :
    (p.map S.observe).mass (S.observe x) = eventMass p.mass (S.fiber x) := by
  rw [FiniteLaw.map_mass]
  exact Finset.sum_congr (by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, observe_eq_iff, mem_fiber]
    exact ⟨S.observation_equivalence.symm, S.observation_equivalence.symm⟩) fun _ _ => rfl

theorem observedEntropy_eq_mean (S : StoppedSet A) (p q : FiniteLaw (∀ i, A i)) :
    S.observedEntropy p q = p.mean fun x =>
      Real.log (eventMass p.mass (S.fiber x)) - Real.log (eventMass q.mass (S.fiber x)) := by
  simp only [observedEntropy, FiniteLaw.entropy, FiniteLaw.map_mean, Function.comp_def,
    observed_mass_eq_fiber]

theorem joint_observed_mass_eq_fiber (S : StoppedSet A) (I : Finset ι) (i : ι)
    (p : FiniteLaw (∀ i, A i)) (x : ∀ i, A i) :
    (p.map (fun y => ((S.addSites I).observe y, y i))).mass ((S.addSites I).observe x, x i) =
      eventMass p.mass ((S.addSites (insert i I)).fiber x) := by
  rw [FiniteLaw.map_mass]
  exact Finset.sum_congr (by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, observe_eq_iff, mem_fiber,
      sameObservation_addSites_insert_iff]
    exact and_congr ⟨(S.addSites I).observation_equivalence.symm,
      (S.addSites I).observation_equivalence.symm⟩ eq_comm) fun _ _ => rfl

/-- Revealing coordinate `i` after a stopped query and a fixed prefix adds the
conditional entropy of that coordinate, averaged over the prefix plus observation. -/
theorem observedEntropy_addSites_insert {p q : FiniteLaw (∀ i, A i)} (hpq : p.Dominated q)
    (S : StoppedSet A) (I : Finset ι) (i : ι) :
    (S.addSites (insert i I)).observedEntropy p q =
      (S.addSites I).observedEntropy p q + p.mean (fun x =>
        let g := (S.addSites I).observe
        (p.conditional g (fun y => y i) (g x)).entropy
          (q.conditional g (fun y => y i) (g x))) := by
  have h := FiniteLaw.entropy_chainRule hpq (S.addSites I).observe (fun x => x i)
  have hmean := FiniteLaw.map_mean p (S.addSites I).observe
    (fun d => (p.conditional (S.addSites I).observe (fun y => y i) d).entropy
      (q.conditional (S.addSites I).observe (fun y => y i) d))
  simp only [Function.comp_def] at hmean
  rw [← hmean]
  change _ = (p.map (S.addSites I).observe).entropy (q.map (S.addSites I).observe) +
    ∑ d, (p.map (S.addSites I).observe).mass d *
      (p.conditional (S.addSites I).observe (fun y => y i) d).entropy
        (q.conditional (S.addSites I).observe (fun y => y i) d)
  rw [← h]
  simp only [observedEntropy_eq_mean, FiniteLaw.entropy, FiniteLaw.map_mean, Function.comp_def,
    joint_observed_mass_eq_fiber]

end StoppedSet

end Lorentz.Adaptive

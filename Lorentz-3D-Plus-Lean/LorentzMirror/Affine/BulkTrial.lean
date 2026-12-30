import LorentzMirror.Affine.NormalizedTrial

open scoped Classical BigOperators

namespace LorentzMirror.Affine.CutVolume

open Moments DirectedNetwork

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (s : V.PathSigns ω) (axis : Fin d) (p : ℝ) (K : ℕ)

local notation "G" => V.directed ω core (V.orientationFromSigns ω core s)
local notation "a" => increment V ω core s axis p
local notation "u" => trial (G) (a) K

/-- Assign each regular arrow's trial energy to its physical tail site.
Sites outside the core have zero score. -/
noncomputable def bulkTrialAt (x : V.sites) : ℝ :=
  ∑ i : V.Interior ω core, if i.val = x then
    (G).outFlux (fun e => if e ∈ (G).regularEdges then (corrected (G) (a) (u) e)^2 else 0) i else 0

theorem bulkTrialAt_eq_zero_of_not_core (x : V.sites) (hx : x.val ∉ core) :
    bulkTrialAt V ω core s axis p K x = 0 := by
  unfold bulkTrialAt
  apply Finset.sum_eq_zero
  intro i _
  have hcore : i.val.val ∈ core := by
    obtain ⟨e,he⟩ := i.property
    cases h : e.val.val with
    | inr t =>
      change V.endpoint e.val.val = .inl i.val at he
      rw [h] at he
      contradiction
    | inl y =>
      change V.endpoint e.val.val = .inl i.val at he
      rw [h] at he
      have hi : y.1 = i.val := Sum.inl.inj he
      have ht := congrArg Subtype.val e.property
      change V.exposedTurn ω core e.val.val = e.val.val at ht
      rw [h] at ht
      by_cases hy : y.1.val ∈ core
      · exact hi ▸ hy
      · simp only [Moments.CutVolume.exposedTurn, ite_eq_right hy, Moments.CutVolume.scatter, Sum.inl.injEq] at ht
        exact ((ω y.1.val).property.2 y.2 (congrArg Prod.snd ht)).elim
  have hneq : i.val ≠ x := fun h => hx (by rwa [← h])
  exact ite_eq_right hneq

/-- The total trial energy splits exactly into the uniform-site
bulk scores and the terminal-edge contribution. -/
theorem affineEnergy_eq_bulkTrial_add_boundary :
    affineEnergy (G) (a) (u) =
      (∑ x : V.sites, bulkTrialAt V ω core s axis p K x) +
        ∑ e ∈ (G).boundaryEdges, (corrected (G) (a) (u) e)^2 := by
  let w (e : V.Arrow ω core (V.orientationFromSigns ω core s)) := (corrected (G) (a) (u) e)^2
  let z (e : V.Arrow ω core (V.orientationFromSigns ω core s)) :=
    if e ∈ (G).regularEdges then w e else 0
  have hbulk : ∑ x : V.sites, bulkTrialAt V ω core s axis p K x = ∑ i, (G).outFlux z i := by
    unfold bulkTrialAt
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_ite_eq Finset.univ i.val (fun _ => (G).outFlux z i)).trans (ite_eq_left (Finset.mem_univ _))
  have hregular : ∑ i, (G).outFlux z i = ∑ e ∈ (G).regularEdges, w e := by
    have ht := (G).sum_mul_outFlux (fun _ => 1) z
    simp only [one_mul] at ht
    rw [ht]
    rw [← Finset.sum_subset (Finset.subset_univ (G).regularEdges)
      (fun e _ h => by change zeroExtend (fun _ => 1) ((G).tail e) * z e = 0
                       rw [show z e = 0 from ite_eq_right h, mul_zero])]
    apply Finset.sum_congr rfl
    intro e he
    have hn : ¬ (G).HasTerminal e := by
      simpa only [regularEdges,Finset.mem_filter,Finset.mem_univ,true_and] using he
    have ht' : ∃ x, (G).tail e = .inl x := by
      cases h : (G).tail e with
      | inl x => exact ⟨x,rfl⟩
      | inr t => exact (hn (Or.inl ⟨t,h⟩)).elim
    obtain ⟨x,hx⟩ := ht'
    change zeroExtend (fun _ => 1) ((G).tail e) * z e = w e
    rw [hx,show z e = w e from ite_eq_left he]
    exact one_mul _
  change ∑ e, w e = _
  rw [hbulk,hregular,add_comm]
  exact ((G).boundary_regular_sum w).symm

theorem normalized_affineEnergy_eq_uniform_bulkTrial_add_boundary :
    affineEnergy (G) (a) (u) / (p * V.sites.card) =
      (∑ x : V.sites, bulkTrialAt V ω core s axis p K x) / V.sites.card / p +
        (∑ e ∈ (G).boundaryEdges, (corrected (G) (a) (u) e)^2) / (p * V.sites.card) := by
  rw [affineEnergy_eq_bulkTrial_add_boundary V ω core s axis p K,add_div,div_div]
  rw [mul_comm (V.sites.card : ℝ) p]

end LorentzMirror.Affine.CutVolume

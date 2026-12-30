module

public import Lorentz.Transport.CanonicalCircuit
public import Lorentz.Transport.OutputEnergy

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry UniqueRay Network.PhysicalEnergy Function
open scoped Classical

theorem circuitTrace_eq_of_inside_agree {inside : Finset Vertex} {ω η : Config} {e : Dart}
    (h : ∀ x ∈ inside, ω x = η x) (hp : Periodic ω e)
    (hin : ∀ d ∈ circuitTrace ω e, d ∈ windowDarts inside) :
    Periodic η e ∧ circuitTrace η e = circuitTrace ω e := by
  let p := minimalPeriod (successor ω) e
  have pp : 0 < p := periodic_minimalPeriod_pos hp
  have hit (i : ℕ) (hi : i ≤ p) : (successor η)^[i] e = (successor ω)^[i] e := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' : i < p := by omega
      have hd : (successor ω)^[i] e ∈ circuitTrace ω e := (mem_circuitTrace_iff hp).mpr ⟨i,rfl⟩
      have hv := (mem_windowDarts _ _).mp (hin _ hd)
      rw [iterate_succ_apply',iterate_succ_apply',ih hi'.le]
      change (⟨_,(η _).mate _⟩ : Dart) = ⟨_,(ω _).mate _⟩
      have heq := h ((successor ω)^[i] e).head hv.2
      exact congrArg (fun p : Pairing ↦ (⟨_,p.mate _⟩ : Dart)) heq.symm
  have hc : IsPeriodicPt (successor η) p e := (hit _ le_rfl).trans iterate_minimalPeriod
  have hq : minimalPeriod (successor η) e = p := by
    refine (hc.minimalPeriod_le pp).antisymm ?_
    have hη := isPeriodicPt_minimalPeriod (successor η) e
    have hω : IsPeriodicPt (successor ω) (minimalPeriod (successor η) e) e :=
      (hit _ (hc.minimalPeriod_le pp)).symm.trans hη
    exact hω.minimalPeriod_le (hc.minimalPeriod_pos pp)
  refine ⟨⟨p,pp,hc⟩,?_⟩
  unfold circuitTrace
  rw [hq]
  exact List.map_congr_left (fun i hi ↦ hit i (List.mem_range.mp hi).le)

theorem transportCircuits_eq_of_inside_agree {inside active : Finset Vertex} {ω η : Config}
    (h : ∀ x ∈ inside, ω x = η x) (code : Dart ↪ ℕ) (cap : ℕ) :
    transportCircuits code inside active η cap = transportCircuits code inside active ω cap := by
  have hsub {a b : Config} (h : ∀ x ∈ inside, a x = b x) :
      transportCircuits code inside active a cap ⊆ transportCircuits code inside active b cap := by
    intro tag ht
    obtain ⟨hd,hrep,hin,hactive⟩ := Finset.mem_filter.mp ht
    obtain ⟨hper,heq⟩ := circuitTrace_eq_of_inside_agree h hrep.1 hin
    apply Finset.mem_filter.mpr
    refine ⟨hd,⟨hper,?_⟩,?_⟩
    · intro e he
      apply hrep.2
      rw [UniqueRay.SameRay] at he ⊢
      rw [exists_or, ← circuitTrace_signed_mem hper, ← circuitTrace_signed_mem hper, heq] at he
      rwa [exists_or, ← circuitTrace_signed_mem hrep.1, ← circuitTrace_signed_mem hrep.1]
    · rw [heq]
      exact ⟨hin,hactive⟩
  exact Finset.Subset.antisymm (hsub (fun x hx ↦ (h x hx).symm)) (hsub h)

theorem physicalCircuitBin_eq_of_inside_agree {inside active : Finset Vertex} {ω η : Config}
    (h : ∀ x ∈ inside, ω x = η x) (code : Dart ↪ ℕ) (cap v : ℕ) (geo : Network.PhysicalEnergy.Geometry) :
    (∑ tag ∈ (transportCircuits code inside active ω cap).filter
      (fun tag ↦ circuitInBin (circuitTrace ω tag) v), circuitStarCharge (inside := inside) (active := active) geo ω tag) =
    ∑ tag ∈ (transportCircuits code inside active η cap).filter
      (fun tag ↦ circuitInBin (circuitTrace η tag) v), circuitStarCharge (inside := inside) (active := active) geo η tag := by
  rw [transportCircuits_eq_of_inside_agree h code cap]
  have he (d : Dart) (hd : d ∈ transportCircuits code inside active ω cap) :
      circuitTrace η d = circuitTrace ω d :=
    (circuitTrace_eq_of_inside_agree h (Finset.mem_filter.mp hd).2.1.1 (Finset.mem_filter.mp hd).2.2.1).2
  apply Finset.sum_congr (Finset.filter_congr (fun d hd ↦ by rw [he d hd]))
  intro tag ht
  unfold circuitStarCharge
  rw [he tag (Finset.mem_filter.mp ht).1]
  apply Finset.sum_congr rfl
  intro a _
  rw [outputEnergy_H_eq_of_visible (fun x hx ↦ h x (Finset.mem_sdiff.mp hx).1) geo a]

end Lorentz.Transport

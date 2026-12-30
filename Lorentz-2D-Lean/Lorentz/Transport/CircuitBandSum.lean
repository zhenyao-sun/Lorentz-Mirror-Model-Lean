module

public import Lorentz.Transport.RemovalRecordCharge
public import Lorentz.Transport.ChosenBand

@[expose] public section

namespace Lorentz.Transport

open Geometry Network Network.PhysicalEnergy Surgery ScaleParameterBudget
open scoped Classical

private theorem dart_unit_euclideanLength (e : Dart) :
    euclideanDistance e.tail.toPoint e.head.toPoint = 1 := by
  rcases e with ⟨p,d⟩
  cases d <;>
    simp [euclideanDistance,Dart.head,Direction.step,Vertex.toPoint,Prod.fst_add,Prod.snd_add,
      Int.cast_add,Real.sqrt_one]

private theorem wholeTrace_endpoint_mem (L : List Dart) {e : Dart} (he : e ∈ L)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    e.point u ∈ TraceSegment.trimmedPoints L 0 1 := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp he
  refine ⟨k,u,by simpa [TraceSegment.lower,TraceSegment.upper] using hu,?_⟩
  rw [hk]

/-- Every actual contained circuit belongs to one of the finite
diameter bins used in the chosen-scale drift. A full physical bond
supplies the lower endpoint of the smallest possible bin. -/
theorem chosenCircuit_has_bin (n : ℕ → ℕ) (j : ℕ) (anchor : Vertex) (ω : Config) (tag : Dart)
    (hp : Periodic ω tag)
    (hcut : ∀ d ∈ circuitTrace ω tag, d ∈ windowDarts (square anchor (energyRadius n j))) :
    ∃ v ∈ Finset.range (n j+3), circuitInBin (circuitTrace ω tag) v := by
  classical
  let L := circuitTrace ω tag
  let P := TraceSegment.trimmedPoints L 0 1
  have hPt (p : Point) (hp : p ∈ P) : p ∈ squarePoints anchor (energyRadius n j) := by
    obtain ⟨i,t,ht,rfl⟩ := hp
    obtain ⟨h₁,h₂⟩ := (mem_windowDarts _ _).mp (hcut _ (List.get_mem _ _))
    exact dart_point_mem_squarePoints _ _ _ h₁ h₂
      (by simpa [TraceSegment.lower,TraceSegment.upper] using ht)
  have hBound (p q : Point) (hp : p ∈ P) (hq : q ∈ P) :
      euclideanDistance p q ≤ 4 * (energyRadius n j : ℝ) := by
    obtain ⟨i,u,hu,rfl⟩ := hp
    obtain ⟨k,v,hv,rfl⟩ := hq
    refine chosenSquare_diameterAtMost n anchor j L ?_ _ (List.get_mem _ _) _ (List.get_mem _ _)
      u (by simpa [TraceSegment.lower,TraceSegment.upper] using hu)
      v (by simpa [TraceSegment.lower,TraceSegment.upper] using hv)
    intro a ha t ht
    exact hPt _ (wholeTrace_endpoint_mem L ha t ht)
  let Q (v : ℕ) := ∀ p ∈ P, ∀ q ∈ P, euclideanDistance p q < (2:ℝ)^(v+1)
  have hQ : Q (n j+2) := by
    intro p hp q hq
    have hr : (energyRadius n j : ℝ) ≤ (2:ℝ)^(n j) := by
      rw [energyRadius,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hstrict : 4*(energyRadius n j : ℝ) < (2:ℝ)^(n j+2+1) := by
      rw [show n j + 2 + 1 = n j + 3 by omega,pow_add]
      norm_num
      linarith only [hr,show 0 < (2:ℝ)^(n j) by positivity]
    exact (hBound p q hp hq).trans_lt hstrict
  have hex : ∃ v, Q v := ⟨_,hQ⟩
  let v := Nat.find hex
  have hv : v ≤ n j+2 := Nat.find_min' hex hQ
  refine ⟨v,Finset.mem_range.mpr (by omega),?_,Nat.find_spec hex⟩
  change ∃ p ∈ P, ∃ q ∈ P, (2:ℝ)^v ≤ euclideanDistance p q
  rcases hv0 : v with _ | w
  · have htag : tag ∈ L := (mem_circuitTrace_iff hp).mpr ⟨0,rfl⟩
    have h₁ := wholeTrace_endpoint_mem L htag 0 (by norm_num)
    have h₂ := wholeTrace_endpoint_mem L htag 1 (by norm_num)
    refine ⟨tag.point 0,h₁,tag.point 1,h₂,?_⟩
    simp [Dart.point,dart_unit_euclideanLength]
  · have hn : ¬ Q w := (Nat.find_min hex) (by omega)
    unfold Q at hn
    push Not at hn
    exact hn

/-- The capped physical circuit energy equals the sum of its actual
diameter-bin costs, with no unclassified circuit contribution. -/
theorem physicalCircuitTotal_eq_bins (n : ℕ → ℕ) (j : ℕ) (anchor : Vertex)
    (ω : Config) (active : Finset Vertex) (code : Dart ↪ ℕ) (cap : ℕ) (geo : PhysicalEnergy.Geometry) :
    let inside := square anchor (energyRadius n j)
    physicalCircuitTotal (inside := inside) (active := active) ω code cap geo =
      ∑ v ∈ Finset.range (n j+3),
        ∑ e ∈ (transportCircuits code inside active ω cap).filter
          (fun e ↦ circuitInBin (circuitTrace ω e) v),
        circuitStarCharge (inside := inside) (active := active) geo ω e := by
  classical
  intro inside
  let C := transportCircuits code inside active ω cap
  let star := circuitStarCharge (inside := inside) (active := active) geo ω
  have hTot : physicalCircuitTotal (inside := inside) (active := active) ω code cap geo =
      ∑ e ∈ C, star e := by
    unfold physicalCircuitTotal physicalCircuitAxisTotal
    change (∑ axis, ∑ e ∈ C, _) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    unfold star circuitStarCharge
    simp only [Finset.sum_filter,H]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
  rw [hTot]
  change (∑ e ∈ C, star e) = ∑ v ∈ Finset.range (n j+3),
    ∑ e ∈ C.filter (fun e ↦ circuitInBin (circuitTrace ω e) v), star e
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.range (n j+3))]
  apply Finset.sum_congr rfl
  intro e he
  have hp := (Finset.mem_filter.mp he).2
  obtain ⟨v,hv,hbin⟩ := chosenCircuit_has_bin n j anchor ω e hp.1.1 hp.2.1
  rw [Finset.sum_eq_single v]
  · simp [hbin]
  · intro w _ hw
    rw [ite_eq_right (fun hb ↦ hw (circuitInBin_index_unique hb hbin))]
  · exact fun h ↦ (h hv).elim

end Lorentz.Transport

module

public import Lorentz.Transport.ForestCircuitCharge
public import Lorentz.Transport.ContactClosed

@[expose] public section

namespace Lorentz.Transport

open Network Network.PhysicalEnergy Network.ExposedWire Exposure Geometry
open scoped Classical

variable {inside active : Finset Vertex}

/-- The sum of actual axis stars at all counted visits of all contained
circuits with the prescribed active cap. -/
noncomputable def physicalCircuitAxisTotal (ω : Config) (code : Dart ↪ ℕ) (cap : ℕ)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) : ℝ :=
  ∑ e ∈ transportCircuits code inside active ω cap,
    ∑ x ∈ (Finset.univ : Finset (Active inside active)).filter
      (fun x ↦ x.val ∈ circuitActiveHeads active (circuitTrace ω e)),
      activeStar ω (minimizer geo axis ω) x

/-- The frozen graph's mean count weighted by its stars is exactly the
mean energy of the physical circuits in the completed colors. -/
theorem physicalCircuitVisitMean_axis_eq (ω : Config) (code : Dart ↪ ℕ) (cap : ℕ)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    (∑ x : Active inside active, physicalCircuitVisitMean ω code cap x * activeStar ω u x) =
    (∑ colors : ExposedVertex inside active → Fin 3,
      physicalCircuitAxisTotal (inside := inside) (active := active)
        (fillActive inside active ω colors) code cap geo axis) /
      (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) := by
  classical
  intro u
  let B := ExposedVertex inside active → Fin 3
  let star (x : Active inside active) := activeStar ω u x
  let z (colors : B) := fillActive inside active ω colors
  let charge (colors : B) (x : Active inside active) :=
    ((transportCircuits code inside active (z colors) cap).filter
      (fun e ↦ x.val ∈ circuitActiveHeads active (circuitTrace (z colors) e))).card
  have hpoint (colors : B) : physicalCircuitAxisTotal (inside := inside) (active := active)
      (z colors) code cap geo axis = ∑ x : Active inside active, (charge colors x : ℝ) * star x := by
    have hg (x : Active inside active) : activeStar (z colors) (minimizer geo axis (z colors)) x = star x :=
      (physicalMinimizer_star_congr_matching geo axis hweak ω (z colors)
        (fun w ↦ other_agree_inactive w (fillActive_agree_inactive ω colors)) x).symm
    unfold physicalCircuitAxisTotal
    simp_rw [Finset.sum_filter,hg]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    unfold charge
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have he (x : Active inside active) :
      (∑ a : B, (charge a x : ℝ)) / (Fintype.card B : ℝ) * star x =
        (∑ a : B, (charge a x : ℝ) * star x) / (Fintype.card B : ℝ) := by
    rw [← Finset.sum_mul]
    ring
  unfold physicalCircuitVisitMean
  change (∑ x, (∑ a : B, (charge a x : ℝ)) / (Fintype.card B : ℝ) * star x) =
    (∑ colors : B, physicalCircuitAxisTotal (inside := inside) (active := active)
      (z colors) code cap geo axis) / (Fintype.card B : ℝ)
  simp_rw [he,hpoint]
  rw [← Finset.sum_div,Finset.sum_comm]


/-- Summing centered removal comparisons charges the actual uniformly
completed physical circuits. The stars are fixed by the frozen
ordinary matching, which allows summation by visit. -/
theorem physicalRemoval_site_sum_le (ω : Config) (code : Dart ↪ ℕ) (r : ℕ)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (hweak : 0 < geo.weak) :
    let u := minimizer (inside := inside) (active := active) geo axis ω
    (∑ x : Active inside active, uniformMean (fun p ↦
      let η := Surgery.switch ω x.val (pairingColor p)
      subtracted (inside := inside) (active := active.erase x.val)
        geo axis η (minimizer geo axis η) - subtracted geo axis ω u)) ≤
      4 * (∑ colors : ExposedVertex inside active → Fin 3,
          physicalCircuitAxisTotal (inside := inside) (active := active)
            (fillActive inside active ω colors) code (2*r+3) geo axis) /
        (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) +
      ((1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak) *
        ∑ x : Active inside active, activeStar ω u x := by
  classical
  intro u
  let cap := 2*r+3
  let star (x : Active inside active) := activeStar ω u x
  let err := (1 / 8 : ℝ) * (1 / 3 : ℝ)^r + 3 / 16 * geo.weak
  have hcharge := physicalCircuitVisitMean_axis_eq (inside := inside) (active := active) ω code cap geo axis hweak
  change (∑ x, physicalCircuitVisitMean ω code cap x * star x) = _ at hcharge
  calc
    _ ≤ ∑ x : Active inside active, (4 * physicalCircuitVisitMean ω code cap x + err) * star x :=
      Finset.sum_le_sum fun x _ ↦ by
        simpa only [cap,err,star,add_assoc] using physicalRemoval_mean_of_physical_visits geo axis ω x code r
    _ = _ := by
      simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,hcharge]
      unfold cap err star
      ring

end Lorentz.Transport

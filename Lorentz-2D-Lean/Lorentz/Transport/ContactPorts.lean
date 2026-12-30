module

public import Lorentz.Transport.LocalReturn
public import Lorentz.Transport.ContactCount

@[expose] public section

namespace Lorentz.Transport

open Exposure Function

/-- The two ports of a given old passage determine the complementary
passage as well. -/
theorem pairedGroup_eq {p : Pairing} {base d e : Direction}
    (h : (d = base ∨ d = p.mate base) ↔ (e = base ∨ e = p.mate base)) :
    e = d ∨ e = p.mate d := by
  revert h
  cases p <;> cases base <;> cases d <;> cases e <;> decide

/-- Four prefixes of the old physical rays at a switch. In each direction
the prefix stays on its old passage until it has left the required
neighborhood, without a second visit to the switch. -/
structure ContactPortPrefixes (ω : Config) (w : Vertex) (r : ℝ)
    (base : Direction) (circuitHeads returnHeads : Finset Vertex) : Type where
  exitIndex : Direction → ℕ
  exitDistance : ∀ d,
    2 * r < dist w.toPoint ((successor ω)^[exitIndex d] (⟨w,d⟩ : Dart)).head.toPoint
  noReturn : ∀ d j, j < exitIndex d → ((successor ω)^[j] (⟨w,d⟩ : Dart)).head ≠ w
  onPassage : ∀ d j, j < exitIndex d →
    let x := ((successor ω)^[j] (⟨w,d⟩ : Dart)).head
    (d = base ∨ d = (ω w).mate base → x ∈ circuitHeads) ∧
    (¬ (d = base ∨ d = (ω w).mate base) → x ∈ returnHeads)

/-- If a previously protected vertex is close enough to read the switch,
any ray reaching it within the inspection ball must hit on one of its
finite old passage prefixes. -/
theorem ContactPortPrefixes.ray_hit_mem {ω : Config} {w x : Vertex} {r : ℝ}
    {base : Direction} {circuitHeads returnHeads : Finset Vertex} {inside : Set Vertex}
    (P : ContactPortPrefixes ω w r base circuitHeads returnHeads)
    (hx : x ∈ inside) (hnear : dist x.toPoint w.toPoint ≤ r)
    {d : Direction} (hreach : rayReachesBeforeSwitch ω w x
      (inside ∩ {y : Vertex | dist x.toPoint y.toPoint ≤ r}) d) :
    (d = base ∨ d = (ω w).mate base → x ∈ circuitHeads) ∧
      (¬ (d = base ∨ d = (ω w).mate base) → x ∈ returnHeads) := by
  let ball := inside ∩ {y : Vertex | dist x.toPoint y.toPoint ≤ r}
  let y := ((successor ω)^[P.exitIndex d] (⟨w,d⟩ : Dart)).head
  have hy : y ∉ ball := by
    intro hy
    have htriangle := dist_triangle w.toPoint x.toPoint y.toPoint
    have hxy : dist x.toPoint y.toPoint ≤ r := hy.2
    have hwx : dist w.toPoint x.toPoint ≤ r := by rwa [dist_comm]
    linarith only [htriangle, hxy, hwx, P.exitDistance d]
  obtain ⟨j, hj, he⟩ := rayReachesBeforeSwitch_index_lt_of_exit
    (inside := ball) ⟨hx, by have := dist_nonneg (x := x.toPoint) (y := w.toPoint); simpa using this.trans hnear⟩
    hy hreach
  simpa only [he] using P.onPassage d j hj

/-- At a retained large contact the output activity mask agrees with the
input mask once the four original prefixes have exited. Retention excludes
shared active vertices of the old circuit and its supporting return. -/
theorem largeInsertion_active_iff_of_contactPrefixes {ι : Type*} [DecidableEq ι] (D : ClockTest ι)
    (lifetime mark : ι → ℝ) (w : Vertex) (p : Pairing) (cleared : Finset ι)
    (base : Direction) (circuitHeads returnHeads : Finset Vertex)
    (hp : p ≠ D.field w)
    (hcleared : ∀ i ∈ cleared, ¬ D.active lifetime mark i)
    (hprotected : ∀ i x, D.active lifetime mark i → D.nomination i = some x →
      x ∉ circuitHeads ∩ returnHeads ∧
      Nonempty (ContactPortPrefixes D.field w (D.alpha * (D.threshold D.time * Real.exp (-mark i)))
        base circuitHeads returnHeads))
    (hfar : ∀ i x, i ∉ cleared → ¬ D.active lifetime mark i →
      Eligible lifetime D.distance D.threshold mark D.start D.time i → D.nomination i = some x →
      D.alpha * (D.threshold D.time * Real.exp (-mark i)) < dist x.toPoint w.toPoint)
    (i : ι) :
    ({D with
      field := Surgery.switch D.field w p
      nomination := fun j ↦ if j ∈ cleared then none else D.nomination j} : ClockTest ι).active
      lifetime mark i ↔ D.active lifetime mark i := by
  classical
  let D' : ClockTest ι := {D with field := Surgery.switch D.field w p}
  let Dc : ClockTest ι := {D' with nomination := fun j ↦ if j ∈ cleared then none else D.nomination j}
  change Dc.active lifetime mark i ↔ D.active lifetime mark i
  by_cases hc : i ∈ cleared
  · refine iff_of_false (fun h ↦ ?_) (hcleared i hc)
    obtain ⟨_, x, _, hx, _⟩ := h
    simp [Dc, hc] at hx
  have hh : Dc.active lifetime mark i ↔ D'.active lifetime mark i := by
    unfold ClockTest.active SampledActive
    simp only [Dc, D', ite_eq_right hc]
  rw [hh]
  by_cases ha : D.active lifetime mark i
  · refine iff_of_true ?_ ha
    obtain ⟨helig, x, hx, hnom, hno⟩ := ha
    let r := D.alpha * (D.threshold D.time * Real.exp (-mark i))
    by_cases hnear : dist x.toPoint w.toPoint ≤ r
    · obtain ⟨hsep, ⟨P⟩⟩ := hprotected i x ⟨helig, x, hx, hnom, hno⟩ hnom
      have hr : 0 ≤ r := dist_nonneg.trans hnear
      have hexit (d : Direction) : portExitsBeforeSwitch D.field w r d :=
        ⟨P.exitIndex d, (by linarith only [hr, P.exitDistance d]), P.noReturn d⟩
      refine ⟨helig, x, hx, hnom, not_shortReturn_after_insertion D.field p D.inside w x r hp hno hexit ?_⟩
      intro d e
      dsimp only
      intro hd he
      obtain ⟨hd₁, hd₂⟩ := P.ray_hit_mem hx hnear hd
      obtain ⟨he₁, he₂⟩ := P.ray_hit_mem hx hnear he
      apply pairedGroup_eq
      exact ⟨fun h ↦ by_contra fun hen ↦ hsep (Finset.mem_inter.mpr ⟨hd₁ h, he₂ hen⟩),
        fun h ↦ by_contra fun hdn ↦ hsep (Finset.mem_inter.mpr ⟨he₁ h, hd₂ hdn⟩)⟩
    · exact (active_switch_iff_outside_return_ball D lifetime mark i x w p hnom
        (lt_of_not_ge hnear)).mpr ⟨helig, x, hx, hnom, hno⟩
  · refine iff_of_false (fun hnew ↦ ha ?_) ha
    have hp := hnew
    obtain ⟨helig, x, _, hnom, _⟩ := hp
    exact (active_switch_iff_outside_return_ball D lifetime mark i x w p hnom
      (hfar i x hc ha helig hnom)).mp hnew

end Lorentz.Transport

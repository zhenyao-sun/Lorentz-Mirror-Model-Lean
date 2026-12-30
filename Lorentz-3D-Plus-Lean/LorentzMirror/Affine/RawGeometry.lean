import LorentzMirror.Affine.SearchLines
import Mathlib.Data.Fintype.Prod

open Set

namespace LorentzMirror.Affine

variable {d : ℕ}

/-- Sites inspected by a straight search, parameterized by its distance
from the anchor, including distance zero for midpoint half searches. -/
def raySite (anchor : Site d) (port : Port d) (distance : ℕ) : Site d :=
  fun k => anchor k + if k = port.1 then (if port.2 then (distance : ℤ) else -(distance : ℤ)) else 0

theorem raySite_mem_axisLine (anchor : Site d) (port : Port d) (distance : ℕ) :
    raySite anchor port distance ∈ axisLine port.1 anchor := by
  intro k hk
  simp [raySite, hk]

theorem raySite_injective (anchor : Site d) (port : Port d) :
    Function.Injective (raySite anchor port) := by
  intro a b h
  have ha := congrFun h port.1
  simp only [raySite, ite_eq_left rfl] at ha
  cases hc : port.2 <;> simp [hc] at ha <;> omega

/-- The two initial half rays of a face bond read the adjacent endpoint
sites and proceed away from the midpoint, rather than querying the midpoint. -/
def midpointRay (lower : Site d) (normal : Fin d) (upper : Bool) (distance : ℕ) : Site d :=
  if upper then raySite (lower + Port.displacement (normal, true)) (normal, true) distance
  else raySite lower (normal, false) distance

theorem midpointRay_tangent (lower : Site d) (normal j : Fin d) (h : j ≠ normal)
    (upper : Bool) (n : ℕ) : midpointRay lower normal upper n j = lower j := by
  cases upper <;> simp [midpointRay, raySite, Port.displacement, h]

theorem midpointRay_normal (lower : Site d) (normal : Fin d) (upper : Bool) (n : ℕ) :
    midpointRay lower normal upper n normal =
      if upper then lower normal + 1 + (n : ℤ) else lower normal - (n : ℤ) := by
  cases upper <;> simp [midpointRay, raySite, Port.displacement] <;> omega

/-- Opposite half searches of the same midpoint never read a common site. -/
theorem midpointRay_opposite_disjoint (lower : Site d) (normal : Fin d) :
    Disjoint (range (midpointRay lower normal false)) (range (midpointRay lower normal true)) := by
  rw [Set.disjoint_left]
  rintro a ⟨m, rfl⟩ ⟨n, hn⟩
  have h := congrFun hn normal
  rw [midpointRay_normal, midpointRay_normal] at h
  simp at h
  omega

/-- Tangentially different face roots have disjoint initial searches,
whatever the signs of their two half rays. -/
theorem midpointRay_windows_disjoint {a b : Site d} {normal tangent : Fin d}
    (ht : tangent ≠ normal) (hd : a tangent ≠ b tangent) (sa sb : Bool) :
    Disjoint (range (midpointRay a normal sa)) (range (midpointRay b normal sb)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, hi⟩ ⟨j, hj⟩
  apply hd
  rw [← midpointRay_tangent a normal tangent ht sa i, hi, ← hj,
    midpointRay_tangent b normal tangent ht sb j]

/-- A mark discovered at a fresh moving coordinate cannot land on a
previously registered transverse line anchored at an old mark. If it
lands on an old parallel line, that line is the line on which it was
discovered. -/
theorem fresh_discovery_on_registered_line {arrival dir : Fin d}
    {base old new : Site d} (hmove : new ∈ axisLine arrival base)
    (hfresh : new arrival ≠ old arrival) (hregistered : new ∈ axisLine dir old) :
    dir = arrival ∧ axisLine dir old = axisLine arrival base := by
  have he : dir = arrival := by
    by_contra hn
    exact hfresh (hregistered arrival (Ne.symm hn))
  subst dir
  exact ⟨rfl, parallel_lines_eq_of_meet hregistered hmove⟩

/-- A new transverse search from a fresh discovery has no previously
registered parallel line anchored at an earlier mark. -/
theorem born_line_disjoint_registered_parallel {arrival dir : Fin d}
    {old new : Site d} (hne : dir ≠ arrival) (hfresh : new arrival ≠ old arrival) :
    Disjoint (axisLine dir new) (axisLine dir old) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact hfresh ((hx arrival hne.symm).symm.trans (hy arrival hne.symm))

/-- A registered line footprint with a known interval of inspected
coordinates. It may contain both marked endpoints and old blank sites. -/
structure LineFootprint (d : ℕ) where
  axis : Fin d
  anchor : Site d
  lo : ℤ
  hi : ℤ

def LineFootprint.Contains (F : LineFootprint d) (x : Site d) : Prop :=
  x ∈ axisLine F.axis F.anchor ∧ F.lo ≤ x F.axis ∧ x F.axis ≤ F.hi

/-- An outward continuation from an endpoint cannot re-read the interval
of that line, even when its coordinates are negative. -/
theorem endpoint_continuation_outside (F : LineFootprint d) (base : Site d)
    (upper : Bool) (n : ℕ) (hn : 0 < n)
    (hfront : base F.axis = if upper then F.hi else F.lo) :
    ¬ F.Contains (raySite base (F.axis, upper) n) := by
  rintro ⟨_, hlo, hhi⟩
  cases upper <;> simp [raySite] at hfront hlo hhi <;> omega

/-- Advancing a line frontier adds exactly the interval just scanned.
This equation allows successive outward searches on the same registered
line to be represented by one interval. -/
theorem advance_frontier_membership (lo hi k : ℤ) (h : lo ≤ hi + 1) (n : ℕ) (upper : Bool) :
    (if upper then lo ≤ k ∧ k ≤ hi + n else lo - n ≤ k ∧ k ≤ hi) ↔
      (lo ≤ k ∧ k ≤ hi) ∨
        (if upper then hi < k ∧ k ≤ hi + n else lo - n ≤ k ∧ k < lo) := by
  cases upper <;> simp <;> omega

/-- In a scan beyond the parallel frontiers, repeated queried sites can
come only from transverse records. Consequently the exact site count is
at most the number of transverse records, regardless of their lengths. -/
theorem repeated_sites_beyond_frontiers {L : Type*} (registered : Finset L)
    (F : L → LineFootprint d) (i : Fin d) (a : Site d) (inspected : Finset (Site d))
    (hline : ∀ x ∈ inspected, x ∈ axisLine i a)
    (hcovered : ∀ x ∈ inspected, ∃ q ∈ registered, (F q).Contains x)
    (hfront : ∀ x ∈ inspected, ∀ q ∈ registered, (F q).axis = i →
      x i < (F q).lo ∨ (F q).hi < x i) :
    inspected.card ≤ (registered.filter fun q => (F q).axis ≠ i).card := by
  classical
  apply transverse_loss_bound (registered.filter fun q => (F q).axis ≠ i) i a
    (fun q => (F q).axis) (fun q => (F q).anchor) (fun q hq =>
      (Finset.mem_filter.mp hq).2.symm) inspected hline
  -- The filter excludes precisely the parallel records already ruled out.
  intro x hx
  obtain ⟨q, hq, hqx⟩ := hcovered x hx
  have hn : (F q).axis ≠ i := by
    intro he
    obtain ⟨_, hlo, hhi⟩ := hqx
    rw [he] at hlo hhi
    rcases hfront x hx q hq he with h | h <;> omega
  exact ⟨q, Finset.mem_filter.mpr ⟨hq, hn⟩, hqx.1⟩

end LorentzMirror.Affine

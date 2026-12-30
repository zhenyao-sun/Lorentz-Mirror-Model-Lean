module

public import Lorentz.UniqueRay.RetentionMass
public import Lorentz.UniqueRay.Winding

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory

/-- A retained half-path is proper because its original occurrence
indices decrease strictly and a surviving physical orbit visits every
finite site set only finitely often. -/
theorem eventually_retention_avoids_finset {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {path : ℕ → ℤ} (hstep : ∀ n, PastStep ω e (path n) (path (n + 1)))
    (sites : Finset Vertex) :
    ∀ᶠ n : ℕ in atTop, (orbit ω e (path n)).tail ∉ sites := by
  obtain ⟨low, hlow⟩ := (finite_orbit_visits he sites).bddBelow
  let N := (path 0 - low + 1).toNat
  filter_upwards [eventually_ge_atTop N] with n hn
  intro h
  have ha : low ≤ path n := hlow h
  have hb := retention_indices_decrease hstep n
  omega

/-- A finitely supported face index must vanish at the retained ray's
start when every forbidden contour vertex lies on the opposite half and
misses the finitely many contacts of the retained half. The face index
is evaluated at the northeast incident face of each primal vertex. -/
theorem remote_contour_index_zero_of_retention {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    {path : ℕ → ℤ} (hstep : ∀ n, PastStep ω e (path n) (path (n + 1)))
    {opposite : Set Vertex} {contacts forbidden : Finset Vertex}
    (hcontact : ∀ n, (orbit ω e (path n)).tail ∈ opposite →
      (orbit ω e (path n)).tail ∈ contacts)
    (hopp : (↑forbidden : Set Vertex) ⊆ opposite) (hdis : Disjoint forbidden contacts)
    (index : Vertex → ZMod 2) (hsupport : (Function.support index).Finite)
    (hStep : ∀ d : Dart, d.tail ∉ forbidden → d.head ∉ forbidden → index d.tail = index d.head) :
    index (orbit ω e (path 0)).tail = 0 := by
  have hav (n : ℕ) : (orbit ω e (path n)).tail ∉ forbidden := fun h ↦
    Finset.disjoint_left.mp hdis h (hcontact n (hopp h))
  have hconst (n : ℕ) : index (orbit ω e (path n)).tail = index (orbit ω e (path 0)).tail := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have heq := (hstep n).tail_eq_previous_head
      have hh : (orbit ω e (path (n + 1))).head ∉ forbidden := by
        rw [← heq]
        exact hav n
      exact (hStep _ (hav (n + 1)) hh).trans (by rw [← heq]; exact ih)
  obtain ⟨n, hn⟩ := (eventually_retention_avoids_finset he hstep hsupport.toFinset).exists
  have hz : index (orbit ω e (path n)).tail = 0 := by
    by_contra hc
    exact hn (hsupport.mem_toFinset.mpr hc)
  exact (hconst n).symm.trans hz

/-- Under the half-retention theorem, a remote contour wholly on the
opposite half cannot enclose the cut. This uses discrete parity
conservation and does not require a simple contour. -/
theorem LastRayHypotheses.ae_no_remote_contour_on_future {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e →
      ∃ r : ℕ, ∀ (forbidden : Finset Vertex) (index : Vertex → ZMod 2),
        (↑forbidden : Set Vertex) ⊆ futureVertices ω e 1 →
        Disjoint forbidden (square 0 r) → (Function.support index).Finite →
        (∀ d : Dart, d.tail ∉ forbidden → d.head ∉ forbidden → index d.tail = index d.head) →
        index e.tail = 0 := by
  classical
  filter_upwards [h.ae_past_retention e] with ω hω he
  obtain ⟨path, contacts, hzero, hstep, hcontacts⟩ := hω he
  let r := contacts.sup fun x ↦ (Geometry.supRadius 0 x).toNat
  have hsites : contacts ⊆ square 0 r := by
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hle : (Geometry.supRadius 0 x).toNat ≤ r :=
      Finset.le_sup (f := fun x ↦ (Geometry.supRadius 0 x).toNat) hx
    omega
  refine ⟨r, fun forbidden index hOpp hBox hFinite hStep ↦ ?_⟩
  have heq := remote_contour_index_zero_of_retention he hstep hcontacts hOpp
    (hBox.mono_right hsites) index hFinite hStep
  simpa [hzero, orbit] using heq

end Lorentz.UniqueRay

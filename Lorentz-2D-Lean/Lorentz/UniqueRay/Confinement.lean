module

public import Lorentz.UniqueRay

@[expose] public section

namespace Lorentz.UniqueRay

/-- Each distinct dart uses one of the four outgoing directions at a
vertex. The selected occurrence indices need not be consecutive. -/
theorem card_orbit_indices_le_of_tails {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (sites : Finset Vertex) (indices : Finset ℤ)
    (hconfined : ∀ j ∈ indices, (orbit ω e j).tail ∈ sites) :
    indices.card ≤ 4 * sites.card := by
  let f (j : ↥indices) : ↥sites × Direction :=
    (⟨(orbit ω e j).tail, hconfined j j.property⟩, (orbit ω e j).direction)
  have hf : Function.Injective f := by
    intro j k h
    have ht : (orbit ω e j).tail = (orbit ω e k).tail :=
      congrArg (fun p : ↥sites × Direction ↦ p.1.val) h
    have hd : (orbit ω e j).direction = (orbit ω e k).direction := congrArg Prod.snd h
    exact Subtype.ext (orbit_bond_injective he (congrArg Dart.bond (Dart.ext ht hd)))
  have hdir : Fintype.card Direction = 4 := by decide
  simpa [Fintype.card_prod, hdir, Nat.mul_comm] using Fintype.card_le_of_injective f hf

theorem orbit_segment_length_le_of_tails {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (sites : Finset Vertex) (start : ℤ) (n : ℕ)
    (hconfined : ∀ j : Fin n, (orbit ω e (start + (j : ℕ))).tail ∈ sites) :
    n ≤ 4 * sites.card := by
  let time : Fin n ↪ ℤ :=
    ⟨fun j ↦ start + (j : ℕ), fun i j h ↦ Fin.ext (by
      have hh : start + (i.val : ℤ) = start + (j.val : ℤ) := h
      omega)⟩
  let indices := Finset.univ.map time
  have hmem (j : ℤ) (hj : j ∈ indices) : (orbit ω e j).tail ∈ sites := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact hconfined k
  simpa [indices] using card_orbit_indices_le_of_tails he sites indices hmem

theorem abs_sum_orbit_indices_le {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (sites : Finset Vertex) (indices : Finset ℤ) (values : ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hconfined : ∀ j ∈ indices, (orbit ω e j).tail ∈ sites)
    (hvalues : ∀ j ∈ indices, |values j| ≤ C) :
    |∑ j ∈ indices, values j| ≤ (4 * (sites.card : ℝ)) * C := by
  have hcard := card_orbit_indices_le_of_tails he sites indices hconfined
  calc
    _ ≤ ∑ j ∈ indices, |values j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ indices, C := Finset.sum_le_sum hvalues
    _ = (indices.card : ℝ) * C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

theorem square_card (center : Vertex) (r : ℕ) : (square center r).card = (2 * r + 1) ^ 2 := by
  have hwidth (a : ℤ) : (Finset.Icc (a - (r : ℤ)) (a + r)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  rw [square, Finset.card_product, hwidth, hwidth, pow_two]

theorem orbit_segment_length_le_of_square {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (center : Vertex) (r : ℕ) (start : ℤ) (n : ℕ)
    (hconfined : ∀ j : Fin n, (orbit ω e (start + (j : ℕ))).tail ∈ square center r) :
    n ≤ 4 * (2 * r + 1) ^ 2 := by
  have h := orbit_segment_length_le_of_tails he (square center r) start n hconfined
  simpa only [square_card] using h

/-- A strip of fixed coordinate width supports at most linearly many
steps of a nonperiodic trajectory. -/
theorem orbit_segment_length_le_of_rectangle {ω : Config} {e : Dart} (he : ¬ Periodic ω e)
    (x₀ x₁ y₀ y₁ : ℤ) (start : ℤ) (n : ℕ)
    (hconfined : ∀ j : Fin n, (orbit ω e (start + (j : ℕ))).tail ∈
      (Finset.Icc x₀ x₁) ×ˢ (Finset.Icc y₀ y₁)) :
    n ≤ 4 * ((x₁ + 1 - x₀).toNat * (y₁ + 1 - y₀).toNat) := by
  have h := orbit_segment_length_le_of_tails he _ start n hconfined
  simpa only [Finset.card_product, Int.card_Icc] using h

def particleFrame (ω : Config) (e : Dart) : Config × Direction :=
  (translateConfig e.tail ω, e.direction)

theorem particleFrame_translateConfig (ω : Config) (e : Dart) (v : Vertex) :
    particleFrame (translateConfig v ω) e = particleFrame ω (e.translate v) := by
  apply Prod.ext
  · funext x
    change ω (x + e.tail + v) = ω (x + (e.tail + v))
    rw [add_assoc]
  · rfl

theorem particleShift_particleFrame (ω : Config) (e : Dart) :
    particleShift (particleFrame ω e) = particleFrame ω (successor ω e) := by
  have hhead : (⟨0, e.direction⟩ : Dart).head + e.tail = e.head := by
    simp [Dart.head, add_comm]
  have hsucc := translate_successor e.tail ω (⟨0, e.direction⟩ : Dart)
  have hroot : (⟨0, e.direction⟩ : Dart).translate e.tail = e := by
    apply Dart.ext
    · simp [Dart.translate]
    · rfl
  rw [hroot] at hsucc
  apply Prod.ext
  · funext x
    change ω (x + (⟨0, e.direction⟩ : Dart).head + e.tail) = ω (x + e.head)
    rw [add_assoc, hhead]
  · have hd := congrArg Dart.direction hsucc
    exact hd

theorem particleShift_iterate_particleFrame (ω : Config) (e : Dart) (n : ℕ) :
    particleShift^[n] (particleFrame ω e) = particleFrame ω ((successor ω)^[n] e) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      particleShift_particleFrame]

end Lorentz.UniqueRay

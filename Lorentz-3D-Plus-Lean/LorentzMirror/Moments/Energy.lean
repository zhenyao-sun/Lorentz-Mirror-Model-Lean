import LorentzMirror.Moments.CutGraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LorentzMirror.Moments

/-- A labelled finite directed multigraph with distinct interior and terminal
vertex types. Labels distinguish parallel edges, loops and direct terminal edges. -/
structure DirectedNetwork (I T E : Type*) where
  tail : E → I ⊕ T
  head : E → I ⊕ T

namespace DirectedNetwork

variable {I T E : Type*} (G : DirectedNetwork I T E)

def zeroExtend (u : I → ℝ) : I ⊕ T → ℝ
  | .inl x => u x
  | .inr _ => 0

@[simp] theorem zeroExtend_inl (u : I → ℝ) (x : I) : zeroExtend u (.inl (β := T) x) = u x :=
  rfl

@[simp] theorem zeroExtend_inr (u : I → ℝ) (t : T) : zeroExtend u (.inr t) = 0 := rfl

def gradient (u : I ⊕ T → ℝ) (e : E) : ℝ := u (G.head e) - u (G.tail e)

noncomputable section

variable [Fintype E]

/-- Pair a test function against an edge field at the departing endpoint. -/
def outFlux (a : E → ℝ) (x : I) : ℝ := by
  classical
  exact ∑ e, if G.tail e = .inl x then a e else 0

/-- Pair a test function against an edge field at the arriving endpoint. -/
def inFlux (a : E → ℝ) (x : I) : ℝ := by
  classical
  exact ∑ e, if G.head e = .inl x then a e else 0

def outDegree (x : I) : ℝ := G.outFlux (fun _ => 1) x

def inDegree (x : I) : ℝ := G.inFlux (fun _ => 1) x

def Balanced : Prop := ∀ x, G.outDegree x = G.inDegree x

/-- Outgoing uniform average, evaluated on a potential with terminal data. -/
def outAverage (u : I ⊕ T → ℝ) (x : I) : ℝ :=
  G.outFlux (fun e => u (G.head e)) x / G.outDegree x

/-- Incoming uniform average, evaluated on a potential with terminal data. -/
def inAverage (u : I ⊕ T → ℝ) (x : I) : ℝ :=
  G.inFlux (fun e => u (G.tail e)) x / G.inDegree x

/-- Grounded outgoing Laplacian `diag(k) - A` on interior potentials. -/
def dirichlet (u : I → ℝ) (x : I) : ℝ := G.outFlux (fun e => -G.gradient (zeroExtend u) e) x

/-- Grounded incoming Laplacian, the transpose under balance. -/
def reverseDirichlet (u : I → ℝ) (x : I) : ℝ := G.inFlux (G.gradient (zeroExtend u)) x

/-- The symmetric grounded Laplacian `L + Lᵀ`. -/
def grounded (u : I → ℝ) (x : I) : ℝ := G.dirichlet u x + G.reverseDirichlet u x

/-- Unsigned incidence. Each loop occurs once for each of its two endpoints. -/
def incidence (a : E → ℝ) (x : I) : ℝ := G.outFlux a x + G.inFlux a x

/-- Bilinear energy counts every directed representative of an edge once. -/
def energyPair (u v : I → ℝ) : ℝ :=
  ∑ e, G.gradient (zeroExtend u) e * G.gradient (zeroExtend v) e

def energy (u : I → ℝ) : ℝ := G.energyPair u u

theorem energy_nonneg (u : I → ℝ) : 0 ≤ G.energy u := by
  apply Finset.sum_nonneg
  intro e _
  exact mul_self_nonneg _

variable [Fintype I]

open Classical in
private theorem sum_mul_endpoint (f : E → I ⊕ T) (u : I → ℝ) (a : E → ℝ) :
    (∑ x, u x * (∑ e, if f e = .inl x then a e else 0)) =
    ∑ e, zeroExtend u (f e) * a e := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  cases f e with
  | inl y => simp [mul_ite]
  | inr t => simp

theorem sum_mul_outFlux (u : I → ℝ) (a : E → ℝ) :
    (∑ x, u x * G.outFlux a x) = ∑ e, zeroExtend u (G.tail e) * a e :=
  sum_mul_endpoint G.tail u a

theorem sum_mul_inFlux (u : I → ℝ) (a : E → ℝ) :
    (∑ x, u x * G.inFlux a x) = ∑ e, zeroExtend u (G.head e) * a e :=
  sum_mul_endpoint G.head u a

theorem grounded_green (u v : I → ℝ) :
    (∑ x, u x * G.grounded v x) = G.energyPair u v := by
  simp only [grounded, mul_add, Finset.sum_add_distrib, dirichlet, reverseDirichlet,
    G.sum_mul_outFlux, G.sum_mul_inFlux, energyPair]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold gradient
  ring

theorem energy_eq_two_dirichlet (h : G.Balanced) (u : I → ℝ) :
    G.energy u = 2 * ∑ x, u x * G.dirichlet u x := by
  have hsq :
      (∑ e, zeroExtend u (G.tail e) * zeroExtend u (G.tail e)) =
        ∑ e, zeroExtend u (G.head e) * zeroExtend u (G.head e) := by
    let u₂ : I → ℝ := fun x => u x * u x
    have hs : ∀ x : I ⊕ T, zeroExtend u₂ x = zeroExtend u x * zeroExtend u x := by
      intro x
      cases x <;> simp [u₂]
    calc
      _ = ∑ x, u₂ x * G.outDegree x := by
        simp only [outDegree, G.sum_mul_outFlux]
        simp [hs]
      _ = ∑ x, u₂ x * G.inDegree x := by
        exact Finset.sum_congr rfl (fun x _ => by rw [h x])
      _ = _ := by
        simp only [inDegree, G.sum_mul_inFlux]
        simp [hs]
  unfold energy energyPair dirichlet
  rw [G.sum_mul_outFlux]
  calc
    _ = (∑ e, zeroExtend u (G.head e) * zeroExtend u (G.head e)) -
        (∑ e, zeroExtend u (G.tail e) * zeroExtend u (G.tail e)) +
        2 * ∑ e, zeroExtend u (G.tail e) * -G.gradient (zeroExtend u) e := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      unfold gradient
      ring
    _ = _ := by rw [hsq, sub_self, zero_add]

/-- Grounded adjacency, with the edge direction forgotten. -/
def Adj (x y : I ⊕ T) : Prop :=
  ∃ e, (G.tail e = x ∧ G.head e = y) ∨ (G.head e = x ∧ G.tail e = y)

def ReachesGround : Prop :=
  ∀ x : I, ∃ t : T, Relation.ReflTransGen G.Adj (.inl x) (.inr t)

omit [Fintype I] in
theorem eq_zero_of_energy_eq_zero (hG : G.ReachesGround) {u : I → ℝ}
    (hu : G.energy u = 0) : u = 0 := by
  have he (e : E) : G.gradient (zeroExtend u) e = 0 := by
    have hn (a : E) (_ : a ∈ Finset.univ) :
        0 ≤ G.gradient (zeroExtend u) a * G.gradient (zeroExtend u) a := mul_self_nonneg _
    have hle := Finset.single_le_sum hn (Finset.mem_univ e)
    change _ ≤ G.energy u at hle
    rw [hu] at hle
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
  have hadj {x y : I ⊕ T} (h : G.Adj x y) : zeroExtend u x = zeroExtend u y := by
    obtain ⟨e, h | h⟩ := h
    · rw [← h.1, ← h.2]
      exact (sub_eq_zero.mp (he e)).symm
    · rw [← h.1, ← h.2]
      exact sub_eq_zero.mp (he e)
  ext x
  obtain ⟨t, ht⟩ := hG x
  have hp : ∀ {v : I ⊕ T}, Relation.ReflTransGen G.Adj (.inl x) v → u x = zeroExtend u v := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ step ih => exact ih.trans (hadj step)
  exact hp ht

omit [Fintype I] in
theorem energy_pos (hG : G.ReachesGround) {u : I → ℝ} (hu : u ≠ 0) :
    0 < G.energy u :=
  lt_of_le_of_ne (G.energy_nonneg u) (fun he => hu (G.eq_zero_of_energy_eq_zero hG he.symm))

end

end DirectedNetwork

end LorentzMirror.Moments

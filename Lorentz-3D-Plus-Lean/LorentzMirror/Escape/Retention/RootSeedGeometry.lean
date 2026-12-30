import LorentzMirror.Escape.Retention.ProbeMass
import LorentzMirror.Escape.Retention.Trail

namespace LorentzMirror.Retention

open scoped Classical BigOperators

variable {d : ℕ}

/-- A seed visits the coordinate axes in the order specified by `order`.
This is its physical point at distance `t` along the current leg. -/
def seedPoint (start : Site d) (order : Fin d ≃ Fin d) (positive : Fin d → Bool)
    (length : Fin d → ℕ) (leg : Fin d) (t : ℕ) : Site d :=
  fun axis =>
    let k := order.symm axis
    start axis + (if positive k then 1 else -1) *
      (if k < leg then (length k : ℤ) else if k = leg then t else 0)

def seedEndpoint (start : Site d) (order : Fin d ≃ Fin d) (positive : Fin d → Bool)
    (length : Fin d → ℕ) : Site d :=
  fun axis =>
    let k := order.symm axis
    start axis + (if positive k then 1 else -1) * (length k : ℤ)

/-- The endpoint after the first prescribed continuation step still
determines every selected length. -/
theorem seedEndpoint_injective (start : Site d) (order : Fin d ≃ Fin d)
    (positive : Fin d → Bool) (shift : Site d) :
    Function.Injective (fun length => seedEndpoint start order positive length + shift) := by
  intro a b h
  funext k
  have hk := congrFun h (order k)
  change seedEndpoint start order positive a (order k) + shift (order k) =
    seedEndpoint start order positive b (order k) + shift (order k) at hk
  unfold seedEndpoint at hk
  rw [Equiv.symm_apply_apply] at hk
  cases ht : positive k <;> simp [ht] at hk <;> omega

/-- Distinct legs have no common positive-offset point. The new
coordinate on the later leg is still untouched by every earlier leg. -/
theorem seedPoint_ne_of_leg_lt (start : Site d) (order : Fin d ≃ Fin d)
    (positive : Fin d → Bool) (length : Fin d → ℕ) {i j : Fin d} {s t : ℕ}
    (hij : i < j) (ht : 0 < t) :
    seedPoint start order positive length i s ≠ seedPoint start order positive length j t := by
  intro h
  have hp := congrFun h (order j)
  unfold seedPoint at hp
  have hji : ¬ j < i := not_lt_of_ge hij.le
  have hne : j ≠ i := hij.ne'
  rw [Equiv.symm_apply_apply] at hp
  cases hb : positive j <;> simp [hji,hne,hb] at hp <;> omega

/-- The steps along each individual leg are injective as physical
points. -/
theorem seedPoint_injective (start : Site d) (order : Fin d ≃ Fin d)
    (positive : Fin d → Bool) (length : Fin d → ℕ) (i : Fin d) :
    Function.Injective (seedPoint start order positive length i) := by
  intro a b he
  have h := congrFun he (order i)
  unfold seedPoint at h
  rw [Equiv.symm_apply_apply] at h
  cases hb : positive i <;> simp [hb] at h <;> omega

/-- If each allowed length set is large, the seed has the product number
of possible length vectors. -/
theorem seedLength_card_ge (allowed : Fin d → Finset ℕ) (L : ℕ)
    (hL : ∀ i, L ≤ (allowed i).card) :
    L^d ≤ Fintype.card (∀ i, ↥(allowed i)) := by
  rw [Fintype.card_pi]
  calc
    L^d = ∏ _ : Fin d, L := by simp
    _ ≤ ∏ i : Fin d, Fintype.card ↥(allowed i) :=
      Finset.prod_le_prod' fun i _ => by simpa using hL i

/-- An unrestricted successful seed cannot concentrate its endpoint:
the vector probabilities are first averaged over the disjoint lengths,
and only then normalized by total success. -/
theorem seed_endpoint_atom_le (start : Site d) (order : Fin d ≃ Fin d)
    (positive : Fin d → Bool) (shift : Site d) (allowed : Fin d → Finset ℕ)
    (L : ℕ) (hL : ∀ i, L ≤ (allowed i).card)
    (w : (∀ i, ↥(allowed i)) → ℝ) (lo hi : ℝ) (hlo : 0 < lo)
    (hw : ∀ v, lo ≤ w v ∧ w v ≤ hi) (hcount : 0 < L^d) (y : Site d) :
    (∑ v, if seedEndpoint start order positive (fun i => (v i).val) + shift = y then w v else 0) /
      (∑ v, w v) ≤ hi / ((L^d : ℕ) * lo) := by
  let A := ∀ i, ↥(allowed i)
  have hA : 0 < Fintype.card A := hcount.trans_le (seedLength_card_ge allowed L hL)
  let endpoint (v : A) := seedEndpoint start order positive (fun i => (v i).val) + shift
  have hinj : Function.Injective endpoint := fun a b h => funext fun i =>
    Subtype.ext (congrFun (seedEndpoint_injective start order positive shift h) i)
  have hc : 0 < ((L^d : ℕ) : ℝ) * lo := mul_pos (by exact_mod_cast hcount) hlo
  have hh : 0 ≤ hi := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hA
    exact hlo.le.trans ((hw a).1.trans (hw a).2)
  have hs : ((L^d : ℕ) : ℝ) * lo ≤ ∑ l, w l := by
    calc
        _ ≤ (Fintype.card A : ℝ) * lo := mul_le_mul_of_nonneg_right
          (by exact_mod_cast seedLength_card_ge allowed L hL) hlo.le
        _ = ∑ _ : A, lo := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => (hw a).1

  have hb := successful_endpoint_atom_le endpoint hinj w hi _ hc hh
    (fun a => ⟨hlo.le.trans (hw a).1,(hw a).2⟩) hs y
  convert hb using 3 <;> split <;> simp_all [endpoint]

end LorentzMirror.Retention

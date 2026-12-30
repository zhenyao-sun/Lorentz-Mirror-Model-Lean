import LorentzMirror.Affine.RawErasedEdges

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

theorem raySite_zero (a : Site d) (v : Port d) : raySite a v 0 = a := by
  ext i
  simp [raySite]

/-- The next marked site on a coordinate ray. This relation is entirely
determined by the flags, before erasure, cuts, or any selected face roots. -/
def MarkGap (field : Site d → Bool) (x y : Site d) (v : Port d) : Prop :=
  field x = true ∧ field y = true ∧
    ∃ n, 0 < n ∧ raySite x v n = y ∧
      ∀ i, 0 < i → i < n → field (raySite x v i) = false

theorem raySite_reverse_at (x : Site d) (v : Port d) (n i : ℕ) (hi : i ≤ n) :
    raySite (raySite x v n) v.opposite i = raySite x v (n - i) := by
  ext j
  have hv : v.opposite.1 = v.1 := rfl
  by_cases hj : j = v.1
  · have hj' : j = v.opposite.1 := hj
    rcases v with ⟨v, b⟩
    cases b <;> simp [raySite, Port.opposite, hj, Nat.cast_sub hi] <;> omega
  · simp [raySite, hv, hj]

theorem MarkGap.reverse {field : Site d → Bool} {x y : Site d} {v : Port d}
    (h : MarkGap field x y v) : MarkGap field y x v.opposite := by
  obtain ⟨hx, hy, n, hn, he, hb⟩ := h
  refine ⟨hy, hx, n, hn, ?_, fun i hi hj => ?_⟩
  · rw [← he, raySite_reverse_at _ _ _ _ le_rfl, Nat.sub_self, raySite_zero]
  · rw [← he, raySite_reverse_at _ _ _ _ hj.le]
    exact hb _ (by omega) (by omega)

theorem MarkGap.endpoint_unique {field : Site d → Bool} {x y z : Site d} {v : Port d}
    (h : MarkGap field x y v) (h' : MarkGap field x z v) : y = z := by
  obtain ⟨_, hy, n, hn, he, hb⟩ := h
  obtain ⟨_, hz, m, hm, hf, hc⟩ := h'
  rcases lt_trichotomy n m with hnm | heq | hmn
  · exact False.elim (Bool.noConfusion (hy.symm.trans ((congrArg field he).symm.trans (hc n hn hnm))))
  · exact he.symm.trans (heq ▸ hf)
  · exact False.elim (Bool.noConfusion (hz.symm.trans ((congrArg field hf).symm.trans (hb m hm hmn))))

theorem MarkGap.ne {field : Site d → Bool} {x y : Site d} {v : Port d}
    (h : MarkGap field x y v) : x ≠ y := by
  rintro rfl
  obtain ⟨_, _, n, hn, he, _⟩ := h
  exact hn.ne' (raySite_injective x v (he.trans (raySite_zero x v).symm))

end LorentzMirror.Affine.Raw

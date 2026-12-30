import LorentzMirror.Moments.ActualJumpMoments

namespace LorentzMirror.Moments.CutVolume

open scoped Classical BigOperators
variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))

private theorem coordinate_activeTail (e : V.Jump ω core) (i : Fin d) :
    V.coordinate ω core i (V.activeTail ω core e) = (V.endpointTwice e.val.val i : ℝ) / 2 := by
  unfold activeTail
  split <;> rename_i x hx
  · cases h : e.val.val with
    | inl port =>
      have he : port.1 = x := Sum.inl.inj (by simpa only [tail, endpoint,h] using hx)
      subst x
      norm_num [coordinate, endpointTwice]
    | inr t => simp [tail, endpoint,h] at hx
  · cases h : e.val.val with
    | inl port => simp [tail,endpoint,h] at hx
    | inr t =>
      have he : t = x := Sum.inr.inj (by simpa only [tail, endpoint,h] using hx)
      subst x
      rfl

private theorem endpointTwice_dartSite (a : V.Dart) (i : Fin d) :
    |(V.endpointTwice a i : ℝ) / 2 - (V.dartSite a i : ℝ)| ≤ 1 / 2 := by
  cases a with
  | inl x => simp [endpointTwice,dartSite]
  | inr t =>
    rcases he : t.val.2 with ⟨j,b⟩
    simp only [endpointTwice, dartSite, Pi.add_apply, Int.cast_add, he]
    by_cases h : i = j <;> cases b <;>
      simp [Port.displacement,h,abs_le] <;> constructor <;> linarith

/-- The site diameter controls the true displacement, including
half-bond midpoints and the final crossing of the compressed route. -/
theorem abs_displacement_le_jumpSiteDiameter (O : V.Orientation ω core) (i : Fin d)
    (e : V.Arrow ω core O) :
    |V.displacement ω core O i e| ≤ (V.jumpSiteDiameter ω core e.val : ℝ) + 2 := by
  let A := V.alternating ω core
  let j : Fin (A.length e.val) := ⟨A.length e.val - 1, by have := A.length_pos e.val; omega⟩
  let k : Fin (A.length e.val) := ⟨0,A.length_pos e.val⟩
  let start := V.dartSite (V.route ω core e.val k) i
  let last := V.dartSite (V.route ω core e.val j) i
  let finish := V.dartSite (V.reverseJump ω core e.val).val.val i
  let D := V.jumpSiteDiameter ω core e.val
  have hforward : (last - start).toNat ≤ D :=
    Finset.le_sup (f := fun t : Fin (A.length e.val) × Fin (A.length e.val) × Fin d =>
      (V.dartSite (V.route ω core e.val t.2.1) t.2.2 -
        V.dartSite (V.route ω core e.val t.1) t.2.2).toNat)
        (Finset.mem_univ (k,j,i))
  have hback : (start - last).toNat ≤ D :=
    Finset.le_sup (f := fun t : Fin (A.length e.val) × Fin (A.length e.val) × Fin d =>
      (V.dartSite (V.route ω core e.val t.2.1) t.2.2 -
        V.dartSite (V.route ω core e.val t.1) t.2.2).toNat)
        (Finset.mem_univ (j,k,i))
  have hbound : |(last : ℝ) - (start : ℝ)| ≤ D := by
    rw [abs_le]
    exact ⟨by exact_mod_cast (show -(D : ℤ) ≤ last - start by omega),
      by exact_mod_cast (show last - start ≤ (D : ℤ) by omega)⟩
  have hfinal : |(finish : ℝ) - (last : ℝ)| ≤ 1 := by
    have he := V.jumpSite_step_bounds ω core e.val i j
    change last - 1 ≤ V.dartSite (A.step^[j.val+1] e.val.val).val i ∧ _ at he
    have hj : j.val + 1 = A.length e.val := by
      dsimp [j]
      have := A.length_pos e.val
      omega
    rw [hj] at he
    change last - 1 ≤ finish ∧ finish ≤ last + 1 at he
    rw [abs_le]
    exact ⟨by exact_mod_cast (show -1 ≤ finish - last by omega),
      by exact_mod_cast (show finish - last ≤ 1 by omega)⟩
  let tailCoord := V.coordinate ω core i (V.activeTail ω core e.val)
  let headCoord := V.coordinate ω core i (V.activeTail ω core (V.reverseJump ω core e.val))
  have ha : |tailCoord - start| ≤ 1/2 := by
    simpa only [tailCoord, coordinate_activeTail, start, route, k, Function.iterate_zero, id_eq] using
      V.endpointTwice_dartSite e.val.val.val i
  have hb : |headCoord - finish| ≤ 1/2 := by
    simpa only [headCoord, coordinate_activeTail, finish] using
      V.endpointTwice_dartSite (V.reverseJump ω core e.val).val.val i
  change |headCoord - tailCoord| ≤ (D : ℝ) + 2
  rw [show headCoord - tailCoord =
      (((headCoord - finish) + ((finish : ℝ) - last)) + ((last : ℝ) - start)) +
        ((start : ℝ) - tailCoord) by ring]
  have h₁ := abs_add_le (headCoord - finish) ((finish : ℝ) - last)
  have h₂ := abs_add_le ((headCoord - finish) + ((finish : ℝ) - last)) ((last : ℝ) - start)
  have h₃ := abs_add_le (((headCoord - finish) + ((finish : ℝ) - last)) + ((last : ℝ) - start))
    ((start : ℝ) - tailCoord)
  rw [abs_sub_comm (start : ℝ) tailCoord] at h₃
  linarith

theorem sum_displacement_pow_le_jumpMoment (O : V.Orientation ω core) (i : Fin d) (r : ℕ) :
    (∑ e : V.Arrow ω core O, |V.displacement ω core O i e|^r) ≤
      2^r * (∑ e : V.Arrow ω core O, (((V.jumpSiteDiameter ω core e.val + 1 : ℕ) : ℝ)^r)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have he := V.abs_displacement_le_jumpSiteDiameter ω core O i e
  push_cast
  exact he.trans (by linarith [Nat.cast_nonneg (α := ℝ) (V.jumpSiteDiameter ω core e.val)])

end LorentzMirror.Moments.CutVolume

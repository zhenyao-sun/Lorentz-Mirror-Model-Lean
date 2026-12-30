import LorentzMirror.Escape.Retention.SharedFace

namespace LorentzMirror.Retention

open scoped Classical BigOperators

/-- Telescoping on an interval of consecutive line-energy edges. -/
private theorem sum_line_differences (f : ℕ → ℝ) (i n : ℕ) :
    (∑ k ∈ Finset.range n, (f (i+k+1)-f (i+k))) = f (i+n)-f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    change f (i+n)-f i + (f (i+n+1)-f (i+n)) = f (i+n+1)-f i
    ring

/-- On any chain of `N` edges, the squared difference between any
two values is at most `N` times the chain energy. The indices count
the graph edges between consecutive marks and face midpoints. -/
theorem line_difference_sq_le (f : ℕ → ℝ) {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (f i-f j)^2 ≤ (N : ℝ) * (∑ k ∈ Finset.range N, (f (k+1)-f k)^2) := by
  have forward (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
      (f b-f a)^2 ≤ (N : ℝ) * (∑ k ∈ Finset.range N, (f (k+1)-f k)^2) := by
    let n := b-a
    have hn : a+n=b := Nat.add_sub_of_le hab
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun _ => (1 : ℝ)) (fun k => f (a+k+1)-f (a+k))
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_range,
      sum_line_differences,hn] at hcs
    let t : ℕ ↪ ℕ := ⟨fun k => a+k, fun _ _ h => Nat.add_left_cancel h⟩
    have hsub : (Finset.range n).map t ⊆ Finset.range N := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
      have hzn := Finset.mem_range.mp hz
      exact Finset.mem_range.mpr (show a+z < N by omega)
    have henergy : (∑ k ∈ Finset.range n, (f (a+k+1)-f (a+k))^2) ≤
        ∑ k ∈ Finset.range N, (f (k+1)-f k)^2 := by
      exact (Finset.sum_map (Finset.range n) t (fun k => (f (k+1)-f k)^2)).ge.trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    refine hcs.trans (mul_le_mul ?_ henergy
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
    exact_mod_cast (show n ≤ N by omega)
  rcases le_total j i with h | h
  · exact forward j i h hi
  · convert forward i j h hj using 1
    ring

/-- Averaging over a nonempty set of marks on the chain gives the
same deviation estimate at every point, including the face endpoints. -/
theorem line_mark_average_sq_le (f : ℕ → ℝ) (N : ℕ) (marks : Finset (Fin (N+1)))
    (hmarks : marks.Nonempty) (i : Fin (N+1)) :
    let m := (∑ j ∈ marks, f j.val)/(marks.card : ℝ)
    (m-f i.val)^2 ≤ (N : ℝ) * (∑ k ∈ Finset.range N, (f (k+1)-f k)^2) := by
  intro m
  let C := (N : ℝ) * (∑ k ∈ Finset.range N, (f (k+1)-f k)^2)
  have hcard : (0 : ℝ) < marks.card := by exact_mod_cast hmarks.card_pos
  have h := faceAverage_sub_sq_le marks hmarks (fun j => f j.val) (f i.val) (fun _ => C)
    (fun j _ => line_difference_sq_le f (by have := j.isLt; omega) (by have := i.isLt; omega))
  change (m-f i.val)^2 ≤ C
  refine h.trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ C hcard.ne'

/-- A row with a zero boundary value absorbs the squared mass on
its interior. The row length is counted in lattice steps, with the
killing edge included in the energy. -/
theorem line_absorbing_sq_le (f : ℕ → ℝ) (N : ℕ) (hkill : f N = 0) :
    (∑ i ∈ Finset.range N, (f i)^2) ≤
      (N : ℝ)^2 * (∑ k ∈ Finset.range N, (f (k+1)-f k)^2) := by
  let E := ∑ k ∈ Finset.range N, (f (k+1)-f k)^2
  have h (i : ℕ) (hi : i ∈ Finset.range N) : (f i)^2 ≤ (N : ℝ)*E := by
    have hc := line_difference_sq_le f (Finset.mem_range.mp hi).le (le_refl N)
    simpa only [hkill,sub_zero] using hc
  calc
    _ ≤ ∑ i ∈ Finset.range N, (N : ℝ)*E := Finset.sum_le_sum h
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

/-- The same telescoping comparison controls row variation around the
counting mean on any nonempty row, with no boundary condition. -/
theorem line_average_variance_le (f : ℕ → ℝ) (N : ℕ) :
    let avg := (∑ j : Fin (N+1), f j.val)/(N+1 : ℕ)
    (∑ i : Fin (N+1), (f i.val-avg)^2) ≤
      ((N+1 : ℕ) : ℝ)*(N : ℝ)*(∑ k ∈ Finset.range N, (f (k+1)-f k)^2) := by
  intro avg
  let E := ∑ k ∈ Finset.range N, (f (k+1)-f k)^2
  have h (i : Fin (N+1)) : (f i.val-avg)^2 ≤ (N : ℝ)*E := by
    have hmarks : (Finset.univ : Finset (Fin (N+1))).Nonempty := ⟨0,Finset.mem_univ _⟩
    have hp := line_mark_average_sq_le f N Finset.univ hmarks i
    have hs : (avg-f i.val)^2 ≤ (N : ℝ)*E := by
      simpa only [avg,Finset.card_univ,Fintype.card_fin] using hp
    convert hs using 1
    ring
  calc
    _ ≤ ∑ _ : Fin (N+1), (N : ℝ)*E := Finset.sum_le_sum fun i _ => h i
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end LorentzMirror.Retention

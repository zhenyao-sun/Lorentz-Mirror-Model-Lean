import LorentzMirror.Homogenization.SpatialUncappedZeroSlope
import LorentzMirror.Homogenization.AncestorRouteExpense

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology unitInterval BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

/-- Both ends of each selected comparison interval are covered by
the same physical window. The length bound comes from its simple
word, so two test coefficients cost at most twice the window sum. -/
theorem norm_cappedZeroAnchorIntegral_le_window
    (L M K h : ℝ) (i : Fin d) (J : ℕ) (w : State d → ℂ)
    (z : RootedZeroSignedSample b d) :
    let S := anchorWindowSites B (0 : Site d) (2*b^J)
    ‖cappedZeroAnchorIntegral (B := B) L M K h i J w z‖ ≤
      2 * (S.card : ℝ) * ∑ x ∈ S, ∑ a : Port d, ‖w (x,a)‖ := by
  intro S
  let C := ∑ x ∈ S, ∑ a : Port d, ‖w (x,a)‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  change _ ≤ 2 * (S.card : ℝ) * C
  cases hh : cappedOriginalAnchorWord (B := B) L M K h 0 i J z.1 with
  | none => simp [cappedZeroAnchorIntegral,hh,show 0 ≤ 2 * (S.card : ℝ) * C by positivity]
  | some word =>
    obtain ⟨x,y,_,_,he⟩ := cappedOriginalAnchorWord_some_eligible L M K h 0 i J z.1 word hh
    have hcard := originalRouteEligible_length_le_window L M K h z.1 0 x y (2*b^J) word he
    let home := gridCellCorner B (0 : Site d)
    let H (a : OriginalRouteLetter d) :=
      let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z
      cappedAnchorFirstCoefficient a c * w (a.firstPort home) + cappedAnchorLastCoefficient a c * w (a.lastPort home)
    have hH (a : OriginalRouteLetter d) (ha : a ∈ word) : ‖H a‖ ≤ 2*C := by
      have hsite (j : ℕ) (hj : j ≤ a.2.2.1) : a.site home j ∈ S :=
        mem_anchorWindowSites_of_within 0 _ (2*b^J) ((he.2.2 _ ha).2.2.2.1 j hj)
      have hval (s : State d) (hs : s.1 ∈ S) : ‖w s‖ ≤ C :=
        (Finset.single_le_sum (f := fun a : Port d => ‖w (s.1,a)‖)
          (fun p _ => norm_nonneg _) (Finset.mem_univ s.2)).trans
          (Finset.single_le_sum (f := fun t : Site d => ∑ p : Port d, ‖w (t,p)‖)
            (fun _ _ => Finset.sum_nonneg fun p _ => norm_nonneg _) hs)
      let c := (cappedAnchorLetterPartition (B := B) L M K h 0 i J word a).zero (B := B) L M K h z
      have hh₁ := norm_cappedLetterCoefficient_le a true c
      have hh₂ := norm_cappedLetterCoefficient_le a false c
      change ‖cappedAnchorFirstCoefficient a c‖ ≤ 1 at hh₁
      change ‖cappedAnchorLastCoefficient a c‖ ≤ 1 at hh₂
      change ‖cappedAnchorFirstCoefficient a c * w (a.firstPort home) +
        cappedAnchorLastCoefficient a c * w (a.lastPort home)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have h₁ := (mul_le_of_le_one_left (norm_nonneg (w (a.firstPort home))) hh₁).trans
        (hval (a.firstPort home) (hsite 0 (Nat.zero_le _)))
      have h₂ := (mul_le_of_le_one_left (norm_nonneg (w (a.lastPort home))) hh₂).trans
        (hval (a.lastPort home) (hsite _ le_rfl))
      linarith
    have hsum (l : OriginalRouteWord d) (hl : ∀ a ∈ l, ‖H a‖ ≤ 2*C) :
        ‖(l.map H).sum‖ ≤ (l.length : ℝ) * (2*C) := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
        refine (norm_add_le _ _).trans ((add_le_add (hl a List.mem_cons_self)
          (ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)))).trans_eq ?_)
        ring
    simp only [cappedZeroAnchorIntegral,hh]
    change ‖(word.map H).sum‖ ≤ _
    have hle : (word.length : ℝ) ≤ S.card := by exact_mod_cast hcard
    exact (hsum word hH).trans ((mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring))

end LorentzMirror.Homogenization

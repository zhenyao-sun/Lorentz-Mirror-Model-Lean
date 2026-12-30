module

public import Lorentz.ExposureEntrance

@[expose] public section

namespace Lorentz.Exposure

/-- The nine normalized top gaps, from `-0.4` to `0.4`. -/
noncomputable def entranceGapCoordinate (g : Fin 9) : ℝ :=
  (g.val : ℝ) / 10 - 2 / 5

private theorem entranceGap_forbidden_card (x : ℝ) :
    (Finset.univ.filter (fun g : Fin 9 ↦ |x - entranceGapCoordinate g| < 1 / 25)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := abs_lt.mp (Finset.mem_filter.mp ha).2
  have hb' := abs_lt.mp (Finset.mem_filter.mp hb).2
  simp only [entranceGapCoordinate] at ha' hb'
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
    linarith [ha'.2, hb'.1]
  · have h : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    linarith [hb'.2, ha'.1]

/-- The four endpoints and two interior reference points forbid at most
six gaps. A deterministic forward assignment can therefore select the
first admissible gap. -/
theorem exists_entranceGap {n : ℕ} (hn : n ≤ 6) (avoid : Fin n → ℝ) :
    ∃ g : Fin 9, ∀ i, (1 : ℝ) / 25 ≤ |avoid i - entranceGapCoordinate g| := by
  classical
  let forbidden := Finset.univ.biUnion fun i : Fin n ↦
    Finset.univ.filter (fun g : Fin 9 ↦ |avoid i - entranceGapCoordinate g| < 1 / 25)
  have hcard : forbidden.card ≤ n := by
    calc
      _ ≤ ∑ i : Fin n, (Finset.univ.filter
        (fun g : Fin 9 ↦ |avoid i - entranceGapCoordinate g| < 1 / 25)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ entranceGap_forbidden_card (avoid i)
      _ = _ := by simp
  by_contra! h
  have hu : forbidden = Finset.univ := by
    refine Finset.eq_univ_of_forall fun g ↦ ?_
    obtain ⟨i, hi⟩ := h g
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ g, hi⟩⟩
  rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- The margin to a designated endpoint makes a switched leftover long.
The window endpoint may incur the stated error in its horizontal coordinate
when a continuous template is captured on the lattice. -/
theorem entrance_leftover_horizontal_span (g : Fin 9) (far near rounding : ℝ)
    (hfar : 1 / 25 ≤ |far - entranceGapCoordinate g|)
    (hnear : |near - entranceGapCoordinate g| ≤ 101 / 5000 + rounding)
    (hr : rounding ≤ 49 / 5000) :
    1 / 100 ≤ |far - near| := by
  have htriangle := abs_sub_le far near (entranceGapCoordinate g)
  linarith

end Lorentz.Exposure

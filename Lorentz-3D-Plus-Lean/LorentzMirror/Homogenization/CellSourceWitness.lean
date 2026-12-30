import LorentzMirror.Homogenization.CellRootNormalization
import LorentzMirror.Homogenization.PhysicalWalkChart

open scoped BigOperators Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments
open LorentzMirror.Retention

variable {d B n : ℕ} (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (sign : V.PathSigns ω) (offset : Site d) (p : Port d)


/-- Ambient roots at which the fixed physical half-bond is an actual
source, with the chosen orientation. The root set is filtered before
summing, while the denominator is the entire ambient root set. -/
noncomputable def witnessedCellSources : Finset (AmbientCell d n) :=
  Finset.univ.filter fun c =>
    ∃ e : V.Arrow ω core (V.orientationFromSigns ω core sign), physicalArrowName V ω core (V.orientationFromSigns ω core sign) e =
      .inr (ambientCellCorner B c + offset,p)

noncomputable def witnessedCellSourceArrow (c : witnessedCellSources (B := B) (n := n)
    V ω core sign offset p) : V.Arrow ω core (V.orientationFromSigns ω core sign) :=
  Classical.choose ((Finset.mem_filter.mp c.property).2)

theorem witnessedCellSourceArrow_name (c : witnessedCellSources (B := B) (n := n)
    V ω core sign offset p) :
    physicalArrowName V ω core (V.orientationFromSigns ω core sign) (witnessedCellSourceArrow V ω core sign offset p c) =
      .inr (ambientCellCorner B c.val + offset,p) :=
  Classical.choose_spec ((Finset.mem_filter.mp c.property).2)

theorem witnessedCellSourceArrow_injective (hB : 0 < B) :
    Function.Injective (witnessedCellSourceArrow (B := B) (n := n) V ω core sign offset p) := by
  intro a b h
  apply Subtype.ext
  apply ambientCellOffset_injective hB offset
  have he := (witnessedCellSourceArrow_name V ω core sign offset p a).symm.trans
    ((congrArg (physicalArrowName V ω core (V.orientationFromSigns ω core sign)) h).trans
      (witnessedCellSourceArrow_name V ω core sign offset p b))
  exact congrArg (Prod.fst : State d → Site d) (Sum.inr.inj he)

private theorem physicalArrowName_inr_source (e : V.Arrow ω core (V.orientationFromSigns ω core sign)) (a : State d)
    (h : physicalArrowName V ω core (V.orientationFromSigns ω core sign) e = .inr a) :
    e ∈ (V.directed ω core (V.orientationFromSigns ω core sign)).sourceArrows := by
  cases he : e.val.val.val with
  | inl x => simp [physicalArrowName, he, finiteDartName] at h
  | inr t =>
    have ht := V.terminalJump_unique ω core t e.val he
    unfold DirectedNetwork.sourceArrows
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨t,(V.tail_terminal_iff ω core (V.orientationFromSigns ω core sign) t e).mpr ht⟩

/-- The actual finite conditional prediction walk has the cell-uniform
jump-tail bound at any fixed physical candidate offset and direction. -/
theorem witnessedCell_walk_tail_le (hB : 0 < B) (hn : 0 < n)
    (hV : V.sites = cube d (B * n)) (M tape : ℕ) :
    (∑ c : witnessedCellSources (B := B) (n := n) V ω core sign offset p,
      sourceTail (V.directed ω core (V.orientationFromSigns ω core sign)) (witnessedCellSourceArrow V ω core sign offset p c)
        M tape) / Fintype.card (AmbientCell d n) ≤
      (4 * (d : ℝ) * (B : ℝ)^d) / (M+1) := by
  classical
  let f := witnessedCellSourceArrow (B := B) (n := n) V ω core sign offset p
  let S := Finset.univ.map ⟨f,witnessedCellSourceArrow_injective V ω core sign offset p hB⟩
  have hs : S ⊆ (V.directed ω core (V.orientationFromSigns ω core sign)).sourceArrows := by
    intro e he
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp he
    exact physicalArrowName_inr_source V ω core sign _
      ((ambientCellCorner B c.val + offset,p) : State d)
      (witnessedCellSourceArrow_name V ω core sign offset p c)
  have h := physical_sourceTail_sum_le V ω core sign M tape S hs
  have h' := div_le_div_of_nonneg_right h
    (Nat.cast_nonneg (Fintype.card (AmbientCell d n)) : 0 ≤ (Fintype.card (AmbientCell d n) : ℝ))
  change (∑ e ∈ S, _) / _ ≤ _ at h'
  rw [Finset.sum_map] at h'
  refine h'.trans_eq ?_
  rw [hV, div_right_comm, mul_div_assoc, ambientCell_volume_ratio B n hn]

end LorentzMirror.Homogenization

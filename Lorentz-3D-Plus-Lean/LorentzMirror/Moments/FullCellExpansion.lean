import LorentzMirror.Moments.GridCoordinateVariance
import LorentzMirror.Moments.CellExpansion

open scoped BigOperators

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} [NeZero B]

namespace CellLine

/-- The line through a cell offset in a specified axial direction. -/
def atOffset (i : Fin d) (x : Fin d → Fin B) : CellLine d B :=
  ⟨i, Function.update x i 0, by simp⟩

private theorem offset_update (i : Fin d) (x : Fin d → Fin B) (y : Fin B) :
    atOffset i (Function.update x i y) = atOffset i x := by
  simp [atOffset, Function.update_idem]

/-- Every line has exactly one incidence at each axial offset. -/
def offsetEquiv : (Fin d × (Fin d → Fin B)) ≃ (CellLine d B × Fin B) where
  toFun x := (atOffset x.1 x.2, x.2 x.1)
  invFun p := (p.1.axis, Function.update p.1.base p.1.axis p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · simp [atOffset, Function.update_idem]
  right_inv p := by
    obtain ⟨⟨a, x, h⟩, j⟩ := p
    have hx : x a = 0 := Fin.ext h
    simp [atOffset, Function.update_idem, ← hx]

noncomputable instance : Fintype (CellLine d B) := by
  classical
  exact Fintype.ofSurjective (fun p : Fin d × (Fin d → Fin B) => (offsetEquiv p).1)
    (fun L => ⟨offsetEquiv.symm (L, 0), by simp⟩)

/-- Label a full-cell contact by the common site and its two axes.
Equal axes are allowed and give loops with zero cut contribution. -/
abbrev FullContact (d B : ℕ) := (Fin d × Fin d) × (Fin d → Fin B)

def fullContactTail (e : FullContact d B) : CellLine d B := atOffset e.1.1 e.2
def fullContactHead (e : FullContact d B) : CellLine d B := atOffset e.1.2 e.2

/-- The unthinned coordinate-line contact network of a cell has
expansion linear in its side length. The constant is uniform in the
cell size and depends only on dimension. -/
theorem fullContact_expansion (hd : 0 < d) (S : Finset (CellLine d B))
    (hhalf : 2 * S.card ≤ Fintype.card (CellLine d B)) :
    (B : ℝ) * S.card ≤ (4 + 8 * (d : ℝ) ^ 2) *
      (contactBoundary fullContactTail fullContactHead S).card := by
  classical
  let z (L : CellLine d B) : ℝ := if L ∈ S then 1 else 0
  let X := Fin d → Fin B
  let Z (i : Fin d) (x : X) := z (atOffset i x)
  let g (x : X) := (∑ i, Z i x) / (d : ℝ)
  let c := (∑ x, g x) / Fintype.card X
  let errors := ∑ i, ∑ x, (g x - Z i x) ^ 2
  let edge := ∑ i : Fin d, ∑ j : Fin d, ∑ x : X, (Z i x - Z j x) ^ 2
  have hvar := grid_coordinate_variance g Z (by intro i x y; simp [Z, offset_update])
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdev (i : Fin d) (x : X) :
      (g x - Z i x) ^ 2 ≤ ∑ j, (Z i x - Z j x) ^ 2 := by
    have hj : (d : ℝ) * (g x - Z i x) = ∑ j, (Z j x - Z i x) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, g]
      field_simp
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun j => Z j x - Z i x)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    rw [← hj, mul_pow] at hcs
    have hx : (d : ℝ) * (g x - Z i x) ^ 2 ≤ ∑ j, (Z j x - Z i x) ^ 2 := by
      apply le_of_mul_le_mul_left _ hd₀
      convert hcs using 1 <;> ring
    have hge : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ ≤ (d : ℝ) * (g x - Z i x) ^ 2 := by nlinarith [sq_nonneg (g x - Z i x)]
      _ ≤ _ := hx.trans (le_of_eq (Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _))
  have herrors : errors ≤ edge := by
    unfold errors edge
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => hdev i x
  have hsum : (B : ℝ) * (∑ L, (z L - c) ^ 2) = ∑ i : Fin d, ∑ x : X, (Z i x - c) ^ 2 := by
    have he := Equiv.sum_comp (offsetEquiv (d := d) (B := B))
      (fun p : CellLine d B × Fin B => (z p.1 - c) ^ 2)
    symm
    simpa [Fintype.sum_prod_type, Z, offsetEquiv, Finset.mul_sum] using he
  have hupper : (B : ℝ) * (∑ L, (z L - c) ^ 2) ≤ (2 + 4 * (d : ℝ) ^ 2) * edge := by
    rw [hsum]
    calc
      _ ≤ ∑ i : Fin d, ∑ x : X, (2 * (g x - Z i x) ^ 2 + 2 * (g x - c) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => by
          nlinarith [sq_nonneg (Z i x + c - 2 * g x)]
      _ = 2 * errors + 2 * (d : ℝ) * ∑ x, (g x - c) ^ 2 := by
        simp [errors, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      _ ≤ _ := by
        change (∑ x : X, (g x - c) ^ 2) ≤ 2 * (d : ℝ) * errors at hvar
        have hmul := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 2 * (d : ℝ) by positivity)
        have hmul' := mul_le_mul_of_nonneg_left herrors (show 0 ≤ 2 + 4 * (d : ℝ) ^ 2 by positivity)
        linarith only [hmul, hmul']
  have hlower : (S.card : ℝ) ≤ 2 * ∑ L, (z L - c) ^ 2 := by
    have hsplit : (∑ L, (z L - c) ^ 2) =
        (S.card : ℝ) * (1 - c) ^ 2 +
          ((Fintype.card (CellLine d B) : ℝ) - S.card) * c ^ 2 := by
      let D := (Finset.univ : Finset (CellLine d B)).filter (fun L => L ∉ S)
      have hcard : D.card + S.card = Fintype.card (CellLine d B) := by
        simpa [D, add_comm] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (CellLine d B))) (· ∈ S)
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (CellLine d B))) (· ∈ S)]
      have h₁ : (∑ L ∈ S, (z L - c) ^ 2) = (S.card : ℝ) * (1 - c) ^ 2 := by
        calc
          _ = ∑ _ ∈ S, (1 - c) ^ 2 := Finset.sum_congr rfl fun _ h => by simp [z, h]
          _ = _ := by simp
      have h₂ : (∑ L ∈ D, (z L - c) ^ 2) = (D.card : ℝ) * c ^ 2 := by
        calc
          _ = ∑ _ ∈ D, c ^ 2 := Finset.sum_congr rfl fun L h => by
            simp [z, (Finset.mem_filter.mp h).2]
          _ = _ := by simp
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h₁, h₂]
      congr 2
      exact eq_sub_of_add_eq (by exact_mod_cast hcard)
    rw [hsplit]
    have hh : (S.card : ℝ) ≤ (Fintype.card (CellLine d B) : ℝ) - S.card := by
      have hh : (2 : ℝ) * S.card ≤ (Fintype.card (CellLine d B) : ℝ) := by exact_mod_cast hhalf
      linarith
    have hl := mul_le_mul_of_nonneg_right hh (sq_nonneg c)
    have hp := mul_nonneg (show 0 ≤ (S.card : ℝ) by positivity) (sq_nonneg (2 * c - 1))
    nlinarith only [hl, hp]
  have hcount : edge = (contactBoundary fullContactTail fullContactHead S).card := by
    unfold edge contactBoundary
    simp only [FullContact, fullContactTail, fullContactHead]
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∑ x : X, (Z i x - Z j x) ^ 2) =
      ∑ e : FullContact d B, (Z e.1.1 e.2 - Z e.1.2 e.2) ^ 2 by simp [Fintype.sum_prod_type, X]]
    calc
      _ = ∑ e : FullContact d B,
          if ¬ (atOffset e.1.1 e.2 ∈ S ↔ atOffset e.1.2 e.2 ∈ S) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun e _ => by
          by_cases ha : atOffset e.1.1 e.2 ∈ S <;> by_cases hb : atOffset e.1.2 e.2 ∈ S <;>
            simp [Z, z, ha, hb]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
  rw [← hcount]
  have h := (mul_le_mul_of_nonneg_left hlower (Nat.cast_nonneg B)).trans (by
    have hh := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (2 : ℝ) by norm_num)
    convert hh using 1 <;> ring)
  convert h using 1 <;> ring

open Classical in
/-- The contacts of the complete-line subgraph crossing (S).
The physical labels still carry the site and both axes. -/
noncomputable def completeContactBoundary (complete S : Finset (CellLine d B)) :
    Finset (FullContact d B) :=
  (contactBoundary fullContactTail fullContactHead S).filter
    (fun e => fullContactTail e ∈ complete ∧ fullContactHead e ∈ complete)

open Classical in
/-- Count the incidences from a line into the removed lines. Each
ordered contact is counted by the included endpoint. -/
noncomputable def missingContactIncidences (complete : Finset (CellLine d B))
    (L : CellLine d B) : Finset (FullContact d B) :=
  Finset.univ.filter fun e => (fullContactTail e = L ∧ fullContactHead e ∉ complete) ∨
    (fullContactHead e = L ∧ fullContactTail e ∉ complete)

/-- Losing at most (D) contact labels per surviving line removes at
most (D|S|) labels from the cut of (S). This is a deterministic
comparison of the full and complete-line networks in the same cell. -/
theorem completeContact_expansion (hd : 0 < d) (complete S : Finset (CellLine d B))
    (hS : S ⊆ complete) (hhalf : 2 * S.card ≤ complete.card) (D : ℕ)
    (hmiss : ∀ L ∈ S, (missingContactIncidences complete L).card ≤ D) :
    ((B : ℝ) - (4 + 8 * (d : ℝ) ^ 2) * D) * S.card ≤
      (4 + 8 * (d : ℝ) ^ 2) * (completeContactBoundary complete S).card := by
  classical
  let full := contactBoundary fullContactTail fullContactHead S
  let kept := completeContactBoundary complete S
  let lost := S.biUnion (missingContactIncidences complete)
  have hfull : full ⊆ kept ∪ lost := by
    intro e he
    have hcut := (Finset.mem_filter.mp he).2
    by_cases ht : fullContactTail e ∈ S
    · have htc := hS ht
      by_cases hh : fullContactHead e ∈ complete
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, htc, hh⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨fullContactTail e, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, hh⟩⟩⟩)
    · have hh : fullContactHead e ∈ S := by
        by_contra hn
        exact hcut ⟨fun h => False.elim (ht h), fun h => False.elim (hn h)⟩
      have hhc := hS hh
      by_cases htc : fullContactTail e ∈ complete
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, htc, hhc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨fullContactHead e, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, htc⟩⟩⟩)
  have hlost : lost.card ≤ S.card * D := by
    calc
      _ ≤ ∑ i ∈ S, (missingContactIncidences complete i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, D := Finset.sum_le_sum hmiss
      _ = _ := by simp
  have hcf : full.card ≤ kept.card + S.card * D :=
    (Finset.card_le_card hfull).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hlost _))
  have h := fullContact_expansion hd S (hhalf.trans (Finset.card_le_univ complete))
  have hr : (full.card : ℝ) ≤ (kept.card : ℝ) + (S.card : ℝ) * D := by exact_mod_cast hcf
  have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ 4 + 8 * (d : ℝ) ^ 2 by positivity)
  change (B : ℝ) * S.card ≤ (4 + 8 * (d : ℝ) ^ 2) * full.card at h
  change _ ≤ _ * (kept.card : ℝ)
  linarith only [h, hh]

/-- A boundary label of the complete-line network is determined by its
physical site and two axes. The boundary therefore supplies distinct
witness sites at density at least one per (d^2) labels. -/
theorem completeContact_card_le_sites (complete S : Finset (CellLine d B)) :
    let labels := completeContactBoundary complete S
    labels.card ≤ (labels.image Prod.snd).card * (d * d) := by
  classical
  intro labels
  let tag (e : labels) : (labels.image Prod.snd) × (Fin d × Fin d) :=
    (⟨e.val.2, Finset.mem_image_of_mem _ e.property⟩, e.val.1)
  have hi : Function.Injective tag := by
    intro e f h
    exact Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg (fun a => a.1.val) h))
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective tag hi

open Classical in
/-- The slice test controls the number of contact labels lost from any
complete line. In the plane spanned by its axis and a transverse axis,
the possible crossings are indexed exactly by its physical offsets.
Ordered contacts count each such eliminated incidence twice. -/
theorem missingContactIncidences_le_of_slices (complete : Finset (CellLine d B))
    (L : CellLine d B) (hL : L ∈ complete) (K : ℕ)
    (slice : ∀ j : Fin d, j ≠ L.axis →
      (Finset.univ.filter (fun k : Fin B =>
        atOffset j (Function.update L.base L.axis k) ∉ complete)).card ≤ K) :
    (missingContactIncidences complete L).card ≤ 2 * d * K := by
  classical
  let bad (j : Fin d) (k : Fin B) := atOffset j (Function.update L.base L.axis k) ∉ complete
  have hslice (j : Fin d) : (Finset.univ.filter (bad j)).card ≤ K := by
    by_cases h : j = L.axis
    · subst j
      have hx : L.base L.axis = 0 := Fin.ext L.axial_zero
      have hnone (k : Fin B) : ¬ bad L.axis k := by
        have he : atOffset L.axis (Function.update L.base L.axis k) = L := by
          simp [atOffset, Function.update_idem, ← hx]
        simpa only [bad, he, not_not] using hL
      simp [hnone]
    · exact slice j h
  let ports := (Finset.univ : Finset (Fin d × Fin B)).filter (fun p => bad p.1 p.2)
  have hp : ports.card ≤ d * K := by
    have he : ports.card = ∑ j : Fin d, (Finset.univ.filter (bad j)).card := by
      classical
      rw [show ports = (Finset.univ : Finset (Fin d × Fin B)).filter (fun p => bad p.1 p.2) from rfl]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Fintype.sum_prod_type (fun p : Fin d × Fin B => if bad p.1 p.2 then 1 else 0)
    rw [he]
    exact (Finset.sum_le_sum fun j _ => hslice j).trans_eq (by simp)
  let forward (p : Fin d × Fin B) : FullContact d B :=
    ((L.axis, p.1), Function.update L.base L.axis p.2)
  let backward (p : Fin d × Fin B) : FullContact d B :=
    ((p.1, L.axis), Function.update L.base L.axis p.2)
  have hline (i : Fin d) (x : Fin d → Fin B) (h : atOffset i x = L) :
      i = L.axis ∧ x = Function.update L.base L.axis (x i) := by
    have h' : offsetEquiv (i, x) = (L, x i) := Prod.ext h rfl
    have he := congrArg offsetEquiv.symm h'
    rw [Equiv.symm_apply_apply] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hi : missingContactIncidences complete L ⊆ ports.image forward ∪ ports.image backward := by
    intro e he
    obtain ⟨⟨i, j⟩, x⟩ := e
    rcases (Finset.mem_filter.mp he).2 with ⟨h, hn⟩ | ⟨h, hn⟩
    · obtain ⟨hi, hx⟩ := hline i x h
      have hp : (j, x i) ∈ ports := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by change atOffset j _ ∉ complete; rw [← hx]; exact hn⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hp, Prod.ext (Prod.ext hi.symm rfl) hx.symm⟩)
    · obtain ⟨hj, hx⟩ := hline j x h
      have hp : (i, x j) ∈ ports := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by change atOffset i _ ∉ complete; rw [← hx]; exact hn⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hp, Prod.ext (Prod.ext rfl hj.symm) hx.symm⟩)
  calc
    _ ≤ (ports.image forward ∪ ports.image backward).card := Finset.card_le_card hi
    _ ≤ (ports.image forward).card + (ports.image backward).card := Finset.card_union_le _ _
    _ ≤ d * K + d * K :=
      Nat.add_le_add (Finset.card_image_le.trans hp) (Finset.card_image_le.trans hp)
    _ = _ := by ring

end CellLine
end LorentzMirror.Moments.CutVolume

import LorentzMirror.Homogenization.RareRoot.LocalExclusionEnergy
import LorentzMirror.Homogenization.RareRoot.SelectedRouteGroundedComparison
import Mathlib.Tactic.Linarith

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {B b d : ℕ} [NeZero B]

private theorem cellSite_mem_of_bounds (c x : Site d) (W : ℕ)
    (h : ∀ i, c i ≤ x i ∧ x i < c i + W) : x ∈ cellSites c W := by
  apply Finset.mem_image.mpr
  let q (i : Fin d) : Fin W :=
    ⟨(x i - c i).toNat, by have := h i; omega⟩
  refine ⟨q, Finset.mem_univ _, ?_⟩
  funext i
  change c i + ((x i - c i).toNat : ℤ) = x i
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h i).1)]
  omega

/-- A window of coarse-cell radius `R` is a physical cube of width
`B (2R+1)`, including the full cells at both extremes. -/
theorem gridCellIndex_mem_physicalWindow (q x : Site d) (R : ℕ)
    (h : cellWithin R (gridCellIndex B x) q) :
    x ∈ cellSites (fun i => (B : ℤ) * (q i - R)) (B * (2*R+1)) := by
  apply cellSite_mem_of_bounds
  intro i
  have hb : (0 : ℤ) < B := by exact_mod_cast NeZero.pos B
  have hi := abs_le.mp (h i)
  change -(R:ℤ) ≤ x i / (B:ℤ) - q i ∧ x i / (B:ℤ) - q i ≤ R at hi
  have hlo : q i - R ≤ x i / (B:ℤ) := by omega
  have hhi : x i / (B:ℤ) ≤ q i + R := by omega
  have hd := Int.ediv_mul_le (x i) hb.ne'
  have hu := Int.emod_lt_of_pos (x i) hb
  have he := Int.emod_add_mul_ediv (x i) (B : ℤ)
  push_cast
  constructor
  · exact (mul_le_mul_of_nonneg_left hlo hb.le).trans (by simpa [mul_comm] using hd)
  · have hm := mul_le_mul_of_nonneg_left hhi hb.le
    nlinarith

/-- Actual simple selected axial words have at most one entry per site
in their physical window. This controls route length without using
the relative word codes as a size bound. -/
theorem originalRouteEligible_length_le
    (L M K h : ℝ) (z : AnchorGeometrySample b d) (q : Site d)
    (R : ℕ) (x y : Site d) (word : OriginalRouteWord d)
    (hw : originalRouteEligible (B := B) L M K h z q R x y word) :
    word.length ≤ (B * (2*R+1))^d := by
  let home := gridCellCorner B q
  let nodes := word.map (OriginalRouteLetter.entry home)
  have hnodup : nodes.Nodup := List.Nodup.sublist (List.sublist_append_left ..) hw.2.1
  have hsub : nodes.toFinset ⊆ cellSites (fun i => (B : ℤ) * (q i - R)) (B * (2*R+1)) := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hr := (hw.2.2 e he).2.2.2.1
    apply gridCellIndex_mem_physicalWindow
    exact hr (if e.2.2.2 then 0 else e.2.2.1) (by split <;> omega)
  calc
    _ = nodes.toFinset.card := by rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    _ ≤ _ := (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))

/-- Locality bounds route congestion by the number of homes near the
port times the number of listed route slots per home cell. -/
theorem originalRoute_port_load_le {I : Type*} [Fintype I]
    (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × I)) (R : ℕ) (port : State d)
    (words : Site d × I → OriginalRouteWord d)
    (hw : ∀ e ∈ links, ∃ x y, originalRouteEligible (B := B) L M K h z e.1 R x y (words e)) :
    ((links.filter fun e => port ∈ (words e).map
      (OriginalRouteLetter.firstPort (gridCellCorner B e.1))).card) ≤ Fintype.card I * (2*R+1)^d := by
  let q := gridCellIndex B port.1
  let corner : Site d := fun j => q j - R
  let homes := cellSites corner (2*R+1)
  have hcard : (homes.product (Finset.univ : Finset I)).card ≤ Fintype.card I * (2*R+1)^d := by
    have he : (homes.product (Finset.univ : Finset I)).card = homes.card * Finset.univ.card :=
      Finset.card_product homes (Finset.univ : Finset I)
    rw [he, Finset.card_univ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (by simp))
  apply (Finset.card_le_card (t := homes.product (Finset.univ : Finset I)) ?_).trans hcard
  intro e he
  obtain ⟨hel, huse⟩ := Finset.mem_filter.mp he
  obtain ⟨letter, hletter, hport⟩ := List.mem_map.mp huse
  obtain ⟨x, y, hh⟩ := hw e hel
  have hp := (hh.2.2 letter hletter).2.2.2.1 0 (Nat.zero_le _)
  have heq : letter.site (gridCellCorner B e.1) 0 = port.1 := congrArg Prod.fst hport
  rw [heq, cellWithin_comm] at hp
  apply Finset.mem_product.mpr
  refine ⟨cellSite_mem_of_bounds _ _ _ ?_, Finset.mem_univ _⟩
  intro i
  obtain ⟨hl, hu⟩ := abs_le.mp (hp i)
  dsimp [corner, q]
  omega

theorem originalAnchorRoute_port_load_le (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × Fin d)) (R : ℕ) (port : State d)
    (words : Site d × Fin d → OriginalRouteWord d)
    (hw : ∀ e ∈ links, ∃ x y, originalRouteEligible (B := B) L M K h z e.1 R x y (words e)) :
    ((links.filter fun e => port ∈ (words e).map
      (OriginalRouteLetter.firstPort (gridCellCorner B e.1))).card) ≤ d * (2*R+1)^d := by
  simpa using originalRoute_port_load_le L M K h z links R port words hw

/-- The same original jump label is available in both directions for
comparison. Keep the direction bit so the entry-site simplicity gives
an injective list of traversal labels. -/
def originalComparisonLabel (home : Site d) (a : OriginalRouteLetter d) :
    State d × State d × Bool :=
  (a.firstPort home, a.lastPort home, a.2.2.2)

private def comparisonEntry (l : State d × State d × Bool) : Site d :=
  if l.2.2 then l.1.1 else l.2.1.1

private theorem comparisonEntry_label (home : Site d) (a : OriginalRouteLetter d) :
    comparisonEntry (originalComparisonLabel home a) = a.entry home := by
  cases h : a.2.2.2 <;> simp [comparisonEntry, originalComparisonLabel,
    OriginalRouteLetter.entry, OriginalRouteLetter.firstPort, OriginalRouteLetter.lastPort, h]

/-- Actual original route families' squared endpoint gaps are bounded by
their original jump charge, with explicit length and congestion from
the common coarse window. The orientation used to traverse an interval
is separate from the sign of the physical harmonic walk. -/
theorem originalRoute_square_le {I : Type*} [Fintype I]
    (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × I)) (R : ℕ)
    (x y : Site d × I → Site d)
    (words : Site d × I → OriginalRouteWord d) (u : Site d → ℂ)
    (hw : ∀ e ∈ links, originalRouteEligible (B := B) L M K h z e.1 R (x e) (y e) (words e)) :
    let route e := ((words e).map (originalComparisonLabel (gridCellCorner B e.1))).toFinset
    let drop (l : State d × State d × Bool) := ‖u l.1.1 - u l.2.1.1‖
    (∑ e ∈ links, ‖u (x e) - u (y e)‖^2) ≤
      ((B * (2*R+1) : ℕ) : ℝ)^d * ((Fintype.card I : ℝ) * ((2*R+1 : ℕ) : ℝ)^d) *
      (∑ l ∈ links.biUnion route, (drop l)^2) := by
  intro route drop
  have hnodup (e : Site d × I) (he : e ∈ links) :
      ((words e).map (originalComparisonLabel (gridCellCorner B e.1))).Nodup := by
    apply List.Nodup.of_map (f := comparisonEntry)
    rw [List.map_map]
    simp only [Function.comp_def, comparisonEntry_label]
    exact List.Nodup.sublist (List.sublist_append_left ..) (hw e he).2.1
  have hgap (e : Site d × I) (he : e ∈ links) :
      |‖u (x e) - u (y e)‖| ≤ ∑ a ∈ route e, drop a := by
    rw [abs_of_nonneg (norm_nonneg _)]
    have htel := originalRouteJoins_norm_le (gridCellCorner B e.1) (x e) (y e)
      (words e) (hw e he).1 u
    have hnorm (a : OriginalRouteLetter d) :
        ‖u (a.entry (gridCellCorner B e.1)) - u (a.exit (gridCellCorner B e.1))‖ =
        drop (originalComparisonLabel (gridCellCorner B e.1) a) := by
      cases hdir : a.2.2.2 <;> simp [drop, originalComparisonLabel, OriginalRouteLetter.entry,
        OriginalRouteLetter.exit, OriginalRouteLetter.firstPort, OriginalRouteLetter.lastPort,
        hdir, norm_sub_rev]
    calc
      _ ≤ ((words e).map fun a =>
        ‖u (a.entry (gridCellCorner B e.1)) - u (a.exit (gridCellCorner B e.1))‖).sum := htel
      _ = _ := by
        simp_rw [hnorm]
        change _ = ∑ a ∈ (((words e).map (originalComparisonLabel (gridCellCorner B e.1))).toFinset), drop a
        rw [List.sum_toFinset _ (hnodup e he), List.map_map]
        rfl
  have hlength (e : Site d × I) (he : e ∈ links) :
      (route e).card ≤ (B * (2*R+1))^d := by
    change (((words e).map (originalComparisonLabel (gridCellCorner B e.1))).toFinset).card ≤ _
    rw [List.toFinset_card_of_nodup (hnodup e he), List.length_map]
    exact originalRouteEligible_length_le L M K h z e.1 R (x e) (y e) (words e) (hw e he)
  have hload (l : State d × State d × Bool) :
      (links.filter fun e => l ∈ route e).card ≤ Fintype.card I * (2*R+1)^d := by
    refine (Finset.card_le_card (t := links.filter fun e => l.1 ∈
      (words e).map (OriginalRouteLetter.firstPort (gridCellCorner B e.1))) ?_).trans ?_
    · intro e he
      obtain ⟨hel, ha⟩ := Finset.mem_filter.mp he
      obtain ⟨a, ha, hl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_filter.mpr ⟨hel, List.mem_map.mpr ⟨a, ha, congrArg Prod.fst hl⟩⟩
    · exact originalRoute_port_load_le L M K h z links R l.1 words
        (fun e he => ⟨x e, y e, hw e he⟩)
  simpa [Nat.cast_pow, Nat.cast_mul] using
    routeFamily_square_le links route drop (fun e => ‖u (x e) - u (y e)‖) hgap
      ((B * (2*R+1))^d) (Fintype.card I * (2*R+1)^d) hlength (fun l _ => by convert hload l using 2; ext e; simp)

theorem originalAnchorRoute_square_le
    (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (links : Finset (Site d × Fin d)) (R : ℕ)
    (x y : Site d × Fin d → Site d)
    (words : Site d × Fin d → OriginalRouteWord d) (u : Site d → ℂ)
    (hw : ∀ e ∈ links, originalRouteEligible (B := B) L M K h z e.1 R (x e) (y e) (words e)) :
    let route e := ((words e).map (originalComparisonLabel (gridCellCorner B e.1))).toFinset
    let drop (l : State d × State d × Bool) := ‖u l.1.1 - u l.2.1.1‖
    (∑ e ∈ links, ‖u (x e) - u (y e)‖^2) ≤
      ((B * (2*R+1) : ℕ) : ℝ)^d * ((d : ℝ) * ((2*R+1 : ℕ) : ℝ)^d) *
      (∑ l ∈ links.biUnion route, (drop l)^2) := by
  simpa using originalRoute_square_le L M K h z links R x y words u hw

/-- The checked first retained heights bound every coordinate of every
interval in the selected word, on the physical simultaneous good event. -/
theorem selectedOriginalAnchorRoute_eligible_at_good_height
    (L M K h : ℝ) (hb : 0 < b) (z : AnchorGeometrySample b d)
    (q : Site d) (i : Fin d) (k : ℕ) (word : OriginalRouteWord d)
    (hselect : selectOriginalAnchorRoute (B := B) L M K h z q i = some word)
    (hgood : z ∉ originalAnchorHeightBad (B := B) L M K h q k ∪
      originalAnchorHeightBad (B := B) L M K h (q + Port.displacement (i,true)) k) :
    let anchor := zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z)
    ∃ j₁ ≤ k, ∃ j₂ ≤ k, ∃ x y,
      anchor q = some (j₁,x) ∧ anchor (q+Port.displacement (i,true)) = some (j₂,y) ∧
      originalRouteEligible (B := B) L M K h z q (2*b^k) x y word := by
  intro anchor
  obtain ⟨j₁,j₂,x,y,hx,hy,hw⟩ :=
    ((selectOriginalAnchorRoute_some_iff L M K h z q i word).mp hselect).1
  have hheight (r : Site d) (j : ℕ) (v : Site d) (ha : anchor r = some (j,v))
      (hh : z ∉ originalAnchorHeightBad (B := B) L M K h r k) : j ≤ k := by
    by_contra! hj
    have hm := (zeroCutAnchor_some_iff_minimal (B := B) L M K h (fun y => (z.2 y).1)
      (fun y => (z.2 y).2) (anchorGeometryDigits z) r j v).mp ha
    exact hm.2.1 k hj (not_not.mp hh)
  have h₁ := hheight q j₁ x hx (fun he => hgood (Or.inl he))
  have h₂ := hheight _ j₂ y hy (fun he => hgood (Or.inr he))
  refine ⟨j₁, h₁, j₂, h₂, x, y, hx, hy, hw.1, hw.2.1, ?_⟩
  intro a ha
  have hL := hw.2.2 a ha
  exact ⟨hL.1,hL.2.1,hL.2.2.1,fun n hn l =>
    (hL.2.2.2.1 n hn l).trans (by
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hb (max_le h₁ h₂))),
    hL.2.2.2.2⟩

/-- Turning a route around can charge the same original interval twice
in a union of route labels, once per traversal bit. -/
theorem originalComparisonLabel_charge_le {d : ℕ}
    (labels : Finset (State d × State d × Bool)) (u : Site d → ℂ) :
    (∑ l ∈ labels, ‖u l.1.1 - u l.2.1.1‖^2) ≤
      2 * ∑ e ∈ labels.image (fun l => (l.1,l.2.1)), ‖u e.1.1 - u e.2.1‖^2 := by
  classical
  let pair (l : State d × State d × Bool) := (l.1,l.2.1)
  let physical := labels.image pair
  let cost (e : State d × State d) := ‖u e.1.1 - u e.2.1‖^2
  let emb : (State d × State d × Bool) ↪ (State d × State d) × Bool :=
    (Equiv.prodAssoc (State d) (State d) Bool).symm.toEmbedding
  have hsub : labels.map emb ⊆ physical.product Finset.univ := by
    intro t ht
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem pair hl, Finset.mem_univ _⟩
  calc
    _ = ∑ t ∈ labels.map emb, cost t.1 := (Finset.sum_map ..).symm
    _ ≤ ∑ t ∈ physical.product (Finset.univ : Finset Bool), cost t.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = 2 * ∑ e ∈ physical, cost e := by
      rw [show (∑ t ∈ physical.product (Finset.univ : Finset Bool), cost t.1) =
        ∑ e ∈ physical, ∑ _ : Bool, cost e from Finset.sum_product .., Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp [Fintype.card_bool, nsmul_eq_mul]

end LorentzMirror.Homogenization

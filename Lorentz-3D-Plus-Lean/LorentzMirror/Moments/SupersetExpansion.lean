import LorentzMirror.Moments.RetainedCellExpansionLaw

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LorentzMirror.Moments

variable {I E : Type*}

/-- Directed contact labels between two sets of lines. -/
noncomputable def contactsBetween (labels : Finset E) (tail head : E → I) (P Q : Finset I) : Finset E := by
  classical
  exact labels.filter (fun e => tail e ∈ P ∧ head e ∈ Q)

/-- Crossing labels with both endpoints in the chosen set of lines.
Ordered contacts in each direction are included. -/
noncomputable def contactsCut (labels : Finset E) (tail head : E → I) (U S : Finset I) : Finset E := by
  classical
  exact labels.filter (fun e => tail e ∈ U ∧ head e ∈ U ∧ ¬ (tail e ∈ S ↔ head e ∈ S))

private theorem contactsBetween_card_tail (labels : Finset E) (tail head : E → I)
    (P Q : Finset I) :
    (contactsBetween labels tail head P Q).card =
      ∑ v ∈ P, (contactsBetween labels tail head {v} Q).card := by
  classical
  let T := contactsBetween labels tail head P Q
  have hm : ∀ e ∈ T, tail e ∈ P := fun e he => (Finset.mem_filter.mp he).2.1
  have hf (v : I) (hv : v ∈ P) :
      T.filter (fun e => tail e = v) = contactsBetween labels tail head {v} Q := by
    ext e
    simp only [T, contactsBetween, Finset.mem_filter, Finset.mem_singleton]
    by_cases h : tail e = v <;> simp [h, hv]
  calc
    _ = ∑ v ∈ P, (T.filter (fun e => tail e = v)).card :=
      (Finset.card_eq_sum_card_fiberwise hm)
    _ = _ := Finset.sum_congr rfl (fun v hv => congrArg Finset.card (hf v hv))

private theorem contactsBetween_card_head (labels : Finset E) (tail head : E → I)
    (P Q : Finset I) :
    (contactsBetween labels tail head P Q).card =
      ∑ v ∈ Q, (contactsBetween labels tail head P {v}).card := by
  classical
  have ht (P Q : Finset I) :
      contactsBetween labels tail head P Q = contactsBetween labels head tail Q P := by
    ext e
    simp [contactsBetween, and_comm]
  simpa only [← ht] using contactsBetween_card_tail labels head tail Q P

/-- Expansion survives adding any collection of omitted lines with
many contacts into the complete set. The sole incidence cost is the
maximum incoming degree on the complete lines. The estimate is
simultaneous over every intermediate superset. -/
theorem contactsCut_superset_expansion (labels : Finset E) (tail head : E → I)
    (G U : Finset I) (hGU : G ⊆ U) {h g : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) (D : ℕ)
    (base : ∀ T : Finset I, T ⊆ G → 2 * T.card ≤ G.card →
      h * (T.card : ℝ) ≤ (contactsCut labels tail head G T).card)
    (attach : ∀ v ∈ U, v ∉ G → g ≤ (contactsBetween labels tail head {v} G).card)
    (degree : ∀ v ∈ G, (contactsBetween labels tail head U {v}).card ≤ D)
    (S : Finset I) (hS : S ⊆ U) (hhalf : 2 * S.card ≤ U.card) :
    h * g * (S.card : ℝ) ≤ (h + g + D) * (contactsCut labels tail head U S).card := by
  classical
  have hlocal (P : Finset I) (hP : P ⊆ U) (hsmall : 2 * (P ∩ G).card ≤ G.card) :
      h * g * (P.card : ℝ) ≤ (h + g + D) * (contactsCut labels tail head U P).card := by
    let I₀ := P ∩ G
    let J := P \ G
    let cut := contactsCut labels tail head U P
    let joins := contactsBetween labels tail head J G
    let inside := contactsBetween labels tail head J I₀
    have hc : h * (I₀.card : ℝ) ≤ cut.card := by
      have hsub : contactsCut labels tail head G I₀ ⊆ cut := by
        intro e he
        obtain ⟨he, ht, hd, hcross⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨he, hGU ht, hGU hd, by simpa [I₀, ht, hd] using hcross⟩
      exact (base I₀ Finset.inter_subset_right hsmall).trans (by exact_mod_cast Finset.card_le_card hsub)
    have hj : g * (J.card : ℝ) ≤ joins.card := by
      rw [contactsBetween_card_tail]
      push_cast
      calc
        _ = ∑ _ ∈ J, g := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v hv =>
          attach v (hP (Finset.mem_sdiff.mp hv).1) (Finset.mem_sdiff.mp hv).2
    have hi : (inside.card : ℝ) ≤ D * (I₀.card : ℝ) := by
      have hs (v : I) (hv : v ∈ I₀) : (contactsBetween labels tail head J {v}).card ≤ D := by
        refine (Finset.card_le_card ?_).trans (degree v (Finset.mem_inter.mp hv).2)
        intro e he
        obtain ⟨he, ht, hd⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨he, hP (Finset.mem_sdiff.mp ht).1, hd⟩
      rw [contactsBetween_card_head]
      push_cast
      calc
        _ ≤ ∑ _ ∈ I₀, (D : ℝ) := Finset.sum_le_sum fun v hv => by exact_mod_cast hs v hv
        _ = _ := by simp [mul_comm]
    have hjc : (joins.card : ℝ) ≤ (cut.card : ℝ) + inside.card := by
      exact_mod_cast (Finset.card_le_card (show joins ⊆ cut ∪ inside from by
        intro e he
        obtain ⟨he, ht, hd⟩ := Finset.mem_filter.mp he
        by_cases hhP : head e ∈ P
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, ht, Finset.mem_inter.mpr ⟨hhP, hd⟩⟩)
        · have htP := (Finset.mem_sdiff.mp ht).1
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, hP htP, hGU hd, fun h => hhP (h.mp htP)⟩))).trans
              (Finset.card_union_le cut inside)
    have hsplit : (I₀.card : ℝ) + J.card = P.card := by
      exact_mod_cast Finset.card_inter_add_card_sdiff P G
    have hJ := mul_le_mul_of_nonneg_left ((hj.trans hjc).trans (add_le_add_right hi _)) hh
    have hI := mul_le_mul_of_nonneg_left hc (show 0 ≤ g + (D : ℝ) by positivity)
    calc
      _ = h * g * ((I₀.card : ℝ) + J.card) := by rw [hsplit]
      _ ≤ _ := by nlinarith only [hI, hJ]
  by_cases hs : 2 * (S ∩ G).card ≤ G.card
  · exact hlocal S hS hs
  · let T := U \ S
    have ht : T ⊆ U := Finset.sdiff_subset
    have hcard : T.card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hS
    have he : T ∩ G = G \ (S ∩ G) := by
      ext x
      have hGU' : x ∈ G → x ∈ U := fun h => hGU h
      simp only [T, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdiff : (G \ (S ∩ G)).card + (S ∩ G).card = G.card :=
      Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
    have hsmall : 2 * (T ∩ G).card ≤ G.card := by rw [he]; omega
    have hle : (S.card : ℝ) ≤ T.card := by exact_mod_cast (show S.card ≤ T.card by omega)
    have hf : contactsCut labels tail head U T = contactsCut labels tail head U S := by
      ext e
      simp only [contactsCut, Finset.mem_filter, T, Finset.mem_sdiff]
      tauto
    exact (mul_le_mul_of_nonneg_left hle (mul_nonneg hh hg)).trans (by
      simpa only [hf] using hlocal T ht hsmall)

namespace CutVolume

variable {d B : ℕ} [NeZero B] (V : CutVolume d) (corner : Site d)
variable (hcell : cellSites corner B ⊆ V.sites)

open Classical in
/-- All ordered line contact labels at marked sites of the actual cell. -/
noncomputable def physicalMarkedContacts (z : MarkedSample V.sites) : Finset (CellLine.FullContact d B) :=
  Finset.univ.filter fun e => (z (V.cellOffsetSite corner hcell e.2)).1 = true

private theorem line_offset_head (l : CellLine d B) (k : Fin B) :
    CellLine.atOffset l.axis (Function.update l.base l.axis k) = l :=
  congrArg Prod.fst (CellLine.offsetEquiv.apply_symm_apply (l, k))

private theorem line_offset_recover (i : Fin d) (x : Fin d → Fin B) {l : CellLine d B}
    (h : CellLine.atOffset i x = l) :
    i = l.axis ∧ x = Function.update l.base l.axis (x i) := by
  have he : CellLine.offsetEquiv (i, x) = (l, x i) := Prod.ext h rfl
  have hh := congrArg CellLine.offsetEquiv.symm he
  rw [Equiv.symm_apply_apply] at hh
  exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩

open Classical in
/-- Each marked transverse witness of an omitted line creates an
actual ordered contact into the complete-line set. -/
theorem transverseWitness_marked_le_contacts (ω : Environment d) (z : MarkedSample V.sites)
    (l : CellLine d B) (j : Fin d) :
    ((V.transverseWitnessSites corner hcell ω l j).filter
      (fun x => (z x).1 = true)).card ≤
      (contactsBetween (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
        CellLine.fullContactHead {l} (V.actualCompleteLines corner hcell ω)).card := by
  classical
  let E := contactsBetween (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
    CellLine.fullContactHead {l} (V.actualCompleteLines corner hcell ω)
  let f (e : CellLine.FullContact d B) := V.cellOffsetSite corner hcell e.2
  refine (Finset.card_le_card (t := E.image f) ?_).trans Finset.card_image_le
  intro x hx
  obtain ⟨hw, hz⟩ := Finset.mem_filter.mp hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
  let e : CellLine.FullContact d B := ((l.axis, j), Function.update l.base l.axis k)
  refine Finset.mem_image.mpr ⟨e, ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, ?_, ?_⟩
  · exact Finset.mem_singleton.mpr (line_offset_head l k)
  · exact (Finset.mem_filter.mp hk).2

open Classical in
/-- The mark-count test bounds the actual incoming degree by dimension
times the number of marked sites on that line. -/
theorem physicalMarkedContacts_degree (z : MarkedSample V.sites) (U : Finset (CellLine d B))
    (l : CellLine d B) (M : ℕ)
    (marks_le : (Finset.univ.filter (fun k : Fin B =>
      (z (V.cellOffsetSite corner hcell (Function.update l.base l.axis k))).1 = true)).card ≤ M) :
    (contactsBetween (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
      CellLine.fullContactHead U {l}).card ≤ d * M := by
  classical
  let marked := Finset.univ.filter (fun k : Fin B =>
    (z (V.cellOffsetSite corner hcell (Function.update l.base l.axis k))).1 = true)
  let embed (p : Fin d × Fin B) : CellLine.FullContact d B :=
    ((p.1, l.axis), Function.update l.base l.axis p.2)
  have hs : contactsBetween (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
      CellLine.fullContactHead U {l} ⊆ ((Finset.univ : Finset (Fin d)) ×ˢ marked).image embed := by
    rintro ⟨⟨i, j⟩, x⟩ he
    obtain ⟨hm, _, hh⟩ := Finset.mem_filter.mp he
    have hsite := (Finset.mem_filter.mp hm).2
    obtain ⟨hj, hx⟩ := line_offset_recover j x (Finset.mem_singleton.mp hh)
    refine Finset.mem_image.mpr ⟨(i, x j), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (z (V.cellOffsetSite corner hcell (Function.update l.base l.axis (x j)))).1 = true
      rw [← hx]
      exact hsite
    · exact Prod.ext (Prod.ext rfl hj.symm) hx.symm
  calc
    _ ≤ _ := (Finset.card_le_card hs).trans Finset.card_image_le
    _ ≤ _ := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ marks_le

open Classical in
/-- Extend the actual marked cut expansion from complete lines to every
prescribed superset. The inputs are exactly the complete-line cut test,
marked transverse witness test for each omitted line, and mark cap
on each complete line. -/
theorem actualMarkedContact_superset_expansion (ω : Environment d) (z : MarkedSample V.sites)
    {h g : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ g) (M : ℕ)
    (base : ∀ T ⊆ V.actualCompleteLines corner hcell ω,
      2 * T.card ≤ (V.actualCompleteLines corner hcell ω).card →
      h * (T.card : ℝ) ≤ (V.markedCompleteContactBoundary corner hcell ω T z).card)
    (attach : ∀ l, l ∉ V.actualCompleteLines corner hcell ω → ∃ j,
      g ≤ (((V.transverseWitnessSites corner hcell ω l j).filter
        (fun x => (z x).1 = true)).card : ℝ))
    (markCap : ∀ l ∈ V.actualCompleteLines corner hcell ω,
      (Finset.univ.filter (fun k : Fin B =>
        (z (V.cellOffsetSite corner hcell (Function.update l.base l.axis k))).1 = true)).card ≤ M)
    (U : Finset (CellLine d B)) (hU : V.actualCompleteLines corner hcell ω ⊆ U)
    (S : Finset (CellLine d B)) (hS : S ⊆ U) (hhalf : 2 * S.card ≤ U.card) :
    h * g * (S.card : ℝ) ≤ (h + g + (d * M : ℕ)) *
      (contactsCut (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
        CellLine.fullContactHead U S).card := by
  classical
  refine contactsCut_superset_expansion _ _ _ _ U hU hh hg (d * M) ?_ ?_ ?_ S hS hhalf
  · intro T hT hsmall
    have he : contactsCut (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
        CellLine.fullContactHead (V.actualCompleteLines corner hcell ω) T =
        V.markedCompleteContactBoundary corner hcell ω T z := by
      ext e
      simp only [contactsCut, physicalMarkedContacts, markedCompleteContactBoundary,
        CellLine.completeContactBoundary, contactBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [he]
    exact base T hT hsmall
  · intro l _ hl
    obtain ⟨j, hj⟩ := attach l hl
    exact hj.trans (by exact_mod_cast V.transverseWitness_marked_le_contacts corner hcell ω z l j)
  · intro l hl
    exact V.physicalMarkedContacts_degree corner hcell z U l M (markCap l hl)

open Classical in
/-- Conditional failure bound for the actual full superset test.
The mark-count cap is part of the failure event. Conditioning fixes
only the matchings with their actual complete lines. -/
theorem actualMarkedContact_superset_failure_cond (ω : Environment d) (hd : 0 < d)
    (p : ℝ) (hp : 0 < density p) (K L A M : ℕ) (hL : 0 < L)
    (transverse : CellLine d B → Fin d) (htransverse : ∀ l, transverse l ≠ l.axis)
    (slice : ∀ l : CellLine d B, ∀ j : Fin d, j ≠ l.axis →
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update l.base l.axis k) ∉
          V.actualCompleteLines corner hcell ω)).card ≤ K)
    (hsmall : 2 * (4 + 8 * (d : ℝ) ^ 2) * (2 * d * K : ℕ) ≤ B)
    (hblock : 2 * (4 + 8 * (d : ℝ) ^ 2) * ((d * d) * (A * L) : ℕ) ≤ B)
    (hsize : A * L ≤ B - K)
    (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹)
    (hA : ((V.actualCompleteLines corner hcell ω).card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A ≤
      (2 : ℝ≥0∞)⁻¹) :
    let complete := V.actualCompleteLines corner hcell ω
    let H := (A / 2 : ℕ)
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | (∀ l ∈ complete, (Finset.univ.filter (fun k : Fin B =>
        (z (V.cellOffsetSite corner hcell (Function.update l.base l.axis k))).1 = true)).card ≤ M) ∧
        ∃ U S : Finset (CellLine d B), complete ⊆ U ∧ S ⊆ U ∧ 2 * S.card ≤ U.card ∧
          ((H : ℝ) ^ 2 * (S.card : ℝ) >
            (2 * (H : ℝ) + (d * M : ℕ)) *
              (contactsCut (V.physicalMarkedContacts corner hcell z) CellLine.fullContactTail
                CellLine.fullContactHead U S).card)} ≤
      (8 * (complete.card : ℝ≥0∞) + 4 * Fintype.card (CellLine d B)) * ((2 : ℝ≥0∞)⁻¹) ^ A := by
  classical
  intro G H
  let μ := cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
  let badComplete : Set (MarkedSample V.sites) :=
    {z | ∃ S : Finset (CellLine d B), S ⊆ G ∧ 0 < S.card ∧
      2 * S.card ≤ G.card ∧
      (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2}
  let badOmitted (l : CellLine d B) : Set (MarkedSample V.sites) :=
    {z | ((V.transverseWitnessSites corner hcell ω l (transverse l)).filter
      (fun x => (z x).1 = true)).card ≤ A / 2}
  have hC : μ badComplete ≤ 8 * (G.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A :=
    V.actualContact_expansion_failure_cond corner hcell ω hd p hp K L A hL
      (fun l _ => slice l) hsmall hblock hblank hA
  have hO (l : CellLine d B) : μ (badOmitted l) ≤ 4 * ((2 : ℝ≥0∞)⁻¹) ^ A :=
    V.transverseWitness_few_marks_cond corner hcell ω l (transverse l) K A L p hp hL
      (slice l _ (htransverse l)) hsize hblank
  have hO' : μ (⋃ l, badOmitted l) ≤
      4 * (Fintype.card (CellLine d B) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _ : CellLine d B, (4 * ((2 : ℝ≥0∞)⁻¹) ^ A) := Finset.sum_le_sum fun l _ => hO l
      _ = _ := by simp [nsmul_eq_mul, mul_left_comm, mul_assoc]
  refine (measure_mono (t := badComplete ∪ ⋃ l, badOmitted l) ?_).trans ?_
  · rintro z ⟨markCap, U, S, hU, hS, hhalf, hfail⟩
    by_contra! hnone
    have hc : z ∉ badComplete := fun h => hnone (Or.inl h)
    have ho (l : CellLine d B) : z ∉ badOmitted l := fun h =>
      hnone (Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩))
    have hbase (T : Finset (CellLine d B)) (hT : T ⊆ G) (ht : 2 * T.card ≤ G.card) :
        (H : ℝ) * T.card ≤ (V.markedCompleteContactBoundary corner hcell ω T z).card := by
      by_cases he : T.card = 0
      · simp [he]
      · have hbad : (A * T.card) / 2 < (V.markedCompleteContactBoundary corner hcell ω T z).card :=
          lt_of_not_ge fun hh => hc ⟨T, hT, Nat.pos_of_ne_zero he, ht, hh⟩
        have hh : H * T.card ≤ (A * T.card) / 2 := by
          apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
          rw [mul_right_comm]
          exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self A 2)
        exact_mod_cast hh.trans hbad.le
    have hattach (l : CellLine d B) (_ : l ∉ G) : ∃ j,
        (H : ℝ) ≤ (((V.transverseWitnessSites corner hcell ω l j).filter
          (fun x => (z x).1 = true)).card : ℝ) := by
      refine ⟨transverse l, ?_⟩
      have hl : H < ((V.transverseWitnessSites corner hcell ω l (transverse l)).filter
          (fun x => (z x).1 = true)).card := lt_of_not_ge (ho l)
      exact_mod_cast hl.le
    have hh := V.actualMarkedContact_superset_expansion corner hcell ω z
      (show 0 ≤ (H : ℝ) by positivity) (show 0 ≤ (H : ℝ) by positivity) M
      hbase hattach markCap U hU S hS hhalf
    apply (not_lt_of_ge hh)
    simpa only [pow_two, two_mul] using hfail
  · exact (measure_union_le _ _).trans (by
      have hsum := add_le_add hC hO'
      simpa only [add_mul] using hsum)

/-- Explicit block count per line at a given cell side length. The
denominator pays for slice comparison, the two sides of ordered
contacts, and the multiplicity of ordered axis pairs at a witness. -/
def expansionBlocksPerLine (d B L : ℕ) : ℕ :=
  B / (2 * (4 + 8 * d ^ 2) * (d * d) * L)

/-- The explicit choice of block count satisfies both block-budget
tests under the prescribed slice-loss restriction. -/
theorem expansionBlocksPerLine_budget {d B K L : ℕ} (hd : 0 < d)
    (hsmall : 2 * (4 + 8 * d ^ 2) * (2 * d * K) ≤ B) :
    let A := expansionBlocksPerLine d B L
    2 * (4 + 8 * d ^ 2) * ((d * d) * (A * L)) ≤ B ∧ A * L ≤ B - K := by
  intro A
  let C := 4 + 8 * d ^ 2
  have hmul : A * (2 * C * (d * d) * L) ≤ B := Nat.div_mul_le_self B _
  have hprod : 2 * C * ((d * d) * (A * L)) ≤ B := by convert hmul using 1 <;> ring
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hd' : 1 ≤ d * d := Nat.mul_pos hd hd
  have hc : 2 ≤ 2 * C * (d * d) := by
    exact (Nat.le_mul_of_pos_right (2 * C) (by omega : 0 < d * d)).trans'
      (Nat.le_mul_of_pos_right 2 (by omega : 0 < C))
  have hA : 2 * (A * L) ≤ B := by
    calc
      _ ≤ (2 * C * (d * d)) * (A * L) := Nat.mul_le_mul_right _ hc
      _ ≤ _ := by convert hprod using 1 <;> ring
  have hK : 2 * K ≤ B := by
    change 2 * C * (2 * d * K) ≤ B at hsmall
    have hh : 2 ≤ 2 * C * (2 * d) := by
      exact (Nat.le_mul_of_pos_right (2 * C) (by omega : 0 < 2 * d)).trans'
        (Nat.le_mul_of_pos_right 2 (by omega : 0 < C))
    exact (Nat.mul_le_mul_right K hh).trans (by convert hsmall using 1 <;> ring)
  exact ⟨hprod, by omega⟩

/-- The transverse axis can be chosen for every line whenever there are
at least two physical directions. The choice is deterministic. -/
def transverseAxis {d : ℕ} (hd : 2 ≤ d) (i : Fin d) : Fin d :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem transverseAxis_ne {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    transverseAxis hd i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hi : i.val = 0 <;> simp [transverseAxis, hi] at hv
  exact hi hv.symm

open Classical in
/-- There are exactly (dB^{d-1}) coordinate line labels in a
physical cell. This bounds the entropy factor in the superset test. -/
theorem card_cellLine (hd : 0 < d) : Fintype.card (CellLine d B) = d * B ^ (d - 1) := by
  have he := Fintype.card_congr (CellLine.offsetEquiv (d := d) (B := B))
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at he
  have hpow : d * B ^ d = (d * B ^ (d - 1)) * B := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hd)]
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos B) (he.symm.trans hpow)

end CutVolume

end LorentzMirror.Moments

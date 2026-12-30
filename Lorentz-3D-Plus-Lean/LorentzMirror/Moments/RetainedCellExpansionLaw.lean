import LorentzMirror.Moments.FullCellExpansion
import LorentzMirror.Moments.WitnessBlocks
import Mathlib.Data.Nat.Choose.Sum

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LorentzMirror.Moments.CutVolume

variable {d B : ℕ} [NeZero B] (V : CutVolume d) (corner : Site d)
variable (hcell : cellSites corner B ⊆ V.sites)

open Classical in
/-- The coordinate lines whose physical dart incidences are all active,
with the specified cuts present in the activity test. -/
noncomputable def actualCompleteLines (ω : Environment d) : Finset (CellLine d B) :=
  Finset.univ.filter (V.CompleteLine ω hcell)

/-- The physical lattice location of an offset in the cell. -/
def cellOffsetSite : (Fin d → Fin B) ↪ V.sites where
  toFun x := ⟨fun i => corner i + (x i : ℤ), hcell (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩
  inj' := by
    intro x y h
    funext i
    have he := congrFun (congrArg Subtype.val h) i
    change corner i + (x i : ℤ) = corner i + (y i : ℤ) at he
    apply Fin.ext
    exact_mod_cast add_left_cancel he

open Classical in
/-- Expansion of the actual complete-line graph before the flags
are imposed. The missing-line slice test is applied to the same
cut-volume activity used in the physical routes. -/
theorem actualCompleteLines_expansion_of_slices (ω : Environment d) (hd : 0 < d)
    (S : Finset (CellLine d B)) (hS : S ⊆ V.actualCompleteLines corner hcell ω)
    (hhalf : 2 * S.card ≤ (V.actualCompleteLines corner hcell ω).card)
    (K : ℕ)
    (slice : ∀ L ∈ S, ∀ j : Fin d, j ≠ L.axis →
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update L.base L.axis k) ∉
          V.actualCompleteLines corner hcell ω)).card ≤ K) :
    ((B : ℝ) - (4 + 8 * (d : ℝ) ^ 2) * (2 * d * K : ℕ)) * S.card ≤
      (4 + 8 * (d : ℝ) ^ 2) *
        (CellLine.completeContactBoundary (V.actualCompleteLines corner hcell ω) S).card :=
  CellLine.completeContact_expansion hd _ S hS hhalf (2 * d * K) fun L hL =>
    CellLine.missingContactIncidences_le_of_slices _ L (hS hL) K (slice L hL)

open Classical in
/-- A boundary's witness sites in the marked finite box. Labels of
multiple contacts at one lattice site are collapsed here, before
conditioning on the mark flags. -/
noncomputable def contactWitnessSites (ω : Environment d) (S : Finset (CellLine d B)) :
    Finset V.sites :=
  (CellLine.completeContactBoundary (V.actualCompleteLines corner hcell ω) S).image
    (fun e => V.cellOffsetSite corner hcell e.2)

/-- There are at least as many distinct physical witness sites as
crossing labels divided by the number of ordered axis pairs. -/
theorem contactWitnessSites_card (ω : Environment d) (S : Finset (CellLine d B)) :
    (CellLine.completeContactBoundary (V.actualCompleteLines corner hcell ω) S).card ≤
      (V.contactWitnessSites corner hcell ω S).card * (d * d) := by
  classical
  have h := CellLine.completeContact_card_le_sites (V.actualCompleteLines corner hcell ω) S
  dsimp only at h
  have he : V.contactWitnessSites corner hcell ω S =
      ((CellLine.completeContactBoundary (V.actualCompleteLines corner hcell ω) S).image Prod.snd).map
        (V.cellOffsetSite corner hcell) := by
    unfold contactWitnessSites
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  rw [he, Finset.card_map]
  exact h

open Classical in
/-- Crossing labels of the physical complete-line cut whose witness
sites are marked in the sampled field. -/
noncomputable def markedCompleteContactBoundary (ω : Environment d) (S : Finset (CellLine d B))
    (z : MarkedSample V.sites) : Finset (CellLine.FullContact d B) :=
  (CellLine.completeContactBoundary (V.actualCompleteLines corner hcell ω) S).filter
    (fun e => (z (V.cellOffsetSite corner hcell e.2)).1 = true)

open Classical in
private theorem markedWitness_card_le (ω : Environment d) (S : Finset (CellLine d B))
    (z : MarkedSample V.sites) :
    ((V.contactWitnessSites corner hcell ω S).filter (fun x => (z x).1 = true)).card ≤
      (V.markedCompleteContactBoundary corner hcell ω S z).card := by
  classical
  have he : (V.contactWitnessSites corner hcell ω S).filter (fun x => (z x).1 = true) =
      (V.markedCompleteContactBoundary corner hcell ω S z).image
        (fun e => V.cellOffsetSite corner hcell e.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm, hx⟩ := Finset.mem_filter.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hx⟩, rfl⟩
    · intro hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨he, hz⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he, hz⟩
  rw [he]
  exact Finset.card_image_le

open Classical in
/-- For a fixed cut of the actual complete-line graph on frozen
matchings, bound the probability that few of its contact labels are
marked. A marked witness site contributes at least one such label. -/
theorem actualContact_few_marks_cond (ω : Environment d) (S : Finset (CellLine d B))
    (p : ℝ) (hp : 0 < density p) (L : ℕ) (hL : 0 < L) (r : ℕ)
    (hr : r ≤ (V.contactWitnessSites corner hcell ω S).card / L) :
    let sites := V.contactWitnessSites corner hcell ω S
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ sites.card / L - r} ≤
      (Nat.choose (sites.card / L) r : ℝ≥0∞) * (1 - flagLowerMass d p) ^ (r * L) := by
  intro sites
  refine (measure_mono (fun z hz => (V.markedWitness_card_le corner hcell ω S z).trans hz)).trans ?_
  exact markedBoxLaw_few_marks_on_witness V.sites p hp (fun x => ω x.val) sites L hL r hr

open Classical in
/-- Under the slice test, every smaller-side set in the actual
complete-line graph has enough distinct physical witness sites to
partition into at least `A` blank-test blocks per line. -/
theorem actualContact_witnessBlocks_lower (ω : Environment d) (hd : 0 < d)
    (S : Finset (CellLine d B)) (hS : S ⊆ V.actualCompleteLines corner hcell ω)
    (hhalf : 2 * S.card ≤ (V.actualCompleteLines corner hcell ω).card)
    (K L A : ℕ) (hL : 0 < L)
    (slice : ∀ l ∈ S, ∀ j : Fin d, j ≠ l.axis →
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update l.base l.axis k) ∉
          V.actualCompleteLines corner hcell ω)).card ≤ K)
    (hsmall : 2 * (4 + 8 * (d : ℝ) ^ 2) * (2 * d * K : ℕ) ≤ B)
    (hblock : 2 * (4 + 8 * (d : ℝ) ^ 2) * ((d * d) * (A * L) : ℕ) ≤ B) :
    A * S.card ≤ (V.contactWitnessSites corner hcell ω S).card / L := by
  let C : ℝ := 4 + 8 * (d : ℝ) ^ 2
  let sites := V.contactWitnessSites corner hcell ω S
  let cut := CellLine.completeContactBoundary (V.actualCompleteLines corner hcell ω) S
  have hC : 0 < C := by dsimp [C]; positivity
  have hcut := V.actualCompleteLines_expansion_of_slices corner hcell ω hd S hS hhalf K slice
  change ((B : ℝ) - C * (2 * d * K : ℕ)) * S.card ≤ C * cut.card at hcut
  have hsites : (cut.card : ℝ) ≤ (sites.card : ℝ) * (d * d : ℕ) := by
    exact_mod_cast V.contactWitnessSites_card corner hcell ω S
  have hscale : C * ((d * d) * (A * L) : ℕ) ≤ (B : ℝ) - C * (2 * d * K : ℕ) := by
    change 2 * C * (2 * d * K : ℕ) ≤ B at hsmall
    change 2 * C * ((d * d) * (A * L) : ℕ) ≤ B at hblock
    linarith only [hsmall, hblock]
  have he := (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg S.card)).trans
    (hcut.trans (mul_le_mul_of_nonneg_left hsites hC.le))
  have ha : (C * (d * d : ℕ)) * (A * S.card * L : ℕ) ≤ (C * (d * d : ℕ)) * sites.card := by
    push_cast at he ⊢
    convert he using 1 <;> ring
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hf : 0 < C * ((d * d : ℕ) : ℝ) := by push_cast; positivity
  exact (Nat.le_div_iff_mul_le hL).mpr (by exact_mod_cast (le_of_mul_le_mul_left ha hf))

open Classical in
/-- The probability bound for a named cut in the actual frozen
complete-line graph. With the slice-loss and block-size tests, the
exponent grows at least linearly with the number of lines in the cut. -/
theorem actualContact_few_marks_geometric (ω : Environment d) (p : ℝ) (hp : 0 < density p)
    (S : Finset (CellLine d B)) (A L : ℕ) (hL : 0 < L)
    (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹)
    (hsites : A * S.card ≤ (V.contactWitnessSites corner hcell ω S).card / L) :
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2} ≤
      4 * ((2 : ℝ≥0∞)⁻¹) ^ (A * S.card) := by
  let sites := V.contactWitnessSites corner hcell ω S
  let k := sites.card / L
  have h := markedBoxLaw_few_marks_on_witness_geometric V.sites p hp
    (fun x => ω x.val) sites L hL hblank
  have hthreshold : (A * S.card) / 2 ≤ k - k / 2 := by
    change A * S.card ≤ k at hsites
    omega
  have hsub : {z : MarkedSample V.sites |
      (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2} ⊆
      {z | (sites.filter (fun x => (z x).1 = true)).card ≤ k - k / 2} := by
    intro z hz
    exact (V.markedWitness_card_le corner hcell ω S z).trans (hz.trans hthreshold)
  exact (measure_mono hsub).trans (h.trans
    (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le (by norm_num) hsites)))

open Classical in
/-- Conditional bound for failure of the marked expansion test on any
nonempty smaller-side cut of the actual post-cut complete-line graph.
The sum groups cuts by their number of lines. -/
theorem actualContact_any_small_cut_cond (ω : Environment d) (hd : 0 < d)
    (p : ℝ) (hp : 0 < density p) (K L A : ℕ) (hL : 0 < L)
    (slice : ∀ l ∈ V.actualCompleteLines corner hcell ω, ∀ j : Fin d, j ≠ l.axis →
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update l.base l.axis k) ∉
          V.actualCompleteLines corner hcell ω)).card ≤ K)
    (hsmall : 2 * (4 + 8 * (d : ℝ) ^ 2) * (2 * d * K : ℕ) ≤ B)
    (hblock : 2 * (4 + 8 * (d : ℝ) ^ 2) * ((d * d) * (A * L) : ℕ) ≤ B)
    (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹) :
    let complete := V.actualCompleteLines corner hcell ω
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | ∃ S : Finset (CellLine d B), S ⊆ complete ∧ 0 < S.card ∧
        2 * S.card ≤ complete.card ∧
        (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2} ≤
      ∑ s ∈ Finset.range (complete.card + 1),
        (complete.card.choose s : ℝ≥0∞) * (if s = 0 then 0 else 4 * ((2 : ℝ≥0∞)⁻¹) ^ (A * s)) := by
  classical
  intro complete
  let μ := cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
  let cuts := complete.powerset
  let bad (S : Finset (CellLine d B)) : Set (MarkedSample V.sites) :=
    {z | 0 < S.card ∧ 2 * S.card ≤ complete.card ∧
      (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2}
  let bound (n : ℕ) : ℝ≥0∞ := if n = 0 then 0 else 4 * ((2 : ℝ≥0∞)⁻¹) ^ (A * n)
  have hsub :
      {z : MarkedSample V.sites | ∃ S : Finset (CellLine d B), S ⊆ complete ∧ 0 < S.card ∧
        2 * S.card ≤ complete.card ∧
        (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2} ⊆
      ⋃ S : cuts, bad S.val := by
    rintro z ⟨S, hS, hz⟩
    exact Set.mem_iUnion.mpr ⟨⟨S, Finset.mem_powerset.mpr hS⟩, hz⟩
  have hone (S : cuts) : μ (bad S.val) ≤ bound S.val.card := by
    by_cases hs : S.val.card = 0
    · have he : bad S.val = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact (Nat.ne_of_gt hz.1) hs
      simp [he, bound, hs]
    · by_cases hf : 2 * S.val.card ≤ complete.card
      · have hS := Finset.mem_powerset.mp S.property
        have hsites := V.actualContact_witnessBlocks_lower corner hcell ω hd S.val hS hf K L A hL
          (fun l hl => slice l (hS hl)) hsmall hblock
        have h := V.actualContact_few_marks_geometric corner hcell ω p hp S.val A L hL hblank hsites
        have hsub' : bad S.val ⊆ {z : MarkedSample V.sites |
            (V.markedCompleteContactBoundary corner hcell ω S.val z).card ≤ (A * S.val.card) / 2} :=
          fun _ hz => hz.2.2
        rw [show bound S.val.card = 4 * ((2 : ℝ≥0∞)⁻¹) ^ (A * S.val.card) from ite_eq_right hs]
        exact (measure_mono hsub').trans h
      · have he : bad S.val = ∅ := by ext z; simp [bad, hf]
        simp [he]
  refine ((measure_mono hsub).trans (measure_iUnion_le _)).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun S _ => hone S)).trans ?_
  rw [← Finset.sum_subtype cuts (fun S => Iff.rfl) (fun S => bound S.card),
    Finset.sum_powerset_apply_card]
  simp [bound, nsmul_eq_mul]

private theorem block_union_series (n A : ℕ)
    (hA : (n : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A ≤ (2 : ℝ≥0∞)⁻¹) :
    (∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ≥0∞) *
      (if s = 0 then 0 else 4 * ((2 : ℝ≥0∞)⁻¹) ^ (A * s))) ≤
      8 * (n : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A := by
  let t : ℝ≥0∞ := (n : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A
  have hgeom (m : ℕ) : (∑ s ∈ Finset.range m, t ^ s) ≤ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ, pow_zero, ← Finset.sum_mul]
      calc
        _ ≤ 2 * ((2 : ℝ≥0∞)⁻¹) + 1 := add_le_add_left (mul_le_mul' ih hA) _
        _ = 2 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]; norm_num
  calc
    _ ≤ ∑ s ∈ Finset.range (n + 1), if s = 0 then 0 else 4 * t ^ s := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : s = 0
      · simp [hs]
      · simp only [hs, ite_false, t, mul_pow, pow_mul]
        rw [mul_left_comm]
        exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast Nat.choose_le_pow n s) le_rfl)
    _ = 4 * t * ∑ s ∈ Finset.range n, t ^ s := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ite_false, ite_eq_left, add_zero, pow_succ, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      have h := mul_le_mul' (show (4 : ℝ≥0∞) * t ≤ 4 * t from le_rfl) (hgeom n)
      convert h using 1
      dsimp [t]
      ring

open Classical in
/-- The simultaneous marked expansion failure estimate after
summing the cut sizes, conditional on the frozen matchings.
The small-binomial-ratio premise compares the block count per
line to the number of candidate lines in this cell. -/
theorem actualContact_expansion_failure_cond (ω : Environment d) (hd : 0 < d)
    (p : ℝ) (hp : 0 < density p) (K L A : ℕ) (hL : 0 < L)
    (slice : ∀ l ∈ V.actualCompleteLines corner hcell ω, ∀ j : Fin d, j ≠ l.axis →
      (Finset.univ.filter (fun k : Fin B =>
        CellLine.atOffset j (Function.update l.base l.axis k) ∉
          V.actualCompleteLines corner hcell ω)).card ≤ K)
    (hsmall : 2 * (4 + 8 * (d : ℝ) ^ 2) * (2 * d * K : ℕ) ≤ B)
    (hblock : 2 * (4 + 8 * (d : ℝ) ^ 2) * ((d * d) * (A * L) : ℕ) ≤ B)
    (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹)
    (hA : ((V.actualCompleteLines corner hcell ω).card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A ≤
      (2 : ℝ≥0∞)⁻¹) :
    let complete := V.actualCompleteLines corner hcell ω
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | ∃ S : Finset (CellLine d B), S ⊆ complete ∧ 0 < S.card ∧
        2 * S.card ≤ complete.card ∧
        (V.markedCompleteContactBoundary corner hcell ω S z).card ≤ (A * S.card) / 2} ≤
      8 * (complete.card : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ A :=
  (V.actualContact_any_small_cut_cond corner hcell ω hd p hp K L A hL
    slice hsmall hblock hblank).trans (block_union_series _ A hA)

open Classical in
/-- Witness sites on a line where a designated transverse line is
complete in the same frozen cut configuration. This definition does
not require the original line to be complete. -/
noncomputable def transverseWitnessSites (ω : Environment d) (l : CellLine d B)
    (j : Fin d) : Finset V.sites :=
  (Finset.univ.filter (fun k : Fin B =>
    CellLine.atOffset j (Function.update l.base l.axis k) ∈ V.actualCompleteLines corner hcell ω)).image
    (fun k => V.cellOffsetSite corner hcell (Function.update l.base l.axis k))

open Classical in
/-- A slice with at most `K` incomplete transverse lines leaves at
least `B-K` distinct marks to test along each omitted line. -/
theorem transverseWitnessSites_card (ω : Environment d) (l : CellLine d B)
    (j : Fin d) (K : ℕ)
    (slice : (Finset.univ.filter (fun k : Fin B =>
      CellLine.atOffset j (Function.update l.base l.axis k) ∉ V.actualCompleteLines corner hcell ω)).card ≤ K) :
    B - K ≤ (V.transverseWitnessSites corner hcell ω l j).card := by
  classical
  have hi : Function.Injective (fun k => V.cellOffsetSite corner hcell
    (Function.update l.base l.axis k)) := by
    intro a b h
    have he := congrFun ((V.cellOffsetSite corner hcell).injective h) l.axis
    simpa using he
  unfold transverseWitnessSites
  rw [Finset.card_image_of_injective _ hi]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B)))
    (fun k => CellLine.atOffset j (Function.update l.base l.axis k) ∈ V.actualCompleteLines corner hcell ω)
  rw [Finset.card_univ, Fintype.card_fin] at h
  omega

open Classical in
/-- An omitted line has many marked contacts with complete lines in
its transverse slice except on the same exponentially small
blank-block event. Each successful witness is a distinct contact
when the two axes differ. -/
theorem transverseWitness_few_marks_cond (ω : Environment d) (l : CellLine d B)
    (j : Fin d) (K A L : ℕ) (p : ℝ) (hp : 0 < density p) (hL : 0 < L)
    (slice : (Finset.univ.filter (fun k : Fin B =>
      CellLine.atOffset j (Function.update l.base l.axis k) ∉ V.actualCompleteLines corner hcell ω)).card ≤ K)
    (hsize : A * L ≤ B - K) (hblank : (1 - flagLowerMass d p) ^ L ≤ (16 : ℝ≥0∞)⁻¹) :
    cond (markedBoxLaw V.sites p) {z | ∀ x, (z x).2 = ω x.val}
      {z | ((V.transverseWitnessSites corner hcell ω l j).filter (fun x => (z x).1 = true)).card ≤ A / 2} ≤
      4 * ((2 : ℝ≥0∞)⁻¹) ^ A := by
  classical
  let sites := V.transverseWitnessSites corner hcell ω l j
  let k := sites.card / L
  have hcard : A ≤ k := (Nat.le_div_iff_mul_le hL).mpr (hsize.trans
    (V.transverseWitnessSites_card corner hcell ω l j K slice))
  have h := markedBoxLaw_few_marks_on_witness_geometric V.sites p hp
    (fun x => ω x.val) sites L hL hblank
  have hsub : {z : MarkedSample V.sites | (sites.filter (fun x => (z x).1 = true)).card ≤ A / 2} ⊆
      {z | (sites.filter (fun x => (z x).1 = true)).card ≤ k - k / 2} := by
    intro z hz
    change (sites.filter (fun x => (z x).1 = true)).card ≤ A / 2 at hz
    change (sites.filter (fun x => (z x).1 = true)).card ≤ k - k / 2
    exact hz.trans (by omega)
  exact (measure_mono hsub).trans (h.trans
    (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le (by norm_num) hcard)))

end LorentzMirror.Moments.CutVolume

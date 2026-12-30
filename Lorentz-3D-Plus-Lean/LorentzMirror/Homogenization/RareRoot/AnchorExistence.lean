import LorentzMirror.Homogenization.ZeroCutGridCore
import LorentzMirror.Escape.Retention.PhysicalTileWitness

open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments CutVolume

variable {d B b : ℕ} [NeZero B]

/-- A coordinate pencil loses at most the actual base-cell
incomplete-line cap. -/
theorem markedCellGood_pencil_loss (i j : Fin d) (hij : i ≠ j)
    (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (box : Finset (Site d)) (corner : Site d)
    (activity : State d → Prop)
    (hgood : MarkedCellGood B lineCap trailCap incompleteCap expansion mark box corner activity) :
    let offset : Fin d → Fin B := fun _ => 0
    let line (k : Fin B) := CellLine.atOffset i (Function.update offset j k)
    ((Finset.univ.filter fun k : Fin B =>
      line k ∉ completeMarkedLines B corner activity).card : ℝ) ≤ incompleteCap := by
  intro offset line
  have hinj : Function.Injective line := by
    intro k l h
    simpa [line,CellLine.atOffset,Function.update_of_ne hij.symm] using
      congrArg (fun L : CellLine d B => L.base j) h
  let bad := Finset.univ.filter fun k : Fin B => line k ∉ completeMarkedLines B corner activity
  refine le_trans ?_ (hgood.2.2.1 i j hij offset)
  exact_mod_cast (show bad.card ≤ _ from calc
    bad.card = (bad.image line).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card (by
      intro L hL
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hL
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨rfl,fun u hi hj => by
          simp [line,CellLine.atOffset,Function.update_of_ne hi,Function.update_of_ne hj]⟩,
        (Finset.mem_filter.mp hk).2⟩))

/-- A good base cell has at least two complete lines. -/
theorem markedCellGood_two_complete (i j : Fin d) (hij : i ≠ j)
    (lineCap trailCap incompleteCap expansion : ℝ)
    (hcap : incompleteCap + 1 < B)
    (mark : Site d → Bool) (box : Finset (Site d)) (corner : Site d)
    (activity : State d → Prop)
    (hgood : MarkedCellGood B lineCap trailCap incompleteCap expansion mark box corner activity) :
    2 ≤ (completeMarkedLines B corner activity).card := by
  let lines := completeMarkedLines B corner activity
  let offset : Fin d → Fin B := fun _ => 0
  let line (k : Fin B) := CellLine.atOffset i (Function.update offset j k)
  have hinj : Function.Injective line := by
    intro k l h
    simpa [line,CellLine.atOffset,Function.update_of_ne hij.symm] using
      congrArg (fun L : CellLine d B => L.base j) h
  let good := Finset.univ.filter fun k : Fin B => line k ∈ lines
  let bad := Finset.univ.filter fun k : Fin B => line k ∉ lines
  have hbad : (bad.card : ℝ) ≤ incompleteCap :=
    markedCellGood_pencil_loss i j hij lineCap trailCap incompleteCap expansion mark box corner activity hgood
  have hcount : good.card + bad.card = B := by
    simpa [good,bad] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin B))) (fun k => line k ∈ lines))
  have hgoodLe : good.card ≤ lines.card := by
    rw [← Finset.card_image_of_injective good hinj]
    exact Finset.card_le_card fun L hL => by
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hL
      exact (Finset.mem_filter.mp hk).2
  change 2 ≤ lines.card
  by_contra! h
  have ha : (good.card : ℝ) ≤ 1 := by exact_mod_cast (show good.card ≤ 1 by omega)
  have hs : (good.card : ℝ) + (bad.card : ℝ) = B := by exact_mod_cast hcount
  linarith

/-- The complete-line and marked-contact tests supply a marked core
site inside any good physical base cell. -/
theorem markedCellGood_has_core_mark (i j : Fin d) (hij : i ≠ j)
    (lineCap trailCap incompleteCap expansion : ℝ)
    (hcap : incompleteCap + 1 < B) (hexp : 0 < expansion)
    (mark : Site d → Bool) (box : Finset (Site d)) (corner : Site d)
    (activity : State d → Prop)
    (hgood : MarkedCellGood B lineCap trailCap incompleteCap expansion mark box corner activity) :
    ∃ x ∈ cellSites corner B, mark x = true ∧ completeLineAtSite (B := B) corner x activity := by
  let lines := completeMarkedLines B corner activity
  have hlines : 2 ≤ lines.card :=
    markedCellGood_two_complete i j hij lineCap trailCap incompleteCap expansion hcap
      mark box corner activity hgood
  obtain ⟨L,hL⟩ := Finset.card_pos.mp (by omega : 0 < lines.card)
  let contacts := contactsCut (markedCellContacts B corner mark) CellLine.fullContactTail
    CellLine.fullContactHead lines {L}
  have hcontacts : expansion ≤ (contacts.card : ℝ) := by
    simpa [contacts] using hgood.2.2.2 lines (subset_refl _) {L}
      (Finset.singleton_subset_iff.mpr hL) (by simpa using hlines)
  have hnonempty : contacts.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have hzero : contacts.card = 0 := by omega
    simp [hzero] at hcontacts
    linarith
  obtain ⟨e,he⟩ := hnonempty
  obtain ⟨hm,htail,_,_⟩ := Finset.mem_filter.mp he
  let x : Site d := fun k => corner k + (e.2 k).val
  have hmark : mark x = true := (Finset.mem_filter.mp hm).2
  have hsite : (CellLine.fullContactTail e).site corner (e.2 e.1.1) = x := by
    funext k
    simp [x,CellLine.fullContactTail,CellLine.atOffset,CellLine.site,Function.update_idem]
  have hcomplete := (Finset.mem_filter.mp htail).2
  exact ⟨x,hsite ▸ (CellLine.fullContactTail e).site_mem_cell corner _,hmark,
    CellLine.fullContactTail e,e.2 e.1.1,hsite,hcomplete⟩

/-- A good aligned ancestor has a base descendant with a good chain
all the way from that base cell to the ancestor. -/
theorem goodAlignedAncestor_has_base (hb : 0 < b) (hsize : 2 ≤ b ^ d)
    (digits : Fin d → ℕ → Fin b) (base : Site d → Prop) (j : ℕ) (x : Site d)
    (hx : goodAt (L := fun _ => Site d) (alignedTileChildren digits) base j x) :
    ∃ q, alignedAncestor digits q j = x ∧
      ∀ k ≤ j, goodAt (L := fun _ => Site d) (alignedTileChildren digits) base k
        (alignedAncestor digits q k) := by
  induction j generalizing x with
  | zero =>
    refine ⟨x,rfl,?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    exact hx
  | succ j ih =>
    let kids := alignedTileChildren digits j x
    have hn : 2 ≤ kids.card := by
      unfold kids alignedTileChildren
      rw [Finset.card_image_of_injective,physicalChildren_card]
      · exact hsize
      · intro a b h
        funext i
        have he := congrFun h i
        change a i - _ = b i - _ at he
        omega
    have hbad : (kids.filter fun c => ¬goodAt (L := fun _ => Site d)
        (alignedTileChildren digits) base j c).card ≤ 1 := hx
    have hExists : ∃ c ∈ kids, goodAt (L := fun _ => Site d) (alignedTileChildren digits) base j c := by
      by_contra! h
      have he : (kids.filter fun c => ¬goodAt (L := fun _ => Site d)
          (alignedTileChildren digits) base j c) = kids := Finset.filter_true_of_mem h
      rw [he] at hbad
      omega
    obtain ⟨c,hc,hcg⟩ := hExists
    obtain ⟨q,hq,hchain⟩ := ih c hcg
    have htop : alignedAncestor digits q (j + 1) = x := by
      change alignedTileParent digits j (alignedAncestor digits q j) = x
      rw [hq]
      exact (mem_alignedTileChildren hb digits j x c).mp hc
    refine ⟨q,htop,?_⟩
    intro k hk
    by_cases h : k ≤ j
    · exact hchain k h
    · obtain rfl : k = j + 1 := by omega
      exact htop ▸ hx

end LorentzMirror.Homogenization

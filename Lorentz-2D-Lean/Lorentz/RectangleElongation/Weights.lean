module

public import Lorentz.RectangleElongation.Joint
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.RectangleElongation

open Classical Function MeasureTheory Lorentz.LocalCounts Lorentz.Surgery
open scoped ENNReal BigOperators

abbrev Filling (inside : Finset Vertex) := inside → Pairing
abbrev Triple (inside : Finset Vertex) :=
  Filling inside × CutStub inside × CutStub inside × CutStub inside

noncomputable def crossingStarts (inside : Finset Vertex) (left right : Set Vertex)
    (ω : Config) : Finset (CutStub inside) :=
  Finset.univ.filter (fun a ↦ FullCrossing left right a ω)

noncomputable def longStarts (inside : Finset Vertex) (span : ℝ) (ω : Config) : Finset (CutStub inside) :=
  Finset.univ.filter (fun a ↦ spanTest Set.univ span (a.trace ω))

theorem longStarts_card (inside : Finset Vertex) (span : ℝ) (ω : Config) :
    (longStarts inside span ω).card = 2 * longCount inside Set.univ span ω :=
  orientedLongCount_eq _ _ _ _

noncomputable def fillingWeight (inside : Finset Vertex) (q : ℝ)
    (hq : 0 < q ∧ q < 1) (f : Filling inside) : ℝ≥0∞ :=
  iidLaw q hq (patternCylinder inside (Adaptive.extendFilling inside f))

private theorem fill_injective (inside : Finset Vertex) :
    Injective (Adaptive.extendFilling inside) := by
  intro f g h
  funext v
  simpa only [Adaptive.extendFilling_apply] using congrFun h v.val

private theorem fill_two_switches {inside : Finset Vertex} (f : Filling inside)
    (x y : Vertex) (p q : Pairing) (hx : x ∈ inside) (hy : y ∈ inside) :
    let out := switch (switch (Adaptive.extendFilling inside f) x p) y q
    Adaptive.extendFilling inside (fun v ↦ out v.val) = out := by
  intro out
  funext z
  by_cases hz : z ∈ inside
  · exact Adaptive.extendFilling_apply _ ⟨z,hz⟩
  · have hn₁ : z ≠ x := fun h ↦ hz (h ▸ hx)
    have hn₂ : z ≠ y := fun h ↦ hz (h ▸ hy)
    change Adaptive.extendFilling inside (fun v ↦ out v.val) z =
      switch (switch (Adaptive.extendFilling inside f) x p) y q z
    rw [switch_eq_of_ne _ _ _ _ hn₂, switch_eq_of_ne _ _ _ _ hn₁]
    simp [Adaptive.extendFilling,hz]

/-- Weight the actual left/right/transverse choices. A fully labelled
output has at most eight old fillings. Once those fillings and the
labelled output are fixed, the original three inlets are determined.
Each output crossing receives at most the square of its oriented
long-count cap many pairs of leftovers. -/
theorem rectangle_triples_weighted (whole left right : Finset Vertex)
    (hL : left ⊆ whole) (hR : right ⊆ whole)
    (leftPorts rightPorts : Set Vertex) (span q : ℝ) (hq : 0 < q ∧ q < 1) (U : ℕ)
    (inputs : Finset (Triple whole))
    (joins : ∀ w : inputs,
      RectangleJoin hL hR (Adaptive.extendFilling whole w.val.1)
        w.val.2.2.2 w.val.2.1 w.val.2.2.1 span)
    (hStarts : ∀ w ∈ inputs, w.2.1.dart.tail ∈ leftPorts ∧ w.2.2.1.dart.tail ∈ rightPorts)
    (hCap : ∀ w ∈ inputs, longCount whole Set.univ span (Adaptive.extendFilling whole w.1) ≤ U) :
    (∑ w ∈ inputs, fillingWeight whole q hq w.1) ≤
      (8 : ℝ≥0∞) * finiteEnergy q ^ 2 * (((2*(U+4))^2 : ℕ) : ℝ≥0∞) *
        ∑ f : Filling whole, ((crossingStarts whole leftPorts rightPorts
          (Adaptive.extendFilling whole f)).card : ℝ≥0∞) * fillingWeight whole q hq f := by
  let fill := Adaptive.extendFilling whole
  let out (w : inputs) : Filling whole := fun v ↦ (joins w).output v.val
  let record (w : inputs) : Triple whole :=
    (out w,w.val.2.1,w.val.2.2.2,otherEnd w.val.2.2.2 (fill w.val.1))
  let outputs := (Finset.univ : Finset inputs).image record
  have hOut (w : inputs) : fill (out w) = (joins w).output :=
    fill_two_switches w.val.1 _ _ _ _ (joins w).x_inside (joins w).y_inside
  have hFiber (t : Triple whole) :
      ((Finset.univ : Finset inputs).filter fun w ↦ record w = t).card ≤ 8 := by
    let B := rectangleDecoder hL hR t.2.2.1 t.2.2.2 t.2.1 (fill t.1)
    refine (Finset.card_le_card_of_injOn (fun w : inputs ↦ fill w.val.1) (t := B) ?_ ?_).trans
      (rectangleDecoder_card_le _ _ _ _ _ _)
    · intro w hw
      have he := (Finset.mem_filter.mp hw).2
      change fill w.val.1 ∈ rectangleDecoder hL hR t.2.2.1 t.2.2.2 t.2.1 (fill t.1)
      rw [← he]
      simpa only [record,hOut,RectangleJoin.output] using (joins w).inverse
    · intro w hw z hz hOld
      have hw' := (Finset.mem_filter.mp hw).2
      have hz' := (Finset.mem_filter.mp hz).2
      have hrec := hw'.trans hz'.symm
      have hnew : out w = out z := congrArg Prod.fst hrec
      have hleft : w.val.2.1 = z.val.2.1 := congrArg (fun t ↦ t.2.1) hrec
      have hvert : w.val.2.2.2 = z.val.2.2.2 := congrArg (fun t ↦ t.2.2.1) hrec
      have hR (w : inputs) : otherEnd w.val.2.1 (fill (out w)) = w.val.2.2.1 := by
        rw [hOut]
        exact (joins w).joined
      have hright : w.val.2.2.1 = z.val.2.2.1 := by
        rw [← hR w, ← hR z, hnew, hleft]
      exact Subtype.ext (Prod.ext (fill_injective _ hOld) (Prod.ext hleft (Prod.ext hright hvert)))
  have hw := sum_patternCylinder_le_of_bounded_preimages q hq whole
    (fun w : inputs ↦ {(joins w).x,(joins w).y}) Finset.univ outputs record
    (fun w ↦ fill w.val.1) (fun t ↦ fill t.1) 2 8
    (fun w hw ↦ Finset.mem_image_of_mem record hw)
    (fun w _ x hx ↦ by
      rcases Finset.mem_insert.mp hx with h | h
      · exact h ▸ (joins w).x_inside
      · exact Finset.mem_singleton.mp h ▸ (joins w).y_inside)
    (fun w _ ↦ (Finset.card_insert_le _ _).trans (by simp))
    (fun w _ x hx ↦ by
      change fill w.val.1 x = fill (out w) x
      rw [hOut,RectangleJoin.output, switch_eq_of_ne _ _ _ _ (fun h ↦ hx (by simp [h])),
        switch_eq_of_ne _ _ _ _ (fun h ↦ hx (by simp [h]))])
    (fun t _ ↦ hFiber t)
  change (∑ w : inputs, fillingWeight whole q hq w.val.1) ≤
    8 * finiteEnergy q ^ 2 * ∑ t ∈ outputs, fillingWeight whole q hq t.1 at hw
  rw [Finset.sum_coe_sort inputs (fun w : Triple whole ↦ fillingWeight whole q hq w.1)] at hw
  let records := (Finset.univ : Finset (Filling whole × CutStub whole)).filter fun t ↦
    t.2 ∈ crossingStarts whole leftPorts rightPorts (fill t.1)
  let project (t : Triple whole) : Filling whole × CutStub whole := (t.1,t.2.1)
  have hproj (t) (ht : t ∈ outputs) : project t ∈ records := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hl,hr⟩ := hStarts _ w.property
    have he : AxialSeed.terminalExit (fill (out w)) w.val.2.1 = w.val.2.2.1.dart.tail := by
      rw [hOut,← otherEnd_tail]
      exact congrArg (fun a ↦ a.dart.tail) (joins w).joined
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,⟨hl,he.symm ▸ hr⟩⟩⟩
  have hLeftovers (t) (ht : t ∈ outputs) :
      t.2.2 ∈ (longStarts whole span (fill t.1)).product (longStarts whole span (fill t.1)) ∧
      longCount whole Set.univ span (fill t.1) ≤ U+4 := by
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ht
    change (w.val.2.2.2,otherEnd w.val.2.2.2 (fill w.val.1)) ∈
      (longStarts whole span (fill (out w))).product (longStarts whole span (fill (out w))) ∧ _
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩,?_⟩
    · rw [hOut]
      exact (joins w).top_long
    · rw [hOut]
      exact (joins w).bottom_long
    · simpa only [record,hOut] using (joins w).cap U (hCap _ w.property)
  have hReturnCap (p : Filling whole × CutStub whole) :
      (outputs.filter fun t ↦ project t = p).card ≤ (2*(U+4))^2 := by
    let F := outputs.filter fun t ↦ project t = p
    by_cases hF : F.Nonempty
    · obtain ⟨t,ht⟩ := hF
      obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
      let L := longStarts whole span (fill p.1)
      have hLong : longCount whole Set.univ span (fill p.1) ≤ U+4 :=
        congrArg Prod.fst he ▸ (hLeftovers _ ht).2
      calc
        F.card ≤ (L.product L).card := by
          apply Finset.card_le_card_of_injOn (fun t ↦ t.2.2)
          · intro t ht
            obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
            have hf : t.1 = p.1 := congrArg Prod.fst he
            change t.2.2 ∈ (longStarts whole span (fill p.1)).product (longStarts whole span (fill p.1))
            rw [← hf]
            exact (hLeftovers _ ht).1
          · intro t ht t' ht' he
            have he' := (Finset.mem_filter.mp ht).2.trans ((Finset.mem_filter.mp ht').2.symm)
            exact Prod.ext (congrArg (fun z : Filling whole × CutStub whole ↦ z.1) he')
              (Prod.ext (congrArg (fun z : Filling whole × CutStub whole ↦ z.2) he') he)
        _ = (2*longCount whole Set.univ span (fill p.1))^2 := by
          have hcard : L.card = 2*longCount whole Set.univ span (fill p.1) := longStarts_card _ _ _
          change (L ×ˢ L).card = _
          rw [Finset.card_product L L,hcard,pow_two]
        _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hLong) _
    · simp [F,Finset.not_nonempty_iff_eq_empty.mp hF]
  have hr := sum_le_of_bounded_preimages outputs records project
    (fun t ↦ fillingWeight whole q hq t.1) (fun p ↦ fillingWeight whole q hq p.1)
    1 ((2*(U+4))^2) hproj (fun _ _ ↦ by simp [project]) (fun p _ ↦ hReturnCap p)
  have hR : ∑ t ∈ records, fillingWeight whole q hq t.1 =
      ∑ f : Filling whole, ((crossingStarts whole leftPorts rightPorts (fill f)).card : ℝ≥0∞) *
        fillingWeight whole q hq f := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun t (_ : t ∈ records) ↦ Finset.mem_univ t.1)
      (fun t ↦ fillingWeight whole q hq t.1)]
    apply Finset.sum_congr rfl
    intro f _
    have he : records.filter (fun t ↦ t.1 = f) =
        (crossingStarts whole leftPorts rightPorts (fill f)).image (Prod.mk f) := by
      ext ⟨g,a⟩
      simp only [records,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Prod.mk.injEq]
      constructor
      · rintro ⟨ha,rfl⟩
        exact ⟨a,ha,rfl,rfl⟩
      · rintro ⟨b,hb,rfl,rfl⟩
        exact ⟨hb,rfl⟩
    rw [he,Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    simp
  rw [mul_one,hR] at hr
  exact hw.trans (by rw [mul_assoc (8 * finiteEnergy q ^ 2)]; exact mul_le_mul' le_rfl hr)

end Lorentz.RectangleElongation

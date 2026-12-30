module

public import Lorentz.RetentionMeasuredCrossing

@[expose] public section

namespace Lorentz.UniqueRay

open Geometry Function
open scoped Classical

theorem finite_sum_cases_support {α β A : Type*} [Zero A] (F : α ⊕ β → A)
    (hl : (support fun x => F (.inl x)).Finite)
    (hr : (support fun x => F (.inr x)).Finite) : (support F).Finite := by
  apply ((hl.image Sum.inl).union (hr.image Sum.inr)).subset
  rintro (x | x) hx
  · exact Or.inl ⟨x,hx,rfl⟩
  · exact Or.inr ⟨x,hx,rfl⟩

theorem finsum_sum_cases {α β A : Type*} [AddCommMonoid A] (F : α ⊕ β → A)
    (hF : (support F).Finite) :
    (∑ᶠ x, F x) = (∑ᶠ x, F (.inl x)) + ∑ᶠ x, F (.inr x) := by
  have hd : Disjoint (Set.range (Sum.inl : α → α ⊕ β))
      (Set.range (Sum.inr : β → α ⊕ β)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    cases h
  have hu : Set.range (Sum.inl : α → α ⊕ β) ∪ Set.range (Sum.inr : β → α ⊕ β) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (x | x)
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨x,rfl⟩
  rw [← finsum_mem_range Sum.inl_injective, ← finsum_mem_range Sum.inr_injective,
    ← finsum_mem_union' hd (hF.inter_of_right _) (hF.inter_of_right _),hu,finsum_mem_univ]

theorem finite_cut_contour_support {ω : Config} {e : Dart} (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (f : Vertex)
    (hC : (support fun C : PhysicalContour ω => C.trail.index f).Finite)
    (hP : (support fun j => (R.past.gapTrail hb j).index f).Finite)
    (hM : (support fun j => (R.future.gapTrail
      (CutRetentions.reverse_orbit_bond_injective hb) j).index f).Finite) :
    (support fun c => (R.contours hb c).index f).Finite := by
  apply finite_sum_cases_support
  · exact hC
  · let L := fun j : Bool × ℕ => (R.omittedTrail hb j).index f
    change (support L).Finite
    apply ((hP.image (false, ·)).union (hM.image (true, ·))).subset
    rintro ⟨b,j⟩ hj
    cases b
    · exact Or.inl ⟨j,hj,rfl⟩
    · exact Or.inr ⟨j,hj,rfl⟩

theorem GoodRetainedPair.finite_contours {code : Dart ↪ ℕ} {ω : Config} {e : Dart}
    {p m : ℕ → ℤ} (h : GoodRetainedPair code ω e p m)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (f : Vertex) :
    (support fun c => (h.cuts.contours hb c).index f).Finite := by
  apply finite_cut_contour_support _ hb _ (finite_physicalContour_index_support (h.physical_support f))
  · simpa only [omittedIndex_compat,GoodRetainedPair.cuts] using h.past_support f
  · simpa only [omittedIndex_compat,GoodRetainedPair.cuts] using h.future_support f

theorem GoodRetainedPair.lastRayContourTerm_finsum_compat
    {code : Dart ↪ ℕ} {ω : Config} {e : Dart} {p m : ℕ → ℤ}
    (h : GoodRetainedPair code ω e p m)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (f : Vertex) :
    (∑ᶠ i, lastRayContourTerm code ω e p m f i) =
      ∑ᶠ c, (h.cuts.contours hb c).index f := by
  let F := lastRayContourTerm code ω e p m f
  have hi : (support fun x : ℕ ⊕ ℕ => F (.inr x)).Finite :=
    finite_sum_cases_support _ (h.past_support f) (h.future_support f)
  rw [finsum_sum_cases F (finite_sum_cases_support F (h.physical_support f) hi),
    finsum_sum_cases (fun x : ℕ ⊕ ℕ => F (.inr x)) hi,
    h.cuts.contour_sum_decompose hb f (h.finite_contours hb f)]
  change (∑ᶠ d, physicalCircuitIndex code ω d f) + ((∑ᶠ j, pastOmittedIndex e p ω f j) +
      ∑ᶠ j, pastOmittedIndex e.reverse m ω f j) = _
  rw [physicalCircuitIndex_finsum_compat]
  simp only [PastRetention.omittedIndex, omittedIndex_compat]
  change _ = _ + ((∑ᶠ j, pastOmittedIndex e.reverse m ω f j) + ∑ᶠ j, pastOmittedIndex e p ω f j)
  rw [add_comm (∑ᶠ j, pastOmittedIndex e p ω f j)]

theorem checkerboard_eq_retentionBitSign (f : Vertex) :
    checkerboard f = retentionBitSign (faceCheckerBit f) := by
  unfold checkerboard retentionBitSign faceCheckerBit
  apply if_congr _ rfl rfl
  rw [even_iff_two_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

theorem retentionBitSign_add (a b : ZMod 2) :
    retentionBitSign (a+b) = retentionBitSign a * retentionBitSign b := by
  have h : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with rfl | rfl
  · simp [retentionBitSign]
  · rw [retentionBitSign_add_one]
    have hn : (1 : ZMod 2) ≠ 0 := by decide
    simp [retentionBitSign,hn]

theorem GoodRetainedPair.retainedContourSign_eq_physicalSign
    {code : Dart ↪ ℕ} {ω : Config} {e : Dart} {p m : ℕ → ℤ}
    (h : GoodRetainedPair code ω e p m) (he : ¬ Periodic ω e) :
    retainedContourSign code ω e p m =
      retentionBitSign (h.cuts.physicalRetentionSignBit (orbit_bond_injective he)) := by
  unfold retainedContourSign
  rw [checkerboard_eq_retentionBitSign, h.lastRayContourTerm_finsum_compat (orbit_bond_injective he)]
  have hc := retainedCrossTerm_finsum_compat h.cuts he
  change (∑ᶠ ij, retainedCrossTerm ω e p m ij) = _ at hc
  rw [hc, ← closedTrail_leftDualFace_eq_leftFace]
  unfold CutRetentions.physicalRetentionSignBit retentionSignBit
  rw [add_assoc, retentionBitSign_add]
  rfl

theorem fullHalfVertices_reverse_subset {ω : Config} {e : Dart} :
    fullHalfVertices ω e.reverse ⊆ insert e.tail (futureVertices ω e 1) := by
  rintro x ⟨i,hi,hx | hx⟩
  · right
    exact ⟨1-i,by omega, (by
      have h := reverse_visit_vertex ω e (1-i)
      rw [sub_sub_cancel] at h
      exact h.symm.trans hx.symm)⟩
  · have hr := orbit_reverse_geometry ω e (-i)
    rw [neg_neg] at hr
    have htail : x = (orbit ω e (-i)).tail := by
      rw [hx, ← hr]
      simp
    by_cases h₀ : i = 0
    · left
      simpa [h₀,orbit] using htail
    · exact Or.inr ⟨-i,by omega,htail.symm⟩

theorem finite_outward_contacts_of_tail_contacts {ω : Config} {e : Dart}
    (P : PastRetention ω e)
    (h : ∃ U : Finset Vertex, ∀ j,
      (orbit ω e (P.time j)).tail ∈ futureVertices ω e 1 →
      (orbit ω e (P.time j)).tail ∈ U) :
    ∃ U : Finset Vertex, ∀ j, (P.outward j).tail ∈ fullHalfVertices ω e.reverse →
      (P.outward j).tail ∈ U := by
  obtain ⟨U, hU⟩ := h
  refine ⟨insert e.head (insert e.tail U), ?_⟩
  intro j hj
  cases j with
  | zero =>
    simp [PastRetention.outward,P.zero,orbit,Dart.reverse]
  | succ j =>
    change (orbit ω e (P.time (j+1))).head ∈ _ at hj ⊢
    rw [P.joined] at hj ⊢
    rcases fullHalfVertices_reverse_subset hj with he | hF
    · exact Finset.mem_insert_of_mem (by simp only [Finset.mem_insert]; exact Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hU j hF))

theorem GoodRetainedPair.retainedContourSign_independent
    {code₁ code₂ : Dart ↪ ℕ} {ω : Config} {e : Dart} {p m p' m' : ℕ → ℤ}
    (h : GoodRetainedPair code₁ ω e p m) (h' : GoodRetainedPair code₂ ω e p' m')
    (he : ¬ Periodic ω e) :
    retainedContourSign code₁ ω e p m = retainedContourSign code₂ ω e p' m' := by
  rw [h.retainedContourSign_eq_physicalSign he,h'.retainedContourSign_eq_physicalSign he]
  apply congrArg retentionBitSign
  obtain ⟨U,hU⟩ := finite_outward_contacts_of_tail_contacts h.cuts.past h.past_contacts
  obtain ⟨V,hV⟩ := finite_outward_contacts_of_tail_contacts h'.cuts.future h'.future_contacts
  have hrev : ¬ Periodic ω e.reverse := (periodic_reverse ω e).not.mpr he
  exact h.cuts.physicalRetentionSignBit_independent h'.cuts (orbit_bond_injective he)
    (orbit_visit_cap he) U V (finite_orbit_visits he) (finite_orbit_visits hrev)
    hU (by simpa using hV) (h.finite_contours _ _) (h'.finite_contours _ _)

end Lorentz.UniqueRay

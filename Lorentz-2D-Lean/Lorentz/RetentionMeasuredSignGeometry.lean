module

public import Lorentz.RetentionMeasuredAdvance
public import Lorentz.RetentionMeasuredTranslation

@[expose] public section

namespace Lorentz.UniqueRay

open Function Geometry
open scoped Classical

private theorem rebaseRetention_time {ω : Config} {a b : Dart} (h : a = b)
    (P : PastRetention ω a) : (h ▸ P : PastRetention ω b).time = P.time := by
  subst b
  rfl

private theorem gapIndex_translate_rebase (ω : Config) (v : Vertex) (e : Dart)
    (P : PastRetention (translateConfig v ω) e)
    (hb : Injective fun i : ℤ => (orbit (translateConfig v ω) e i).bond)
    {d : Dart} (hd : e.translate v = d)
    (hb' : Injective fun i : ℤ => (orbit ω d i).bond) (f : Vertex) (j : ℕ) :
    ((hd ▸ translateRetention ω v e P : PastRetention ω d).gapTrail hb' j).index (f+v) =
      (P.gapTrail hb j).index f := by
  subst d
  exact gapIndex_translate ω v e P hb hb' f j

private theorem translateCuts_retainedTime (ω : Config) (v : Vertex) (e : Dart)
    (R : CutRetentions (translateConfig v ω) e) :
    {i | (translateCuts ω v e R).retainedTime i} = {i | R.retainedTime i} := by
  ext i
  change (_ ∨ (translated_dart_reverse v e ▸ translateRetention ω v e.reverse R.future :
    PastRetention ω (e.translate v).reverse).kept (-i)) ↔ _
  unfold PastRetention.kept
  rw [rebaseRetention_time]
  rfl

private theorem translate_past_contacts (ω : Config) (v : Vertex) (e : Dart)
    (P : PastRetention (translateConfig v ω) e)
    (h : ∃ U : Finset Vertex, ∀ j, (orbit (translateConfig v ω) e (P.time j)).tail ∈
      futureVertices (translateConfig v ω) e 1 →
      (orbit (translateConfig v ω) e (P.time j)).tail ∈ U) :
    ∃ U : Finset Vertex, ∀ j, (orbit ω (e.translate v) ((translateRetention ω v e P).time j)).tail ∈
      futureVertices ω (e.translate v) 1 →
      (orbit ω (e.translate v) ((translateRetention ω v e P).time j)).tail ∈ U := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U.image (· + v),?_⟩
  intro j hj
  change (orbit ω (e.translate v) (P.time j)).tail ∈ futureVertices ω (e.translate v) 1 at hj
  change (orbit ω (e.translate v) (P.time j)).tail ∈ U.image (· + v)
  obtain ⟨i,hi,hEq⟩ := hj
  have ht (t : ℤ) : (orbit (translateConfig v ω) e t).tail + v =
      (orbit ω (e.translate v) t).tail := congrArg Dart.tail (orbit_translate_commute ω e v t)
  have h' : (orbit (translateConfig v ω) e (P.time j)).tail ∈
      futureVertices (translateConfig v ω) e 1 :=
    ⟨i,hi,add_right_cancel ((ht i).trans (hEq.trans (ht (P.time j)).symm))⟩
  exact Finset.mem_image.mpr ⟨_,hU j h',ht _⟩

private theorem faceCheckerBit_unit (u : Direction) (f : Vertex) :
    faceCheckerBit (f+u.step) = faceCheckerBit f + 1 := by
  rcases f with ⟨x,y⟩
  cases u <;> simp [faceCheckerBit,Direction.step,Int.cast_add,Int.cast_neg] <;> ring_nf

private theorem translated_physicalSign_unit (ω : Config) (e : Dart) (u : Direction)
    (R : CutRetentions (translateConfig u.step ω) e)
    (hb : Injective fun i : ℤ => (orbit (translateConfig u.step ω) e i).bond)
    (hb' : Injective fun i : ℤ => (orbit ω (e.translate u.step) i).bond)
    (hR : (support fun c => (R.contours hb c).index (leftDualFace e)).Finite)
    (hS : (support fun c => ((translateCuts ω u.step e R).contours hb' c).index
      (leftDualFace (e.translate u.step))).Finite) :
    (translateCuts ω u.step e R).physicalRetentionSignBit hb' = R.physicalRetentionSignBit hb + 1 := by
  let S := translateCuts ω u.step e R
  let f := leftDualFace e
  have hP : S.past.omittedIndex hb' (f+u.step) = R.past.omittedIndex hb f := by
    unfold PastRetention.omittedIndex
    apply congrArg finsum
    funext j
    exact gapIndex_translate ω u.step e R.past hb hb' f j
  have hM : S.future.omittedIndex (CutRetentions.reverse_orbit_bond_injective hb') (f+u.step) =
      R.future.omittedIndex (CutRetentions.reverse_orbit_bond_injective hb) f := by
    unfold PastRetention.omittedIndex
    apply congrArg finsum
    funext j
    exact gapIndex_translate_rebase ω u.step e.reverse R.future
      (CutRetentions.reverse_orbit_bond_injective hb) (translated_dart_reverse u.step e).symm
      (CutRetentions.reverse_orbit_bond_injective hb') f j
  have hcross : RetainedCrossing ω (e.translate u.step) {i | S.retainedTime i} =
      RetainedCrossing (translateConfig u.step ω) e {i | R.retainedTime i} := by
    rw [translateCuts_retainedTime]
    funext z
    exact propext (retainedCrossing_translate ω e u.step {i | R.retainedTime i} z).symm
  change S.physicalRetentionSignBit hb' = _
  unfold CutRetentions.physicalRetentionSignBit retentionSignBit
  rw [S.contour_sum_decompose hb' _ hS, R.contour_sum_decompose hb _ hR,
    translated_leftDualFace,hcross,hP,hM,physicalContour_index_translate,faceCheckerBit_unit]
  abel

theorem GoodRetainedPair.retainedContourSign_translate_unit
    {code : Dart ↪ ℕ} {ω : Config} {e : Dart} {u : Direction} {p m p' m' : ℕ → ℤ}
    (he : ¬ Periodic ω (e.translate u.step))
    (h : GoodRetainedPair code ω (e.translate u.step) p m)
    (h' : GoodRetainedPair code (translateConfig u.step ω) e p' m') :
    retainedContourSign code (translateConfig u.step ω) e p' m' =
      -retainedContourSign code ω (e.translate u.step) p m := by
  let v := u.step
  let E := e.translate v
  let R := h'.cuts
  let S := translateCuts ω v e R
  have hrev : ¬ Periodic ω E.reverse := (periodic_reverse ω E).not.mpr he
  have htr : ¬ Periodic (translateConfig v ω) e := (periodic_translate_iff ω e v).not.mpr he
  let hb := orbit_bond_injective htr
  let hb' := orbit_bond_injective he
  let f := leftDualFace e
  have hf : leftDualFace E = f+v := translated_leftDualFace v e
  have hC : (support fun C : PhysicalContour ω => C.trail.index (f+v)).Finite :=
    finite_physicalContour_index_support (h.physical_support (f+v))
  have hP : (support fun j => (S.past.gapTrail hb' j).index (f+v)).Finite := by
    have hF : (fun j => (S.past.gapTrail hb' j).index (f+v)) =
        pastOmittedIndex e p' (translateConfig v ω) f := by
      funext j
      rw [show (S.past.gapTrail hb' j).index (f+v) = (R.past.gapTrail hb j).index f from
        gapIndex_translate ω v e R.past hb hb' f j,omittedIndex_compat]
      rfl
    rw [hF]
    exact h'.past_support f
  have hM : (support fun j => (S.future.gapTrail
      (CutRetentions.reverse_orbit_bond_injective hb') j).index (f+v)).Finite := by
    have hF : (fun j => (S.future.gapTrail (CutRetentions.reverse_orbit_bond_injective hb') j).index (f+v)) =
        pastOmittedIndex e.reverse m' (translateConfig v ω) f := by
      funext j
      have hG := gapIndex_translate_rebase ω v e.reverse R.future
        (CutRetentions.reverse_orbit_bond_injective hb) (translated_dart_reverse v e).symm
        (CutRetentions.reverse_orbit_bond_injective hb') f j
      change (S.future.gapTrail (CutRetentions.reverse_orbit_bond_injective hb') j).index (f+v) =
        (R.future.gapTrail (CutRetentions.reverse_orbit_bond_injective hb) j).index f at hG
      rw [hG,omittedIndex_compat]
      rfl
    rw [hF]
    exact h'.future_support f
  have hS : (support fun c => (S.contours hb' c).index (leftDualFace E)).Finite := by
    rw [hf]
    exact finite_cut_contour_support S hb' _ hC hP hM
  obtain ⟨U,hU⟩ := finite_outward_contacts_of_tail_contacts S.past
    (translate_past_contacts ω v e R.past h'.past_contacts)
  obtain ⟨V,hV⟩ := finite_outward_contacts_of_tail_contacts h.cuts.future h.future_contacts
  have hEq := S.physicalRetentionSignBit_independent h.cuts hb' (orbit_visit_cap he) U V
    (finite_orbit_visits he) (finite_orbit_visits hrev) hU (by simpa using hV)
    hS (h.finite_contours _ _)
  have hT : S.physicalRetentionSignBit hb' = R.physicalRetentionSignBit hb + 1 :=
    translated_physicalSign_unit ω e u R hb hb' (h'.finite_contours hb _) hS
  have hbit : R.physicalRetentionSignBit hb = h.cuts.physicalRetentionSignBit hb' + 1 := by
    rw [← hEq,hT,add_assoc,zmodTwo_add_self,add_zero]
  rw [h'.retainedContourSign_eq_physicalSign htr,h.retainedContourSign_eq_physicalSign he,
    hbit,retentionBitSign_add_one]

/-- The two comparisons used by the measured sign on the particle space. -/
theorem actualRetainedSignGeometry (code : Dart ↪ ℕ) : RetainedSignGeometry code where
  advance _ _ _ _ _ _ hu he h h' := h.retainedContourSign_advance hu he h'
  recenter ω e p m p' m' hroot _ he h h' := by
    let next := successor ω e
    let r : Dart := ⟨0,next.direction⟩
    have hn : ¬ Periodic ω next := (periodic_orbit_iff ω e 1).not.mpr he
    have hv : e.head = e.direction.step := by
      change e.tail + e.direction.step = e.direction.step
      rw [hroot,zero_add]
    have hnext : r.translate e.direction.step = next := by
      apply Dart.ext
      · change 0 + e.direction.step = next.tail
        rw [zero_add,← hv,← successor_tail]
      · rfl
    have hgood : GoodRetainedPair code ω (r.translate e.direction.step) p m := by
      rwa [hnext]
    have hgood' : GoodRetainedPair code (translateConfig e.direction.step ω) r p' m' := by
      rwa [← hv]
    have hsurv : ¬ Periodic ω (r.translate e.direction.step) := by rwa [hnext]
    have ht := hgood.retainedContourSign_translate_unit hsurv hgood'
    rw [hnext,← hv] at ht
    exact ht

end Lorentz.UniqueRay

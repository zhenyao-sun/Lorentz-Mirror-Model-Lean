module

public import Lorentz.Transport.ContactMultiplicity
public import Lorentz.Transport.DepthEntry

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Geometry Network Network.ExposedWire Network.PhysicalEnergy MeasureTheory
open scoped Classical ENNReal

/-- Truncate the rounded support cut at the opposite side of a slab.
An insertion of the chosen scale can be scored without rereading
active pairings in the other slabs. -/
def transportDepthSlab (r v : ℕ) (j : Fin 256) (k : ℤ) : Finset Vertex :=
  (transportCutAtIndex r v j k).filter fun y ↦ y.2 ≤ k * (transportRouteUnit v j : ℤ) + 3 * (2 : ℤ)^v

noncomputable def transportSlabDepth (v : ℕ) (j : Fin 256) (k : ℤ) : CutLine :=
  halfIntegerCut .vertical (k * (transportRouteUnit v j : ℤ) + 12 * (transportRouteUnit v j : ℤ))

theorem transportDepthSlab_overlap_le (r v : ℕ) (hv : 530 ≤ v) (j : Fin 256)
    (rows : Finset ℤ) (y : Vertex) :
    (rows.filter fun k ↦ y ∈ transportDepthSlab r v j k).card ≤ transportLineBound := by
  have hs : 0 < (transportRouteUnit v j : ℝ) := by
    rw [transportRouteUnit_eq v j hv]
    push_cast
    positivity
  apply le_trans (Finset.card_le_card _) (transportMarkedLines_card_le v hv j y)
  intro k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ((Finset.mem_filter.mp hk).2)
  have hlo := (Finset.mem_filter.mp h₁).2
  unfold transportMarkedLines
  rw [mem_insertionLineIndices_iff hs,zero_add,abs_le]
  have hA : (k : ℝ) * transportRouteUnit v j < y.2 := by exact_mod_cast hlo
  have hB : (y.2 : ℝ) ≤ (k : ℝ) * transportRouteUnit v j + 3 * (2 : ℝ)^v := by exact_mod_cast h₂
  exact ⟨by linarith [show 0 ≤ (3 : ℝ) * 2^v by positivity], by linarith⟩

theorem depthCutFamily_headCost_sum_le {J : Type*} (inside active : Finset Vertex)
    (rows : Finset J) (cut : J → Finset Vertex) (K : ℕ)
    (hcover : ∀ y, (rows.filter fun k ↦ y ∈ cut k).card ≤ K)
    (cost : Vertex → ℝ) (hcost : ∀ y, 0 ≤ cost y) :
    (∑ k ∈ rows, ∑ y ∈ inside ∩ active ∩ cut k, cost y) ≤
      K * ∑ y ∈ inside ∩ active, cost y := by
  have he (k : J) : (∑ y ∈ inside ∩ active ∩ cut k, cost y) =
      ∑ y ∈ inside ∩ active, if y ∈ cut k then cost y else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  simp_rw [he]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcover y)
    (hcost y)

theorem transportDepthSlabs_headCost_sum_le (inside active : Finset Vertex)
    (r v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (rows : Finset ℤ)
    (cost : Vertex → ℝ) (hcost : ∀ y, 0 ≤ cost y) :
    (∑ k ∈ rows, ∑ y ∈ inside ∩ active ∩ transportDepthSlab r v j k, cost y) ≤
      transportLineBound * ∑ y ∈ inside ∩ active, cost y :=
  depthCutFamily_headCost_sum_le inside active rows (transportDepthSlab r v j) transportLineBound
    (transportDepthSlab_overlap_le r v hv j rows) cost hcost

set_option maxHeartbeats 400000 in
/-- Sum the conditional depth-score bounds over all rounded slabs of a
fixed scale and unit. The cost is the local head charge times the
actual bounded slab overlap, independent of the number of rows. -/
theorem transportDepthSlabs_expectation_le {inside active : Finset Vertex}
    (geo : Geometry) (axis : Bool) (base : Config) (region : Set Point)
    (r v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (rows : Finset ℤ) (n : ℕ) :
    let u := minimizer (inside := inside) (active := active) geo axis base
    let score (k : ℤ) (color : ExposedVertex inside active → Fin 3) :=
      ∑ a : CutStub (transportDepthSlab r v j k),
        (depthScoreChargeAt base (transportDepthSlab r v j k) (fun w ↦ u (.inl w)) n
          (physicalDepthColorEntry a (transportSlabDepth v j k) region base color) color).score
    (∑ k ∈ rows, (∑ color, score k color) / (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ)) ≤
      300 * transportLineBound * ((2 + (n : ℝ) * geo.weak / 4) *
        D (inside := inside) (active := active) geo base) := by
  intro u score
  let cost := physicalDepthHeadCost (inside := inside) (active := active) geo base n
  have hcost (k : ℤ) :
      (∑ color, score k color) / (Fintype.card (ExposedVertex inside active → Fin 3) : ℝ) ≤
        300 * ∑ y ∈ inside ∩ active ∩ transportDepthSlab r v j k, cost y :=
    physicalDepthAllEntries_local_expectation_le geo axis (transportDepthSlab r v j k)
      (transportSlabDepth v j k) region base n
  have hsum := transportDepthSlabs_headCost_sum_le inside active r v hv j rows cost
    (physicalDepthHeadCost_nonneg geo base n)
  calc
    _ ≤ ∑ k ∈ rows, 300 * ∑ y ∈ inside ∩ active ∩ transportDepthSlab r v j k, cost y :=
      Finset.sum_le_sum (fun k _ ↦ hcost k)
    _ = 300 * (∑ k ∈ rows, ∑ y ∈ inside ∩ active ∩ transportDepthSlab r v j k, cost y) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      have hglobal := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo base n
      have hab := hsum.trans (mul_le_mul_of_nonneg_left hglobal (Nat.cast_nonneg transportLineBound))
      have h := mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 300)
      simpa only [mul_assoc] using h

/-- The whole rounded slab catalog is charged on a single actual
completed exposure record. Recombination uses its joint physical
and clock law, and the multiplicity is independent of the row count. -/
theorem transportDepthSlabs_record_expected_le {ι : Type*} [Fintype ι] {inside active : Finset Vertex}
    (geo : Geometry) (axis : Bool) (region : Set Point)
    (r v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (rows : Finset ℤ) (n : ℕ)
    (R : FreshExposureRecord ι) (hhidden : R.nominal.hidden = inside ∩ active)
    (q : ℝ) (hq : 0 < q ∧ q < 1) (c : ℝ≥0∞)
    (hcap : ∀ (x : R.nominal.sites → Pairing) i,
      (∑ y ∈ (R.nominal.tile i).sites,
        (R.nominal.tile i).siteMass q c (fill R.nominal.sites R.exterior x) y) ≤ 1) :
    let μ := R.law q hq c hcap
    (∑ k ∈ rows, ∫ z, physicalDepthRecordScore geo axis (transportDepthSlab r v j k)
      (transportSlabDepth v j k) region R hhidden n (R.readHidden z.1) ∂μ.restrict R.event) ≤
      (μ R.event).toReal * (300 * transportLineBound * ((2 + (n : ℝ) * geo.weak / 4) *
        D (inside := inside) (active := active) geo R.test.field)) := by
  intro μ
  let cost := physicalDepthHeadCost (inside := inside) (active := active) geo R.test.field n
  have hsum := transportDepthSlabs_headCost_sum_le inside active r v hv j rows cost
    (physicalDepthHeadCost_nonneg geo R.test.field n)
  calc
    _ ≤ ∑ k ∈ rows, (μ R.event).toReal * (300 * ∑ y ∈ inside ∩ active ∩ transportDepthSlab r v j k, cost y) :=
      Finset.sum_le_sum (fun k _ ↦ physicalDepthRecord_output_local_expected_le geo axis _ _ region
        R hhidden n q hq c hcap)
    _ = (μ R.event).toReal * (300 * ∑ k ∈ rows, ∑ y ∈ inside ∩ active ∩ transportDepthSlab r v j k, cost y) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      have hglobal := physicalDepthHeadCost_sum_active_le (inside := inside) (active := active) geo R.test.field n
      have hb := hsum.trans (mul_le_mul_of_nonneg_left hglobal (Nat.cast_nonneg transportLineBound))
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem transportSlabDepth_eq (v : ℕ) (j : Fin 256) (k : ℤ) :
    (transportSlabDepth v j k).level =
      (k : ℝ) * transportRouteUnit v j + 12 * transportRouteUnit v j + 1/2 := by
  unfold transportSlabDepth halfIntegerCut
  push_cast
  ring

/-- Restricting a cut does not alter a terminal trace when every
arrival before its outward dart lies in the smaller window. -/
theorem restrictCutStub_same_trace {inside cut : Finset Vertex} (hsub : inside ⊆ cut)
    (a : CutStub cut) (ω : Config)
    (hbefore : ∀ e ∈ (a.trace ω).dropLast, e.head ∈ inside) :
    ∃ b : CutStub inside, b.dart = a.dart ∧ b.trace ω = a.trace ω := by
  have hp : 0 < ((a.trace ω).dropLast).length := by
    rw [List.length_dropLast,CutStub.trace_length,Nat.add_sub_cancel]
    exact a.exitIndex_pos ω
  have hd : a.dart ∈ (a.trace ω).dropLast := by
    apply List.mem_iff_getElem.mpr
    refine ⟨0,hp,?_⟩
    rw [List.getElem_dropLast, a.trace_getElem]
    rfl
  let b : CutStub inside := ⟨a.dart, hbefore _ hd, fun h ↦ a.tail_outside (hsub h)⟩
  refine ⟨b,rfl,?_⟩
  symm
  apply eq_cutTrace_of_follows_exit b ω (a.trace ω) (terminal_head?_eq a ω) (a.trace_follows ω)
  · intro i hi
    have hi' : i < ((a.trace ω).dropLast).length := by rw [List.length_dropLast]; omega
    rw [← List.getElem_dropLast hi']
    exact hbefore _ (List.getElem_mem hi')
  · let e := (successor ω)^[a.exitIndex ω] a.dart
    have he : (a.trace ω).getLast? = some e := by
      rw [List.getLast?_eq_getElem?,a.trace_length,Nat.add_sub_cancel,
        List.getElem?_eq_getElem (by simp), a.trace_getElem]
    exact ⟨e,he ▸ Option.mem_some.mpr rfl, fun h ↦ a.head_exitIndex ω (hsub h)⟩

set_option maxHeartbeats 400000 in
/-- The completed output of a rounded return fits in the corresponding
depth slab. In particular it is still the same physical terminal trace
when the upper cut of that slab is installed. -/
theorem transportReturn_output_trace_in_slab (r v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (k : ℤ)
    (ω η : Config) (near : Vertex)
    (hrow : lowerSupportRow near.2 (transportRouteUnit v j) = k * (transportRouteUnit v j : ℤ))
    (R : LowerGridReturns (transportCutAtIndex r v j k) ω near (transportRouteUnit v j))
    (ret : R.returns) (pre C post : List Dart)
    (htrace : ret.val.trace η = pre ++ C ++ post)
    (hreturn : ∀ d ∈ pre ++ post, d ∈ ret.val.trace ω)
    (hcircuit : ∀ d ∈ C, (d.head.2 : ℝ) ≤ near.2 + 2 * (2 : ℝ)^v) :
    ∃ a : CutStub (transportDepthSlab r v j k), a.dart = ret.val.dart ∧ a.trace η = pre ++ C ++ post := by
  let s := transportRouteUnit v j
  have hs : 0 < s := by rw [show s = _ from transportRouteUnit_eq v j hv]; positivity
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsmall : 8 * (s : ℝ) ≤ (2 : ℝ)^v := by
    rw [show s = _ from transportRouteUnit_eq v j hv]
    push_cast
    rw [show (8 : ℝ) = 2^3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := j.isLt; omega)
  have hNear := (lowerSupportRow_margin near.2 s hs).2
  have hNearR : (near.2 : ℝ) ≤ (k : ℝ) * s + 2 * s := by
    have h := show (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) ≤ 2 * (s : ℝ) by exact_mod_cast hNear
    have hr := show (lowerSupportRow near.2 s : ℝ) = (k : ℝ) * s by exact_mod_cast hrow
    linarith only [h,hr]
  have hbefore (d : Dart) (hd : d ∈ (ret.val.trace η).dropLast) :
      d.head ∈ transportDepthSlab r v j k := by
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
    have hi' : i < ret.val.exitIndex η := by
      simpa only [List.length_dropLast,CutStub.trace_length,Nat.add_sub_cancel] using hi
    rw [List.getElem_dropLast, ret.val.trace_getElem] at he
    have hold : d.head ∈ transportCutAtIndex r v j k := he ▸ ret.val.head_before_exitIndex η hi'
    apply Finset.mem_filter.mpr
    refine ⟨hold,?_⟩
    have hin : d ∈ ret.val.trace η := List.mem_of_mem_dropLast hd
    rw [htrace,List.mem_append,List.mem_append] at hin
    have hR (hm : d ∈ pre ∨ d ∈ post) :
        (d.head.2 : ℝ) ≤ (k : ℝ) * s + 3 * (2 : ℝ)^v := by
      have h := transportReturn_vertex_row_le R ret d (hreturn d (List.mem_append.mpr hm)) d.head (Or.inr rfl)
      have hr := show (lowerSupportRow near.2 s : ℝ) = (k : ℝ) * s by exact_mod_cast hrow
      linarith only [h,hr,hsR,hsmall]
    have hbound : (d.head.2 : ℝ) ≤ (k : ℝ) * s + 3 * (2 : ℝ)^v := by
      rcases hin with (hm | hm) | hm
      · exact hR (Or.inl hm)
      · linarith only [hcircuit d hm,hNearR,hsmall,hsR]
      · exact hR (Or.inr hm)
    exact_mod_cast hbound
  obtain ⟨a,ha,ht⟩ := restrictCutStub_same_trace (Finset.filter_subset _ _) ret.val η hbefore
  exact ⟨a,ha,ht.trans htrace⟩

end Lorentz.Transport

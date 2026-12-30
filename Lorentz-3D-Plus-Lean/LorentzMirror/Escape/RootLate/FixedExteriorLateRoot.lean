import LorentzMirror.Escape.RootLate.LateRootSplit
import LorentzMirror.Escape.RootLate.LinkedMarkTail

open MeasureTheory
open scoped Classical ENNReal BigOperators

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

noncomputable def rootExteriorSplice (Q : LongRootBox d B) (η : MarkedEnvironment d) :
    MarkedEnvironment d :=
  fun z => if z ∈ gridRegion Q.low Q.sign B then η z else (true,Q.exterior z)

def fixedExteriorLateRoot (Q : LongRootBox d B) (p : ℝ) : Set (MarkedEnvironment d) :=
  {η | let ω := matchingField (rootExteriorSplice Q η)
    ∃ N, cutoff p < N ∧ stateAt ω Q.root N = Q.root ∧
      (∀ t, 0 < t → t < N → stateAt ω Q.root t ≠ Q.root) ∧
      ∀ t ≤ N, (stateAt ω Q.root t).1 ∈ Q.keep}

theorem linkedScheduledHit_history_full {region : Finset (Site d)}
    (L : ExteriorLinks ↥region d) (start : GridState region)
    (eligible : ℕ → Set (MarkedEnvironment d))
    (hel : ∀ j, linkedHistoryEvent L start j (eligible j)) (M i : ℕ) :
    linkedHistoryEvent L start M (linkedScheduledHit L start eligible M i) := by
  intro η ξ h
  simp only [linkedScheduledHit,Set.mem_iUnion]
  apply exists_congr
  intro j
  exact (((linkedScheduled_history L start eligible hel i j).mono_time j.isLt.le).inter
    ((linkedMarkAtNext_history L start j).mono_time j.isLt)) h

/-- Outer probability of a late circuit in a fixed exterior with
retained-arm scale data. All four terms come from the actual linked
exploration under the original product law on the interior. -/
theorem fixedExteriorLateRoot_le (Q : LongRootBox d B) (hd : 3 ≤ d)
    (hroot : Q.root = root (by omega : 0 < d)) {p : ℝ} (P : LongRootScale Q p)
    (M markCap E nLong : ℕ)
    (hradius : ∀ x : Site d, (∀ i, |x i| ≤ (cutoff p : ℤ)) → x ∈ gridRegion Q.low Q.sign B)
    (hH : 8*((2*d+4:ℕ):ℝ) ≤ Real.log (1/p)^2)
    (hlong : nLong*(2*LongRootScale.clock p) ≤ M)
    (hfit : (2*d+3)*seedScale p ≤ LongRootScale.clock p) (hhalf : 2*E ≤ seedScale p)
    (hshortCaps : ∀ a < M, a+cutoff p ≤ M → ∀ j < ⌊Real.log (1/p)^2/(4*((2*d+4:ℕ):ℝ))⌋₊,
        let W := (2*d+4)*seedScale p
        let U := ((a/W+1+j)*W+W)/B+5*d*markCap+3
        2*(U+markCap+2) ≤ seedScale p ∧
        (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E)
    (hlongCaps : ∀ j < nLong, let U := (j*(2*LongRootScale.clock p)+2*LongRootScale.clock p)/B+5*d*markCap+3
        2*(U+markCap+2) ≤ seedScale p ∧ U+(markCap+d+1)*d ≤ P.rowsCap ∧
        (markCap+1+U*(U+(markCap+1)*d))*Fintype.card (Port d) ≤ E) :
    let nShort := ⌊Real.log (1/p)^2/(4*((2*d+4:ℕ):ℝ))⌋₊
    let K := (M/B+5*d*markCap+3)*(d*markCap+1)*Fintype.card (Port d)+1
    Coefficient.markedEnvironmentLaw d p (fixedExteriorLateRoot Q p) ≤
      (1+ENNReal.ofReal p)^M/2^(markCap+1) +
      (ENNReal.ofReal (1-(seedSuccessFloor d/2)*(1-Real.exp (-1/2))))^nLong +
      (M : ℝ≥0∞)*(ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^nShort +
      (K : ℝ≥0∞)^2*(ENNReal.ofReal p)^2 := by
  intro nShort K
  let region := gridRegion Q.low Q.sign B
  let L := Q.links
  let W := (2*d+4)*seedScale p
  let μ := Coefficient.markedEnvironmentLaw d p
  let gate := fun j => cappedRootLive region L Q.start j markCap
  let eligible := fun j => gate j ∩ linkedCoincidence L Q.start markCap j
  let A := {η | markCap+1 ≤ (linkedKnownMarks L Q.start η M).card}
  let D := allBlocksFail (fun j => LongRootScale.blockFailure Q p (j*(2*LongRootScale.clock p)) markCap) 0 nLong
  let starts := (Finset.range M).filter (fun a => a+cutoff p ≤ M)
  let S := ⋃ a ∈ starts, allBlocksFail (lateRootShortFailure Q hd p markCap) (a/W+1) nShort
  let C := {η | ∃ i j : Fin K, i < j ∧ η ∈ linkedScheduledHit L Q.start eligible M i ∧
    η ∈ linkedScheduledHit L Q.start eligible M j}
  have hgate (j : ℕ) : linkedHistoryEvent L Q.start j (gate j) :=
    cappedRootLive_history region L Q.start j markCap
  have hEl (j : ℕ) : linkedHistoryEvent L Q.start j (eligible j) :=
    (hgate j).inter (linkedCoincidence_history L Q.start markCap j)
  have hins : fixedExteriorLateRoot Q p ⊆ {η | ¬ValidMarks η} ∪ (((A ∪ D) ∪ S) ∪ C) := by
    intro η hη
    by_cases hv : ValidMarks η
    · right
      let ξ := rootExteriorSplice Q η
      have hei (z : Site d) (hz : z ∈ region) : ξ z = η z := if_pos hz
      have heo (z : Site d) (hz : z ∉ region) : Q.exterior z = matchingField ξ z := by
        simp [matchingField,ξ,rootExteriorSplice,show z ∉ gridRegion Q.low Q.sign B from hz]
      have hv' : ValidMarks ξ := by
        intro z hz
        by_cases hi : z ∈ region
        · rw [hei z hi] at hz ⊢
          exact hv z hz
        · simp [ξ,rootExteriorSplice,show z ∉ gridRegion Q.low Q.sign B from hi] at hz
      have hh (j : ℕ) := linkedHistory_of_interior_eq region L Q.start hei j
      obtain ⟨N,hN,hc,hf,hk⟩ := hη
      rcases physicalLateRoot_split Q hd ξ hv' p P.hp hroot heo N M markCap nLong hN
        hradius hc hf hk hH P.seedRoom hlong with hA | hD | hS | hC
      · refine Or.inl (Or.inl (Or.inl ?_))
        change markCap+1 ≤ (linkedKnownMarks L Q.start η M).card
        rw [← linkedKnownMarks_history_eq L Q.start (hh M)]
        exact hA
      · refine Or.inl (Or.inl (Or.inr ?_))
        intro j hj
        have h := hD j hj
        change ξ ∈ gate ((0+j)*(2*LongRootScale.clock p)+2*LongRootScale.clock p) at h
        exact (hgate _ (hh _)).mp h
      · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hS
        obtain ⟨haM,ha⟩ := Set.mem_iUnion.mp ha
        refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨haM,?_⟩⟩))
        intro j hj
        exact (shortRootBlockFailure_history region (by omega : 2 ≤ d) Q.exterior Q.keep
          Q.start ((a/W+1+j)*W) markCap Q.lo Q.hi P.hp (hh _) ).mp (ha j hj)
      · obtain ⟨i,j,hij,hi,hj⟩ := hC
        exact Or.inr ⟨i,j,hij,(linkedScheduledHit_history_full L Q.start eligible hEl M i (hh M)).mp hi,
          (linkedScheduledHit_history_full L Q.start eligible hEl M j (hh M)).mp hj⟩
    · exact Or.inl hv
  have hnull : μ {η | ¬ValidMarks η} = 0 := ae_iff.mp (validMarks_ae d p)
  have hA := linkedDiscovery_tail L Q.start M (markCap+1) ⟨P.hp.1.le,by linarith [P.hp.2]⟩
  have hD := P.blocksFailure_le Q nLong markCap E hfit hhalf hlongCaps
  have hS : μ S ≤
      (M : ℝ≥0∞)*(ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^nShort := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ starts, (ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^nShort := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨haM,hR⟩ := Finset.mem_filter.mp ha
        exact shortRootPhysicalBlocks_fail_le region (by omega : 2 ≤ d) Q.exterior Q.keep
          Q.keepsInterior Q.start Q.root (a/W+1) nShort markCap E B Q.lo Q.hi P.hp
          Q.coordinateBox Q.rootBond P.seedRoom Q.width hhalf
          (hshortCaps a (Finset.mem_range.mp haM) hR)
      _ = (starts.card : ℝ≥0∞)*(ENNReal.ofReal (1-seedSuccessFloor d*(1-Real.exp (-1/2))))^nShort := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range M)
  have hC := linkedCoincidence_two_le L Q.start markCap M K gate hgate ⟨P.hp.1.le,by linarith [P.hp.2]⟩
  calc
    μ (fixedExteriorLateRoot Q p) ≤ μ ({η | ¬ValidMarks η} ∪ (((A ∪ D) ∪ S) ∪ C)) := measure_mono hins
    _ ≤ μ (((A ∪ D) ∪ S) ∪ C) := (measure_union_le _ _).trans_eq (by rw [hnull,zero_add])
    _ ≤ μ (A ∪ D ∪ S) + μ C := measure_union_le _ _
    _ ≤ (μ A+μ D)+μ S+μ C :=
      add_le_add ((measure_union_le (A ∪ D) S).trans
        (add_le_add (measure_union_le A D) le_rfl)) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add hA hD) hS) hC

end LorentzMirror.Escape.RootLate

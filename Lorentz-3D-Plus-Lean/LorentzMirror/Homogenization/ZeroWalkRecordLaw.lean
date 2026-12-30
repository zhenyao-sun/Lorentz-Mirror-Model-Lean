import LorentzMirror.Homogenization.ZeroWalkEdgeDrift
import Mathlib.MeasureTheory.Constructions.Pi

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

local instance recordEndpointMeasurable : MeasurableSpace (Option (PhysicalDart d)) := ⊤
local instance recordEndpointSingleton : MeasurableSingletonClass (Option (PhysicalDart d)) := ⟨fun _ => trivial⟩

/-- The record stores a physical directed edge or an idle slot.
The direction of a genuine edge is kept fixed by time reversal. -/
abbrev ZeroWalkRecord (b d B : ℕ) := Unit ⊕ ZeroWalkLabelledEdge b d B

noncomputable def zeroWalkChoiceRecord (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) (q : Option (Port d)) : ZeroWalkRecord b d B :=
  match q with
  | none => .inl ()
  | some port =>
    match zeroWalkChosenEndpoint L M K slope v (some port) with
    | some (.inl a) =>
      let w := (shiftZeroObserved (B := B) (walkCellIndex B a.1) v.1, walkWithinCell B a.1)
      if forward then .inr (v,w,port,a.2,walkCellIndex B a.1)
      else .inr (w,v,a.2,port,-walkCellIndex B a.1)
    | _ => .inl ()

theorem measurable_zeroWalkChoiceRecord (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool) :
    Measurable (Function.uncurry (zeroWalkChoiceRecord (b := b) (d := d) (B := B) L M K slope forward)) := by
  apply measurable_from_prod_countable_left
  intro choice
  cases choice with
  | none => exact measurable_const
  | some q =>
    let g (e : ZeroWalkView b d B × Option (PhysicalDart d)) : ZeroWalkRecord b d B :=
      match e.2 with
      | some (.inl a) =>
        let w := (shiftZeroObserved (B := B) (walkCellIndex B a.1) e.1.1, walkWithinCell B a.1)
        if forward then .inr (e.1,w,q,a.2,walkCellIndex B a.1)
        else .inr (w,e.1,a.2,q,-walkCellIndex B a.1)
      | _ => .inl ()
    have hg : Measurable g := by
      apply measurable_from_prod_countable_left
      intro e
      rcases e with _ | (a | a)
      · exact measurable_const
      · have hw : Measurable (fun v : ZeroWalkView b d B =>
            (shiftZeroObserved (B := B) (walkCellIndex B a.1) v.1,walkWithinCell B a.1)) :=
          ((shiftZeroObserved_preserves (B := B) p (walkCellIndex B a.1) rank hr).measurable.comp
            measurable_fst).prodMk measurable_const
        cases forward
        · exact measurable_inr.comp (hw.prodMk (measurable_id.prodMk measurable_const))
        · exact measurable_inr.comp (measurable_id.prodMk (hw.prodMk measurable_const))
      · exact measurable_const
    exact hg.comp (measurable_id.prodMk
      ((measurable_zeroWalkChosenEndpoint L M K slope).comp
        (measurable_id.prodMk (measurable_const (a := some q)))))

theorem zeroWalkLabelledChoiceTest_eq_record (L M K slope : ℝ) (forward : Bool)
    (test : ZeroWalkLabelledEdge b d B → ℝ≥0∞) (v : ZeroWalkView b d B) (q : Option (Port d)) :
    zeroWalkLabelledChoiceTest L M K slope forward test v q =
      Sum.elim (fun _ : Unit => 0) test (zeroWalkChoiceRecord L M K slope forward v q) := by
  cases q with
  | none => rfl
  | some q =>
    cases forward <;> rcases h : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (a | a) <;>
      simp [zeroWalkLabelledChoiceTest,zeroWalkChoiceRecord,h]

noncomputable def zeroWalkHistoryRecords (L M K slope : ℝ) (forward : Bool) :
    (n : ℕ) → ZeroWalkHistory b d B n → Fin n → ZeroWalkRecord b d B
  | 0, _ => Fin.elim0
  | n+1, h => Fin.lastCases
      (zeroWalkChoiceRecord L M K slope forward (zeroWalkHistoryView L M K slope n h.1) h.2)
      (zeroWalkHistoryRecords L M K slope forward n h.1)

theorem measurable_zeroWalkHistoryRecords (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool) (n : ℕ) :
    Measurable (zeroWalkHistoryRecords (b := b) (d := d) (B := B) L M K slope forward n) := by
  induction n with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [zeroWalkHistoryRecords,Fin.lastCases_last]
      have hv : Measurable (fun h : ZeroWalkHistory b d B n × Option (Port d) =>
        zeroWalkHistoryView L M K slope n h.1) :=
        (measurable_zeroWalkHistoryView L M K slope p rank hr n).comp measurable_fst
      exact (measurable_zeroWalkChoiceRecord L M K slope p rank hr forward).comp
        (hv.prodMk measurable_snd)
    · simp only [zeroWalkHistoryRecords,Fin.lastCases_castSucc]
      exact ((measurable_pi_apply i).comp ih).comp measurable_fst

theorem zeroWalkFinitePathLaw_prefix (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (b := b) (B := B) L M K slope p rank) (n : ℕ) :
    MeasurePreserving (Prod.fst : ZeroWalkHistory b d B (n+1) → ZeroWalkHistory b d B n)
      (zeroWalkFinitePathLaw L M K slope p rank hr forward (n+1))
      (zeroWalkFinitePathLaw L M K slope p rank hr forward n) := by
  letI := zeroWalkFinitePathLaw_isProbability L M K slope p rank hr forward hpos n
  exact ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem ae_zeroWalkHistoryRecords_physical (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ) :
    ∀ᵐ h ∂zeroWalkFinitePathLaw (b := b) (B := B) L M K slope p rank hr forward n, ∀ j : Fin n,
      zeroWalkHistoryRecords L M K slope forward n h j ≠ .inl () := by
  induction n with
  | zero => exact Eventually.of_forall (fun _ j => j.elim0)
  | succ n ih =>
    filter_upwards [(zeroWalkFinitePathLaw_prefix L M K slope p rank hr forward hpos n).quasiMeasurePreserving.ae ih,
      (zeroWalkFinitePathLaw_step L M K slope p rank hr hb hmiss forward hpos n).quasiMeasurePreserving.ae
        (ae_zeroWalkPalmLaw_choiceTest_one (B := B) (b := b) L M K slope p rank hr hb hmiss forward)] with h hp hs
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [zeroWalkHistoryRecords,Fin.lastCases_last]
      intro he
      rw [zeroWalkLabelledChoiceTest_eq_record,he] at hs
      exact zero_ne_one hs
    · simpa only [zeroWalkHistoryRecords,Fin.lastCases_castSucc] using hp k

private theorem zeroWalkHistoryProduct_eq_pi (L M K slope : ℝ) (forward : Bool)
    (weights : ℕ → ZeroWalkLabelledEdge b d B → ℝ≥0∞) (n : ℕ) (h : ZeroWalkHistory b d B n) :
    zeroWalkHistoryProduct L M K slope forward weights (fun _ => 1) n h =
      ∏ j : Fin n, Sum.elim (fun _ : Unit => 0) (weights j)
        (zeroWalkHistoryRecords L M K slope forward n h j) := by
  induction n with
  | zero => simp [zeroWalkHistoryProduct]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [zeroWalkHistoryProduct,zeroWalkHistoryRecords,Fin.lastCases_castSucc,Fin.lastCases_last,
      Fin.val_castSucc,Fin.val_last,ih,zeroWalkLabelledChoiceTest_eq_record]

private noncomputable def recordBoxWeight {n : ℕ}
    (S : Fin n → Set (ZeroWalkRecord b d B)) (k : ℕ) (e : ZeroWalkLabelledEdge b d B) : ℝ≥0∞ :=
  if h : k < n then (S ⟨k,h⟩).indicator 1 (.inr e) else 1

private theorem measurable_recordBoxWeight {n : ℕ}
    (S : Fin n → Set (ZeroWalkRecord b d B)) (hS : ∀ j, MeasurableSet (S j)) (k : ℕ) :
    Measurable (recordBoxWeight S k) := by
  by_cases hk : k < n
  · rw [show recordBoxWeight S k = ((S ⟨k,hk⟩).indicator (fun _ => (1 : ℝ≥0∞))) ∘ Sum.inr from
      funext fun e => by simp [recordBoxWeight,hk,Pi.one_def]]
    exact (measurable_const.indicator (hS ⟨k,hk⟩)).comp measurable_inr
  · rw [show recordBoxWeight S k = (fun _ => (1 : ℝ≥0∞)) from funext fun e => by simp [recordBoxWeight,hk]]
    exact measurable_const

private theorem lintegral_recordBox (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (n : ℕ) (S : Fin n → Set (ZeroWalkRecord b d B)) :
    (∫⁻ h, zeroWalkHistoryProduct L M K slope forward (recordBoxWeight S) (fun _ => 1) n h
      ∂zeroWalkFinitePathLaw L M K slope p rank hr forward n) =
    ∫⁻ h, (Set.univ.pi S).indicator 1 (zeroWalkHistoryRecords L M K slope forward n h)
      ∂zeroWalkFinitePathLaw L M K slope p rank hr forward n := by
  apply lintegral_congr_ae
  filter_upwards [ae_zeroWalkHistoryRecords_physical L M K slope p rank hr hb hmiss forward hpos n] with h hh
  rw [zeroWalkHistoryProduct_eq_pi]
  have he (j : Fin n) : Sum.elim (fun _ : Unit => 0) (recordBoxWeight S j)
      (zeroWalkHistoryRecords L M K slope forward n h j) =
        if zeroWalkHistoryRecords L M K slope forward n h j ∈ S j then 1 else 0 := by
    rcases hj : zeroWalkHistoryRecords L M K slope forward n h j with (_ | a)
    · exact False.elim (hh j (by simpa using hj))
    · simp [recordBoxWeight,j.isLt,Set.indicator_apply]
  simp_rw [he]
  rw [Finset.prod_ite_zero]
  simp [Set.indicator_apply,Set.mem_pi]

/-- Equality of the entire finite named-record distributions under
time reversal, including arbitrary signed observables by pushforward. -/
theorem zeroWalkFinitePathLaw_record_reverse (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank) (n : ℕ) :
    (zeroWalkFinitePathLaw L M K slope p rank hr true n).map
      (zeroWalkHistoryRecords (b := b) (B := B) L M K slope true n) =
    (zeroWalkFinitePathLaw L M K slope p rank hr false n).map
      (fun h j => zeroWalkHistoryRecords L M K slope false n h j.rev) := by
  let E := ZeroWalkRecord b d B
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true n
  let ν := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr false n
  let F := zeroWalkHistoryRecords (B := B) (b := b) (d := d) L M K slope true n
  let G := zeroWalkHistoryRecords (B := B) (b := b) (d := d) L M K slope false n
  let rev (f : Fin n → E) := fun j : Fin n => f j.rev
  have hFm := measurable_zeroWalkHistoryRecords (B := B) (b := b) L M K slope p rank hr true n
  have hGm := measurable_zeroWalkHistoryRecords (B := B) (b := b) L M K slope p rank hr false n
  have hrm : Measurable rev := measurable_pi_iff.mpr fun j => measurable_pi_apply j.rev
  letI : IsProbabilityMeasure μ := zeroWalkFinitePathLaw_isProbability L M K slope p rank hr true hpos n
  letI : IsProbabilityMeasure (μ.map F) :=
    ⟨by rw [Measure.map_apply hFm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  change μ.map F = ν.map (rev ∘ G)
  apply Measure.ext_of_generateFrom_of_iUnion _ (fun _ : ℕ => Set.univ) generateFrom_pi.symm isPiSystem_pi
  · ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_iUnion.mpr ⟨(0 : ℕ),Set.mem_univ _⟩⟩
  · intro _
    refine ⟨(fun _ => Set.univ),?_,by simp⟩
    intro j _
    change MeasurableSet (Set.univ : Set E)
    exact MeasurableSet.univ
  · intro _
    rw [measure_univ]
    exact ENNReal.one_ne_top
  · rintro _ ⟨S,hS,rfl⟩
    have hsm j : MeasurableSet (S j) := hS j (Set.mem_univ j)
    let S' (j : Fin n) := S j.rev
    have hrev : rev ⁻¹' (Set.univ.pi S) = Set.univ.pi S' := by
      ext f
      simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,rev,S']
      constructor <;> intro hf j <;> simpa only [Fin.rev_rev] using hf j.rev
    have hord : (List.range n).map (recordBoxWeight S') =
        ((List.range n).map (recordBoxWeight S)).reverse := by
      apply List.ext_getElem (by simp)
      intro k hk hk'
      have hk₀ : k < n := by simpa using hk
      have hk₁ : n - 1 - k < n := by omega
      simp only [List.getElem_map,List.getElem_range,List.getElem_reverse,List.length_map,List.length_range]
      have hidx : (⟨k,hk₀⟩ : Fin n).rev = ⟨n-1-k,hk₁⟩ := by
        apply Fin.ext
        simp [Fin.rev]
        omega
      funext e
      simp only [recordBoxWeight,dite_eq_left hk₀,dite_eq_left hk₁,S',hidx]
    have hpath := zeroWalkFinitePathLaw_reverse_product L M K slope p rank hr hb hmiss hpos
      (recordBoxWeight S) (recordBoxWeight S') (measurable_recordBoxWeight S hsm)
      (measurable_recordBoxWeight S' (fun j => hsm j.rev)) (fun _ => 1) (fun _ => 1)
      measurable_const measurable_const n hord
    have hI :
        (∫⁻ h, (Set.univ.pi S).indicator 1 (F h) ∂μ) =
          ∫⁻ h, (Set.univ.pi S').indicator 1 (G h) ∂ν := by
      rw [← lintegral_recordBox L M K slope p rank hr hb hmiss true hpos n S,
        ← lintegral_recordBox L M K slope p rank hr hb hmiss false hpos n S']
      simpa only [mul_one] using hpath
    rw [Measure.map_apply hFm (MeasurableSet.pi Set.countable_univ hS),
      Measure.map_apply (hrm.comp hGm) (MeasurableSet.pi Set.countable_univ hS),
      Set.preimage_comp,hrev,← lintegral_indicator_one (hFm (MeasurableSet.pi Set.countable_univ hS)),
      ← lintegral_indicator_one (hGm (MeasurableSet.pi Set.countable_univ (fun j _ => hsm j.rev)))]
    exact hI

end LorentzMirror.Homogenization

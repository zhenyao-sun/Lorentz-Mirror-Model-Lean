import LorentzMirror.Homogenization.AdaptiveCoinTape
import LorentzMirror.Homogenization.CompressedExitLabels
import LorentzMirror.Homogenization.CellSourceWitness

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments

variable {d : ℕ}

noncomputable def chartTapeHead (A : PortWalkChart d) :
    (n : ℕ) → PhysicalDart d → ChoiceTape (PortCoin d) n → PhysicalDart d
  | 0, a, _ => a
  | n+1, a, z => chartTapeHead A n (A.nextHead a z.1) z.2

def chronologicalCoinTape (coins : ℕ → PortCoin d) :
    (n : ℕ) → ChoiceTape (PortCoin d) n
  | 0 => PUnit.unit
  | n+1 => (coins 0,chronologicalCoinTape (fun k => coins (k+1)) n)

private theorem headAt_shift (A : PortWalkChart d) (a : PhysicalDart d) (coins : ℕ → PortCoin d)
    (n : ℕ) :
    A.headAt a coins (n+1) = A.headAt (A.nextHead a (coins 0)) (fun k => coins (k+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv_lhs => rw [PortWalkChart.headAt]
    conv_rhs => rw [PortWalkChart.headAt]
    rw [ih]

theorem chartTapeHead_eq_headAt (A : PortWalkChart d) (a : PhysicalDart d)
    (coins : ℕ → PortCoin d) (n : ℕ) :
    chartTapeHead A n a (chronologicalCoinTape coins n) = A.headAt a coins n := by
  induction n generalizing a coins with
  | zero => rfl
  | succ n ih =>
    rw [headAt_shift]
    exact ih _ _

def chartHeadSite : PhysicalDart d → Option (Site d) :=
  Sum.elim (fun a => some a.1) fun _ => none

def tapeLiveEndpoint {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E) :
    (n : ℕ) → Option I → ChoiceTape (Option E) n → Option I
  | 0, x, _ => x
  | n+1, x, z => tapeLiveEndpoint G n (G.outgoingStep x z.1) z.2

private theorem tapeLiveEndpoint_none {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)
    (n : ℕ) (z : ChoiceTape (Option E) n) : tapeLiveEndpoint G n none z = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih z.2

private theorem liveLength_eq_depth_of_endpoint {I T E : Type*} [Fintype E] (G : DirectedNetwork I T E)
    (n : ℕ) (x : Option I) (z : ChoiceTape (Option E) n)
    (h : tapeLiveEndpoint G n x z ≠ none) : G.outgoingLiveLength n x z = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | none => exact (h (tapeLiveEndpoint_none G (n+1) z)).elim
    | some x =>
      change 1 + G.outgoingLiveLength n (G.outgoingStep (some x) z.1) z.2 = n+1
      rw [ih _ _ h, Nat.add_comm]

section Actual

variable (V : CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

private theorem chartHeadSite_arrowEnd (e : V.Arrow ω core O) :
    chartHeadSite (physicalArrowEnd V ω core O e) =
      (DirectedNetwork.interiorOption ((V.directed ω core O).head e)).map (physicalInteriorSite V ω core) := by
  change chartHeadSite (finiteDartName V (V.reverseJump ω core e.val).val.val) =
    (DirectedNetwork.interiorOption (V.activeTail ω core (V.reverseJump ω core e.val))).map _
  rw [physical_vertexSite_activeTail]
  unfold CutVolume.tail
  cases (V.reverseJump ω core e.val).val.val <;> rfl

/-- The chart and finite outgoing assignment tape agree on the occupied
site after each whole prefix. A terminal has no occupied site. -/
theorem chartTapeHead_site_eq (hs : (V.directed ω core O).ReachesSink)
    (n : ℕ) (a : PhysicalDart d) (x : Option (V.Interior ω core))
    (z : ChoiceTape (PortCoin d) n)
    (h : chartHeadSite a = x.map (physicalInteriorSite V ω core)) :
    let G := V.directed ω core O
    chartHeadSite (chartTapeHead (physicalPortWalkChart V ω core O) n a z) =
      (tapeLiveEndpoint G n x
        (readCoinTape G.outgoingStep (physicalArrowCoin V ω core O) n x z)).map
          (physicalInteriorSite V ω core) := by
  let G := V.directed ω core O
  induction n generalizing a x with
  | zero => exact h
  | succ n ih =>
    change chartHeadSite (chartTapeHead (physicalPortWalkChart V ω core O) n
      ((physicalPortWalkChart V ω core O).nextHead a z.1) z.2) =
        (tapeLiveEndpoint G n (G.outgoingStep x (physicalArrowCoin V ω core O x z.1))
          (readCoinTape G.outgoingStep (physicalArrowCoin V ω core O) n
            (G.outgoingStep x (physicalArrowCoin V ω core O x z.1)) z.2)).map _
    apply ih
    cases a with
    | inr a =>
      cases x with
      | none => rfl
      | some x => cases h
    | inl a =>
      cases x with
      | none => cases h
      | some x =>
        obtain ⟨site,port⟩ := a
        have hsite : site = x.val.val := Option.some.inj h
        subst site
        cases he : physicalArrowCoin V ω core O (some x) z.1 with
        | none => exact (physicalArrowCoin_live V ω core O hs x z.1 he).elim
        | some e =>
          rw [physicalArrowCoin_nextHead V ω core O x port z.1 e he]
          exact chartHeadSite_arrowEnd V ω core O e

/-- The uniform coin expectation of any outgoing tape observable uses
the established outgoing choice weights, with no change of labels. -/
private theorem physicalTape_sum (hs : (V.directed ω core O).ReachesSink)
    (n : ℕ) (x : Option (V.Interior ω core))
    (test : ChoiceTape (Option (V.Arrow ω core O)) n → ℝ) :
    let G := V.directed ω core O
    (∑ z : ChoiceTape (PortCoin d) n,
      test (readCoinTape G.outgoingStep (physicalArrowCoin V ω core O) n x z)) /
        Fintype.card (ChoiceTape (PortCoin d) n) =
      ∑ z, ChoiceTape.weight G.outgoingStep G.outgoingChoiceWeight n x z * test z := by
  let G := V.directed ω core O
  let read := readCoinTape G.outgoingStep (physicalArrowCoin V ω core O) n x
  change (∑ z, test (read z)) / _ = _
  rw [← Fintype.sum_fiberwise read (fun z => test (read z)),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  have h (u : {u : ChoiceTape (PortCoin d) n // read u = z}) :
      test (read u.val) = test z := congrArg test u.property
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_div_right_comm,← Nat.card_eq_fintype_card]
  rw [physicalArrowCoin_tape_probability V ω core O hs n x z]

/-- A walk still alive after the displayed coin prefix is charged to
the existing physical source tail. This is the terminal cutoff event
for the named physical walk, rather than an abstract arrow walk. -/
theorem physicalChart_source_survival_le (hs : (V.directed ω core O).ReachesSink)
    (e : V.Arrow ω core O) (n : ℕ) :
    (∑ z : ChoiceTape (PortCoin d) n,
      if chartHeadSite (chartTapeHead (physicalPortWalkChart V ω core O) n
        (physicalArrowEnd V ω core O e) z) ≠ none then (1 : ℝ) else 0) /
        Fintype.card (ChoiceTape (PortCoin d) n) ≤ sourceTail (V.directed ω core O) e n n := by
  let G := V.directed ω core O
  let x := DirectedNetwork.interiorOption (G.head e)
  let test (z : ChoiceTape (Option (V.Arrow ω core O)) n) :=
    if tapeLiveEndpoint G n x z ≠ none then (1 : ℝ) else 0
  have he (z : ChoiceTape (PortCoin d) n) :
      (if chartHeadSite (chartTapeHead (physicalPortWalkChart V ω core O) n
        (physicalArrowEnd V ω core O e) z) ≠ none then (1 : ℝ) else 0) =
        test (readCoinTape G.outgoingStep (physicalArrowCoin V ω core O) n x z) := by
    rw [chartTapeHead_site_eq V ω core O hs n _ x z (chartHeadSite_arrowEnd V ω core O e)]
    simp [test,G]
  simp_rw [he]
  rw [physicalTape_sum V ω core O hs n x test]
  unfold sourceTail DirectedNetwork.sampledDuration
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (ChoiceTape.weight_nonneg G.outgoingStep
    G.outgoingChoiceWeight (G.outgoingChoiceWeight_nonneg hs) _ _ _)
  change test z ≤ (if n < 1 + G.outgoingLiveLength n x z then 1 else 0)
  by_cases hz : tapeLiveEndpoint G n x z ≠ none
  · have hlen := liveLength_eq_depth_of_endpoint G n x z hz
    simp [test,hz,hlen,Nat.add_comm]
  · simp only [test,ite_eq_right hz]
    split <;> norm_num

/-- The probability of a surviving named chart trace, averaged over
all ambient cell roots at a fixed source slot. -/
theorem witnessedCell_chart_survival_le {side B : ℕ}
    (s : V.PathSigns ω) (offset : Site d) (p : Port d) (hB : 0 < B) (hside : 0 < side)
    (hV : V.sites = cube d (B * side)) (n : ℕ) :
    let O := V.orientationFromSigns ω core s
    (∑ c : witnessedCellSources (B := B) (n := side) V ω core s offset p,
      (∑ z : ChoiceTape (PortCoin d) n,
        if chartHeadSite (chartTapeHead (physicalPortWalkChart V ω core O) n
          (physicalArrowEnd V ω core O (witnessedCellSourceArrow V ω core s offset p c)) z) ≠ none
          then (1 : ℝ) else 0) / Fintype.card (ChoiceTape (PortCoin d) n)) /
      Fintype.card (AmbientCell d side) ≤ (4 * (d : ℝ) * (B : ℝ)^d) / (n+1) := by
  intro O
  have ht := witnessedCell_walk_tail_le V ω core s offset p hB hside hV n n
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ => ?_) (by positivity)).trans ht
  exact physicalChart_source_survival_le V ω core O (V.physicalOrientation_reachesSink ω core s)
    (witnessedCellSourceArrow V ω core s offset p c) n

end Actual

end LorentzMirror.Homogenization

import LorentzMirror.Homogenization.ZeroWalkRecordLaw

open Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal Topology

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b d B : ℕ} [NeZero b] [NeZero B]

def zeroWalkHistoryStart : (n : ℕ) → ZeroWalkHistory b d B n → ZeroWalkView b d B
  | 0, v => v
  | n+1, h => zeroWalkHistoryStart n h.1

theorem zeroWalkFinitePathLaw_start (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (forward : Bool)
    (hpos : 0 < zeroWalkRootMass (b := b) (B := B) L M K slope p rank) (n : ℕ) :
    MeasurePreserving (zeroWalkHistoryStart (b := b) (d := d) (B := B) n)
      (zeroWalkFinitePathLaw L M K slope p rank hr forward n) (zeroWalkPalmLaw L M K slope p rank) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact ih.comp (zeroWalkFinitePathLaw_prefix L M K slope p rank hr forward hpos n)

/-- The cell offset recorded by a forward arrow is the physical
coordinate displacement between the two recentered lattice sites. -/
noncomputable def zeroWalkRecordDelta (i : Fin d) : ZeroWalkRecord b d B → ℝ :=
  Sum.elim (fun _ => 0) fun e =>
    (walkCellSite B e.2.2.2.2 e.2.1.2 i : ℝ) - (walkCellSite B 0 e.1.2 i : ℝ)

theorem measurable_zeroWalkRecordDelta (i : Fin d) :
    Measurable (zeroWalkRecordDelta (b := b) (B := B) i) := by
  apply measurable_const.sumElim
  have h₁ : Measurable (fun e : ZeroWalkLabelledEdge b d B => (e.2.2.2.2,e.2.1.2)) := by fun_prop
  have h₂ : Measurable (fun e : ZeroWalkLabelledEdge b d B => e.1.2) := by fun_prop
  exact ((measurable_of_countable (fun x : Site d × AmbientCell d B =>
    (walkCellSite B x.1 x.2 i : ℝ))).comp h₁).sub
      ((measurable_of_countable (fun t : AmbientCell d B => (walkCellSite B 0 t i : ℝ))).comp h₂)

/-- The accumulated actual elementary cell index. Each offset in
the sum is read from the named physical edge at that step. -/
def zeroWalkRecordOffset : ZeroWalkRecord b d B → Site d :=
  Sum.elim (fun _ => 0) (fun e => e.2.2.2.2)

noncomputable def zeroWalkHistoryPosition (L M K slope : ℝ) (n : ℕ)
    (h : ZeroWalkHistory b d B n) : Site d :=
  walkCellSite B (∑ j : Fin n, zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true n h j))
    (zeroWalkHistoryView L M K slope n h).2

private theorem zeroWalkChoiceRecord_delta (L M K slope : ℝ)
    (v : ZeroWalkView b d B) (q : Option (Port d)) (i : Fin d) :
    zeroWalkRecordDelta i (zeroWalkChoiceRecord L M K slope true v q) =
      (walkCellSite B (zeroWalkRecordOffset (zeroWalkChoiceRecord L M K slope true v q))
        (zeroWalkMove L M K slope v q).2 i : ℝ) - (walkCellSite B 0 v.2 i : ℝ) := by
  cases q with
  | none => simp [zeroWalkRecordDelta,zeroWalkChoiceRecord,zeroWalkRecordOffset,zeroWalkMove,zeroWalkChosenEndpoint]
  | some q =>
    rcases h : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (a | a) <;>
      simp [zeroWalkRecordDelta,zeroWalkChoiceRecord,zeroWalkRecordOffset,zeroWalkMove,h]

theorem zeroWalkHistoryPosition_delta (L M K slope : ℝ) (n : ℕ)
    (h : ZeroWalkHistory b d B n) (i : Fin d) :
    (zeroWalkHistoryPosition L M K slope n h i : ℝ) -
        (walkCellSite B 0 (zeroWalkHistoryStart n h).2 i : ℝ) =
      ∑ j : Fin n, zeroWalkRecordDelta i (zeroWalkHistoryRecords L M K slope true n h j) := by
  induction n with
  | zero => simp [zeroWalkHistoryPosition,zeroWalkHistoryView,zeroWalkHistoryStart]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [zeroWalkHistoryRecords,Fin.lastCases_last,Fin.lastCases_castSucc]
    rw [← ih h.1,zeroWalkChoiceRecord_delta]
    unfold zeroWalkHistoryPosition
    simp only [Fin.sum_univ_castSucc,zeroWalkHistoryRecords,Fin.lastCases_last,Fin.lastCases_castSucc,
      zeroWalkHistoryStart,zeroWalkHistoryView,walkCellSite,Pi.add_apply]
    push_cast
    simp only [Pi.zero_apply,Int.cast_zero]
    ring

/-- Read the centered corrected increment at the starting end of a
physical recorded arrow. In the reverse walk this is the head. -/
noncomputable def zeroWalkRecordScore (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) : ZeroWalkRecord b d B → ℝ :=
  Sum.elim (fun _ => 0) fun e =>
    if forward then f e.1 (some e.2.2.1) - zeroWalkPortMean L M K slope true f e.1
    else f e.2.1 (some e.2.2.2.1) - zeroWalkPortMean L M K slope false f e.2.1

theorem measurable_zeroWalkRecordScore (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (zeroWalkRecordScore L M K slope forward f) := by
  have hm := measurable_zeroWalkPortMean L M K slope forward f hf
  apply measurable_const.sumElim
  cases forward
  · have h₁ : Measurable (fun e : ZeroWalkLabelledEdge b d B => (e.2.1,some e.2.2.2.1)) := by
      exact (measurable_fst.comp measurable_snd).prodMk ((measurable_of_countable Option.some).comp (by fun_prop))
    exact (hf.comp h₁).sub (hm.comp (measurable_fst.comp measurable_snd))
  · have h₁ : Measurable (fun e : ZeroWalkLabelledEdge b d B => (e.1,some e.2.2.1)) := by
      exact measurable_fst.prodMk ((measurable_of_countable Option.some).comp (by fun_prop))
    exact (hf.comp h₁).sub (hm.comp measurable_fst)

private theorem zeroWalkChoiceRecord_score (L M K slope : ℝ) (forward : Bool)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (v : ZeroWalkView b d B) (q : Option (Port d))
    (h : zeroWalkChoiceRecord L M K slope forward v q ≠ .inl ()) :
    zeroWalkRecordScore L M K slope forward f (zeroWalkChoiceRecord L M K slope forward v q) =
      f v q - zeroWalkPortMean L M K slope forward f v := by
  cases q with
  | none => exact False.elim (h rfl)
  | some q =>
    rcases he : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (a | a)
    · exact False.elim (h (by simp [zeroWalkChoiceRecord,he]))
    · cases forward <;> simp [zeroWalkRecordScore,zeroWalkChoiceRecord,he]
    · exact False.elim (h (by simp [zeroWalkChoiceRecord,he]))

theorem ae_zeroWalkHistoryCenteredSum_eq_records (L M K slope : ℝ) (p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (forward : Bool) (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (n : ℕ) :
    ∀ᵐ h ∂zeroWalkFinitePathLaw L M K slope p rank hr forward n,
      zeroWalkCenteredSum L M K slope forward f n h =
        ∑ j : Fin n, zeroWalkRecordScore L M K slope forward f (zeroWalkHistoryRecords L M K slope forward n h j) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => by simp [zeroWalkCenteredSum]
  | succ n ih =>
    filter_upwards [(zeroWalkFinitePathLaw_prefix L M K slope p rank hr forward hpos n).quasiMeasurePreserving.ae ih,
      ae_zeroWalkHistoryRecords_physical L M K slope p rank hr hb hmiss forward hpos (n+1)] with h hp hs
    rw [Fin.sum_univ_castSucc]
    change zeroWalkCenteredSum L M K slope forward f n h.1 =
      ∑ j : Fin n, zeroWalkRecordScore L M K slope forward f (zeroWalkHistoryRecords L M K slope forward n h.1 j) at hp
    have ht := hs (Fin.last n)
    simp only [zeroWalkHistoryRecords,Fin.lastCases_last] at ht
    simp only [zeroWalkCenteredSum,zeroWalkHistoryRecords,Fin.lastCases_last,Fin.lastCases_castSucc,
      zeroWalkChoiceRecord_score L M K slope forward f _ _ ht,hp]

/-- The backward-centered sum, when read from the forward history,
has exactly the signed distribution of the actual backward martingale. -/
theorem zeroWalkBackwardSum_map_forward (L M K slope : ℝ) (p : ℝ) (rank : State d → ℕ)
    (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (f : ZeroWalkView b d B → Option (Port d) → ℝ) (hf : Measurable (Function.uncurry f)) (n : ℕ) :
    (zeroWalkFinitePathLaw L M K slope p rank hr true n).map
      (fun h => ∑ j : Fin n, zeroWalkRecordScore L M K slope false f (zeroWalkHistoryRecords L M K slope true n h j)) =
    (zeroWalkFinitePathLaw L M K slope p rank hr false n).map
      (zeroWalkCenteredSum L M K slope false f n) := by
  let S (records : Fin n → ZeroWalkRecord b d B) :=
    ∑ j, zeroWalkRecordScore L M K slope false f (records j)
  have hm : Measurable S := Finset.measurable_sum _ fun j _ =>
    (measurable_zeroWalkRecordScore L M K slope false f hf).comp (measurable_pi_apply j)
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true n
  let ν := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr false n
  let F := zeroWalkHistoryRecords (b := b) (B := B) (d := d) L M K slope true n
  let G := zeroWalkHistoryRecords (b := b) (B := B) (d := d) L M K slope false n
  let G' (h : ZeroWalkHistory b d B n) := fun j : Fin n => G h j.rev
  have hF : Measurable F := measurable_zeroWalkHistoryRecords L M K slope p rank hr true n
  have hG : Measurable G := measurable_zeroWalkHistoryRecords L M K slope p rank hr false n
  have hG' : Measurable G' := measurable_pi_iff.mpr fun j => (measurable_pi_apply j.rev).comp hG
  change μ.map (S ∘ F) = _
  rw [← Measure.map_map hm hF,show μ.map F = ν.map G' from
    zeroWalkFinitePathLaw_record_reverse L M K slope p rank hr hb hmiss hpos n,
    Measure.map_map hm hG']
  apply Measure.map_congr
  filter_upwards [ae_zeroWalkHistoryCenteredSum_eq_records L M K slope p rank hr hb hmiss false hpos f n] with h hh
  change S (G' h) = _
  rw [hh]
  exact Equiv.sum_comp (Fin.revPerm (n := n)) (fun j => zeroWalkRecordScore L M K slope false f (G h j))

end LorentzMirror.Homogenization

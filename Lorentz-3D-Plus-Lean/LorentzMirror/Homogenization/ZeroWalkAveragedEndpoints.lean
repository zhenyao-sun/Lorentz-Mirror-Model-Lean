import LorentzMirror.Homogenization.HarmonicPotentialHistory

open Filter MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- The weight of an absolute endpoint after summing over a finite
window of starting cells. The test uses the view rooted at that
endpoint, with its within-cell remainder preserved. -/
noncomputable def zeroWalkEndpointWindow (U V : Finset (Site d))
    (g : Site d → ZeroWalkView b d B → ℝ≥0∞) (a : Site d) (v : ZeroWalkView b d B) : ℝ≥0∞ :=
  ∑ x ∈ U, if x+a ∈ V then g (x+a) v else 0

private theorem zeroWalkEndpointWindow_le (U V : Finset (Site d))
    (g : Site d → ZeroWalkView b d B → ℝ≥0∞) (a : Site d) (v : ZeroWalkView b d B) :
    zeroWalkEndpointWindow U V g a v ≤ ∑ y ∈ V, g y v := by
  unfold zeroWalkEndpointWindow
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (fun x => x+a)
  · intro x _ y _ h
    exact add_right_cancel h
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro _ _
    exact le_rfl
  · intro _ _ _
    exact zero_le

theorem measurable_zeroWalkEndpointWindow (U V : Finset (Site d))
    (g : Site d → ZeroWalkView b d B → ℝ≥0∞) (hg : ∀ a, Measurable (g a)) :
    Measurable (Function.uncurry (zeroWalkEndpointWindow U V g)) := by
  apply measurable_from_prod_countable_right
  intro a
  apply Finset.measurable_sum
  intro x _
  by_cases hx : x+a ∈ V
  · simpa only [hx,ite_true] using hg (x+a)
  · simpa only [hx,ite_false] using (measurable_const (a := (0 : ℝ≥0∞)))

private def zeroWalkRecordHead (e : ZeroWalkRecord b d B) : Unit ⊕ ZeroWalkView b d B :=
  e.elim Sum.inl (Sum.inr ∘ fun e => e.2.1)

private theorem measurable_zeroWalkRecordHead :
    Measurable (zeroWalkRecordHead (b := b) (d := d) (B := B)) :=
  measurable_inl.sumElim (measurable_inr.comp (measurable_fst.comp measurable_snd))

private theorem zeroWalkChoiceRecord_head (L M K slope : ℝ) (forward : Bool)
    (v : ZeroWalkView b d B) (q : Option (Port d))
    (h : zeroWalkChoiceRecord L M K slope forward v q ≠ .inl ()) :
    zeroWalkRecordHead (zeroWalkChoiceRecord L M K slope forward v q) =
      .inr (if forward then zeroWalkMove L M K slope v q else v) := by
  cases q with
  | none => exact (h rfl).elim
  | some q =>
    rcases he : zeroWalkChosenEndpoint L M K slope v (some q) with _ | (a | a)
    · exact (h (by simp [zeroWalkChoiceRecord,he])).elim
    · cases forward <;> simp [zeroWalkChoiceRecord,zeroWalkRecordHead,zeroWalkMove,he]
    · exact (h (by simp [zeroWalkChoiceRecord,he])).elim

private theorem zeroWalkHistoryRecords_first_head_reverse (L M K slope : ℝ)
    (n : ℕ) (h : ZeroWalkHistory b d B (n+1))
    (hgood : zeroWalkHistoryRecords L M K slope false (n+1) h 0 ≠ .inl ()) :
    zeroWalkRecordHead (zeroWalkHistoryRecords L M K slope false (n+1) h 0) =
      .inr (zeroWalkHistoryStart (n+1) h) := by
  induction n with
  | zero =>
    change zeroWalkChoiceRecord L M K slope false h.1 h.2 ≠ .inl () at hgood
    exact zeroWalkChoiceRecord_head L M K slope false h.1 h.2 hgood
  | succ n ih =>
    change zeroWalkHistoryRecords L M K slope false (n+2) h ((0 : Fin (n+1)).castSucc) ≠ .inl () at hgood
    change zeroWalkRecordHead (zeroWalkHistoryRecords L M K slope false (n+2) h ((0 : Fin (n+1)).castSucc)) = _
    simp only [zeroWalkHistoryRecords,Fin.lastCases_castSucc,zeroWalkHistoryStart] at hgood ⊢
    exact ih h.1 hgood

set_option maxHeartbeats 1100000 in
/-- Annealed endpoint domination for the actual balanced network after
averaging the absolute initial cells. It is proved by reversal of the
entire named physical history. In the reversed history every allowed
endpoint cell has at most one initial summand. -/
theorem zeroWalkAveragedEndpoint_le (L M K slope p : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (hmiss : ∀ a : State d, ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
      (rootedZeroCutMiss (B := B) L M K slope a) = 0)
    (hpos : 0 < zeroWalkRootMass (B := B) (b := b) L M K slope p rank)
    (n : ℕ) (U V : Finset (Site d)) (g : Site d → ZeroWalkView b d B → ℝ≥0∞)
    (hg : ∀ a, Measurable (g a)) :
    (∫⁻ h, zeroWalkEndpointWindow U V g
      (∑ j : Fin (n+1), zeroWalkRecordOffset (zeroWalkHistoryRecords L M K slope true (n+1) h j))
      (zeroWalkHistoryView L M K slope (n+1) h)
        ∂zeroWalkFinitePathLaw L M K slope p rank hr true (n+1)) ≤
      ∫⁻ v, ∑ y ∈ V, g y v ∂zeroWalkPalmLaw L M K slope p rank := by
  let F := zeroWalkHistoryRecords (B := B) (b := b) (d := d) L M K slope true (n+1)
  let G (h : ZeroWalkHistory b d B (n+1)) (j : Fin (n+1)) := zeroWalkHistoryRecords L M K slope false (n+1) h j.rev
  let μ := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr true (n+1)
  let ν := zeroWalkFinitePathLaw (B := B) (b := b) L M K slope p rank hr false (n+1)
  let φ (f : Fin (n+1) → ZeroWalkRecord b d B) :=
    (zeroWalkRecordHead (f (Fin.last n))).elim (fun _ => 0)
      (zeroWalkEndpointWindow U V g (∑ j, zeroWalkRecordOffset (f j)))
  have hφ : Measurable φ := by
    let t (v : Site d × (Unit ⊕ ZeroWalkView b d B)) :=
      v.2.elim (fun _ => 0) (zeroWalkEndpointWindow U V g v.1)
    have ht : Measurable t := by
      apply measurable_from_prod_countable_right
      intro a
      exact measurable_const.sumElim ((measurable_zeroWalkEndpointWindow U V g hg).comp
        (measurable_const.prodMk measurable_id))
    have hsum : Measurable (fun f : Fin (n+1) → ZeroWalkRecord b d B =>
        ∑ j, zeroWalkRecordOffset (f j)) :=
      (measurable_of_countable (fun a : Fin (n+1) → Site d => ∑ j, a j)).comp
        (measurable_pi_iff.mpr fun j => (measurable_const.sumElim (by fun_prop : Measurable
          (fun e : ZeroWalkLabelledEdge b d B => e.2.2.2.2))).comp
          (measurable_pi_apply j))
    have hhead : Measurable (fun f : Fin (n+1) → ZeroWalkRecord b d B =>
        zeroWalkRecordHead (f (Fin.last n))) :=
      measurable_zeroWalkRecordHead.comp (measurable_pi_apply (Fin.last n))
    have hc := ht.comp (hsum.prodMk hhead)
    exact hc
  have hF : Measurable F := measurable_zeroWalkHistoryRecords L M K slope p rank hr true _
  have hG : Measurable G := measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j.rev).comp (measurable_zeroWalkHistoryRecords L M K slope p rank hr false _)
  have hmap : μ.map F = ν.map G :=
    zeroWalkFinitePathLaw_record_reverse L M K slope p rank hr hb hmiss hpos _
  have hforward : ∀ᵐ h ∂μ, zeroWalkRecordHead (F h (Fin.last n)) =
      .inr (zeroWalkHistoryView L M K slope (n+1) h) := by
    filter_upwards [ae_zeroWalkHistoryRecords_physical (B := B) L M K slope p rank hr hb hmiss true hpos (n+1)] with h hh
    have hp := hh (Fin.last n)
    simp only [zeroWalkHistoryRecords,Fin.lastCases_last] at hp
    simpa only [F,zeroWalkHistoryRecords,Fin.lastCases_last,zeroWalkHistoryView,ite_true]
      using zeroWalkChoiceRecord_head L M K slope true _ _ hp
  have hback : ∀ᵐ h ∂ν, zeroWalkRecordHead (G h (Fin.last n)) =
      .inr (zeroWalkHistoryStart (n+1) h) := by
    filter_upwards [ae_zeroWalkHistoryRecords_physical (B := B) L M K slope p rank hr hb hmiss false hpos (n+1)] with h hh
    simpa only [G,Fin.rev_last] using zeroWalkHistoryRecords_first_head_reverse L M K slope n h (hh 0)
  calc
    _ = ∫⁻ h, φ (F h) ∂μ := lintegral_congr_ae (hforward.mono fun h hh => by simp only [φ,hh,Sum.elim_inr]; rfl)
    _ = ∫⁻ h, φ (G h) ∂ν := by rw [← lintegral_map hφ hF,hmap,lintegral_map hφ hG]
    _ ≤ ∫⁻ h, ∑ y ∈ V, g y (zeroWalkHistoryStart (n+1) h) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hback] with h hh
      simp only [φ,hh,Sum.elim_inr]
      exact zeroWalkEndpointWindow_le _ _ _ _ _
    _ = _ := (zeroWalkFinitePathLaw_start L M K slope p rank hr false hpos (n+1)).lintegral_comp
      (Finset.measurable_sum _ fun y _ => hg y)

end LorentzMirror.Homogenization

import LorentzMirror.Escape.Coefficient.CompressedTrace
import LorentzMirror.Escape.Coefficient.CapAsymptotics

open MeasureTheory Filter
open scoped Topology

namespace LorentzMirror.Escape.Coefficient

theorem few_coincidences_off_badShort {s : State d} {η : MarkedEnvironment d} {N : ℕ} {p : ℝ}
    (hη : ValidMarks η) (hgood : η ∉ badShortExploration s p)
    (hN : N ≤ cutoff p) (hret : walk s η N = s)
    (hfirst : ∀ k, 0 < k → k < N → walk s η k ≠ s) :
    (coincidences (compressedPoint s η N) (compressedAxis s η N) (compressedLength s η N)).card ≤ 1 := by
  classical
  let E := coincidences (compressedPoint s η N) (compressedAxis s η N) (compressedLength s η N)
  change E.card ≤ 1
  have hb : (knownMarks s η N).card ≤ shortMarkCap p :=
    (Finset.card_le_card (knownMarks_mono s η hN)).trans
      (le_of_not_gt fun h => hgood (Or.inl h))
  by_contra! hh
  obtain ⟨i,j,hi,hj,hij⟩ := Finset.one_lt_card_iff.mp hh
  wlog hlt : i < j generalizing i j
  · exact this j i hj hi hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let a := compressedTime s η N (i+1)-1
  let b := compressedTime s η N (j+1)-1
  obtain ⟨ha,hae,ham⟩ := compressed_coincidence_is_success hη hret hfirst hb hi
  obtain ⟨hbt,hbe,hbm⟩ := compressed_coincidence_is_success hη hret hfirst hb hj
  have hjL := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hab : a < b := by
    have h := compressedTime_lt s η N (show i+1 < j+1 by omega) (Nat.succ_le_of_lt hjL)
    have hpos : 0 < compressedTime s η N (i+1) :=
      Nat.zero_lt_of_lt (compressedTime_lt s η N (Nat.lt_succ_self i) (by omega))
    exact Nat.sub_lt_sub_right hpos h
  exact hgood (Or.inr ⟨a,b,hbt.trans_le hN,hab,hae,ham,hbe,hbm⟩)

/-- Capped short returns with two compressed coordinate coincidences, together
with the cases where the cap is exceeded, form a negligible mass. -/
def exceptionalCompressed (s : State d) (p : ℝ) : Set (MarkedEnvironment d) :=
  {η | ∃ N, 0 < N ∧ N ≤ cutoff p ∧ walk s η N = s ∧
      (∀ k, 0 < k → k < N → walk s η k ≠ s) ∧
      (shortMarkCap p < (knownMarks s η (cutoff p)).card ∨
        1 < (coincidences (compressedPoint s η N) (compressedAxis s η N)
          (compressedLength s η N)).card)}

theorem exceptionalCompressed_le (s : State d) (p : ℝ) :
    markedEnvironmentLaw d p (exceptionalCompressed s p) ≤
      markedEnvironmentLaw d p (badShortExploration s p) := by
  apply measure_mono_ae
  filter_upwards [validMarks_ae d p] with η hη
  rintro ⟨N,_,hN,hret,hfirst,hbad⟩
  by_contra hgood
  rcases hbad with hb | hb
  · exact hgood (Or.inl hb)
  · exact hb.not_ge (few_coincidences_off_badShort hη hgood hN hret hfirst)

theorem exceptionalCompressed_rate (s : State d) :
    Tendsto (fun p : ℝ => (markedEnvironmentLaw d p (exceptionalCompressed s p)).toReal / p)
      (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ (badShortExploration_rate s)
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with p hp
    exact div_nonneg ENNReal.toReal_nonneg (show 0 < p from hp).le
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with p hp
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (measure_ne_top _ _) (exceptionalCompressed_le s p)) (show 0 < p from hp).le

end LorentzMirror.Escape.Coefficient

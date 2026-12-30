import LorentzMirror.Escape.Retention.PlaneProbeClassPartition

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical BigOperators

/-- Finite coordinates for a padded fresh schedule. The initial
straight length and completed extras have the common safe bound `R`.
The following transverse port is present before the padded tail. -/
abbrev PlaneProbeSchedule (d N R : ℕ) :=
  Fin (R+1) × (Fin N → Port d) × (Fin N → Fin (R+1)) × Port d × ProbeWords d R

namespace PlaneProbeSchedule

variable {d N R k : ℕ}

def history (s : PlaneProbeSchedule d N R) : ProbeTurnPrefix d N :=
  ⟨s.1.val,s.2.1,fun i => (s.2.2.1 i).val⟩

def schedulePrefix (s : PlaneProbeSchedule d N R) (a : Port d) : List (Port d) :=
  List.replicate s.1.val a ++
    ((List.ofFn fun i : Fin N => (s.2.1 i,(s.2.2.1 i).val)).flatMap ProbeFlight.word) ++ [s.2.2.2.1]

def render (s : PlaneProbeSchedule d N R) (a : Port d) : List (Port d) :=
  (s.schedulePrefix a ++ s.2.2.2.2.ports).take R

theorem prefix_length (s : PlaneProbeSchedule d N R) (a : Port d) :
    (s.schedulePrefix a).length = s.history.timeThroughFollowingTurn := by
  unfold schedulePrefix history ProbeTurnPrefix.timeThroughFollowingTurn
  simp [List.length_flatMap,List.map_ofFn,List.sum_ofFn,ProbeFlight.word,Nat.add_comm] <;> omega

def valid (s : PlaneProbeSchedule d N R) (desired : Fin (k+1) ↪ Fin d) : Prop :=
  s.history.selectedBy desired R

noncomputable def weight (p : ℝ) (a : Port d) (s : PlaneProbeSchedule d N R) : ℝ :=
  let t := freshTransverseProb d p
  t^(N+1)*(1-t)^(s.1.val+∑ i, (s.2.2.1 i).val) *
    transverseWordWeight a ((List.ofFn s.2.1) ++ [s.2.2.2.1]) *
    freeWordWeight p s.2.2.2.2.ports s.2.2.2.1

theorem transverseProb_mem {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    freshTransverseProb d p ∈ Set.Icc 0 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : 0 ≤ 2*(d : ℝ)-2 := by linarith
  have hden : 0 < 2*(d : ℝ)-1 := by linarith
  constructor
  · exact div_nonneg (mul_nonneg hp.1 hn) hden.le
  · apply (div_le_iff₀ hden).mpr
    have H := mul_le_mul_of_nonneg_right hp.2 hn
    linarith

theorem transverseProb_pos {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) :
    0 < freshTransverseProb d p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (mul_pos hp (by linarith)) (by linarith)

theorem weight_nonneg (hd : 2 ≤ d) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (a : Port d) (s : PlaneProbeSchedule d N R) : 0 ≤ s.weight p a := by
  have ht := transverseProb_mem hd hp
  have hq := sub_nonneg.mpr ht.2
  have ht0 := ht.1
  have hdir := transverseWordWeight_nonneg hd a ((List.ofFn s.2.1) ++ [s.2.2.2.1])
  have hw : ∀ u a, 0 ≤ freeWordWeight (d := d) p u a := by
    intro u a
    induction u generalizing a with
    | nil => exact zero_le_one
    | cons b u ih => exact mul_nonneg (freshScatter_nonneg hp _ _) (ih _)
  unfold weight
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg hq _)) hdir) (hw _ _)

private theorem embed_word_padding {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (a : Port d) (keep : ProbeTurnPrefix d N → Prop) (w : ProbeWords d R)
    (hselected : (∃ h, decodeCompleteTurnPrefix a w.ports N = some h ∧ keep h)) (hw : 0 < freeWordWeight p w.ports a) :
    freeWordWeight p w.ports a ≤
      ∑ s ∈ (Finset.univ.filter (fun s : PlaneProbeSchedule d N R =>
        (s.history.timeThroughFollowingTurn ≤ R ∧ keep s.history) ∧ s.render a = w.ports)), s.weight p a := by
  classical
  obtain ⟨history,hdec,hall⟩ := hselected
  obtain ⟨next,suffix,hword,hlen,he⟩ := decodeCompleteTurnPrefix_exact_weight hd hp hdec hw
  have hclock := decodeCompleteTurnPrefix_clock hdec
  rw [ProbeWords.ports_length] at hclock hlen
  have hf : history.firstStraight < R+1 := by
    unfold ProbeTurnPrefix.timeThroughFollowingTurn at hclock
    omega
  have hlenBound (i : Fin N) : history.extraStraight i < R+1 := by
    have hle : history.extraStraight i+1 ≤ ∑ j, (history.extraStraight j+1) :=
      Finset.single_le_sum (f := fun j => history.extraStraight j+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold ProbeTurnPrefix.timeThroughFollowingTurn at hclock
    omega
  let make (tail : ProbeWords d R) : PlaneProbeSchedule d N R :=
    (⟨history.firstStraight,hf⟩, history.departure,
      (fun i => ⟨history.extraStraight i,hlenBound i⟩), next, tail)
  have hinj : Function.Injective make := fun _ _ h => congrArg (fun s : PlaneProbeSchedule d N R => s.2.2.2.2) h
  let T := Finset.univ.filter (fun tail : ProbeWords d R => tail.ports.take suffix.length = suffix)
  have hsubset : T.image make ⊆ Finset.univ.filter (fun s : PlaneProbeSchedule d N R =>
        (s.history.timeThroughFollowingTurn ≤ R ∧ keep s.history) ∧ s.render a = w.ports) := by
    intro s hs
    obtain ⟨tail,htail,rfl⟩ := Finset.mem_image.mp hs
    have htail' := (Finset.mem_filter.mp htail).2
    have hhist : (make tail).history = history := by cases history; rfl
    have hpre := (make tail).prefix_length a
    rw [hhist] at hpre
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨?_,?_⟩⟩
    · change (make tail).history.timeThroughFollowingTurn ≤ R ∧ keep (make tail).history
      rw [hhist]
      exact ⟨hclock,hall⟩
    · unfold render
      rw [List.take_append,List.take_of_length_le (hpre.symm ▸ hclock),hpre,← hlen]
      change (make tail).schedulePrefix a ++ tail.ports.take suffix.length = w.ports
      rw [htail',hword]
      simp [schedulePrefix,make,List.append_assoc]
  have hprefix : suffix.length ≤ R := by rw [hlen]; omega
  rw [he,← freeWordWeight_sum_fixed_prefix p next suffix R hprefix]
  have heq :
      freshTransverseProb d p ^ (N+1) *
          (1-freshTransverseProb d p)^(history.firstStraight+∑ i,history.extraStraight i) *
          transverseWordWeight a ((List.ofFn history.departure) ++ [next]) *
          (∑ tail ∈ T, freeWordWeight p tail.ports next) =
        ∑ s ∈ T.image make, s.weight p a := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h),Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  exact (heq.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun s _ _ => weight_nonneg hd hp a s)))

/-- Exhaustive domination of any test of completed histories by
one disjoint normalized padded schedule family. The reward is any
nonnegative test on the observed deterministic-time word. -/
theorem completed_free_sum_le_schedule_sum {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (a : Port d) (keep : ProbeTurnPrefix d N → Prop) (reward : List (Port d) → ℝ)
    (hn : ∀ w, 0 ≤ reward w) :
    (∑ w : ProbeWords d R, if (∃ h, decodeCompleteTurnPrefix a w.ports N = some h ∧ keep h) then
      freeWordWeight p w.ports a * reward w.ports else 0) ≤
      ∑ s : PlaneProbeSchedule d N R, if (s.history.timeThroughFollowingTurn ≤ R ∧ keep s.history) then s.weight p a * reward (s.render a) else 0 := by
  classical
  let F (w : ProbeWords d R) := Finset.univ.filter (fun s : PlaneProbeSchedule d N R =>
    (s.history.timeThroughFollowingTurn ≤ R ∧ keep s.history) ∧ s.render a = w.ports)
  have hstep (w : ProbeWords d R) :
      (if (∃ h, decodeCompleteTurnPrefix a w.ports N = some h ∧ keep h) then freeWordWeight p w.ports a * reward w.ports else 0) ≤
        ∑ s ∈ F w, s.weight p a * reward (s.render a) := by
    have hsum : 0 ≤ ∑ s ∈ F w, s.weight p a * reward (s.render a) :=
      Finset.sum_nonneg (fun s _ => mul_nonneg (weight_nonneg hd hp a s) (hn _))
    by_cases hs : (∃ h, decodeCompleteTurnPrefix a w.ports N = some h ∧ keep h)
    · rw [ite_eq_left hs]
      by_cases hw : 0 < freeWordWeight p w.ports a
      · have hle := embed_word_padding hd hp a keep w hs hw
        have hf : (∑ s ∈ F w, s.weight p a) * reward w.ports =
            ∑ s ∈ F w, s.weight p a * reward (s.render a) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs' => ?_
          rw [(Finset.mem_filter.mp hs').2.2]
        rw [← hf]
        exact mul_le_mul_of_nonneg_right hle (hn _)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hw) (hn _)).trans hsum
    · simpa only [ite_eq_right hs] using hsum
  refine (Finset.sum_le_sum fun w _ => hstep w).trans ?_
  simp only [F,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases hs : (s.history.timeThroughFollowingTurn ≤ R ∧ keep s.history)
  · simp only [hs,true_and,ite_true]
    by_cases he : ∃ w : ProbeWords d R, s.render a = w.ports
    · obtain ⟨w,hw⟩ := he
      simp only [hw,ProbeWords.ports_injective.eq_iff,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
      exact le_rfl
    · have hz : ∀ w : ProbeWords d R, s.render a ≠ w.ports := fun w h => he ⟨w,h⟩
      simp [hz,mul_nonneg (weight_nonneg hd hp a s) (hn _)]
  · simp [hs]

/-- Exhaustive padded-schedule domination for the actual axis selection test. -/
theorem selected_free_sum_le_schedule_sum {p : ℝ} (hd : 2 ≤ d) (hp : p ∈ Set.Icc 0 1)
    (a : Port d) (desired : Fin (k+1) ↪ Fin d) (reward : List (Port d) → ℝ)
    (hn : ∀ w, 0 ≤ reward w) :
    (∑ w : ProbeWords d R, if selectedProbeWord a w.ports N desired then
      freeWordWeight p w.ports a * reward w.ports else 0) ≤
      ∑ s : PlaneProbeSchedule d N R, if s.valid desired then s.weight p a * reward (s.render a) else 0 :=
  by
    have h := completed_free_sum_le_schedule_sum (N := N) (R := R) hd hp a
      (fun h => h.hasAllAxes desired) reward hn
    convert h using 1
    · apply Finset.sum_congr rfl
      intro w _
      by_cases h : selectedProbeWord a w.ports N desired
      · have h' : ∃ h, decodeCompleteTurnPrefix a w.ports N = some h ∧ h.hasAllAxes desired := h
        simp only [ite_eq_left h,ite_eq_left h']
      · have h' : ¬ ∃ h, decodeCompleteTurnPrefix a w.ports N = some h ∧ h.hasAllAxes desired := h
        simp only [ite_eq_right h,ite_eq_right h']
    · apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.valid desired
      · simp only [ite_eq_left h,ite_eq_left (show _ ∧ _ from h)]
      · simp only [ite_eq_right h,ite_eq_right (show ¬ (_ ∧ _) from h)]

end PlaneProbeSchedule

end LorentzMirror.Retention

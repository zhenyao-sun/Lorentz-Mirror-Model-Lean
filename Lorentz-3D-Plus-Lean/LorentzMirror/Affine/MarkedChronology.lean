import LorentzMirror.Affine.StoppedChronology
import LorentzMirror.Affine.MarkedRootExploration
import LorentzMirror.Affine.StageWaitingIdentification

open scoped Classical

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- The stopped transcript of the actual tagged-root scheduler. -/
noncomputable def markedStoppedFlags (cutoff : ℕ) (root : Site d) (K : ℕ)
    (field : Site d → Bool) : List Bool :=
  let s := initialMarked root K
  stopFlags cutoff s (Adaptive.physicalHistory (query cutoff s) field (markedScanLength cutoff d K))

theorem markedStoppedFlags_report (cutoff : ℕ) (root : Site d) (K : ℕ)
    (field : Site d → Bool) :
    PhysicalReport (query cutoff (initialMarked root K)) field (markedStoppedFlags cutoff root K field) := by
  let s := initialMarked root K
  let T := markedScanLength cutoff d K
  let tape := Adaptive.physicalHistory (query cutoff s) field T
  obtain ⟨j,hj,he⟩ := stopFlags_eq_take cutoff s tape
  have hj' : j ≤ T := by simpa only [tape,physicalHistory_length] using hj
  change PhysicalReport (query cutoff s) field (stopFlags cutoff s tape)
  rw [he,physicalHistory_take _ _ hj']
  exact physicalHistory_report _ _ _

theorem markedStoppedFlags_stops (cutoff : ℕ) (root : Site d) (K : ℕ)
    (hc : 1 < cutoff) (field : Site d → Bool) :
    (replay cutoff (initialMarked root K) (markedStoppedFlags cutoff root K field)).pending = [] := by
  unfold markedStoppedFlags
  rw [replay_stopFlags]
  exact markedRoot_terminates cutoff root K hc _ (by rw [physicalHistory_length])

theorem markedStoppedFlags_no_dummy (cutoff : ℕ) (root : Site d) (K : ℕ)
    (field : Site d → Bool) (j : ℕ) (hj : j < (markedStoppedFlags cutoff root K field).length) :
    (replay cutoff (initialMarked root K) ((markedStoppedFlags cutoff root K field).take j)).pending ≠ [] := by
  let s := initialMarked root K
  let tape := Adaptive.physicalHistory (query cutoff s) field (markedScanLength cutoff d K)
  change j < (stopFlags cutoff s tape).length at hj
  change (replay cutoff s ((stopFlags cutoff s tape).take j)).pending ≠ []
  by_cases H : ∃ k ≤ tape.length, (replay cutoff s (tape.take k)).pending = []
  · have hle := (Nat.find_spec H).1
    rw [stopFlags,dif_pos H,List.length_take,Nat.min_eq_left hle] at hj
    rw [stopFlags,dif_pos H,List.take_take,Nat.min_eq_left hj.le]
    exact fun he => Nat.find_min H hj ⟨hj.le.trans hle,he⟩
  · rw [stopFlags,dif_neg H] at hj ⊢
    exact fun he => H ⟨j,hj.le,he⟩

/-- The full original stopped report can be reconstructed from the
finite flags whenever its actual inspection footprint fits in the box. -/
theorem markedStoppedFlags_congr {cutoff : ℕ} {root : Site d} {K : ℕ}
    (hc : 1 < cutoff) {f g : Site d → Bool}
    (he : ∀ x ∈ transcriptFootprint cutoff (initialMarked root K)
        (markedStoppedFlags cutoff root K f), g x = f x) :
    markedStoppedFlags cutoff root K g = markedStoppedFlags cutoff root K f := by
  let s := initialMarked root K
  let T := markedScanLength cutoff d K
  let tape := Adaptive.physicalHistory (query cutoff s) g T
  let h := markedStoppedFlags cutoff root K f
  have hr := (markedStoppedFlags_report cutoff root K f).congr_footprint he
  have hh := hr.eq_history
  have hlen : h.length ≤ T := by
    obtain ⟨j,hj,hj'⟩ := stopFlags_eq_take cutoff s (Adaptive.physicalHistory (query cutoff s) f T)
    change h = _ at hj'
    rw [hj',List.length_take,physicalHistory_length]
    exact Nat.min_le_right _ _
  have ht : tape.take h.length = h := (physicalHistory_take (query cutoff s) g hlen).trans hh
  have hstop : (replay cutoff s h).pending = [] := markedStoppedFlags_stops cutoff root K hc f
  change stopFlags cutoff s tape = h
  unfold stopFlags
  have hex : ∃ j ≤ tape.length, (replay cutoff s (tape.take j)).pending = [] := by
    refine ⟨h.length, by simpa [tape, physicalHistory_length] using hlen,?_⟩
    exact ht.symm ▸ hstop
  rw [dite_eq_left hex]
  have hj : Nat.find hex = h.length := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨by simpa [tape,physicalHistory_length] using hlen,ht.symm ▸ hstop⟩
    · by_contra! hlt
      have ht' : h.take (Nat.find hex) = tape.take (Nat.find hex) := by
        rw [← ht,List.take_take,Nat.min_eq_left hlt.le]
      exact markedStoppedFlags_no_dummy cutoff root K f _ hlt
        (ht' ▸ (Nat.find_spec hex).2)
  exact hj.symm ▸ ht

/-- The physical marked-root stop is a prefix of the numbered tape with
the tagged mark reserved. Dummy coordinates remain available to the
iid waiting law, and are never read by the stopped physical frame. -/
theorem markedStoppedFlags_eq_numbered (cutoff : ℕ) (root : Site d) (K n : ℕ)
    (hc : 1 < cutoff) (F : Site d ⊕ ℕ → Bool) (hn : markedScanLength cutoff d K ≤ n)
    (ha : F ∉ activeDisagrees cutoff (initialMarked root K)) :
    let s := initialMarked root K
    let tape := Adaptive.history (query cutoff s) F n
    markedStoppedFlags cutoff root K (markedRootField root F) = stopFlags cutoff s tape := by
  intro s tape
  let ask := query cutoff s
  let field := markedRootField root F
  let h := markedStoppedFlags cutoff root K field
  have hlen : h.length ≤ n := by
    obtain ⟨j,hj,he⟩ := stopFlags_eq_take cutoff s
      (Adaptive.physicalHistory ask field (markedScanLength cutoff d K))
    change h = _ at he
    rw [he,List.length_take,physicalHistory_length]
    exact (Nat.min_le_right _ _).trans hn
  have hp : Adaptive.physicalHistory ask field h.length = h :=
    (markedStoppedFlags_report cutoff root K field).eq_history
  have hactive (j : ℕ) (hj : j < h.length) :
      (replay cutoff s (Adaptive.history ask F j)).pending ≠ [] := by
    have he := (replay_markedRootField_eq_latent cutoff root K F j
      (fun _ _ ha => markedRoot_query_ne root K cutoff _ ha)).trans
      (replay_physical_eq_ideal cutoff s F ha j)
    rw [← he, ← physicalHistory_take ask field hj.le, hp]
    exact markedStoppedFlags_no_dummy cutoff root K field j hj
  have hagree (i : ℕ) (hi : i < h.length) :
      Adaptive.answer ask F i = F (.inl (ask (Adaptive.history ask F i))) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_contra hne
      exact ha ⟨i,hactive i hi,fun j hj => ih j hj (hj.trans hi),hne⟩
  have hreserve (i : ℕ) (hi : i < h.length) :
      field (ask (Adaptive.history ask F i)) = F (.inl (ask (Adaptive.history ask F i))) := by
    have hne := markedRoot_query_ne root K cutoff _ (hactive i hi)
    exact if_neg hne
  have he (j : ℕ) (hj : j ≤ h.length) :
      Adaptive.history ask F j = Adaptive.physicalHistory ask field j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < h.length := hj
      have he := ih hj'.le
      change Adaptive.history ask F j ++ [Adaptive.answer ask F j] =
        Adaptive.physicalHistory ask field j ++ [field (ask (Adaptive.physicalHistory ask field j))]
      rw [hagree j hj', ← hreserve j hj',he]
  have ht : tape.take h.length = h := by
    rw [Adaptive.history_take ask F hlen, he _ le_rfl, hp]
  have hstop := markedStoppedFlags_stops cutoff root K hc field
  change h = stopFlags cutoff s tape
  unfold stopFlags
  have hex : ∃ j ≤ tape.length, (replay cutoff s (tape.take j)).pending = [] := by
    refine ⟨h.length,by simpa [tape,Adaptive.length_history] using hlen,?_⟩
    rwa [ht]
  rw [dif_pos hex]
  have hj : Nat.find hex = h.length := by
    apply le_antisymm
    · exact Nat.find_min' hex ⟨by simpa [tape,Adaptive.length_history] using hlen,ht.symm ▸ hstop⟩
    · by_contra! hlt
      have hnil := (Nat.find_spec hex).2
      rw [Adaptive.history_take ask F (by omega : Nat.find hex ≤ n)] at hnil
      exact hactive _ hlt hnil
  rw [hj,ht]

/-- All booked marked-root flights use the actual chronological wait
plus the first step out from the preceding mark. -/
theorem markedStopped_numbered_distance (cutoff : ℕ) (root : Site d) (K n : ℕ)
    (hc : 1 < cutoff) (F : Site d ⊕ ℕ → Bool) (hn : markedScanLength cutoff d K ≤ n)
    (ha : F ∉ activeDisagrees cutoff (initialMarked root K)) :
    let s := initialMarked root K
    let flags := markedStoppedFlags cutoff root K (markedRootField root F)
    ∀ (h : CompleteFlags cutoff s flags) (i : StageScans s),
      (acceptedStageTask cutoff s flags h i).distance =
        waitingPrefix _ (Adaptive.answer (query cutoff s) F) i + 1 := by
  intro s flags h i
  let tape := Adaptive.history (query cutoff s) F n
  have ht : flags = stopFlags cutoff s tape := markedStoppedFlags_eq_numbered cutoff root K n hc F hn ha
  obtain ⟨j,hj,he⟩ := stopFlags_eq_take cutoff s tape
  have hj' : j ≤ n := by simpa [tape,Adaptive.length_history] using hj
  have hflags : flags = Adaptive.history (query cutoff s) F j :=
    ht.trans (he.trans (Adaptive.history_take (query cutoff s) F hj'))
  revert h
  rw [hflags]
  exact fun h => markedStage_geometric_distance cutoff hc root K F j h i


/-- When the numbered scheduler has neither an ideal failure nor an
active disagreement, its actual tagged-root stop is complete. -/
theorem markedStopped_complete_of_good (cutoff : ℕ) (root : Site d) (K n : ℕ)
    (hc : 1 < cutoff) (F : Site d ⊕ ℕ → Bool) (hn : markedScanLength cutoff d K ≤ n)
    (ha : F ∉ activeDisagrees cutoff (initialMarked root K))
    (hf : F ∉ idealFails cutoff (initialMarked root K)) :
    CompleteFlags cutoff (initialMarked root K)
      (markedStoppedFlags cutoff root K (markedRootField root F)) := by
  let s := initialMarked root K
  let flags := markedStoppedFlags cutoff root K (markedRootField root F)
  let tape := Adaptive.history (query cutoff s) F n
  have hflags : flags = stopFlags cutoff s tape := markedStoppedFlags_eq_numbered cutoff root K n hc F hn ha
  refine ⟨markedStoppedFlags_stops cutoff root K hc _,Bool.eq_false_iff.mpr ?_⟩
  intro h
  apply hf
  refine ⟨n,?_⟩
  change (replay cutoff s flags).failed = true at h
  rwa [hflags,replay_stopFlags] at h

end LorentzMirror.Affine.Raw

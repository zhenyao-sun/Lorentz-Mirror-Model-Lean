import LorentzMirror.Affine.MarkedChronology
import LorentzMirror.Affine.RawRepeatCount
import LorentzMirror.Affine.KineticRawFailure
import LorentzMirror.Affine.RawFootprintBound

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal NNReal Topology unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

private theorem freshQueue_active_firstStage (cutoff : ℕ) (s : SearchState d) (hc : 1 < cutoff)
    (hstart : ∀ task ∈ s.pending, task.distance ≤ 1) (h : List Bool) :
    (replay cutoff s h).pending ≠ [] →
      ∃ h₀ n task rest, h = h₀ ++ List.replicate n false ∧
        Adaptive.FirstStage (score cutoff s) (score cutoff s h₀) h₀ ∧
        (replay cutoff s h₀).pending = task :: rest ∧ task.distance ≤ 1 ∧
        task.distance + n < cutoff := by
  have ht : freshTail s := fun t hm => hstart t (List.mem_of_mem_tail hm)
  induction h using List.reverseRecOn with
  | nil =>
    intro hl
    cases hp : s.pending with
    | nil => exact (hl hp).elim
    | cons task rest =>
      have hdist := hstart task (by rw [hp]; exact List.mem_cons_self)
      exact ⟨[],0,task,rest,rfl,by simp [Adaptive.FirstStage],hp,hdist,by omega⟩
  | append_singleton h b ih =>
    intro hl
    rw [replay_append, replay_singleton] at hl
    cases b
    · obtain ⟨h₀, n, task, rest, he, hs, hp, hd, hn⟩ :=
        ih (nonempty_step cutoff _ false hl)
      have hj : replay cutoff s h =
          {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
        rw [he, replay_append]
        exact replay_blanks cutoff _ task rest hp n hn
      have hbound : task.distance + (n + 1) < cutoff := by
        by_contra! hbad
        apply hl
        have hb : cutoff ≤ task.distance + n + 1 := by omega
        simp [hj, recordFlag, RayTask.advanceBy, hb]
      exact ⟨h₀, n + 1, task, rest, by rw [he, List.replicate_succ', List.append_assoc],
        hs, hp, hd, hbound⟩
    · let j := h ++ [true]
      have hj : replay cutoff s j = recordFlag cutoff (replay cutoff s h) true := by simp [j]
      have hg : score cutoff s j = score cutoff s h + 1 := by
        unfold score
        rw [hj, live_true_score cutoff _ hl]
      have hs : Adaptive.FirstStage (score cutoff s) (score cutoff s j) j := by
        refine ⟨rfl, fun k hk => ?_⟩
        have hk' : k ≤ h.length := by simp [j] at hk; omega
        have hh : j.take k = h.take k := by simp [j, List.take_append_of_le_length hk']
        rw [hh, hg]
        have hle := score_take_le cutoff s h k
        omega
      cases hp : (replay cutoff s j).pending with
      | nil => exact (hl (hj ▸ hp)).elim
      | cons task rest =>
        have hd : task.distance ≤ 1 := by
          apply recordFlag_true_fresh cutoff _ (replay_freshTail cutoff s h ht)
          rw [← hj, hp]
          exact List.mem_cons_self
        exact ⟨j, 0, task, rest, by simp [j], hs, hp, hd, by omega⟩

private theorem freshQueue_active_score_lt (cutoff : ℕ) (s : SearchState d) (h : List Bool)
    (hl : (replay cutoff s h).pending ≠ []) :
    score cutoff s h < s.discoveries.length + pendingBudget s.pending := by
  have hbudget := replay_budget cutoff s h
  cases hp : (replay cutoff s h).pending with
  | nil => exact (hl hp).elim
  | cons task rest =>
    rw [hp,pendingBudget_cons] at hbudget
    have := searchBudget_pos d task.depth
    unfold score
    omega

private theorem freshQueue_failure_cases (cutoff : ℕ) (s : SearchState d) (hc : 1 < cutoff)
    (hstart : ∀ task ∈ s.pending, task.distance ≤ 1) (hfailed0 : s.failed = false) (h : List Bool) :
    let M := s.discoveries.length + pendingBudget s.pending
    (replay cutoff s h).failed = true →
      Adaptive.report (query cutoff s) h ⊆ collisionReports cutoff s M ∪ timeoutReports cutoff s M := by
  let M := s.discoveries.length + pendingBudget s.pending
  change (replay cutoff s h).failed = true →
    Adaptive.report (query cutoff s) h ⊆ collisionReports cutoff s M ∪ timeoutReports cutoff s M
  induction h using List.reverseRecOn with
  | nil => simp [replay,hfailed0]
  | append_singleton h b ih =>
    intro hfailed F hF
    have hprefix := report_prefix (query cutoff s) h [b] hF
    by_cases hf : (replay cutoff s h).failed = true
    · exact ih hf hprefix
    rw [replay_append, replay_singleton] at hfailed
    have hl : (replay cutoff s h).pending ≠ [] := by
      intro hnil
      exact hf (by simpa [recordFlag, hnil] using hfailed)
    obtain ⟨h₀, n, task, rest, he, hs, hp, hd, hn⟩ :=
      freshQueue_active_firstStage cutoff s hc hstart h hl
    have hj : replay cutoff s h =
        {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
      rw [he, replay_append]
      exact replay_blanks cutoff _ task rest hp n hn
    let k : Fin M := ⟨score cutoff s h₀, freshQueue_active_score_lt cutoff s h₀ (by rw [hp]; simp)⟩
    have hfailed₀ : (replay cutoff s h₀).failed = false := by
      rw [hj] at hf
      exact Bool.eq_false_iff.mpr hf
    cases b
    · have hb : cutoff ≤ task.distance + n + 1 := by
        by_contra! hh
        simp [hj, recordFlag, RayTask.advanceBy, Nat.not_le_of_gt hh, hfailed₀] at hfailed
      have hlen : cutoff - 1 ≤ n + 1 := by omega
      right
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨h₀, hs⟩, ?_⟩⟩
      have hFF : F ∈ Adaptive.report (query cutoff s)
          ((h₀ ++ List.replicate (cutoff - 1) false) ++
            List.replicate (n + 1 - (cutoff - 1)) false) := by
        rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le hlen]
        simpa only [he, List.replicate_succ', List.append_assoc] using hF
      exact report_prefix (query cutoff s) _ _ hFF
    · have hconf : conflicts (task.advanceBy n) (replay cutoff s h₀) = true := by
        by_contra! hh
        have hfalse : conflicts (task.advanceBy n) (replay cutoff s h₀) = false :=
          Bool.eq_false_iff.mpr hh
        have heq : conflicts (task.advanceBy n)
            {replay cutoff s h₀ with pending := task.advanceBy n :: rest, failed := false} = false := hfalse
        simp [hj, recordFlag, heq, hfailed₀] at hfailed
      have hmem : n ∈ conflictOffsets cutoff (replay cutoff s h₀) := by
        change (replay cutoff s h₀).pending = task :: rest at hp
        simp only [conflictOffsets, hp, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hconf⟩
      left
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨h₀, hs⟩, ?_⟩⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hmem, by simpa only [he] using hF⟩⟩

/-- The ideal chronological scheduler from a reserved marked root
has the exact finite collision and geometric-timeout budget. -/
theorem marked_ideal_failure_probability (cutoff : ℕ) (root : Site d) (K : ℕ) (hc : 1 < cutoff) (p : I) :
    let s := initialMarked root K
    let M := 1+2*d*searchBudget d K
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    μ (idealFails cutoff s) ≤
      (M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) +
        (M : ℝ≥0∞) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1) := by
  intro s M μ
  have hM : s.discoveries.length + pendingBudget s.pending = M := by
    change (initialMarked root K).discoveries.length + pendingBudget (initialMarked root K).pending = M
    rw [initialMarked_budget]
    rfl
  have hsub : idealFails cutoff s ⊆ collisionReports cutoff s M ∪ timeoutReports cutoff s M := by
    rintro F ⟨n,hn⟩
    have he := freshQueue_failure_cases cutoff s hc
      (fun t ht => (initialMarked_task_data root K ht).2.1.le) rfl
      (Adaptive.history (query cutoff s) F n)
    rw [hM] at he
    apply he hn
    change Adaptive.history (query cutoff s) F (Adaptive.history (query cutoff s) F n).length = _
    rw [Adaptive.length_history]
  have htime : μ (timeoutReports cutoff s M) ≤
      (M : ℝ≥0∞) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1) := by
    unfold timeoutReports
    calc
      _ ≤ ∑ k : Fin M, μ (⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
          Adaptive.report (query cutoff s) (h.val ++ List.replicate (cutoff - 1) false)) :=
        measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : Fin M, (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1) :=
        Finset.sum_le_sum fun k _ => Adaptive.stage_timeout_le _ _ k.val (cutoff - 1) p
      _ = _ := by simp [nsmul_eq_mul]
  let bad (h : List Bool) := conflictOffsets cutoff (replay cutoff s h)
  have hbad (h : List Bool) : (bad h).card ≤ M := by
    apply (conflictOffsets_card cutoff _).trans
    have hb := replay_budget cutoff s h
    rw [hM] at hb
    omega
  let E (k : Fin M) := ⋃ h : {h // Adaptive.FirstStage (score cutoff s) k.val h},
    ⋃ i ∈ bad h.val, Adaptive.report (query cutoff s) (h.val ++ List.replicate i false ++ [true])
  have hcoll : μ (collisionReports cutoff s M) ≤ (M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) := by
    change μ (⋃ k : Fin M, E k) ≤ _
    calc
      _ ≤ ∑ k : Fin M, μ (E k) := measure_iUnion_fintype_le μ E
      _ ≤ ∑ _ : Fin M, (M : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) :=
        Finset.sum_le_sum fun k _ => Adaptive.stage_forbidden_hit_le (query cutoff s) (score cutoff s)
          k.val M bad hbad p
      _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hcoll htime))

/-- All initial rays start one step away from the reserved mark. They
are disjoint in parallel directions and none revisits the root. -/
theorem registered_markedInitial (root : Site d) (K : ℕ) :
    Registered [] (initialMarked root K) [] := by
  refine ⟨?_,by simp [ClearParallel],?_,?_⟩
  · have hn : (ports d).Nodup := by
      change ((List.ofFn fun i : Fin d => i).product [false,true]).Nodup
      exact (List.nodup_ofFn_ofInjective (fun _ _ h => h)).product (by decide)
    unfold initialMarked
    rw [List.pairwise_map]
    apply hn.imp
    rintro ⟨i,l⟩ ⟨j,r⟩ hne haxis
    change i = j at haxis
    subst j
    apply Set.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,ha,hea⟩ := hx
    obtain ⟨b,hb,heb⟩ := hx'
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    have h := congrFun (hea.trans heb.symm) i
    change raySite root (i,l) a i = raySite root (i,r) b i at h
    cases l <;> cases r <;> simp [raySite] at h hne <;> omega
  · intro x hx task ht hbad
    have hroot : x = root := by simpa [initialMarked] using hx
    subst x
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨k,hk,hsite⟩ := hbad
    change 1 ≤ k at hk
    have he : raySite root v k = raySite root v 0 := hsite.trans (by funext x; simp [raySite])
    have := raySite_injective root v he
    omega
  · intro t ht
    right
    exact List.mem_singleton.mpr (initialMarked_task_data root K (by simpa using ht)).1

private theorem noSeeds_safe (cutoff : ℕ) (s : SearchState d) (h : List Bool) :
    SeedSafeHistory cutoff [] s h := by
  induction h generalizing s with
  | nil => trivial
  | cons b h ih => exact ⟨fun _ _ _ _ _ hm => (List.not_mem_nil hm).elim, ih _⟩

private theorem marked_repeat_witness (cutoff : ℕ) (root : Site d) (K : ℕ)
    (hc : 1 < cutoff) (h : List Bool) (j : ℕ) :
    let s := initialMarked root K
    (replay cutoff s h).pending ≠ [] →
    Adaptive.repeated (query cutoff s) (h.take j) →
    Nonempty (ActiveRepeat cutoff s [] (s.discoveries.length + pendingBudget s.pending) h j) := by
  intro s
  let seeds : List (Site d) := []
  intro hl hre
  let hj := h.take j
  have haj := active_take cutoff s h j hl
  obtain ⟨l, hl, he⟩ := hre
  obtain ⟨q, hq, hqsite⟩ := earlier_query_archived cutoff s [] hj l hl haj
  obtain ⟨h₀, n, task, rest, heq, hfirst, hp, _, hn⟩ :=
    freshQueue_active_firstStage cutoff s hc
      (fun t ht => (initialMarked_task_data root K ht).2.1.le) hj haj
  change (replay cutoff s h₀).pending = task :: rest at hp
  have hstate : replay cutoff s hj = {replay cutoff s h₀ with pending := task.advanceBy n :: rest} := by
    rw [heq, replay_append]
    exact replay_blanks cutoff _ task rest hp n hn
  have hpend : (replay cutoff s hj).pending = task.advanceBy n :: rest := by rw [hstate]
  have hq' : q.site = query cutoff s hj := hqsite.trans he
  have hqsite' : q.site = (task.advanceBy n).site := by simpa [query, hpend] using hq'
  have hreg := registered_replay cutoff seeds s [] hj (registered_markedInitial root K)
    (noSeeds_safe cutoff s hj)
  have hf := repeated_active_transverse_blank hreg hpend hq hqsite'
  have hanchor : q.anchor ∈ seeds ++ (replay cutoff s h).discoveries := by
    apply List.mem_append.mpr
    apply (hreg.anchors q (List.mem_append_right _ hq)).imp_right
    have hex := replay_append cutoff s hj (h.drop j)
    rw [List.take_append_drop j h] at hex
    rw [hex]
    exact fun ha => discoveries_subset_replay cutoff (replay cutoff s hj) (h.drop j) ha
  exact ⟨⟨⟨score cutoff s h₀, freshQueue_active_score_lt cutoff s h₀
    (by rw [hp]; simp)⟩, h₀, n, task, rest, q, heq, hfirst, hp, hn, hq', hf.1, hanchor⟩⟩

/-- Repeated physical sites during the active tagged report are
charged by stage, transverse axis, and booked anchor. -/
theorem marked_repeat_budget (cutoff : ℕ) (root : Site d) (K : ℕ) (hc : 1 < cutoff)
    (h : List Bool) (axis : Fin d) :
    let s := initialMarked root K
    let M := s.discoveries.length + pendingBudget s.pending
    (replay cutoff s h).pending ≠ [] →
    Adaptive.previousRepeats (query cutoff s) h ≤ M*(d*M) := by
  intro s M hl
  let seeds : List (Site d) := []
  let repeats := (Finset.range h.length).filter fun j => Adaptive.repeated (query cutoff s) (h.take j)
  change repeats.card ≤ _
  let target := (Finset.univ : Finset (Fin M)) ×ˢ
    ((Finset.univ : Finset (Fin d)) ×ˢ (seeds ++ (replay cutoff s h).discoveries).toFinset)
  have hex (j : ℕ) (hj : j ∈ repeats) : Nonempty (ActiveRepeat cutoff s seeds M h j) :=
    marked_repeat_witness cutoff root K hc h j hl (Finset.mem_filter.mp hj).2
  let witness (j : ℕ) (hj : j ∈ repeats) := Classical.choice (hex j hj)
  let pick (j : ℕ) : Fin M × Fin d × Site d := if hj : j ∈ repeats then
      let w := witness j hj
      (w.stage, w.old.direction.1, w.old.anchor)
    else (⟨0,by change 0 < 1 + _; omega⟩, axis, 0)
  have hcard : repeats.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro j hj
      change j ∈ repeats at hj
      change pick j ∈ target
      simp only [pick, dite_eq_left hj, target, Finset.mem_product, Finset.mem_univ, true_and, List.mem_toFinset]
      exact (witness j hj).oldAnchor
    · intro a ha b hb he
      change a ∈ repeats at ha
      change b ∈ repeats at hb
      simp only [pick, dite_eq_left ha, dite_eq_left hb, Prod.mk.injEq] at he
      exact ActiveRepeat.index_eq (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) (witness a ha) (witness b hb) he.1 he.2.1 he.2.2
  refine hcard.trans ?_
  simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul_left M
  apply Nat.mul_le_mul_left d
  refine (List.toFinset_card_le _).trans ?_
  have hb := replay_budget cutoff s h
  simp only [seeds,List.nil_append]
  change (replay cutoff s h).discoveries.length ≤ s.discoveries.length + pendingBudget s.pending
  omega

private theorem marked_repeat_physical_blank (cutoff : ℕ) (root : Site d) (K : ℕ)
    (F : Site d ⊕ ℕ → Bool) (n : ℕ) :
    let s := initialMarked root K
    let ask := query cutoff s
    let h := Adaptive.history ask F n
    (replay cutoff s h).pending ≠ [] →
    (∀ j < n, Adaptive.answer ask F j = F (.inl (ask (Adaptive.history ask F j)))) →
    Adaptive.repeated ask h → F (.inl (ask h)) = false := by
  intro s ask h
  intro hl hagree hr
  obtain ⟨j, hj, hq⟩ := hr
  have hj' : j < n := by simpa [h] using hj
  have htake : h.take j = Adaptive.history ask F j := Adaptive.history_take ask F hj'.le
  have hx : Adaptive.answer ask F j = F (.inl (ask h)) := by
    rw [hagree j hj']
    change F (.inl (ask (Adaptive.history ask F j))) = F (.inl (ask h))
    rw [← htake, hq]
  by_contra! hbad
  have hf : F (.inl (ask h)) = true := by simpa using hbad
  have hb : h[j] = true := by
    change (Adaptive.history ask F n)[j] = true
    exact (Adaptive.history_get ask F hj').trans (hx.trans hf)
  have hm := earlier_true_discovered cutoff s h j hj hl hb
  obtain ⟨q, hqmem, hqs⟩ := earlier_query_archived cutoff s [] h j hj hl
  have hg := registered_replay cutoff [] s [] h (registered_markedInitial root K) (noSeeds_safe cutoff s h)
  cases hp : (replay cutoff s h).pending with
  | nil => exact hl hp
  | cons task rest =>
    have hqtask : q.site = task.site := by
      rw [hqs, show query cutoff s (h.take j) = query cutoff s h from hq]
      simp [query, hp]
    exact (repeated_active_transverse_blank hg hp hqmem hqtask).2 (hqs.symm ▸ hm)

/-- The first active discrepancy can occur only on a charged
transverse repeat whose independent numbered coin is true. -/
theorem marked_activeDisagrees_probability (cutoff : ℕ) (root : Site d) (K : ℕ)
    (hc : 1 < cutoff) (axis : Fin d) (p : I) :
    let s := initialMarked root K
    let M := s.discoveries.length + pendingBudget s.pending
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    μ (activeDisagrees cutoff s) ≤ ((M*(d*M)+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  intro s M μ
  apply (measure_mono ?_).trans (Adaptive.bounded_repeat_failure (query cutoff s) (M*(d*M)+1) p)
  rintro F ⟨n,hl,hagree,hdiff⟩
  let ask := query cutoff s
  let h := Adaptive.history ask F n
  have hre : Adaptive.repeated ask h := by
    by_contra hn
    apply hdiff
    unfold Adaptive.answer Adaptive.source
    change F (if Adaptive.repeated ask h then .inr h.length else .inl (ask h)) = _
    rw [ite_eq_right hn]
  have hb := marked_repeat_physical_blank cutoff root K F n hl hagree hre
  change Adaptive.answer ask F n ≠ F (.inl (ask h)) at hdiff
  rw [hb] at hdiff
  exact ⟨n,hre,Nat.lt_succ_of_le (marked_repeat_budget cutoff root K hc h axis hl),by simpa using hdiff⟩

/-- The single-root raw coupling pays only the numbered ideal failures
and active repeat disagreements, with no extra seed exclusions. -/
theorem marked_raw_joint_failure (cutoff : ℕ) (root : Site d) (K : ℕ) (hc : 1 < cutoff)
    (axis : Fin d) (p : I) :
    let s := initialMarked root K
    let M := 1+2*d*searchBudget d K
    let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,p))
    μ (idealFails cutoff s ∪ activeDisagrees cutoff s) ≤
      ((M : ℝ≥0∞)^2 * ENNReal.ofReal (p : ℝ) +
        (M : ℝ≥0∞) * (↑(unitInterval.toNNReal (σ p)) : ℝ≥0∞) ^ (cutoff - 1)) +
          ((M*(d*M)+1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (p : ℝ) := by
  intro s M μ
  have hM : s.discoveries.length + pendingBudget s.pending = M := by
    change (initialMarked root K).discoveries.length + pendingBudget (initialMarked root K).pending = M
    rw [initialMarked_budget]
    rfl
  have hactive := marked_activeDisagrees_probability cutoff root K hc axis p
  dsimp only at hactive
  rw [show (initialMarked root K).discoveries.length + pendingBudget (initialMarked root K).pending = M from hM] at hactive
  exact (measure_union_le _ _).trans (add_le_add (marked_ideal_failure_probability cutoff root K hc p) hactive)

/-- At the actual quarter-box cutoff, the whole raw marked scheduler
has a power bound uniformly over the choice of tagged root. -/
theorem eventually_kinetic_marked_raw_power (c γ : ℝ) (hc : 0 ≤ c)
    (hγ : γ < 1-c*Real.log ((2*(d : ℝ)+1)^2)) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ q : I, (q : ℝ) = p →
      ∀ (root : Site d) (axis : Fin d),
      let K := Affine.depth c p
      let cutoff := Retention.ClippedProbeScale.box p / 4
      let s := initialMarked root K
      let μ := Measure.infinitePi (fun _ : Site d ⊕ ℕ => Ber(true,false,q))
      (μ (idealFails cutoff s ∪ activeDisagrees cutoff s)).toReal ≤
        (((d : ℝ)+1)*(1+2*(d : ℝ))^2+(1+2*(d : ℝ))+1) * p^γ := by
  let D : ℝ := (2*(d : ℝ)+1)^2
  let C : ℝ := ((d : ℝ)+1)*(1+2*(d : ℝ))^2+(1+2*(d : ℝ))+1
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [show (0 : ℝ) ≤ d by positivity]
  have hp8 : ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ 1/8 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num))
  filter_upwards [hp8,Retention.ClippedProbeScale.logDensity_tendsto.eventually_ge_atTop 3,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)), Affine.eventually_exploration_power 0 hc hD hγ]
    with p hp8 hH hp hpow
  intro q hq root axis K cutoff s μ
  have hp0 : 0 < p := hp
  have hcut : 1 < cutoff := (kinetic_quarter_bounds hp0 hp8 (by linarith)).1
  have htail : (1-p)^(cutoff-1) ≤ p := kinetic_timeout_tail hp0 hp8 hH
  let M := 1+2*d*searchBudget d K
  let t := (↑(unitInterval.toNNReal (σ q)) : ℝ≥0∞)
  have ht : t.toReal = 1-p := by
    change (unitInterval.toNNReal (σ q) : ℝ) = _
    rw [unitInterval.coe_toNNReal]
    exact congrArg (1-·) hq
  have he := marked_raw_joint_failure cutoff root K hcut axis q
  change μ _ ≤ ((M : ℝ≥0∞)^2 * ENNReal.ofReal (q : ℝ) +
    (M : ℝ≥0∞)*t^(cutoff-1)) + ((M*(d*M)+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (q : ℝ) at he
  let p₀ := unitInterval.toNNReal q
  let q₀ := unitInterval.toNNReal (σ q)
  let N := M*(d*M)+1
  have hpc : ENNReal.ofReal (q : ℝ) = (p₀ : ℝ≥0∞) := by
    rw [← unitInterval.coe_toNNReal q,ENNReal.ofReal_coe_nnreal]
  have hval : ((M : ℝ≥0∞)^2 * ENNReal.ofReal (q : ℝ) + (M : ℝ≥0∞)*t^(cutoff-1)) +
      (N : ℝ≥0∞)*ENNReal.ofReal (q : ℝ) =
      ((((M : ℝ≥0)^2*p₀ + (M : ℝ≥0)*q₀^(cutoff-1)) + (N : ℝ≥0)*p₀ : ℝ≥0) : ℝ≥0∞) := by
    rw [hpc]
    push_cast
    rfl
  change μ _ ≤ _ + (N : ℝ≥0∞)*ENNReal.ofReal (q : ℝ) at he
  rw [hval] at he
  have hv := ENNReal.toReal_mono ENNReal.coe_ne_top he
  rw [ENNReal.coe_toReal] at hv
  have hreal : (μ (idealFails cutoff s ∪ activeDisagrees cutoff s)).toReal ≤
      ((M : ℝ)^2*p+(M : ℝ)*(1-p)^(cutoff-1))+((M : ℝ)*((d : ℝ)*M)+1)*p := by
    simpa [p₀,q₀,unitInterval.coe_symm_eq,hq,N] using hv
  let g := (2*(d : ℝ)+1)^K
  have hg : 1 ≤ g := one_le_pow₀ (by linarith only [show (0 : ℝ) ≤ d by positivity])
  have hm : (M : ℝ) ≤ (1+2*(d : ℝ))*g := by
    have hB : (searchBudget d K : ℝ) ≤ g := by
      dsimp [g]
      exact_mod_cast searchBudget_exp_le d K
    dsimp only [M]
    push_cast
    nlinarith only [hB,hg,mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 2*d by positivity)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (M : ℝ)) hm 2
  have hlin : (M : ℝ) ≤ (1+2*(d : ℝ))*g^2 := by
    exact hm.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g-1)]) (by positivity))
  have hcoeff : ((d : ℝ)+1)*(M : ℝ)^2+(M : ℝ)+1 ≤ C*g^2 := by
    dsimp only [C]
    nlinarith only [hlin, one_le_pow₀ hg (n := 2),
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ (d : ℝ)+1 by positivity)]
  have htrans : ((M : ℝ)^2*p+(M : ℝ)*(1-p)^(cutoff-1))+((M : ℝ)*((d : ℝ)*M)+1)*p ≤
      (((d : ℝ)+1)*(M : ℝ)^2+(M : ℝ)+1)*p := by
    nlinarith only [mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ M by positivity)]
  have hpw : g^2*p ≤ p^γ := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simpa [D,K] using hpow
  exact (hreal.trans htrans).trans ((mul_le_mul_of_nonneg_right hcoeff hp0.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpw (by dsimp [C]; positivity)))

set_option maxHeartbeats 1000000 in
/-- The actual stopped marked-root footprint is contained in one
deterministic inspection box, uniformly in all flag fields. -/
theorem markedStopped_footprint_subset (cutoff : ℕ) (root : Site d) (K : ℕ)
    (hc : 1 < cutoff) (field : Site d → Bool) :
    transcriptFootprint cutoff (initialMarked root K) (markedStoppedFlags cutoff root K field) ⊆
      inspectionBox root ((K+1)*cutoff+1) := by
  let s := initialMarked root K
  let flags := markedStoppedFlags cutoff root K field
  have hs : BoundedQueue root root K cutoff s := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rw [(initialMarked_task_data root K ht).2.1]
      exact hc
    · intro t ht
      obtain ⟨hr,_,hd⟩ := initialMarked_task_data root K ht
      refine ⟨hd.le,root,Or.inl rfl,?_⟩
      rw [hr,hd]
      simp [Nearby]
    · intro x hx
      have hx' : x = root := by simpa [s,initialMarked] using hx
      refine ⟨root,Or.inl rfl,fun i => ?_⟩
      simp only [hx',sub_self,abs_zero]
      positivity
  intro x hx
  apply mem_inspectionBox.mpr
  have hfoot : ∃ a, (a = root ∨ a = root) ∧ Nearby a x ((K+1)*cutoff+1) := by
    rcases Finset.mem_union.mp hx with hq | hm
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
      have he := markedStoppedFlags_no_dummy cutoff root K field j (Finset.mem_range.mp hj)
      cases hp : (replay cutoff s (flags.take j)).pending with
      | nil => exact (he hp).elim
      | cons t rest =>
        have hb := boundedQueue_replay hc s (flags.take j) hs
        change ∃ a, (a = root ∨ a = root) ∧ Nearby a (query cutoff s (flags.take j)) _
        have hquery : query cutoff s (flags.take j) = t.site := by unfold query; rw [hp]
        rw [hquery]
        exact boundedQueue_site hb (by rw [hp]; exact List.mem_cons_self)
    · exact (boundedQueue_replay hc s flags hs).2.2 _ (List.mem_toFinset.mp hm)
  rcases hfoot with ⟨_,rfl | rfl,h⟩ <;> exact h

/-- For a tagged root whose inspection box and its shell lie in the
volume, the chance of a cut spoiling its actual stopped report is
uniform in the flags and linear in the cut rate. -/
theorem markedStopped_cut_failure_le (sites : Finset (Site d)) (cutoff : ℕ) (root : Site d)
    (K : ℕ) (hc : 1 < cutoff) (field : Site d → Bool) (rate : I)
    (hs : HasShell sites (inspectionBox root ((K+1)*cutoff+1))) :
    let F := transcriptFootprint cutoff (initialMarked root K) (markedStoppedFlags cutoff root K field)
    cutLaw sites rate {c | ¬Intact (sampleVolume sites c) F} ≤
      (((2*((K+1)*cutoff+1)+1)^d : ℕ) : ℝ≥0∞) * (2*d : ℕ) * ENNReal.ofReal (rate : ℝ) := by
  intro F
  let region := inspectionBox root ((K+1)*cutoff+1)
  have hsub : F ⊆ region := markedStopped_footprint_subset cutoff root K hc field
  calc
    _ ≤ cutLaw sites rate {c | ¬Intact (sampleVolume sites c) region} := measure_mono (by
      intro c hbad hgood
      exact hbad (fun x hx => hgood x (hsub hx)))
    _ ≤ (region.card : ℝ≥0∞)*(2*d : ℕ)*ENNReal.ofReal (rate : ℝ) :=
      local_cut_failure_le sites region hs rate
    _ ≤ _ := by gcongr; exact inspectionBox_card _ _

end LorentzMirror.Affine.Raw

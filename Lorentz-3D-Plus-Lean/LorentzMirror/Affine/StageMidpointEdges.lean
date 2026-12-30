import LorentzMirror.Affine.StageChildEdges
import LorentzMirror.Affine.RawMidpointHits

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

theorem initial_pending_le_plan (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (_h : CompleteFlags cutoff s flags) : s.pending.length ≤
    (forestPlan s.discoveries.length s.idealRoots).length := by
  obtain ⟨rest, he, _⟩ := forestPlan_initial_prefix s.discoveries.length s.idealRoots [] (by simp)
  rw [List.append_nil] at he
  rw [he, List.length_append]
  simp [SearchState.idealRoots]

/-- Root slots zero and one are the first midpoint, and slots two and
three are the second. The slot names are fixed by the initial queue. -/
def midpointSlot (second upper : Bool) : ℕ :=
  (if second then 2 else 0) + if upper then 1 else 0

def midpointStage (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second upper : Bool) : StageScans (initial lo₁ lo₂ normal K) :=
  ⟨midpointSlot second upper, lt_of_lt_of_le
    (by cases second <;> cases upper <;> simp [midpointSlot, initial])
    (initial_pending_le_plan cutoff _ flags h)⟩

theorem midpointStage_birth (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (flags : List Bool) (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (second upper : Bool) :
    (midpointTask (if second then lo₂ else lo₁) normal upper K).SameRay
      (acceptedStageTask cutoff _ flags h (midpointStage cutoff lo₁ lo₂ normal K flags h second upper)) := by
  let s := initial lo₁ lo₂ normal K
  let i := midpointStage cutoff lo₁ lo₂ normal K flags h second upper
  have hi : i.val < s.pending.length := by cases second <;> cases upper <;> simp [midpointStage, midpointSlot, initial, s, i]
  have he : s.pending[i.val]'hi = midpointTask (if second then lo₂ else lo₁) normal upper K := by
    cases second <;> cases upper <;> rfl
  have hb := completed_initial_task_at cutoff s flags h i.val hi
    ((List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ i.isLt)
  rw [he] at hb
  exact hb

/-- Any accepted task with a specified midpoint birth is the first mark
on that exact half-line, even if the other midpoint lies on the same axis. -/
theorem accepted_midpoint_first (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (field : Site d → Bool)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) field flags)
    (lo : Site d) (upper : Bool) (t : RayTask d)
    (ht : AcceptedRay cutoff (initial lo₁ lo₂ normal K) flags t)
    (hbirth : (midpointTask lo normal upper K).SameRay t) :
    MidpointFirst field lo normal upper t.site := by
  let s := initial lo₁ lo₂ normal K
  have hm := physical_report_discoveries_marked cutoff s field flags (by simp [s, initial])
    hreport t.site (List.mem_toFinset.mp ht.site_mem_erased)
  obtain ⟨pref, rest, todo, he, hpend, _⟩ := ht
  obtain ⟨base, n, born, rs, hpref, hbase, hb, htime⟩ :=
    active_scan_birth cutoff lo₁ lo₂ normal K hc pref (by rw [hpend]; simp)
  have hp' : replay cutoff s pref = {replay cutoff s base with pending := born.advanceBy n :: rs} := by
    rw [hpref, replay_append]
    exact replay_blanks cutoff _ born rs hbase n htime
  have ht' : born.advanceBy n = t := by
    have h := congrArg SearchState.pending hp'
    rw [hpend] at h
    exact (List.cons.inj h).1.symm
  have hr : born.SameRay t := ht' ▸ ⟨rfl,rfl,rfl⟩
  have hk := hr.2.2.trans hbirth.2.2.symm
  have hd : born.distance = 0 := by
    rcases hb with ⟨hb,_⟩ | ⟨_,_,hk'⟩
    · exact (initial_task_data lo₁ lo₂ normal K hb).2
    · change born.depth = K at hk
      omega
  have hq : born = midpointTask lo normal upper K :=
    RayTask.eq_of_same_of_distance (RayTask.sameRay_trans hr
      ⟨hbirth.1.symm,hbirth.2.1.symm,hbirth.2.2.symm⟩) hd
  have hdist (i : ℕ) : (born.advanceBy i).site = midpointRay lo normal upper i := by
    rw [hq]
    cases upper <;> simp [midpointTask, RayTask.advanceBy, RayTask.site, midpointRay]
  have hf : flags = base ++ List.replicate n false ++ [true] ++ rest := by rw [he, hpref]
  have hquery (j : ℕ) (hj : j ≤ n) :
      query cutoff s (base ++ List.replicate j false) = midpointRay lo normal upper j := by
    unfold query
    rw [replay_append, replay_blanks cutoff _ born rs hbase j (by omega)]
    exact hdist j
  exact ⟨n, by rw [← ht', hdist], hm, fun j hj => hquery j hj.le ▸ flag_at_blank_offset hf hj hreport⟩

theorem acceptedStageTask_site (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (h : CompleteFlags cutoff s flags) (i : StageScans s) :
    forestSite cutoff s flags (discoveryLabel s i) = (acceptedStageTask cutoff s flags h i).site := by
  have hi : i.val < (acceptedRays cutoff s flags).length :=
    (List.Forall₂.length_eq (completed_initial_linked cutoff flags s h).alignment).symm ▸ i.isLt
  have hl : s.discoveries.length ≤ (discoveryLabel s i).val := Nat.le_add_right _ _
  unfold forestSite
  rw [replay_discoveries_eq_acceptedRays, List.getElem?_append_right hl]
  rw [show (discoveryLabel s i).val - s.discoveries.length = i.val by simp [discoveryLabel],
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- The central edges of the two midpoint windows have exactly the
predetermined opposite inward stage ports. The proof uses the actual
first marked endpoints, including a zero-length half-search. -/
theorem midpoint_stage_central_route (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool)
    (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (second : Bool) :
    let s := initial lo₁ lo₂ normal K
    let E := stagePortEquiv V cutoff s flags (by simp [s, initial]) h hfit
    let left : StagePort s := (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second false), (normal,true))
    let right : StagePort s := (discoveryLabel s (midpointStage cutoff lo₁ lo₂ normal K flags h second true), (normal,false))
    ErasedRoute V (fun x => (η x).2) (transcriptErased cutoff s flags) (E left).val (E right).val := by
  intro s E left right
  let lo := if second then lo₂ else lo₁
  have hlo : lo = lo₁ ∨ lo = lo₂ := by cases second <;> simp [lo]
  obtain ⟨r, _, hl, hr, _, _, hlport, hrport, hroute⟩ :=
    physical_midpoint_root V cutoff lo₁ lo₂ normal K hc flags η hfield hreport hintact h.1 h.2 lo hlo
  have hfirst (upper : Bool) : MidpointFirst (fun x => (η x).1) lo normal upper
      (acceptedStageTask cutoff s flags h (midpointStage cutoff lo₁ lo₂ normal K flags h second upper)).site :=
    accepted_midpoint_first cutoff lo₁ lo₂ normal K hc flags _ hreport lo upper _
      (acceptedStageTask_accepted cutoff s flags h _) (midpointStage_birth cutoff lo₁ lo₂ normal K flags h second upper)
  have hleft : (E left).val = r.endpoint₁ := by
    apply Prod.ext
    · apply Subtype.ext
      change forestSite cutoff s flags (discoveryLabel s
        (midpointStage cutoff lo₁ lo₂ normal K flags h second false)) = _
      rw [acceptedStageTask_site cutoff s flags h]
      exact (hfirst false).unique hl
    · obtain ⟨t, _, hbirth, _, hp⟩ := hlport
      change (normal,true) = r.endpoint₁.2
      rw [hp, ← hbirth.2.1]
      rfl
  have hright : (E right).val = r.endpoint₂ := by
    apply Prod.ext
    · apply Subtype.ext
      change forestSite cutoff s flags (discoveryLabel s
        (midpointStage cutoff lo₁ lo₂ normal K flags h second true)) = _
      rw [acceptedStageTask_site cutoff s flags h]
      exact (hfirst true).unique hr
    · obtain ⟨t, _, hbirth, _, hp⟩ := hrport
      change (normal,false) = r.endpoint₂.2
      rw [hp, ← hbirth.2.1]
      rfl
  rwa [hleft,hright]

end LorentzMirror.Affine.Raw

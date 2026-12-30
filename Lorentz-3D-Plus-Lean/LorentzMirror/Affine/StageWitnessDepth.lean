import LorentzMirror.Affine.StageWitnessWalk
import LorentzMirror.Affine.StageTreeSlots

open scoped Classical

open LorentzMirror.Moments MeasureTheory
open scoped ENNReal

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

private theorem forestChild_depth (q : ForestRay d) (j : ℕ) {r : ForestRay d}
    (hr : r ∈ q.children j) : r.depth + 1 = q.depth := by
  cases hd : q.depth with
  | zero => simp [ForestRay.children,hd] at hr
  | succ k =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children,hd] using hr)
    rfl

private theorem forestChild_parent (q : ForestRay d) (j : ℕ) {r : ForestRay d}
    (hr : r ∈ q.children j) : r.parent = some j := by
  cases hd : q.depth with
  | zero => simp [ForestRay.children,hd] at hr
  | succ k =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children,hd] using hr)
    rfl

/-- An internal child slot has residual depth one less than the stage
that appended it. The exact parent index is retained by queue replay. -/
theorem forestPlan_parent_depth (start : ℕ) (rays : List (ForestRay d))
    (hEarlier : ∀ r ∈ rays, ∀ p, r.parent = some p → p < start)
    (i : ℕ) (hi : i < (forestPlan start rays).length)
    (p : ℕ) (hp : start ≤ p) (h : (forestPlan start rays)[i].parent = some p) :
    ∃ j : Fin (forestPlan start rays).length, start + j.val = p ∧
      (forestPlan start rays)[i].depth + 1 = ((forestPlan start rays).get j).depth := by
  fun_induction forestPlan start rays generalizing i p with
  | case1 => simp at hi
  | case2 start q tail ih =>
    cases i with
    | zero =>
      have hq := hEarlier q (by simp) p h
      omega
    | succ i =>
      let next := tail ++ q.children start
      have hi' : i < (forestPlan (start+1) next).length := by
        simpa only [forestPlan, List.length_cons, Nat.succ_lt_succ_iff] using hi
      let r := (forestPlan (start+1) next)[i]
      have hr : r.parent = some p := h
      by_cases he : p = start
      · have hm := forestPlan_oldParent_mem (start+1) next r (List.getElem_mem hi') p (by omega) hr
        have hrt : r ∈ q.children start := (List.mem_append.mp hm).resolve_left fun ht => by
          have hlt := hEarlier r (List.mem_cons_of_mem _ ht) p hr
          omega
        exact ⟨⟨0,by simp⟩,by change start + 0 = p; omega,forestChild_depth q start hrt⟩
      · have hNext : ∀ r ∈ next, ∀ p, r.parent = some p → p < start+1 := by
          intro a ha k hk
          rcases List.mem_append.mp ha with ht | hc
          · exact Nat.lt_succ_of_lt (hEarlier a (List.mem_cons_of_mem _ ht) k hk)
          · have hk' := Option.some.inj (hk.symm.trans (forestChild_parent q start hc))
            omega
        obtain ⟨j,hj,hd⟩ := ih hNext i hi' p (by omega) hr
        exact ⟨⟨j.val+1,by simpa only [forestPlan,List.length_cons,Nat.add_lt_add_iff_right] using j.isLt⟩,
          by change start + (j.val + 1) = p; omega,hd⟩

theorem stageRay_parent_depth (s : SearchState d) (i : StageScans s) {p : ℕ}
    (h : (stageRay s i).parent = some p) :
    (stageRay s i).depth + 1 = (stageRay s (stageParentScan s i p h)).depth := by
  have hStart : s.discoveries.length ≤ p := by
    have hlabel := stageParentScan_label s i p h
    change s.discoveries.length + _ = p at hlabel
    omega
  obtain ⟨j,hj,hd⟩ := forestPlan_parent_depth s.discoveries.length s.idealRoots (by
    intro r hr q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
    cases hq) i.val i.isLt p hStart h
  have he : stageParentScan s i p h = j := Fin.ext (by
    change p - s.discoveries.length = j.val
    omega)
  exact he.symm ▸ hd

/-- Root distance plus residual depth is exactly the booked search
depth, in every midpoint half and in every marked-root child tree. -/
theorem stageTreeAddress_length_depth (s : SearchState d) (K : ℕ)
    (hdepth : ∀ t ∈ s.pending, t.depth = K) (i : StageScans s) :
    (stageTreeAddress s i).2.length + (stageRay s i).depth = K := by
  induction hv : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases h : (stageRay s i).parent with
    | none =>
      rw [stageTreeAddress_root s i h]
      simpa only [List.length_nil, Nat.zero_add, stageRay] using (initial_plan_atDepth K s hdepth _ (List.get_mem _ _)).2.mp h
    | some p =>
      let j := stageParentScan s i p h
      have hj : j.val < n := by rw [← hv]; exact stageParentScan_earlier s i p h
      have ha := ih j.val hj (i := j) rfl
      have hd := stageRay_parent_depth s i h
      rw [stageTreeAddress_child s i p h]
      change (stageTreeAddress s j).2.length + 1 + (stageRay s i).depth = K
      change (stageRay s i).depth + 1 = (stageRay s j).depth at hd
      omega

theorem midpointStage_address_length_le (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (i : StageScans (initial lo₁ lo₂ normal K)) :
    (stageTreeAddress (initial lo₁ lo₂ normal K) i).2.length ≤ K := by
  have h := stageTreeAddress_length_depth (initial lo₁ lo₂ normal K) K
    (fun t ht => (initial_task_data lo₁ lo₂ normal K ht).1) i
  omega

/-- For a selected same-midpoint route, the window shape alone supplies
the exact interior walk budget before the exterior edge is added. -/
theorem midpointStage_short_physical_walk (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (flags : List Bool)
    (h : CompleteFlags cutoff (initial lo₁ lo₂ normal K) flags)
    (hfit : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ V.sites)
    (ω : Environment d)
    (hcert : ∀ a b, midpointForestEdge cutoff lo₁ lo₂ normal K flags h a b →
      let E := stagePortEquiv V cutoff (initial lo₁ lo₂ normal K) flags (by simp [initial]) h hfit
      ErasedRoute V ω (transcriptErased cutoff (initial lo₁ lo₂ normal K) flags) (E a).val (E b).val)
    (second a b : Bool) (i j : StageScans (initial lo₁ lo₂ normal K))
    (hi : (stageTreeAddress _ i).1 = midpointSlot second a)
    (hj : (stageTreeAddress _ j).1 = midpointSlot second b) (u v : Port d) :
    let s := initial lo₁ lo₂ normal K
    let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
    let reg := stageRegistration E (midpointForestEdge cutoff lo₁ lo₂ normal K flags h)
    ∃ w : (interiorGraph V ω (transcriptErased cutoff s flags) (fun x => ∃ y, reg x y)).Walk
        (E (discoveryLabel s i,u)).val.1 (E (discoveryLabel s j,v)).val.1,
      w.length ≤ 2 * K + 1 := by
  intro s E reg
  let G := stageSiteGraphHom V cutoff s flags (by simp [s,initial]) h hfit u
    (midpointForestEdge cutoff lo₁ lo₂ normal K flags h) ω hcert
  obtain ⟨w,hw⟩ := midpointStage_walk_of_rootSlots cutoff lo₁ lo₂ normal K flags h second a b i j hi hj
  have hiK := midpointStage_address_length_le lo₁ lo₂ normal K i
  have hjK := midpointStage_address_length_le lo₁ lo₂ normal K j
  exact ⟨w.map G, (SimpleGraph.Walk.length_map G w).le.trans (by omega)⟩

/-- The selected report whose two endpoints have the same midpoint
ancestor. The witness retains its actual port labels and chosen cell. -/
noncomputable def midpointSelectedSameRoot (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (cell : Finset (Site d)) : Set (Site d → Bool × Matching d) :=
  {η |
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let core := transcriptErased cutoff s flags
    let ω := fun x => (η x).2
    (∀ x, (η x).1 = false → (η x).2 = Matching.straight d) ∧
      Intact V (transcriptFootprint cutoff s flags) ∧
      ∃ (h : CompleteFlags cutoff s flags) (hfit : core ⊆ V.sites),
        let E := stagePortEquiv V cutoff s flags (by simp [s,initial]) h hfit
        let reg := stageRegistration E (midpointForestEdge cutoff lo₁ lo₂ normal K flags h)
        ∃ (i j : StageScans s) (u v : Port d) (second a b : Bool),
          (stageTreeAddress s i).1 = midpointSlot second a ∧
          (stageTreeAddress s j).1 = midpointSlot second b ∧
          selectedExteriorPorts V ω core (fun x y => ¬reg x y) =
            some ((E (discoveryLabel s i,u)).val,(E (discoveryLabel s j,v)).val) ∧
          (E (discoveryLabel s j,v)).val.1.val ∈ cell}

theorem midpointSelectedSameRoot_charge (V : CutVolume d) (cutoff : ℕ)
    (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (cell : Finset (Site d)) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ (2*K+2)) *
      μ (midpointSelectedSameRoot V cutoff lo₁ lo₂ normal K hc cell) ≤ μ (windowDefect V cell) := by
  intro μ
  apply le_trans _ (midpointStageSelfLink_charge V cutoff lo₁ lo₂ normal K hc cell (2*K+2) hp hp1)
  gcongr
  intro η hη
  obtain ⟨hfield, hintact, h, hfit, i, j, u, v, second, a, b, hi, hj, hreport, hcell⟩ := hη
  let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  have hs := stoppedTranscript_report cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  have hcert := midpointForestEdge_route V cutoff lo₁ lo₂ normal K hc flags η hfield hs hintact h hfit
  obtain ⟨w,hw⟩ := midpointStage_short_physical_walk V cutoff lo₁ lo₂ normal K flags h hfit
    (fun x => (η x).2) hcert second a b i j hi hj u v
  exact ⟨hfield,hintact,h,hfit,_,_,hreport,hcell,w,by omega⟩

end LorentzMirror.Affine.Raw

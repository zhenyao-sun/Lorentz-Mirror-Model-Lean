import LorentzMirror.Affine.RawTermination
import LorentzMirror.Affine.CompletedPhysicalChildren
import LorentzMirror.Affine.IdealStageCoupling

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The sampled root is already known to be marked. Every first scan
starts one step out, including both directions on every axis. -/
def initialMarked (root : Site d) (depth : ℕ) : SearchState d where
  pending := (ports d).map fun v => ⟨root,v,1,depth⟩
  discoveries := [root]
  failed := false

theorem initialMarked_task_data (root : Site d) (depth : ℕ) {q : RayTask d}
    (hq : q ∈ (initialMarked root depth).pending) :
    q.anchor = root ∧ q.distance = 1 ∧ q.depth = depth := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨rfl,rfl,rfl⟩

theorem initialMarked_budget (root : Site d) (depth : ℕ) :
    pendingBudget (initialMarked root depth).pending = 2*d*searchBudget d depth := by
  simp [pendingBudget,initialMarked,ports,List.map_map,Function.comp_def,List.length_flatMap,
    List.ofFn_const,Nat.mul_comm,Nat.mul_assoc]

def markedScanLength (cutoff : ℕ) (d : ℕ) (depth : ℕ) : ℕ :=
  cutoff * (2*d*searchBudget d depth)

theorem markedRoot_terminates (cutoff : ℕ) (root : Site d) (depth : ℕ) (hc : 1 < cutoff)
    (h : List Bool) (hlen : markedScanLength cutoff d depth ≤ h.length) :
    (replay cutoff (initialMarked root depth) h).pending = [] := by
  let s := initialMarked root depth
  have hw : WithinCutoff cutoff s.pending := fun q hq => ((initialMarked_task_data root depth hq).2.1).symm ▸ hc
  by_contra ha
  have hf := replay_active_length_lt_fuel cutoff hc s h hw ha
  have hb := scanFuel_le cutoff s.pending
  change scanFuel cutoff s.pending ≤ cutoff * pendingBudget (initialMarked root depth).pending at hb
  rw [initialMarked_budget] at hb
  exact (not_lt_of_ge (hb.trans hlen)) hf

theorem markedRoot_port_accepted (cutoff : ℕ) (root : Site d) (depth : ℕ) (flags : List Bool)
    (hstop : (replay cutoff (initialMarked root depth) flags).pending = [])
    (hsucc : (replay cutoff (initialMarked root depth) flags).failed = false) :
    ∀ v : Port d, ∃ t, AcceptedRay cutoff (initialMarked root depth) flags t ∧
      t.anchor = root ∧ t.direction = v ∧ t.depth = depth := by
  intro v
  let q : RayTask d := ⟨root,v,1,depth⟩
  have hq : q ∈ (initialMarked root depth).pending := List.mem_map.mpr ⟨v,mem_ports v,rfl⟩
  obtain ⟨t,h,ht⟩ := pending_ray_accepted cutoff _ flags q hq hstop hsucc
  exact ⟨t,ht,h.1.symm,h.2.1.symm,h.2.2.symm⟩

/-- Every hit, including the first layer at the tagged marked site,
comes from a one-step-out scan. -/
theorem markedRoot_scan (V : CutVolume d) (cutoff : ℕ) (root : Site d) (depth : ℕ)
    (hc : 1 < cutoff) (flags : List Bool) (t : RayTask d)
    (hintact : Intact V (transcriptFootprint cutoff (initialMarked root depth) flags))
    (ht : AcceptedRay cutoff (initialMarked root depth) flags t) :
    Nonempty (AcceptedChildScan V cutoff (initialMarked root depth) flags t) := by
  apply acceptedChildScan_of_initial V cutoff depth hc _ flags t _ _ hintact ht
  · intro q h
    have hh := initialMarked_task_data root depth h
    exact ⟨hh.2.2,hh.2.1.symm ▸ hc⟩
  · intro q h _
    have hh := initialMarked_task_data root depth h
    exact ⟨by simp [initialMarked,hh.1], hh.2.1⟩

/-- Reserve the tagged mark before comparing flags. The ideal tape
still uses the latent independent Bernoulli coordinate at that site.
A visit to it must be excluded from the good coupling event. -/
def markedRootField (root : Site d) (F : Site d ⊕ ℕ → Bool) (x : Site d) : Bool :=
  if x = root then true else F (.inl x)

theorem replay_markedRootField_eq_latent (cutoff : ℕ) (root : Site d) (depth : ℕ)
    (F : Site d ⊕ ℕ → Bool) (n : ℕ)
    (havoid : ∀ j < n, (replay cutoff (initialMarked root depth)
      (Adaptive.physicalHistory (query cutoff (initialMarked root depth)) (fun x => F (.inl x)) j)).pending ≠ [] →
      query cutoff (initialMarked root depth)
        (Adaptive.physicalHistory (query cutoff (initialMarked root depth)) (fun x => F (.inl x)) j) ≠ root) :
    replay cutoff (initialMarked root depth)
        (Adaptive.physicalHistory (query cutoff (initialMarked root depth)) (markedRootField root F) n) =
      replay cutoff (initialMarked root depth)
        (Adaptive.physicalHistory (query cutoff (initialMarked root depth)) (fun x => F (.inl x)) n) := by
  let s := initialMarked root depth
  let ask := query cutoff s
  let a := markedRootField root F
  let b (x : Site d) := F (.inl x)
  change replay cutoff s (Adaptive.physicalHistory ask a n) = replay cutoff s (Adaptive.physicalHistory ask b n)
  have h (j : ℕ) (hj : j ≤ n) :
      replay cutoff s (Adaptive.physicalHistory ask a j) = replay cutoff s (Adaptive.physicalHistory ask b j) ∧
      ((replay cutoff s (Adaptive.physicalHistory ask b j)).pending = [] ∨
        Adaptive.physicalHistory ask a j = Adaptive.physicalHistory ask b j) := by
    induction j with
    | zero => exact ⟨rfl,Or.inr rfl⟩
    | succ j ih =>
      obtain ⟨hs,hist⟩ := ih (by omega)
      by_cases hz : (replay cutoff s (Adaptive.physicalHistory ask b j)).pending = []
      · constructor
        · rw [Adaptive.physicalHistory,Adaptive.physicalHistory,replay_append,replay_append,
            replay_singleton,replay_singleton,hs]
          simp [recordFlag,hz]
        · left
          rw [Adaptive.physicalHistory,replay_append,replay_singleton]
          simp [recordFlag,hz]
      · have he := hist.resolve_left hz
        have hn : Adaptive.physicalHistory ask a (j+1) = Adaptive.physicalHistory ask b (j+1) := by
          rw [Adaptive.physicalHistory,Adaptive.physicalHistory,he]
          have hh : ask (Adaptive.physicalHistory ask b j) ≠ root := havoid j (by omega) hz
          change Adaptive.physicalHistory ask b j ++ [a (ask (Adaptive.physicalHistory ask b j))] = _
          rw [show a (ask (Adaptive.physicalHistory ask b j)) = b (ask (Adaptive.physicalHistory ask b j)) by
            exact ite_eq_right hh]
        exact ⟨congrArg (replay cutoff s) hn,Or.inr hn⟩
  exact (h n le_rfl).1


/-- The same completed marked-root transcript supplies all first
arrows and, via the child certificate, all accepted descendant arrows. -/
theorem markedRoot_physical_hits (V : CutVolume d) (cutoff : ℕ) (root : Site d)
    (depth : ℕ) (hc : 1 < cutoff) (flags : List Bool)
    (η : Site d → Bool × Matching d)
    (hintact : Intact V (transcriptFootprint cutoff (initialMarked root depth) flags))
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initialMarked root depth)) (fun x => (η x).1) flags)
    (core : Finset (Site d)) (hcore : ∀ x ∈ core, (η x).1 = true)
    (hretain : transcriptErased cutoff (initialMarked root depth) flags ⊆ core)
    (hactive : ∀ x : V.PortAt, x.1.val ∈ transcriptErased cutoff (initialMarked root depth) flags →
      V.Active (fun z => (η z).2) (.inl x))
    (signs : V.PathSigns (fun x => (η x).2)) (axis : Fin d) (p : ℝ) :
    ∀ t, AcceptedRay cutoff (initialMarked root depth) flags t →
      PhysicalTranscriptChild V η core signs axis p t := by
  intro t ht
  obtain ⟨W⟩ := markedRoot_scan V cutoff root depth hc flags t hintact ht
  exact W.physical_arrow η hfield hreport core hcore hretain hactive signs axis p

/-- Every pending ray of the marked-root scheduler stays away from
the tagged starting site, including at future blank offsets. -/
def RayTask.AvoidsRoot (root : Site d) (t : RayTask d) : Prop :=
  ∀ j, t.distance ≤ j → raySite t.anchor t.direction j ≠ root

private theorem RayTask.children_avoid {root : Site d} {s : SearchState d} {t q : RayTask d}
    (hroot : root ∈ s.discoveries) (hf : ¬conflicts t s) (ht : t.AvoidsRoot root)
    (hq : q ∈ t.children) : q.AvoidsRoot root := by
  cases hd : t.depth with
  | zero => simp [RayTask.children,hd] at hq
  | succ n =>
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (by simpa only [RayTask.children,hd] using hq)
    have hopp : v ≠ t.direction.opposite := by
      simpa using (List.mem_filter.mp hv).2
    intro j hj
    by_cases haxis : v.1 = t.direction.1
    · have hdir : v = t.direction := by
        apply Prod.ext haxis
        cases h₁ : v.2 <;> cases h₂ : t.direction.2 <;> try rfl
        all_goals exfalso; exact hopp (Prod.ext haxis (by simp [Port.opposite,h₁,h₂]))
      change raySite t.site v j ≠ root
      rw [hdir]
      have hadd : raySite t.site t.direction j = raySite t.anchor t.direction (t.distance+j) := by
        funext k
        unfold RayTask.site raySite
        by_cases hk : k = t.direction.1
        · cases h : t.direction.2 <;> simp [hk,h,Nat.cast_add] <;> ring
        · simp [hk]
      rw [hadd]
      exact ht _ (Nat.le_add_right _ _)
    · intro he
      have hbad : conflicts t s = true := by
        unfold conflicts
        apply List.any_eq_true.mpr
        refine ⟨root,hroot,?_⟩
        have heq : t.site t.direction.1 = root t.direction.1 := by
          simpa only [raySite,ite_eq_right (Ne.symm haxis),add_zero] using congrFun he t.direction.1
        exact beq_iff_eq.mpr heq.symm
      exact hf hbad

private theorem markedRoot_avoid_step (root : Site d) (cutoff : ℕ) (s : SearchState d) (b : Bool)
    (h : (∀ t ∈ s.pending, t.AvoidsRoot root) ∧ root ∈ s.discoveries) :
    (∀ t ∈ (recordFlag cutoff s b).pending, t.AvoidsRoot root) ∧
      root ∈ (recordFlag cutoff s b).discoveries := by
  have hroot : root ∈ (recordFlag cutoff s b).discoveries := by
    rw [← replay_singleton]
    exact discoveries_subset_replay cutoff s [b] h.2
  refine ⟨?_,hroot⟩
  cases hp : s.pending with
  | nil => simp [recordFlag,hp]
  | cons t rest =>
    have ht := h.1 t (hp ▸ List.mem_cons_self)
    have hr : ∀ q ∈ rest, q.AvoidsRoot root := fun q hq => h.1 q (hp ▸ List.mem_cons_of_mem _ hq)
    cases b
    · by_cases hb : t.distance + 1 ≥ cutoff
      · simp [recordFlag,hp,hb]
      · intro q hq
        simp only [recordFlag,hp,Bool.false_eq_true,ite_false,ite_eq_right hb] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun j hj => ht j (by change t.distance + 1 ≤ j at hj; omega)
        · exact hr q hq
    · by_cases hb : conflicts t s
      · simp [recordFlag,hp,hb]
      · intro q hq
        simp only [recordFlag,hp,ite_true,ite_eq_right hb] at hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hr q hq
        · exact RayTask.children_avoid h.2 hb ht hq

theorem markedRoot_query_ne (root : Site d) (depth cutoff : ℕ) (flags : List Bool)
    (hactive : (replay cutoff (initialMarked root depth) flags).pending ≠ []) :
    query cutoff (initialMarked root depth) flags ≠ root := by
  let s := initialMarked root depth
  have hs : (∀ t ∈ s.pending, t.AvoidsRoot root) ∧ root ∈ s.discoveries := by
    refine ⟨?_,by simp [s,initialMarked]⟩
    intro t ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    intro j hj hh
    have he := raySite_injective root v (hh.trans (raySite_zero root v).symm)
    change 1 ≤ j at hj
    omega
  have hi (out : SearchState d) (bits : List Bool)
      (h : (∀ t ∈ out.pending, t.AvoidsRoot root) ∧ root ∈ out.discoveries) :
      (∀ t ∈ (replay cutoff out bits).pending, t.AvoidsRoot root) ∧
        root ∈ (replay cutoff out bits).discoveries := by
    induction bits generalizing out with
    | nil => exact h
    | cons b bits ih => exact ih _ (markedRoot_avoid_step root cutoff out b h)
  cases hp : (replay cutoff s flags).pending with
  | nil => exact (hactive hp).elim
  | cons t rest =>
    have ht := (hi s flags hs).1 t (hp ▸ List.mem_cons_self)
    simpa [query,s,hp] using (show t.site ≠ root from ht t.distance le_rfl)

/-- Overriding the tagged root to be marked changes no read made by
the active scheduler. Thus the same iid latent tape can be used in
the marked-root coupling. -/
theorem markedRoot_reservation_invisible (cutoff : ℕ) (root : Site d) (depth : ℕ)
    (F : Site d ⊕ ℕ → Bool) (n : ℕ) :
    replay cutoff (initialMarked root depth)
        (Adaptive.physicalHistory (query cutoff (initialMarked root depth)) (markedRootField root F) n) =
      replay cutoff (initialMarked root depth)
        (Adaptive.physicalHistory (query cutoff (initialMarked root depth)) (fun x => F (.inl x)) n) :=
  replay_markedRootField_eq_latent cutoff root depth F n
    (fun _ _ ha => markedRoot_query_ne root depth cutoff _ ha)

end LorentzMirror.Affine.Raw

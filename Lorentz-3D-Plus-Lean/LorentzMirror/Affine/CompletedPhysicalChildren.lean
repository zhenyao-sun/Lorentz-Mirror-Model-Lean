import LorentzMirror.Affine.CompletedChildCoverage
import LorentzMirror.Affine.PhysicalChildLength

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

/-- The learned straight scan, with all its ports in the box and its
crossed bonds uncut. These fields come from a completed transcript. -/
structure AcceptedChildScan (V : CutVolume d) (cutoff : ℕ) (s : SearchState d)
    (flags : List Bool) (t : RayTask d) where
  base : List Bool
  remaining : List Bool
  born : RayTask d
  queue : List (RayTask d)
  blanks : ℕ
  report_eq : flags = base ++ List.replicate blanks false ++ [true] ++ remaining
  pending_eq : (replay cutoff s base).pending = born :: queue
  born_distance : born.distance = 1
  time_lt : 1 + blanks < cutoff
  hit_eq : born.advanceBy blanks = t
  anchor_erased : born.anchor ∈ transcriptErased cutoff s flags
  hit_erased : t.site ∈ transcriptErased cutoff s flags
  inside : ∀ i ≤ blanks + 1, raySite born.anchor born.direction i ∈ V.sites
  uncut : ∀ i (hi : i < blanks + 1),
    ¬V.IsTerminated (⟨raySite born.anchor born.direction i,inside i hi.le⟩,born.direction)

/-- Recover the witnessed scan of an accepted hit. Initial
tasks at this depth must start one step out from a previously
registered mark. Midpoint half-searches use their separate certificate. -/
theorem acceptedChildScan_of_initial (V : CutVolume d) (cutoff K : ℕ) (hc : 1 < cutoff)
    (s : SearchState d) (flags : List Bool) (t : RayTask d)
    (hini : ∀ task ∈ s.pending, task.depth = K ∧ task.distance < cutoff)
    (hborn : ∀ task ∈ s.pending, task.depth = t.depth →
      task.anchor ∈ s.discoveries ∧ task.distance = 1)
    (hintact : Intact V (transcriptFootprint cutoff s flags))
    (ht : AcceptedRay cutoff s flags t) : Nonempty (AcceptedChildScan V cutoff s flags t) := by
  let E := transcriptErased cutoff s flags
  have hmarkEnd := ht.site_mem_erased
  obtain ⟨pref, tail, rest, he, hp, hconf⟩ := ht
  obtain ⟨base, n, born, rs, hpref, hbase, hb, htime⟩ :=
    active_scan_birth_of_initial cutoff K hc s hini pref (by rw [hp]; simp)
  have hp' : replay cutoff s pref =
      {replay cutoff s base with pending := born.advanceBy n :: rs} := by
    rw [hpref, replay_append]
    exact replay_blanks cutoff _ born rs hbase n htime
  have ht' : born.advanceBy n = t := by
    have h := congrArg SearchState.pending hp'
    rw [hp] at h
    exact (List.cons.inj h).1.symm
  have hdet : born.anchor ∈ (replay cutoff s base).discoveries ∧ born.distance = 1 := by
    rcases hb with ⟨_, hk⟩ | ⟨ha, hd, _⟩
    · have heq : born.depth = t.depth := by simpa only [RayTask.advanceBy] using congrArg RayTask.depth ht'
      exact ⟨discoveries_subset_replay cutoff s base (hborn born ‹born ∈ s.pending› heq).1,
        (hborn born ‹born ∈ s.pending› heq).2⟩
    · exact ⟨ha, hd⟩
  have hflags : flags = (base ++ List.replicate n false ++ [true]) ++ tail := by
    rw [he, hpref]
  have hmem0 : born.anchor ∈ E := by
    unfold E
    rw [hflags, List.append_assoc, List.append_assoc]
    exact prefix_discovery_mem_erased hdet.1
  have hfoot (i : ℕ) (hi : i ≤ n + 1) :
      raySite born.anchor born.direction i ∈ transcriptFootprint cutoff s flags := by
    by_cases hz : i = 0
    · subst i
      rw [raySite_zero]
      exact Finset.mem_union_right _ hmem0
    · have hsum : 1 + (i - 1) = i := by omega
      have hquery := child_query_at_offset cutoff s base born rs hbase hdet.2 (i - 1) (by omega)
      rw [hsum] at hquery
      have hh : flags = (base ++ List.replicate (i - 1) false) ++
          (List.replicate (n - (i - 1)) false ++ [true] ++ tail) := by
        have hrep : List.replicate n false =
            List.replicate (i - 1) false ++ List.replicate (n - (i - 1)) false := by
          rw [← List.replicate_add, Nat.add_sub_of_le (by omega)]
        rw [hflags, hrep]
        simp only [List.append_assoc]
      cases htail : (List.replicate (n - (i - 1)) false ++ [true] ++ tail) with
      | nil => simp at htail
      | cons b tl =>
        rw [htail] at hh
        exact hquery ▸ footprint_query_of_split hh
  have hv (i : ℕ) (hi : i ≤ n + 1) :
      raySite born.anchor born.direction i ∈ V.sites := (hintact _ (hfoot i hi)).choose
  exact ⟨⟨base,tail,born,rs,n,hflags,hbase,hdet.2,(by simpa [hdet.2] using htime),ht',hmem0,hmarkEnd,hv,
    fun i hi => (hintact _ (hfoot i hi.le)).choose_spec born.direction⟩⟩

/-- Noninitial midpoint tasks are all one-step child scans. -/
theorem acceptedChildScan_nonempty (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (flags : List Bool) (t : RayTask d)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (ht : AcceptedRay cutoff (initial lo₁ lo₂ normal K) flags t) (hK : t.depth < K) :
    Nonempty (AcceptedChildScan V cutoff (initial lo₁ lo₂ normal K) flags t) := by
  apply acceptedChildScan_of_initial V cutoff K hc _ flags t _ _ hintact ht
  · intro q hq
    have ⟨hk, hd⟩ := initial_task_data lo₁ lo₂ normal K hq
    exact ⟨hk, hd ▸ (by omega)⟩
  · intro q hq h
    exact (hK.ne (h.symm.trans (initial_task_data lo₁ lo₂ normal K hq).1)).elim

open scoped Classical

/-- The child stage has the exact labelled physical first-return
arrow, in whichever orientation the full path selects. -/
def PhysicalTranscriptChild (V : CutVolume d) (η : Site d → Bool × Matching d)
    (core : Finset (Site d)) (signs : V.PathSigns (fun x => (η x).2))
    (axis : Fin d) (p : ℝ) (t : RayTask d) : Prop :=
    let ω := fun x => (η x).2
    let O := V.orientationFromSigns ω core signs
    ∃ x y : V.PortAt, x.1.val = t.anchor ∧ x.2 = t.direction ∧
      y.1.val = t.site ∧ y.2 = t.direction.opposite ∧
      ∃ e : V.Arrow ω core O, (V.alternating ω core).length e.val = t.distance ∧
        ((e.val.val.val = .inl x ∧ (V.reverseJump ω core e.val).val.val = .inl y ∧
            CutVolume.increment V ω core signs axis p e = p * (t.distance : ℝ) * portCoordinate axis t.direction) ∨
         (e.val.val.val = .inl y ∧ (V.reverseJump ω core e.val).val.val = .inl x ∧
            CutVolume.increment V ω core signs axis p e = -(p * (t.distance : ℝ) * portCoordinate axis t.direction)))

/-- An intact registered scan supplies the exact labelled
arrow in any retained core containing its two endpoint marks. -/
theorem AcceptedChildScan.physical_arrow {V : CutVolume d} {cutoff : ℕ}
    {s : SearchState d} {flags : List Bool} {t : RayTask d}
    (W : AcceptedChildScan V cutoff s flags t) (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff s) (fun x => (η x).1) flags)
    (core : Finset (Site d)) (hcore : ∀ x ∈ core, (η x).1 = true)
    (hretain : transcriptErased cutoff s flags ⊆ core)
    (hactive : ∀ x : V.PortAt, x.1.val ∈ transcriptErased cutoff s flags →
      V.Active (fun z => (η z).2) (.inl x))
    (signs : V.PathSigns (fun x => (η x).2)) (axis : Fin d) (p : ℝ) :
    PhysicalTranscriptChild V η core signs axis p t := by
  unfold PhysicalTranscriptChild
  have hborn : W.born.anchor = t.anchor ∧ W.born.direction = t.direction := by
    constructor
    · simpa only [RayTask.advanceBy] using congrArg RayTask.anchor W.hit_eq
    · simpa only [RayTask.advanceBy] using congrArg RayTask.direction W.hit_eq
  have hd : t.distance = W.blanks + 1 := by
    simpa only [RayTask.advanceBy,W.born_distance,Nat.add_comm] using
      (congrArg RayTask.distance W.hit_eq).symm
  have hy : raySite W.born.anchor W.born.direction (W.blanks + 1) = t.site := by
    unfold RayTask.site
    rw [hd,hborn.1,hborn.2]
  have hpre : PhysicalReport (query cutoff s) (fun x => (η x).1)
      (W.base ++ List.replicate W.blanks false ++ [true]) := by
    rw [W.report_eq] at hreport
    exact hreport.prefix
  have hxCore : raySite W.born.anchor W.born.direction 0 ∈ core := by
    rw [raySite_zero]
    exact hretain W.anchor_erased
  have hyCore : raySite W.born.anchor W.born.direction (W.blanks + 1) ∈ core := by
    rw [hy]
    exact hretain W.hit_erased
  let x : V.PortAt :=
    (⟨raySite W.born.anchor W.born.direction 0,W.inside 0 (Nat.zero_le _)⟩,W.born.direction)
  let y : V.PortAt := (⟨raySite W.born.anchor W.born.direction (W.blanks+1),W.inside _ le_rfl⟩,
    W.born.direction.opposite)
  have he := physical_child_scan_arrow V cutoff s W.base W.born W.queue W.pending_eq W.born_distance
    W.blanks W.time_lt η core hfield hcore hpre W.inside W.uncut hxCore hyCore (hactive x (by
      change raySite W.born.anchor W.born.direction 0 ∈ _
      rw [raySite_zero]
      exact W.anchor_erased)) signs axis p
  refine ⟨x,y,(raySite_zero _ _).trans hborn.1,hborn.2,hy,congrArg Port.opposite hborn.2,?_⟩
  simpa only [hd,← hborn.2,Nat.cast_add,Nat.cast_one] using he

/-- On an intact window contained in the retained core with active
incidences, every noninitial accepted hit is a true physical arrow,
with the exact geometric length and first-return endpoints. -/
theorem accepted_child_physical_arrow (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool) (t : RayTask d)
    (ht : AcceptedRay cutoff (initial lo₁ lo₂ normal K) flags t) (hK : t.depth < K)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (core : Finset (Site d)) (hcore : ∀ x ∈ core, (η x).1 = true)
    (hretain : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ core)
    (hactive : ∀ x : V.PortAt, x.1.val ∈ transcriptErased cutoff (initial lo₁ lo₂ normal K) flags →
      V.Active (fun z => (η z).2) (.inl x))
    (signs : V.PathSigns (fun x => (η x).2)) (axis : Fin d) (p : ℝ) :
    PhysicalTranscriptChild V η core signs axis p t := by
  obtain ⟨W⟩ := acceptedChildScan_nonempty V cutoff lo₁ lo₂ normal K hc flags t hintact ht hK
  exact W.physical_arrow η hfield hreport core hcore hretain hactive signs axis p

/-- On one successful intact physical transcript, every nonparent
port at every internal accepted midpoint-tree mark has an exact
physical child arrow. For a directed walk arriving at the mark, its
incoming dart belongs to the omitted parent port. -/
theorem completed_physical_nonparent_ports (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (η : Site d → Bool × Matching d) (flags : List Bool)
    (hstop : (replay cutoff (initial lo₁ lo₂ normal K) flags).pending = [])
    (hsucc : (replay cutoff (initial lo₁ lo₂ normal K) flags).failed = false)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (core : Finset (Site d)) (hcore : ∀ x ∈ core, (η x).1 = true)
    (hretain : transcriptErased cutoff (initial lo₁ lo₂ normal K) flags ⊆ core)
    (hactive : ∀ x : V.PortAt, x.1.val ∈ transcriptErased cutoff (initial lo₁ lo₂ normal K) flags →
      V.Active (fun z => (η z).2) (.inl x))
    (signs : V.PathSigns (fun x => (η x).2)) (axis : Fin d) (p : ℝ)
    (parent : RayTask d) (hp : AcceptedRay cutoff (initial lo₁ lo₂ normal K) flags parent)
    (j : ℕ) (hj : parent.depth = j+1) (hK : j < K) :
    ∀ v : Port d, v ≠ parent.direction.opposite →
      ∃ t, AcceptedRay cutoff (initial lo₁ lo₂ normal K) flags t ∧ t.anchor = parent.site ∧
        t.direction = v ∧ t.depth = j ∧ PhysicalTranscriptChild V η core signs axis p t := by
  intro v hv
  obtain ⟨t,ht,ha,hv',hd⟩ := acceptedRay_nonparent_ports cutoff _ flags hstop hsucc parent hp j hj v hv
  exact ⟨t,ht,ha,hv',hd,accepted_child_physical_arrow V cutoff lo₁ lo₂ normal K hc η flags t ht
    (hd.symm ▸ hK) hfield hreport hintact core hcore hretain hactive signs axis p⟩

end LorentzMirror.Affine.Raw

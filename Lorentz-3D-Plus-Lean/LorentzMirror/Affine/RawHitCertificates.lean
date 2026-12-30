import LorentzMirror.Affine.RawBirths
import LorentzMirror.Affine.MarkGap
import LorentzMirror.Affine.RawTreeAncestry

namespace LorentzMirror.Affine.Raw

open Moments Set

variable {d : ℕ}

/-- A recorded hit is a true answer accepted by the actual scheduler,
including the last hit that empties the queue. -/
def AcceptedRay (cutoff : ℕ) (s : SearchState d) (flags : List Bool) (t : RayTask d) : Prop :=
  ∃ base tail rest, flags = base ++ [true] ++ tail ∧
    (replay cutoff s base).pending = t :: rest ∧ ¬conflicts t (replay cutoff s base)

def transcriptErased (cutoff : ℕ) (s : SearchState d) (flags : List Bool) : Finset (Site d) :=
  (replay cutoff s flags).discoveries.toFinset

def transcriptRoots (cutoff : ℕ) (s : SearchState d) (K : ℕ) (flags : List Bool) : Set (Site d) :=
  {x | ∃ t, AcceptedRay cutoff s flags t ∧ t.depth = K ∧ t.site = x}

def transcriptChildPorts (cutoff : ℕ) (s : SearchState d) (K : ℕ) (flags : List Bool)
    (V : CutVolume d) (x : V.PortAt) : Prop :=
  ∃ t, AcceptedRay cutoff s flags t ∧ t.depth < K ∧
    ((x.1.val = t.anchor ∧ x.2 = t.direction) ∨ (x.1.val = t.site ∧ x.2 = t.direction.opposite))

def transcriptFootprint (cutoff : ℕ) (s : SearchState d) (flags : List Bool) : Finset (Site d) :=
  ((Finset.range flags.length).image (fun j => query cutoff s (flags.take j)) ∪
    transcriptErased cutoff s flags)

def Intact (V : CutVolume d) (F : Finset (Site d)) : Prop :=
  ∀ x ∈ F, ∃ hx : x ∈ V.sites, ∀ v, ¬V.IsTerminated (⟨x, hx⟩, v)

theorem PhysicalReport.prefix {ask : Adaptive.Query (Site d)} {field : Site d → Bool}
    {h t : List Bool} (hr : PhysicalReport ask field (h ++ t)) : PhysicalReport ask field h := by
  intro j hj
  have h' := hr j (by simp; omega)
  rwa [List.take_append_of_le_length hj.le, List.getElem_append_left hj] at h'

theorem AcceptedRay.site_mem_erased {cutoff : ℕ} {s : SearchState d} {flags : List Bool} {t : RayTask d}
    (ht : AcceptedRay cutoff s flags t) : t.site ∈ transcriptErased cutoff s flags := by
  obtain ⟨base, tail, rest, he, hp, hc⟩ := ht
  rw [transcriptErased, List.mem_toFinset, he, replay_append, replay_append, replay_singleton]
  apply discoveries_subset_replay
  simp [recordFlag, hp, hc]

theorem prefix_discovery_mem_erased {cutoff : ℕ} {s : SearchState d} {h t : List Bool}
    {x : Site d} (hx : x ∈ (replay cutoff s h).discoveries) :
    x ∈ transcriptErased cutoff s (h ++ t) := by
  rw [transcriptErased, List.mem_toFinset, replay_append]
  exact discoveries_subset_replay cutoff _ t hx

theorem footprint_query_of_split {cutoff : ℕ} {s : SearchState d} {flags pre tail : List Bool}
    {b : Bool} (h : flags = pre ++ b :: tail) :
    query cutoff s pre ∈ transcriptFootprint cutoff s flags := by
  apply Finset.mem_union_left
  apply Finset.mem_image.mpr
  refine ⟨pre.length, Finset.mem_range.mpr (by rw [h]; simp), ?_⟩
  rw [h, List.take_append_of_le_length le_rfl, List.take_length]

theorem erased_marks_of_physical {cutoff : ℕ} {s : SearchState d} {flags : List Bool}
    {η : Site d → Bool × Matching d}
    (hstart : ∀ x ∈ s.discoveries, (η x).1 = true)
    (h : PhysicalReport (query cutoff s) (fun x => (η x).1) flags) :
    ∀ x ∈ transcriptErased cutoff s flags, (η x).1 = true :=
  fun x hx => physical_report_discoveries_marked cutoff s _ flags hstart h x (List.mem_toFinset.mp hx)

/-- The accepted child of a physical transcript yields its registered
erased edge. The intact footprint is a finite, directly testable event.
It includes the parent's marked site and every intermediate query. -/
theorem accepted_child_erased_route (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool) (t : RayTask d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (ht : AcceptedRay cutoff (initial lo₁ lo₂ normal K) flags t) (hK : t.depth < K) :
    let s := initial lo₁ lo₂ normal K
    ∃ x y : V.PortAt,
      x.1.val = t.anchor ∧ x.2 = t.direction ∧ y.1.val = t.site ∧
      y.2 = t.direction.opposite ∧ x.1 ≠ y.1 ∧
      ErasedRoute V (fun z => (η z).2) (transcriptErased cutoff s flags) x y ∧
      MarkGap (fun z => (η z).1) t.anchor t.site t.direction := by
  let s := initial lo₁ lo₂ normal K
  let E := transcriptErased cutoff s flags
  have hmarkEnd := ht.site_mem_erased
  obtain ⟨pref, tail, rest, he, hp, hconf⟩ := ht
  obtain ⟨base, n, born, rs, hpref, hbase, hb, htime⟩ :=
    active_scan_birth cutoff lo₁ lo₂ normal K hc pref (by rw [hp]; simp)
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
    · have heq := congrArg RayTask.depth ht'
      exact (hK.ne (heq.symm.trans hk)).elim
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
    · have hp' : 1 + (i - 1) = i := by omega
      have hquery := child_query_at_offset cutoff s base born rs hbase hdet.2 (i - 1) (by omega)
      rw [hp'] at hquery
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
  have hhcut (i : ℕ) (hi : i < n + 1) :
      ¬V.IsTerminated (⟨raySite born.anchor born.direction i, hv i hi.le⟩, born.direction) :=
    (hintact _ (hfoot i hi.le)).choose_spec born.direction
  have hsite : raySite born.anchor born.direction (n + 1) = t.site := by
    rw [← ht']
    simp [RayTask.site, RayTask.advanceBy, hdet.2, Nat.add_comm]
  have hphys : PhysicalReport (query cutoff s) (fun x => (η x).1)
      (base ++ List.replicate n false ++ [true]) := by
    rw [hflags] at hreport
    exact hreport.prefix
  let x : V.PortAt := (⟨raySite born.anchor born.direction 0, hv 0 (Nat.zero_le _)⟩, born.direction)
  let y : V.PortAt := (⟨raySite born.anchor born.direction (n + 1), hv _ le_rfl⟩, born.direction.opposite)
  have hx : x.1.val = t.anchor := by rw [← ht']; exact raySite_zero _ _
  have hy : y.1.val = t.site := hsite
  have hne : x.1 ≠ y.1 := by
    intro h
    have hh := raySite_injective born.anchor born.direction (congrArg Subtype.val h)
    omega
  have hmarks := erased_marks_of_physical (by simp [s, initial]) hreport
  refine ⟨x, y, hx, by rw [← ht']; rfl, hy, by rw [← ht']; rfl, hne, ?_, ?_⟩
  · exact erased_child_scan V cutoff s base born rs hbase hdet.2 n (by omega) η E hfield
      hmarks hphys hv hhcut
      (by rw [raySite_zero]; exact hmem0) (hsite.symm ▸ hmarkEnd)
  · have he : born.anchor = t.anchor := by simpa only [RayTask.advanceBy] using congrArg RayTask.anchor ht'
    have hd : born.direction = t.direction := by simpa only [RayTask.advanceBy] using congrArg RayTask.direction ht'
    refine ⟨he ▸ hmarks _ hmem0, hmarks _ hmarkEnd, n + 1, by omega, ?_, ?_⟩
    · simpa only [he, hd] using hsite
    · intro i hi hj
      let j := base.length + (i - 1)
      let h := base ++ List.replicate n false ++ [true]
      have hj' : j < (base ++ List.replicate n false).length := by simp [j]; omega
      have hlt : j < h.length := by simp [j, h]; omega
      have hf := hphys j hlt
      have htake : h.take j = base ++ List.replicate (i - 1) false := by
        change ((base ++ List.replicate n false) ++ [true]).take _ = _
        rw [List.take_append_of_le_length hj'.le, List.take_append]
        simp [j, List.take_replicate, Nat.min_eq_left (by omega : i - 1 ≤ n)]
      have hget : h[j] = false := by
        rw [List.getElem_append_left hj', List.getElem_append_right (by simp [j])]
        simp
      rw [htake, child_query_at_offset cutoff s base born rs hbase hdet.2 (i - 1) (by omega),
        show 1 + (i - 1) = i by omega, he, hd] at hf
      exact hf.trans hget

/-- All accepted hits are certified on the real, intact physical
transcript. A registry may additionally contain the central midpoint
edges, since this proof only requires it to contain the child ports. -/
theorem certifiedHits_of_physical (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags))
    (registered : V.PortAt → Prop)
    (hreg : ∀ x, transcriptChildPorts cutoff (initial lo₁ lo₂ normal K) K flags V x → registered x) :
    let s := initial lo₁ lo₂ normal K
    let E := transcriptErased cutoff s flags
    let G := latticeTree (interiorGraph V (fun x => (η x).2) E registered)
    CertifiedHits G (transcriptRoots cutoff s K flags) K cutoff s flags := by
  let s := initial lo₁ lo₂ normal K
  apply certifiedHits_of_prefixes
  intro j hj hjtrue t rest hp hcon
  have hsplit : flags = flags.take j ++ [true] ++ flags.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j flags, List.drop_eq_getElem_cons hj, hjtrue]
    simp only [List.append_assoc, List.singleton_append]
  have ht : AcceptedRay cutoff s flags t := ⟨flags.take j, flags.drop (j + 1), rest, hsplit, hp, hcon⟩
  refine ⟨fun h => ⟨t, ht, h, rfl⟩, fun h => ?_⟩
  obtain ⟨x, y, hx, hdx, hy, hdy, hne, he, _⟩ :=
    accepted_child_erased_route V cutoff lo₁ lo₂ normal K hc η flags t hfield hreport hintact ht h
  have hax := hreg x ⟨t, ht, h, Or.inl ⟨hx, hdx⟩⟩
  have hay := hreg y ⟨t, ht, h, Or.inr ⟨hy, hdy⟩⟩
  simpa only [hx, hy] using latticeTree_adj_of_route hne hax hay he

theorem transcript_discovery_tree_walks (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (flags : List Bool)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (hreport : PhysicalReport (query cutoff (initial lo₁ lo₂ normal K)) (fun x => (η x).1) flags)
    (hintact : Intact V (transcriptFootprint cutoff (initial lo₁ lo₂ normal K) flags)) :
    let s := initial lo₁ lo₂ normal K
    let E := transcriptErased cutoff s flags
    let G := latticeTree (interiorGraph V (fun x => (η x).2) E (transcriptChildPorts cutoff s K flags V))
    ∀ x ∈ E, ∃ r ∈ transcriptRoots cutoff s K flags, ∃ w : G.Walk r x, w.length ≤ K := by
  let s := initial lo₁ lo₂ normal K
  dsimp only
  intro x hx
  exact discoveries_bounded_walk _ _ cutoff lo₁ lo₂ normal K flags
    (certifiedHits_of_physical V cutoff lo₁ lo₂ normal K hc η flags hfield hreport hintact _ fun _ => id)
    x (List.mem_toFinset.mp hx)

end LorentzMirror.Affine.Raw

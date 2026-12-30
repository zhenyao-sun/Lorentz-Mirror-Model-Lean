import LorentzMirror.Affine.ExteriorTreePath
import LorentzMirror.Affine.RawObservation
import LorentzMirror.Affine.PhysicalFlags

namespace LorentzMirror.Affine.Raw

open Moments MeasureTheory ProbabilityTheory Set

variable {d : ℕ}

/-- In a genuine physical transcript the next flag is that of the queried
lattice site, whether it is fresh or repeated. -/
def PhysicalReport (ask : Adaptive.Query (Site d)) (field : Site d → Bool) (h : List Bool) : Prop :=
  ∀ j (hj : j < h.length), field (ask (h.take j)) = h[j]

theorem physicalHistory_length (ask : Adaptive.Query (Site d)) (field : Site d → Bool) (n : ℕ) :
    (Adaptive.physicalHistory ask field n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Adaptive.physicalHistory, ih]

theorem physicalHistory_take (ask : Adaptive.Query (Site d)) (field : Site d → Bool)
    {j n : ℕ} (hj : j ≤ n) :
    (Adaptive.physicalHistory ask field n).take j = Adaptive.physicalHistory ask field j := by
  induction n with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h : j ≤ n
    · have hle : j ≤ (Adaptive.physicalHistory ask field n).length := by
        rwa [physicalHistory_length]
      rw [Adaptive.physicalHistory, List.take_append_of_le_length hle, ih h]
    · have he : j = n + 1 := by omega
      subst j
      exact List.take_of_length_le (physicalHistory_length ask field _).le

theorem physicalHistory_report (ask : Adaptive.Query (Site d)) (field : Site d → Bool) (n : ℕ) :
    PhysicalReport ask field (Adaptive.physicalHistory ask field n) := by
  intro j hj
  have hj' : j < n := by simpa only [physicalHistory_length] using hj
  have he := physicalHistory_take ask field (j := j + 1) (n := n) (by omega)
  have ht := List.getElem_of_eq he (i := j) (by simp [hj])
  rw [physicalHistory_take ask field hj'.le]
  simpa [Adaptive.physicalHistory, physicalHistory_length, List.getElem_append_right] using ht.symm

theorem raySite_step (a : Site d) (v : Port d) (i : ℕ) :
    raySite a v (i + 1) = raySite a v i + v.displacement := by
  ext j
  by_cases hj : j = v.1
  · cases h : v.2 <;> simp [raySite, Port.displacement, hj, h] <;> omega
  · simp [raySite, Port.displacement, hj]

/-- The nth blank-run query of a distance-one child reads the next
physical lattice site, following the direction of that child. -/
theorem child_query_at_offset (cutoff : ℕ) (s : SearchState d) (base : List Bool)
    (task : RayTask d) (rest : List (RayTask d))
    (hp : (replay cutoff s base).pending = task :: rest) (hd : task.distance = 1)
    (i : ℕ) (hi : 1 + i < cutoff) :
    query cutoff s (base ++ List.replicate i false) =
      raySite task.anchor task.direction (1 + i) := by
  unfold query
  rw [replay_append, replay_blanks cutoff _ task rest hp i (hd ▸ hi)]
  simp [RayTask.site, RayTask.advanceBy, hd]

/-- An actual child scan of the scheduler ending at a marked site yields
the physical erased route from its parent. The only geometric inputs are
containment in the finite volume and the absence of cuts on this segment. -/
theorem erased_child_scan_length (V : CutVolume d) (cutoff : ℕ) (s : SearchState d)
    (base : List Bool) (task : RayTask d) (rest : List (RayTask d))
    (hp : (replay cutoff s base).pending = task :: rest) (hd : task.distance = 1)
    (n : ℕ) (hn : 1 + n < cutoff)
    (η : Site d → Bool × Matching d) (erased : Finset (Site d))
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (herased : ∀ x ∈ erased, (η x).1 = true)
    (hreport : PhysicalReport (query cutoff s) (fun x => (η x).1)
      (base ++ List.replicate n false ++ [true]))
    (hvol : ∀ i ≤ n + 1, raySite task.anchor task.direction i ∈ V.sites)
    (hcut : ∀ (i : ℕ) (hi : i < n + 1),
      ¬ V.IsTerminated (⟨raySite task.anchor task.direction i, hvol i hi.le⟩, task.direction))
    (hparent : raySite task.anchor task.direction 0 ∈ erased)
    (hchild : raySite task.anchor task.direction (n + 1) ∈ erased) :
    ∃ e : Affine.CutVolume.ErasedLink V (fun x => (η x).2) erased,
      e.val = .inl (⟨raySite task.anchor task.direction 0, hvol 0 (Nat.zero_le _)⟩, task.direction) ∧
      ((Affine.CutVolume.erasedAlternating V (fun x => (η x).2) erased).opposite e).val =
        .inl (⟨raySite task.anchor task.direction (n + 1), hvol _ le_rfl⟩, task.direction.opposite) ∧
      (Affine.CutVolume.erasedAlternating V (fun x => (η x).2) erased).length e = n+1 := by
  let pos (i : ℕ) : V.PortAt :=
    (⟨raySite task.anchor task.direction (min i (n + 1)), hvol _ (Nat.min_le_right _ _)⟩, task.direction)
  have he (i : ℕ) (hi : i ≤ n + 1) :
      pos i = (⟨raySite task.anchor task.direction i, hvol i hi⟩, task.direction) := by
    unfold pos
    simp [Nat.min_eq_left hi]
  have hb (i : ℕ) (hi : 0 < i) (hj : i < n + 1) :
      (η (raySite task.anchor task.direction i)).1 = false := by
    let t := base.length + (i - 1)
    let h := base ++ List.replicate n false ++ [true]
    have hlt : t < h.length := by simp [t, h]; omega
    have htake : h.take t = base ++ List.replicate (i - 1) false := by
      change ((base ++ List.replicate n false) ++ [true]).take _ = _
      rw [List.take_append_of_le_length (by simp [t]; omega), List.take_append]
      simp [t, List.take_replicate, Nat.min_eq_left (by omega : i - 1 ≤ n)]
    have hget : h[t] = false := by
      have hj : t < (base ++ List.replicate n false).length := by simp [t]; omega
      rw [List.getElem_append_left hj, List.getElem_append_right (by simp [t])]
      simp
    have hh := hreport t hlt
    rw [htake, child_query_at_offset cutoff s base task rest hp hd (i - 1) (by omega),
      show 1 + (i - 1) = i by omega] at hh
    exact hh.trans hget
  obtain ⟨e,h₁,h₂,hlen,_⟩ := Affine.CutVolume.straight_erased_link_trace V (fun x => (η x).2) erased pos
    (Nat.succ_pos n)
    (by rw [he 0 (Nat.zero_le _)]; exact hparent)
    (by rw [he _ le_rfl]; exact hchild)
    (fun i hi => by rw [he _ hi, he _ hi.le]; exact raySite_step _ _ _)
    (fun i hi => by rw [he _ hi, he _ hi.le])
    (fun i hi => by rw [he _ hi.le]; exact hcut i hi)
    (fun i hi hj => by
      rw [he _ hj.le]
      exact ⟨fun hm => by simpa [herased _ hm] using hb i hi hj, hfield _ (hb i hi hj)⟩)
  rw [he 0 (Nat.zero_le _)] at h₁
  rw [he _ le_rfl] at h₂
  exact ⟨e,h₁,h₂,hlen⟩

theorem erased_child_scan (V : CutVolume d) (cutoff : ℕ) (s : SearchState d)
    (base : List Bool) (task : RayTask d) (rest : List (RayTask d))
    (hp : (replay cutoff s base).pending = task :: rest) (hd : task.distance = 1)
    (n : ℕ) (hn : 1 + n < cutoff)
    (η : Site d → Bool × Matching d) (erased : Finset (Site d))
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (herased : ∀ x ∈ erased, (η x).1 = true)
    (hreport : PhysicalReport (query cutoff s) (fun x => (η x).1)
      (base ++ List.replicate n false ++ [true]))
    (hvol : ∀ i ≤ n + 1, raySite task.anchor task.direction i ∈ V.sites)
    (hcut : ∀ (i : ℕ) (hi : i < n + 1),
      ¬ V.IsTerminated (⟨raySite task.anchor task.direction i, hvol i hi.le⟩, task.direction))
    (hparent : raySite task.anchor task.direction 0 ∈ erased)
    (hchild : raySite task.anchor task.direction (n + 1) ∈ erased) :
    ErasedRoute V (fun x => (η x).2) erased
      (⟨raySite task.anchor task.direction 0, hvol 0 (Nat.zero_le _)⟩, task.direction)
      (⟨raySite task.anchor task.direction (n + 1), hvol _ le_rfl⟩, task.direction.opposite) := by
  obtain ⟨e,h₁,h₂,_⟩ := erased_child_scan_length V cutoff s base task rest hp hd n hn
    η erased hfield herased hreport hvol hcut hparent hchild
  exact ⟨e,h₁,h₂⟩

/-- Almost surely every blank site in the pinned physical law has its
straight matching. Marked sites may still have that same matching. -/
theorem physical_blanks_straight (d : ℕ) (p : ℝ) :
    ∀ᵐ η ∂Retention.markedEnvironmentLaw d p,
      ∀ x, (η x).1 = false → (η x).2 = Matching.straight d := by
  let U : Set (Bool × Matching d) := {z | z.1 = false ∧ z.2 ≠ Matching.straight d}
  have hm : MeasurableSet U := U.to_countable.measurableSet
  have h0 : Retention.markedSiteLaw d p U = 0 := by
    have hpre : (fun m : Matching d => (true, m)) ⁻¹' U = ∅ := by
      ext m
      simp [U]
    have hmap : Measurable (fun m : Matching d => (true, m)) :=
      measurable_const.prodMk measurable_id
    rw [Retention.markedSiteLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.map_apply hmap hm, hpre, Measure.dirac_apply' _ hm]
    simp [U]
  have hx (x : Site d) : ∀ᵐ η ∂Retention.markedEnvironmentLaw d p, η x ∉ U := by
    rw [ae_iff]
    push Not
    have he := Measure.map_apply (μ := Retention.markedEnvironmentLaw d p)
      (measurable_pi_apply x) hm
    rw [Retention.markedEnvironmentLaw, Measure.infinitePi_map_eval, h0] at he
    exact he.symm
  filter_upwards [ae_all_iff.mpr hx] with η h x hf
  exact by_contradiction fun hn => h x ⟨hf, hn⟩

end LorentzMirror.Affine.Raw

import LorentzMirror.Affine.RawMidpointHits

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

theorem mem_ports (v : Port d) : v ∈ ports d := by
  rcases v with ⟨i,b⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_ofFn.mpr ⟨i,rfl⟩, by cases b <;> simp⟩

theorem child_mem_children (t : RayTask d) (j : ℕ) (ht : t.depth = j+1)
    (v : Port d) (hv : v ≠ t.direction.opposite) :
    (⟨t.site,v,1,j⟩ : RayTask d) ∈ t.children := by
  simp only [RayTask.children,ht]
  apply List.mem_map.mpr
  exact ⟨v, List.mem_filter.mpr ⟨mem_ports v, by simpa using hv⟩,rfl⟩

theorem acceptedRay_append_prefix (cutoff : ℕ) (s : SearchState d) (pre flags : List Bool)
    (t : RayTask d) (ht : AcceptedRay cutoff (replay cutoff s pre) flags t) :
    AcceptedRay cutoff s (pre ++ flags) t := by
  obtain ⟨base,tail,rest,hflags,hp,hc⟩ := ht
  refine ⟨pre ++ base,tail,rest,?_,?_,?_⟩
  · simp only [hflags,List.append_assoc]
  · rw [replay_append]
    exact hp
  · rw [replay_append]
    exact hc

/-- Every child enqueued by an accepted hit is eventually accepted in
the same successfully completed transcript. This proves simultaneous
coverage of all nonparent ports at every internal midpoint-tree mark. -/
theorem acceptedRay_all_children (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hstop : (replay cutoff s flags).pending = [])
    (hsucc : (replay cutoff s flags).failed = false)
    (parent : RayTask d) (hp : AcceptedRay cutoff s flags parent)
    (q : RayTask d) (hq : q ∈ parent.children) :
    ∃ t, q.SameRay t ∧ AcceptedRay cutoff s flags t := by
  obtain ⟨base,tail,rest,hflags,hpending,hconf⟩ := hp
  let pre := base ++ [true]
  let next := replay cutoff s pre
  have hs : flags = pre ++ tail := hflags
  have hm : q ∈ next.pending := by
    dsimp only [next,pre]
    rw [replay_append,replay_singleton]
    simp only [recordFlag,hpending,ite_true,ite_eq_right hconf]
    exact List.mem_append_right _ hq
  have hend : replay cutoff next tail = replay cutoff s flags := by rw [hs,replay_append]
  obtain ⟨t,hr,ht⟩ := pending_ray_accepted cutoff next tail q hm
    (hend.symm ▸ hstop) (hend.symm ▸ hsucc)
  exact ⟨t,hr,hs.symm ▸ acceptedRay_append_prefix cutoff s pre tail t ht⟩

/-- All actual children of every completed ray use the scheduler's
registered direction, including the forward continuation of a line. -/
theorem acceptedRay_nonparent_ports (cutoff : ℕ) (s : SearchState d) (flags : List Bool)
    (hstop : (replay cutoff s flags).pending = [])
    (hsucc : (replay cutoff s flags).failed = false)
    (parent : RayTask d) (hp : AcceptedRay cutoff s flags parent)
    (j : ℕ) (hj : parent.depth = j+1) :
    ∀ v : Port d, v ≠ parent.direction.opposite →
      ∃ t, AcceptedRay cutoff s flags t ∧ t.anchor = parent.site ∧ t.direction = v ∧ t.depth = j := by
  intro v hv
  obtain ⟨t,h,ht⟩ := acceptedRay_all_children cutoff s flags hstop hsucc parent hp
    ⟨parent.site,v,1,j⟩ (child_mem_children parent j hj v hv)
  exact ⟨t,ht,h.1.symm,h.2.1.symm,h.2.2.symm⟩

end LorentzMirror.Affine.Raw

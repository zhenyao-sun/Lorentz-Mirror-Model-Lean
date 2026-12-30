import LorentzMirror.Affine.StageParentOrder
import LorentzMirror.Affine.StageTreeChildren

open scoped Classical

namespace LorentzMirror.Affine.Raw

variable {d : ℕ}

/-- Two queue entries cannot name the same parent port. Initial half
scans are identified by their own root slots instead. -/
def DistinctChildKeys (rays : List (ForestRay d)) : Prop :=
  rays.Pairwise (fun a b => ∀ p, a.parent = some p → b.parent = some p → a.direction ≠ b.direction)

private theorem rawPorts_nodup (d : ℕ) : (ports d).Nodup := by
  change ((List.ofFn fun i : Fin d => i).product [false,true]).Nodup
  exact (List.nodup_ofFn_ofInjective (fun _ _ h => h)).product (by decide)

private theorem child_parent_id (q : ForestRay d) (j : ℕ) {r : ForestRay d}
    (hr : r ∈ q.children j) : r.parent = some j := by
  cases hd : q.depth with
  | zero => simp [ForestRay.children, hd] at hr
  | succ k =>
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (by simpa only [ForestRay.children, hd] using hr)
    rfl

private theorem child_keys (q : ForestRay d) (j : ℕ) : DistinctChildKeys (q.children j) := by
  unfold DistinctChildKeys
  cases hd : q.depth with
  | zero => simp [ForestRay.children, hd]
  | succ k =>
    simp only [ForestRay.children, hd, List.pairwise_map]
    exact ((rawPorts_nodup d).filter _).imp fun h _ _ _ => h

theorem forestPlan_oldParent_mem (start : ℕ) (rays : List (ForestRay d))
    (r : ForestRay d) (hr : r ∈ forestPlan start rays) (p : ℕ)
    (hp : p < start) (hparent : r.parent = some p) : r ∈ rays := by
  fun_induction forestPlan start rays with
  | case1 => simpa using hr
  | case2 j q tail ih =>
    rcases List.mem_cons.mp hr with he | hr
    · exact List.mem_cons.mpr (Or.inl he)
    · rcases List.mem_append.mp (ih hr (by omega)) with ht | hc
      · exact List.mem_cons_of_mem _ ht
      · have he := Option.some.inj (hparent.symm.trans (child_parent_id q j hc))
        omega

theorem forestPlan_distinctChildKeys (start : ℕ) (rays : List (ForestRay d))
    (hKeys : DistinctChildKeys rays)
    (hEarlier : ∀ r ∈ rays, ∀ p, r.parent = some p → p < start) :
    DistinctChildKeys (forestPlan start rays) := by
  fun_induction forestPlan start rays with
  | case1 _ => exact List.Pairwise.nil
  | case2 j q tail ih =>
    have htail := (List.pairwise_cons.mp hKeys).2
    have hqt := (List.pairwise_cons.mp hKeys).1
    have hNew : DistinctChildKeys (tail ++ q.children j) := by
      apply List.pairwise_append.mpr
      refine ⟨htail,child_keys q j,?_⟩
      intro a ha b hb p hap hbp _
      have hlt := hEarlier a (List.mem_cons_of_mem _ ha) p hap
      have he := Option.some.inj (hbp.symm.trans (child_parent_id q j hb))
      omega
    have hEarlier' : ∀ r ∈ tail ++ q.children j, ∀ p, r.parent = some p → p < j+1 := by
      intro r hr p hp
      rcases List.mem_append.mp hr with hr | hr
      · exact Nat.lt_succ_of_lt (hEarlier r (List.mem_cons_of_mem _ hr) p hp)
      · have he := Option.some.inj (hp.symm.trans (child_parent_id q j hr))
        omega
    have hNext := ih hNew hEarlier'
    refine List.pairwise_cons.mpr ⟨?_,hNext⟩
    intro b hb p hqp hbp
    have hlt := hEarlier q (by simp) p hqp
    have hb' : b ∈ tail := by
        -- A parent identifier older than the current queue can only
        -- occur in its input stock.
        exact (List.mem_append.mp (forestPlan_oldParent_mem (j+1) (tail ++ q.children j) b hb p (by omega) hbp)).elim
          (fun ht => ht) (fun hh => False.elim (by
            have he := Option.some.inj (hbp.symm.trans (child_parent_id q j hh))
            omega))
    exact hqt b hb' p hqp hbp

private theorem idealRoot_parent_none (s : SearchState d) {r : ForestRay d} (h : r ∈ s.idealRoots) :
    r.parent = none := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem stageRay_childKey_unique (s : SearchState d) {i j : StageScans s} {p : ℕ}
    (hi : (stageRay s i).parent = some p) (hj : (stageRay s j).parent = some p)
    (hdir : (stageRay s i).direction = (stageRay s j).direction) : i = j := by
  have hKeys : DistinctChildKeys s.idealRoots := by
    apply List.pairwise_iff_get.mpr
    intro a b hab p he
    rw [idealRoot_parent_none s (List.get_mem _ _)] at he
    contradiction
  have h := forestPlan_distinctChildKeys s.discoveries.length s.idealRoots hKeys (by
    intro r hr p he
    rw [idealRoot_parent_none s hr] at he
    contradiction)
  rcases lt_trichotomy i j with he | he | he
  · exact False.elim ((h.rel_get_of_lt he p hi hj) hdir)
  · exact he
  · exact False.elim ((h.rel_get_of_lt he p hj hi) hdir.symm)

private theorem stageRay_parent_ge_booked (s : SearchState d) (i : StageScans s) {p : ℕ}
    (h : (stageRay s i).parent = some p) : s.discoveries.length ≤ p := by
  by_contra! hlt
  have hm := forestPlan_oldParent_mem _ _ _ (List.get_mem _ i) p hlt h
  have he : (none : Option ℕ) = some p := (idealRoot_parent_none s hm).symm.trans h
  contradiction

def stageParentScan (s : SearchState d) (i : StageScans s) (p : ℕ)
    (h : (stageRay s i).parent = some p) : StageScans s :=
  ⟨p - s.discoveries.length, by
    have he := stageRay_parent_earlier s i h
    have hi := i.isLt
    change p < s.discoveries.length + i.val at he
    omega⟩

theorem stageParentScan_earlier (s : SearchState d) (i : StageScans s) (p : ℕ)
    (h : (stageRay s i).parent = some p) : (stageParentScan s i p h).val < i.val := by
  have he := stageRay_parent_earlier s i h
  change p < s.discoveries.length + i.val at he
  have hlo := stageRay_parent_ge_booked s i h
  change p - s.discoveries.length < i.val
  omega

theorem stageParentScan_label (s : SearchState d) (i : StageScans s) (p : ℕ)
    (h : (stageRay s i).parent = some p) : (discoveryLabel s (stageParentScan s i p h)).val = p :=
  Nat.add_sub_of_le (stageRay_parent_ge_booked s i h)

/-- The root scan number and the port word in reverse order. Initial
half scans retain separate roots even when their port names agree. -/
noncomputable def stageTreeAddress (s : SearchState d) (i : StageScans s) : ℕ × List (Port d) :=
  if h : ∃ p, (stageRay s i).parent = some p then
    let a := stageTreeAddress s (stageParentScan s i h.choose h.choose_spec)
    (a.1, (stageRay s i).direction :: a.2)
  else (i.val, [])
termination_by i.val
decreasing_by exact stageParentScan_earlier s i h.choose h.choose_spec

theorem stageTreeAddress_root (s : SearchState d) (i : StageScans s)
    (h : (stageRay s i).parent = none) : stageTreeAddress s i = (i.val, []) := by
  rw [stageTreeAddress, dite_eq_right (by simp [h])]

theorem stageTreeAddress_child (s : SearchState d) (i : StageScans s) (p : ℕ)
    (h : (stageRay s i).parent = some p) :
    let a := stageTreeAddress s (stageParentScan s i p h)
    stageTreeAddress s i = (a.1, (stageRay s i).direction :: a.2) := by
  let hh : ∃ q, (stageRay s i).parent = some q := ⟨p,h⟩
  change stageTreeAddress s i = _
  conv_lhs => rw [stageTreeAddress, dite_eq_left hh]
  have he := Option.some.inj (hh.choose_spec.symm.trans h)
  have he' : stageParentScan s i hh.choose hh.choose_spec = stageParentScan s i p h := by
    apply Fin.ext
    simp [stageParentScan, he]
  rw [he']

theorem stageTreeAddress_injective (s : SearchState d) : Function.Injective (stageTreeAddress s) := by
  intro i j
  induction hlarge : i.val + j.val using Nat.strong_induction_on generalizing i j with
  | h m ih =>
    intro he
    cases hi : (stageRay s i).parent with
    | none =>
      cases hj : (stageRay s j).parent with
      | none =>
        have hv := congrArg Prod.fst he
        rw [stageTreeAddress_root s i hi, stageTreeAddress_root s j hj] at hv
        exact Fin.ext hv
      | some q =>
        have hv := congrArg Prod.snd he
        rw [stageTreeAddress_root s i hi, stageTreeAddress_child s j q hj] at hv
        contradiction
    | some p =>
      cases hj : (stageRay s j).parent with
      | none =>
        have hv := congrArg Prod.snd he
        rw [stageTreeAddress_child s i p hi, stageTreeAddress_root s j hj] at hv
        contradiction
      | some q =>
        let u := stageParentScan s i p hi
        let v := stageParentScan s j q hj
        rw [stageTreeAddress_child s i p hi, stageTreeAddress_child s j q hj] at he
        have hd := List.cons.inj (congrArg Prod.snd he)
        have hf := congrArg Prod.fst he
        have huv : stageTreeAddress s u = stageTreeAddress s v := Prod.ext hf hd.2
        have hu := stageParentScan_earlier s i p hi
        have hv := stageParentScan_earlier s j q hj
        have hn : u.val + v.val < m := by change u.val < i.val at hu; change v.val < j.val at hv; omega
        have huv' := ih (u.val + v.val) hn (i := u) (j := v) rfl huv
        have hpq := (stageParentScan_label s i p hi).symm.trans
          ((congrArg (fun j => (discoveryLabel s j).val) huv').trans (stageParentScan_label s j q hj))
        exact stageRay_childKey_unique s hi (hpq.symm ▸ hj) hd.1

end LorentzMirror.Affine.Raw

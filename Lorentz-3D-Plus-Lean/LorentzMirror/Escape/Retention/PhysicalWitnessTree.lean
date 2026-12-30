import LorentzMirror.Escape.Retention.PhysicalTileWitness

namespace LorentzMirror.Retention

open scoped Classical

/-- A bad physical tile with an adjacent good tile. -/
structure TileWitness {d : ℕ} (b : ℕ) (base : Site d → Prop) (h : ℕ) where
  bad : Site d
  good : Site d
  edge : (tileGrid d).Adj bad good
  bad_test : ¬physicalTileGood b base h bad
  good_test : physicalTileGood b base h good

/-- Both branches of a physical witness, with the paths of their
good endpoints to a common good child of the good parent. -/
theorem TileWitness.branchPaths (b n : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (h : ℕ) (w : TileWitness b base (h+1)) :
    ∃ r : Site (n+3), tileParent b r = w.good ∧ physicalTileGood b base h r ∧
      ∃ u v : PhysicalWitnessPair b w.bad w.good r (physicalTileGood b base h),
        u.live ≠ v.live ∧ u.dead ≠ v.dead := by
  let test := physicalTileGood b base h
  have hsize : 3 ≤ b^(n+3) := by
    refine hb.trans ?_
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ n+3 by omega)
  have hg : ((physicalChildren b w.good).filter fun x => ¬test x).card ≤ 1 := w.good_test
  have hd : 1 < ((physicalChildren b w.bad).filter fun x => ¬test x).card :=
    Nat.lt_of_not_ge w.bad_test
  obtain ⟨r,hr,s,hs,hrs,hrg,hsg⟩ := (physicalChildren_two_good_bad w.good test hsize).1 hg
  obtain ⟨x,hx,y,hy,hxy,hxb,hyb⟩ := (physicalChildren_two_good_bad w.bad test hsize).2 hd
  rw [mem_physicalChildren (by omega)] at hr hs hx hy
  have produce (a c : Site (n+3)) (left : Bool) (axis : Fin (n+3))
      (hstep : axisStep a c axis) (hbad : (if left then c else a) = w.bad)
      (hgood : (if left then a else c) = w.good) :
      ∃ u v : PhysicalWitnessPair b w.bad w.good r test, u.live ≠ v.live ∧ u.dead ≠ v.dead := by
    let frame : Fin (n+3) ≃ Fin (n+3) := Equiv.swap 0 axis
    have he : frame 0 = axis := Equiv.swap_apply_left _ _
    have hh : axisStep a c (frame 0) := he.symm ▸ hstep
    have H := physicalTile_two_child_witnesses b n hb a c frame hh left test r s x y
      (hgood.symm ▸ hr) (hgood.symm ▸ hs) hrg hsg hrs (hbad.symm ▸ hx) (hbad.symm ▸ hy)
      hxb hyb hxy (hgood.symm ▸ hg)
    rwa [hbad,hgood] at H
  obtain ⟨u,v,huv,hduv⟩ : ∃ u v : PhysicalWitnessPair b w.bad w.good r test,
      u.live ≠ v.live ∧ u.dead ≠ v.dead := by
    obtain ⟨a,ha | ha⟩ := w.edge
    · exact produce w.bad w.good false a ha rfl rfl
    · exact produce w.good w.bad true a ha rfl rfl
  exact ⟨r,hr,hrg,u,v,huv,hduv⟩

private theorem TileWitness.branch (b n : ℕ) (hb : 3 ≤ b)
    (base : Site (n+3) → Prop) (h : ℕ) (w : TileWitness b base (h+1)) :
    ∃ x y : TileWitness b base h,
      x.bad ≠ y.bad ∧ x.good ≠ y.good ∧
      (∀ z ∈ ({x,y} : Set (TileWitness b base h)), tileParent b z.bad = w.bad ∧
        (tileParent b z.good = w.bad ∨ tileParent b z.good = w.good)) := by
  obtain ⟨r,_,_,u,v,huv,hduv⟩ := w.branchPaths b n hb base h
  let test := physicalTileGood b base h
  let pack (z : PhysicalWitnessPair b w.bad w.good r test) : TileWitness b base h :=
    ⟨z.dead,z.live,z.edge.symm,z.deadBad,z.liveGood⟩
  refine ⟨pack u,pack v,hduv,huv,?_⟩
  intro z hz
  have hz' : z = pack u ∨ z = pack v := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz
  rcases hz' with rfl | rfl
  · exact ⟨u.deadParent,u.liveParent⟩
  · exact ⟨v.deadParent,v.liveParent⟩

/-- Vertex disjointness for two labelled bad-good pairs. -/
def TileWitness.disjoint {d b h : ℕ} {base : Site d → Prop}
    (v w : TileWitness b base h) : Prop :=
  ∀ x ∈ ({v.bad,v.good} : Set (Site d)), x ∉ ({w.bad,w.good} : Set (Site d))

/-- Recursive disjoint physical witnesses at every requested depth.
In particular the depth-`k` bad tiles are all distinct and have
distinct adjacent good tiles at the same level. -/
theorem TileWitness.binary {b n : ℕ} (hb : 3 ≤ b) (base : Site (n+3) → Prop)
    (h k : ℕ) (w : TileWitness b base (h+k)) :
    ∃ f : (Fin k → Bool) → TileWitness b base h,
      ∀ i j, i ≠ j → (f i).disjoint (f j) := by
  classical
  induction k generalizing h with
  | zero =>
    refine ⟨fun _ => w,fun i j hn => ?_⟩
    exact (hn (Subsingleton.elim i j)).elim
  | succ k ih =>
    have he : h+(k+1) = (h+1)+k := by omega
    obtain ⟨f,hf⟩ := ih (h := h+1) (he ▸ w)
    have hb' (i : Fin k → Bool) := TileWitness.branch b n hb base h (f i)
    let child (i : Fin k → Bool) (a : Bool) : TileWitness b base h :=
      if a then (hb' i).choose else (hb' i).choose_spec.choose
    have hchild (i : Fin k → Bool) (a : Bool) :
        tileParent b (child i a).bad = (f i).bad ∧
          (tileParent b (child i a).good = (f i).bad ∨
            tileParent b (child i a).good = (f i).good) := by
      apply (hb' i).choose_spec.choose_spec.2.2
      cases a <;> simp [child]
    let tail (i : Fin (k+1) → Bool) : Fin k → Bool := fun j => i j.succ
    refine ⟨fun i => child (tail i) (i 0),?_⟩
    intro i j hij p hip hjp
    by_cases ht : tail i = tail j
    · have hdiff : i 0 ≠ j 0 := by
        intro h
        apply hij
        funext z
        exact Fin.cases h (congrFun ht) z
      have hs := (hb' (tail i)).choose_spec.choose_spec
      have hi : p = (child (tail i) (i 0)).bad ∨ p = (child (tail i) (i 0)).good := by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hip
      have hj : p = (child (tail i) (j 0)).bad ∨ p = (child (tail i) (j 0)).good := by
        simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,← ht] using hjp
      have hbad (a c : Bool) (hn : a ≠ c) :
          (child (tail i) a).bad ≠ (child (tail i) c).bad := by
        cases a <;> cases c
        · exact (hn rfl).elim
        · exact hs.1.symm
        · exact hs.1
        · exact (hn rfl).elim
      have hgood (a c : Bool) (hn : a ≠ c) :
          (child (tail i) a).good ≠ (child (tail i) c).good := by
        cases a <;> cases c
        · exact (hn rfl).elim
        · exact hs.2.1.symm
        · exact hs.2.1
        · exact (hn rfl).elim
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact hbad _ _ hdiff (hi.symm.trans hj)
      · exact (child (tail i) (i 0)).bad_test
          ((hi.symm.trans hj).symm ▸ (child (tail i) (j 0)).good_test)
      · exact (child (tail i) (j 0)).bad_test
          ((hj.symm.trans hi).symm ▸ (child (tail i) (i 0)).good_test)
      · exact hgood _ _ hdiff (hi.symm.trans hj)
    · have lift (a : Fin (k+1) → Bool) (hp : p ∈
          ({(child (tail a) (a 0)).bad,(child (tail a) (a 0)).good} : Set (Site (n+3)))) :
          tileParent b p ∈ ({(f (tail a)).bad,(f (tail a)).good} : Set (Site (n+3))) := by
        rcases hp with he | he
        · exact Or.inl (congrArg (tileParent b) he |>.trans (hchild _ _).1)
        · exact (hchild _ _).2.imp ((congrArg (tileParent b) he).trans) ((congrArg (tileParent b) he).trans)
      exact hf _ _ ht (tileParent b p) (lift i hip) (lift j hjp)

end LorentzMirror.Retention

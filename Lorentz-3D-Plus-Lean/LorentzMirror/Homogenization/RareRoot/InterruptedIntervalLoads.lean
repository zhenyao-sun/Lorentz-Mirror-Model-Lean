import LorentzMirror.Homogenization.RareRoot.AxialIntervalLabels
import LorentzMirror.Homogenization.RouteLoads

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume
open scoped Classical Sym2 BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- The original interval inside the actual cut volume, with its
two retained signed port darts. All the labels are the ordinary
physical site/port names, unchanged by cuts. -/
structure AxialIntervalInVolume (V : CutVolume d) (ω : Environment d)
    (C : Finset (Site d)) {mark : Site d → Bool} (I : OriginalAxialInterval mark) where
  left : V.Jump ω C
  right : V.Jump ω C
  left_name : finiteDartName V left.val.val = .inl I.left
  right_name : finiteDartName V right.val.val = .inl I.right
  contained : ∀ n ≤ I.gap, I.site n ∈ V.sites

namespace AxialIntervalInVolume

variable {V : CutVolume d} {ω : Environment d} {C : Finset (Site d)} {mark : Site d → Bool}
  {I : OriginalAxialInterval mark}

/-- The exact two candidate unordered jump labels charged by an
original interval. They coincide when the interval is unbroken. -/
noncomputable def labels (a : AxialIntervalInVolume V ω C I) : Finset (Sym2 (V.Jump ω C)) :=
  {s(a.left,V.reverseJump ω C a.left),s(a.right,V.reverseJump ω C a.right)}

theorem card_labels_le_two (a : AxialIntervalInVolume V ω C I) : a.labels.card ≤ 2 := by
  classical
  unfold labels
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem alternatives (a : AxialIntervalInVolume V ω C I)
    (hC : ∀ x ∈ C, mark x = true)
    (hs : ∀ x, mark x = false → ω x = Matching.straight d) :
    V.reverseJump ω C a.left = a.right ∨
      ∃ t t' : V.Terminal, V.reverseJump ω C a.left = V.terminalJump ω C t ∧
        V.reverseJump ω C a.right = V.terminalJump ω C t' := by
  let N := I.gap-1
  have hN : N+1 = I.gap := Nat.sub_add_cancel I.gap_pos
  let v : Port d := (I.axis,true)
  let x (n : ℕ) : {x : Site d // x ∈ V.sites} :=
    ⟨I.site (min n I.gap),a.contained _ (min_le_right _ _)⟩
  have hsite (n : ℕ) (hn : n ≤ I.gap) : (x n).val = I.site n := by
    simp [x,min_eq_left hn]
  apply V.axial_interval_jumps ω C a.left a.right x v N
  · apply finiteDartName_injective V
    rw [a.left_name]
    change Sum.inl I.left = Sum.inl ((x 0).val,v)
    rw [hsite 0 (Nat.zero_le _),I.site_zero]
    rfl
  · apply finiteDartName_injective V
    rw [a.right_name]
    change Sum.inl I.right = Sum.inl ((x (N+1)).val,v.opposite)
    rw [hN,hsite I.gap le_rfl]
    rfl
  · intro j hj
    rw [hsite _ (by omega),hsite _ (by omega),I.site_succ]
  · intro j hj
    rw [hsite _ (by omega)]
    have hb := I.inner_blank (j+1) (by omega) (by omega)
    exact ⟨fun hc => Bool.noConfusion (hb.symm.trans (hC _ hc)),hs _ hb⟩

/-- Bound for the actual grounded walk potential on the two original
endpoint darts, with the labels of the actual post-cut jumps. -/
theorem grounded_norm_le (a : AxialIntervalInVolume V ω C I)
    (hC : ∀ x ∈ C, mark x = true)
    (hs : ∀ x, mark x = false → ω x = Matching.straight d)
    (s : V.PathSigns ω) (payoff : State d → ℂ) :
    let u := groundedPhysicalHarmonicWalk V ω C s payoff
    ‖u (V.activeTail ω C a.left) - u (V.activeTail ω C a.right)‖ ≤
      ∑ e ∈ a.labels, unorderedJumpNorm V ω C u e := by
  classical
  intro u
  rcases a.alternatives hC hs with h | ⟨t,t',hl,hr⟩
  · unfold labels
    have he : s(a.left,V.reverseJump ω C a.left) = s(a.right,V.reverseJump ω C a.right) := by
      rw [← h,reverseJump_reverseJump,Sym2.eq_swap]
    simp only [he,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton]
    change _ ≤ ‖u (V.activeTail ω C a.right) -
      u (V.activeTail ω C (V.reverseJump ω C a.right))‖
    rw [← h,reverseJump_reverseJump,norm_sub_rev]
  · unfold labels
    have hne : s(a.left,V.reverseJump ω C a.left) ≠ s(a.right,V.reverseJump ω C a.right) := by
      intro he
      rcases (Sym2.mk_eq_mk_iff
        (p := (a.left,V.reverseJump ω C a.left))
        (q := (a.right,V.reverseJump ω C a.right))).mp he with he | he
      · have hn := congrArg (fun e : V.Jump ω C => finiteDartName V e.val.val) (congrArg Prod.fst he)
        rw [a.left_name,a.right_name] at hn
        exact I.left_ne_right I (Sum.inl.inj hn)
      · have hn := congrArg (fun e : V.Jump ω C => finiteDartName V e.val.val) (congrArg Prod.fst he)
        rw [a.left_name,hr] at hn
        cases hn
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hne),Finset.sum_singleton]
    change _ ≤ ‖u (V.activeTail ω C a.left) -
        u (V.activeTail ω C (V.reverseJump ω C a.left))‖ +
      ‖u (V.activeTail ω C a.right) - u (V.activeTail ω C (V.reverseJump ω C a.right))‖
    rw [hl,hr,activeTail_terminalJump,activeTail_terminalJump,
      show u (.inr t) = 0 from rfl,show u (.inr t') = 0 from rfl,sub_zero,sub_zero]
    exact norm_sub_le _ _

end AxialIntervalInVolume

/-- A post-cut physical jump can be charged by at most two original
intervals. Its two labelled end ports are the only possible source
of a charge, and each original end belongs to a unique interval. -/
theorem postCut_label_overlap_le_two {V : CutVolume d} {ω : Environment d}
    {C : Finset (Site d)} {mark : Site d → Bool}
    (S : Finset (OriginalAxialInterval mark))
    (spec : ∀ I : S, AxialIntervalInVolume V ω C I.val)
    (q : Sym2 (V.Jump ω C)) :
    (Finset.univ.filter fun I : S => q ∈ (spec I).labels).card ≤ 2 := by
  classical
  let chosen (I : S) := if q = s((spec I).left,V.reverseJump ω C (spec I).left)
    then (spec I).left else (spec I).right
  have hchosen (I : S) (hi : q ∈ (spec I).labels) :
      q = s(chosen I,V.reverseJump ω C (chosen I)) := by
    by_cases h : q = s((spec I).left,V.reverseJump ω C (spec I).left)
    · simpa [chosen,h]
    · simpa [chosen,h,AxialIntervalInVolume.labels] using hi
  have hname (I : S) :
      ∃ u ∈ I.val.ends, finiteDartName V (chosen I).val.val = .inl u := by
    unfold chosen
    split
    · exact ⟨_,Finset.mem_insert_self _ _,(spec I).left_name⟩
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),(spec I).right_name⟩
  let T : Finset (V.Jump ω C) := {q.out.1,q.out.2}
  have hT : T.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  refine (Finset.card_le_card_of_injOn chosen ?_ ?_).trans hT
  · intro I hI
    have he := hchosen I (Finset.mem_filter.mp hI).2
    have hm : chosen I ∈ q := he.symm ▸ (Sym2.mem_iff'.mpr (Or.inl rfl))
    have hh : chosen I = q.out.1 ∨ chosen I = q.out.2 :=
      Sym2.mem_iff'.mp ((Sym2.mk_fst_out_snd_out q).symm ▸ hm)
    simpa [T] using hh
  · intro I _ J _ h
    obtain ⟨u,hu,he⟩ := hname I
    obtain ⟨v,hv,he'⟩ := hname J
    rw [h,he'] at he
    exact Subtype.ext (OriginalAxialInterval.eq_of_mem_ends hu (Sum.inl.inj he ▸ hv))

/-- The original interval squared-load budget is transferred to the
actual cut-jump labels with bounded overlap. -/
theorem postCut_squared_load_le {V : CutVolume d} {ω : Environment d}
    {C : Finset (Site d)} {mark : Site d → Bool}
    (S : Finset (OriginalAxialInterval mark))
    (spec : ∀ I : S, AxialIntervalInVolume V ω C I.val) (load : S → ℝ) :
    (∑ q : Sym2 (V.Jump ω C), (∑ I : S, if q ∈ (spec I).labels then load I else 0)^2) ≤
      4 * ∑ I : S, (load I)^2 := by
  classical
  have h := splitInterval_load_energy (fun I : S => (spec I).labels) load 2
    (fun I => (spec I).card_labels_le_two) (fun q => by
      have hh := postCut_label_overlap_le_two S spec q
      convert hh using 2 <;> ext I <;> simp only [Finset.mem_filter])
  convert h using 1
  · apply Finset.sum_congr rfl
    intro q _
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    by_cases he : q ∈ (spec I).labels <;> simp [he]
  · norm_num

end LorentzMirror.Homogenization

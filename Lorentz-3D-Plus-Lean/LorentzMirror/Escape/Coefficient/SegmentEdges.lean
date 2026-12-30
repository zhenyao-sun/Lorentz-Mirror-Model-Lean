import LorentzMirror.Escape.Coefficient.CompressedTrace

namespace LorentzMirror.Escape.Coefficient

private theorem scaled_port_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {v w : Port d}
    (he : a • v.displacement = b • w.displacement) : v = w := by
  obtain ⟨i,x⟩ := v
  obtain ⟨j,y⟩ := w
  have hx := congrFun he i
  simp only [Pi.smul_apply, Port.displacement, Prod.fst, Prod.snd, eq_self, ite_true] at hx
  have hij : i = j := by
    by_contra hne
    simp only [hne, ite_false, smul_zero] at hx
    cases x <;> simp_all <;> omega
  subst j
  cases x <;> cases y <;> simp_all <;> omega

/-- The direction of a positive-length separator segment is determined by
its two endpoint sites. -/
private theorem compressed_same_dir {s : State d} {η : MarkedEnvironment d} {N i j : ℕ}
    (hη : ValidMarks η) (hi : i < compressedLength s η N) (hj : j < compressedLength s η N)
    (ha : compressedPoint s η N i = compressedPoint s η N j)
    (hb : compressedPoint s η N (i+1) = compressedPoint s η N (j+1)) :
    (walk s η (compressedTime s η N i)).2 = (walk s η (compressedTime s η N j)).2 := by
  rw [compressedPoint_step hη hi, compressedPoint_step hη hj, ha] at hb
  apply scaled_port_eq _ _ (add_left_cancel hb)
  all_goals
    apply Nat.sub_pos_of_lt
    exact compressedTime_lt s η N (Nat.lt_succ_self _) (by omega)

private theorem compressed_reversed_dir {s : State d} {η : MarkedEnvironment d} {N i j : ℕ}
    (hη : ValidMarks η) (hi : i < compressedLength s η N) (hj : j < compressedLength s η N)
    (ha : compressedPoint s η N i = compressedPoint s η N (j+1))
    (hb : compressedPoint s η N (i+1) = compressedPoint s η N j) :
    (walk s η (compressedTime s η N j)).2 = (walk s η (compressedTime s η N i)).2.opposite := by
  rw [compressedPoint_step hη hi] at hb
  rw [compressedPoint_step hη hj, ← hb] at ha
  have he := add_left_cancel (a := compressedPoint s η N i) (show
    compressedPoint s η N i + 0 = compressedPoint s η N i +
      ((compressedTime s η N (i+1) - compressedTime s η N i) •
        (walk s η (compressedTime s η N i)).2.displacement +
        (compressedTime s η N (j+1) - compressedTime s η N j) •
        (walk s η (compressedTime s η N j)).2.displacement) from by simpa [add_assoc] using ha)
  apply scaled_port_eq (a := compressedTime s η N (j+1) - compressedTime s η N j)
    (b := compressedTime s η N (i+1) - compressedTime s η N i)
  · exact Nat.sub_pos_of_lt (compressedTime_lt s η N (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj))
  · exact Nat.sub_pos_of_lt (compressedTime_lt s η N (Nat.lt_succ_self i) (Nat.succ_le_of_lt hi))
  · rw [Port.displacement_opposite, smul_neg]
    exact eq_neg_of_add_eq_zero_right he.symm

theorem compressed_last_orientation {s : State d} {η : MarkedEnvironment d} {N j : ℕ}
    (hη : ValidMarks η) (hj : j < compressedLength s η N) :
    reverseState (walk s η (compressedTime s η N (j+1)-1)) =
      (compressedPoint s η N (j+1), (walk s η (compressedTime s η N j)).2.opposite) := by
  let a := compressedTime s η N j
  let b := compressedTime s η N (j+1)
  have hab : a < b := compressedTime_lt s η N (Nat.lt_succ_self _) (by omega)
  have hq : b-1+1=b := by omega
  have hv := separator_velocity hη (compressedTime_mem s η N (j+1))
    (compressedTime_gap s η N hj) (c := b-1) (by omega) (by omega)
  have hp : walk s η b = step (matchingField η) (walk s η (b-1)) := by
    rw [← hq]
    exact stateAt_succ _ _ _
  apply Prod.ext
  · change (walk s η (b-1)).1 + (walk s η (b-1)).2.displacement = (walk s η b).1
    rw [hp]
    rfl
  · exact congrArg Port.opposite hv

/-- No compressed undirected edge can repeat before the first directed
return. Both orientations are ruled out by the physical bond invariant. -/
theorem compressed_edges_inj {s : State d} {η : MarkedEnvironment d} {N : ℕ}
    (hη : ValidMarks η) (hfirst : ∀ k, 0 < k → k < N → walk s η k ≠ s) :
    Set.InjOn (fun j => s(compressedPoint s η N j, compressedPoint s η N (j+1)))
      (Finset.range (compressedLength s η N) : Set ℕ) := by
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  change s(compressedPoint s η N i, compressedPoint s η N (i+1)) =
    s(compressedPoint s η N j, compressedPoint s η N (j+1)) at he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hr : walk s η (compressedTime s η N i) = walk s η (compressedTime s η N j) :=
      Prod.ext ha (compressed_same_dir hη hi' hj' ha hb)
    have hbounds (k : ℕ) (hk : k < compressedLength s η N) : compressedTime s η N k < N :=
      (compressedTime_lt s η N hk le_rfl).trans_le (compressedTime_last s η N).le
    have hh := (stateAt_inj_before_return (matchingField η) s N hfirst)
      (Finset.mem_range.mpr (hbounds i hi')) (Finset.mem_range.mpr (hbounds j hj')) hr
    rcases lt_trichotomy i j with h | he | h
    · exact False.elim ((compressedTime_lt s η N h hj'.le).ne hh)
    · exact he
    · exact False.elim ((compressedTime_lt s η N h hi'.le).ne hh.symm)
  · have hdir := compressed_reversed_dir hη hi' hj' ha hb
    have hr := compressed_last_orientation hη hj'
    rw [← ha, hdir, Port.opposite_opposite] at hr
    have he' : physicalBond (walk s η (compressedTime s η N (j+1)-1)) =
        physicalBond (walk s η (compressedTime s η N i)) := by
      rw [← physicalBond_reverseState, hr]
      rfl
    have hN (l : ℕ) (hl : l < compressedLength s η N) : compressedTime s η N (l+1) ≤ N :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp
        (compressedTime_mem s η N (l+1))).1)
    have hpos (l : ℕ) (hl : l < compressedLength s η N) :
        compressedTime s η N l < compressedTime s η N (l+1) :=
      compressedTime_lt s η N (Nat.lt_succ_self l) (Nat.succ_le_of_lt hl)
    have hiN : compressedTime s η N i < N := (hpos i hi').trans_le (hN i hi')
    have hjN : compressedTime s η N (j+1) - 1 < N := by
      have hh := hpos j hj'
      have hh' := hN j hj'
      omega
    have htime := physicalBond_inj_before_return (matchingField η) s N hfirst
      (Finset.mem_range.mpr hjN) (Finset.mem_range.mpr hiN) he'
    rcases lt_trichotomy i j with hik | heq | hik
    · have hlt := compressedTime_lt s η N hik hj'.le
      have hh := hpos j hj'
      omega
    · exact heq
    · have hlt : compressedTime s η N (j+1) ≤ compressedTime s η N i := by
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hik) with hh | hh
        · exact (compressedTime_lt s η N hh hi'.le).le
        · exact (congrArg (compressedTime s η N) hh).le
      have hh := hpos j hj'
      omega

end LorentzMirror.Escape.Coefficient

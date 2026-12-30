import LorentzMirror.Escape.RootLate.LateSeedWitness
import LorentzMirror.Escape.RootLate.LinkedCoincidenceBudget

open scoped Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient Retention

variable {d B : ℕ}

noncomputable def lateRootShortFailure (Q : LongRootBox d B) (hd : 3 ≤ d)
    (p : ℝ) (markCap j : ℕ) : Set (MarkedEnvironment d) :=
  shortRootBlockFailure _ (by omega : 2 ≤ d) Q.exterior Q.keep Q.start
    (j*((2*d+4)*seedScale p)) markCap Q.lo Q.hi p

/-- The four exceptional events cover every kept physical late
closure in an agreeing exterior. The successful-seed case uses the
actual prespecified vectors and the original final physical interval. -/
theorem physicalLateRoot_split (Q : LongRootBox d B) (hd : 3 ≤ d) (η : MarkedEnvironment d)
    (hv : ValidMarks η) (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) (1/3))
    (hroot : Q.root = root (by omega : 0 < d))
    (hexterior : ∀ z ∉ gridRegion Q.low Q.sign B, Q.exterior z = matchingField η z)
    (N M markCap nLong : ℕ) (hN : cutoff p < N)
    (hradius : ∀ x : Site d, (∀ i, |x i| ≤ (cutoff p : ℤ)) → x ∈ gridRegion Q.low Q.sign B)
    (hclose : stateAt (matchingField η) Q.root N = Q.root)
    (hfirst : ∀ t, 0 < t → t < N → stateAt (matchingField η) Q.root t ≠ Q.root)
    (hkeep : ∀ t ≤ N, (stateAt (matchingField η) Q.root t).1 ∈ Q.keep)
    (hH : 8*((2*d+4:ℕ):ℝ) ≤ Real.log (1/p)^2)
    (hwidth : 6*((2*seedScale p+1:ℕ):ℤ) ≤ Q.hi-Q.lo)
    (hlong : nLong*(2*LongRootScale.clock p) ≤ M) :
    let R := cutoff p
    let W := (2*d+4)*seedScale p
    let nShort := ⌊Real.log (1/p)^2/(4*((2*d+4:ℕ):ℝ))⌋₊
    let U := M/B+5*d*markCap+3
    let K := U*(d*markCap+1)*Fintype.card (Port d)+1
    let gate := fun j => cappedRootLive _ Q.links Q.start j markCap
    let eligible := fun j => gate j ∩ linkedCoincidence Q.links Q.start markCap j
    markCap < (linkedKnownMarks Q.links Q.start η M).card ∨
    η ∈ allBlocksFail (fun j => LongRootScale.blockFailure Q p (j*(2*LongRootScale.clock p)) markCap) 0 nLong ∨
    η ∈ ⋃ a ∈ (Finset.range M).filter (fun a => a+R ≤ M), allBlocksFail (lateRootShortFailure Q hd p markCap) (a/W+1) nShort ∨
    ∃ i j : Fin K, i < j ∧ η ∈ linkedScheduledHit Q.links Q.start eligible M i ∧
      η ∈ linkedScheduledHit Q.links Q.start eligible M j := by
  intro R W nShort U K gate eligible
  by_cases hm : markCap < (linkedKnownMarks Q.links Q.start η M).card
  · exact Or.inl hm
  right
  let region := gridRegion Q.low Q.sign B
  let T := linkedPhysicalClock region η Q.exterior Q.keep Q.start
  have hR : 0 < R := by
    have hh := (cutoff_mul_bounds hp.1).1
    have hpos : 0 < Real.log (1/p) := Real.log_pos (by
      apply (lt_div_iff₀ hp.1).mpr
      linarith [hp.2])
    by_contra! h
    have he : cutoff p = 0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hh
    exact (not_le_of_gt (sq_pos_of_pos hpos)) hh
  obtain ⟨n,hn,hnState,hnFirst,hnT,hwindow⟩ := physicalLateRoot_linked Q η (by omega : 0 < d)
    hroot hexterior N R hR hN hradius hclose hfirst hkeep
  change T n = N at hnT
  change ∀ k ≤ R, T (n-k) = N-k at hwindow
  have hlive (j : ℕ) (hj : j < n) (hjM : j ≤ M) : η ∈ gate j := by
    have hIs : (linkedState Q.links Q.start η n).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨Q.start,hnState⟩
    exact ⟨linkedState_live_earlier _ Q.links Q.start η hj.le hIs,
      fun k hk hkj => hnFirst k hk (hkj.trans_lt hj),
      (Finset.card_le_card (linkedKnownMarks_mono_time Q.links Q.start η hjM)).trans (by omega)⟩
  by_cases hnM : M < n
  · left
    intro j hj
    change η ∈ gate ((0+j)*(2*LongRootScale.clock p)+2*LongRootScale.clock p)
    have he : (0+j)*(2*LongRootScale.clock p)+2*LongRootScale.clock p ≤ M := by
      rw [Nat.zero_add,← Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ hj).trans hlong
    exact hlive _ (he.trans_lt hnM) he
  right
  let a := n-R
  have haM : a < M := by omega
  let k := a/W+1
  by_cases hfail : η ∈ allBlocksFail (lateRootShortFailure Q hd p markCap) k nShort
  · exact Or.inl (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haM,by omega⟩,hfail⟩⟩)
  right
  have hfit : a < k*W ∧ (k+nShort)*W < n := by
    have hh := shortRoot_exact_blocks d a hp hH
    change a < k*W ∧ (k+nShort)*W < a+R at hh
    exact ⟨hh.1,hh.2.trans_le (by omega)⟩
  obtain ⟨j,hjn,hj⟩ : ∃ j < nShort, η ∉ lateRootShortFailure Q hd p markCap (k+j) := by
    simpa only [allBlocksFail,Set.mem_setOf_eq,not_forall,exists_prop] using hfail
  let u := (k+j)*W
  have hu : a < u := hfit.1.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hEnd : u+W < n := by
    rw [show u+W = (k+j+1)*W by dsimp [u]; rw [Nat.add_mul (k+j) 1,one_mul]]
    exact (Nat.mul_le_mul_right _ (by omega : k+j+1 ≤ k+nShort)).trans_lt hfit.2
  have hEndLive : η ∈ gate (u+W) := hlive _ hEnd (by omega)
  have hsearch : ∃ seed < u+seedScale p,
      η ∈ firstEligibleMark Q.links Q.start
        (windowEligible (budgetSeedEligible Q.links Q.start p) Set.univ u (u+seedScale p)) seed ∧
      η ∈ certifiedTrialSuccessAt _ (by omega : 2 ≤ d) Q.exterior Q.keep Q.start seed Q.lo Q.hi p := by
    change ¬(η ∈ gate (u+W) ∧ _) at hj
    push Not at hj
    exact hj hEndLive
  obtain ⟨seed,hseed,hel,hcert⟩ := hsearch
  have huse : u ≤ seed ∧ η ∈ linkedSeedEligible Q.links Q.start seed := by
    have hmem := hel.1.2
    unfold windowEligible at hmem
    split at hmem
    next h => exact ⟨h.1,hmem.2.1⟩
    next _ => exact False.elim hmem
  have hScale : seedScale p ≤ W := by
    change seedScale p ≤ (2*d+4)*seedScale p
    simpa using Nat.mul_le_mul_right (seedScale p) (show 1 ≤ 2*d+4 by omega)
  let finish := n-1-seed
  have hfinish : 0 < finish := by omega
  have hf : seed+finish = n-1 := by omega
  have hsT : T seed = N-(n-seed) := by
    have hh := hwindow (n-seed) (by omega)
    simpa only [show n-(n-seed) = seed by omega] using hh
  have hclock : T seed+finish+1 = N := by omega
  have hins (t : ℕ) (ht : t ≤ finish) :
      (nextIncoming (matchingField η) Q.root (T seed+t)).1 ∈ region := by
    rcases ht.lt_or_eq with ht | rfl
    · rw [nextIncoming_physical_site]
      apply hradius
      intro i
      have hret : stateAt (matchingField η) (root (by omega : 0 < d)) N =
          root (by omega : 0 < d) := by rwa [←hroot]
      have hs := returning_position_abs_le (by omega : 0 < d) (matchingField η) hret
        (show T seed+t+1 ≤ N by omega) i
      rw [← hroot] at hs
      exact hs.trans (by exact_mod_cast (show N-(T seed+t+1) ≤ R by omega))
    · rw [nextIncoming_physical_site,hclock,hclose,hroot]
      apply hradius
      intro i
      simp [root]
  have hpos : (stateAt (matchingField η) Q.root (T seed+finish+1)).1 = 0 := by
    rw [hclock,hclose,hroot]
    rfl
  have hw := lateSeedWitness Q hd η hv p seed finish markCap M K hexterior hwidth huse.2 hcert
    hfinish (by omega) hins hpos (fun t ht => hlive _ (by omega) (by omega))
    (cappedRootCoincidence_count Q η hv M markCap)
  obtain ⟨hvalid,hcap,b,axis,forward,len,hlen,seed',finish',ht,hM',htrial,hline,hcoord,
    hlink,hroot',hmark,hg⟩ := hw
  exact seedToScheduledHits Q.links Q.start hd η hvalid b axis forward len hlen htrial
    seed' finish' markCap M K ht hM' gate hline hcoord hlink hroot' hmark hg hcap

end LorentzMirror.Escape.RootLate

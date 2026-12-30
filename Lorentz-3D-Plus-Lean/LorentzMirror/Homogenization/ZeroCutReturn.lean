import LorentzMirror.Homogenization.RootedZeroCutTailLaw

open Filter MeasureTheory
open scoped Classical ENNReal

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d : ℕ}

private theorem namedStep_of_uncut (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : State d) (h : c (physicalBond a) = false) :
    namedStep ω c K (.inl a) = namedTurn ω K (.inl (reverseState a)) := by
  simp [namedStep, namedCross, h]

private theorem namedTurn_inl_ne_of_not_mem (ω : Environment d) (K : Set (Site d))
    (a : State d) (h : a.1 ∉ K) :
    namedTurn ω K (.inl a) ≠ .inl a := by
  intro he
  have hp : (a.1, ω a.1 a.2) = a := Sum.inl.inj (by simpa only [namedTurn, ite_eq_right h] using he)
  exact Matching.apply_ne (ω a.1) a.2 (congrArg Prod.snd hp)

/-- A first retained-site hit by a frozen ray gives the exact named
stop, with its incoming port and the actual number of crossed bonds. -/
theorem namedReturn_of_frozen_firstHit (ω : Environment d) (c : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : State d) (m : ℕ)
    (hkeep : ∀ k ≤ m, c (physicalBond (stateAt ω a k)) = false)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉ K)
    (hhit : (stateAt ω a (m + 1)).1 ∈ K) :
    namedReturn ω c K (.inl a) =
      some (m + 1, .inl (reverseState (stateAt ω a m))) := by
  let F := namedStep ω c K
  have htrace (k : ℕ) (hk : k ≤ m) : F^[k] (.inl a) = .inl (stateAt ω a k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      change namedStep ω c K _ = _
      rw [namedStep_of_uncut ω c K _ (hkeep k (by omega))]
      have hmiss : (reverseState (stateAt ω a k)).1 ∉ K := by
        change (step ω (stateAt ω a k)).1 ∉ K
        rw [← stateAt_succ]
        exact havoid _ (by omega) hk
      rw [stateAt_succ]
      simp only [namedTurn, hmiss, ite_false]
      rfl
  have hlast : F^[m + 1] (.inl a) = .inl (reverseState (stateAt ω a m)) := by
    rw [Function.iterate_succ_apply', htrace m le_rfl]
    change namedStep ω c K _ = _
    rw [namedStep_of_uncut ω c K _ (hkeep m le_rfl)]
    have hmem : (reverseState (stateAt ω a m)).1 ∈ K := by
      change (step ω (stateAt ω a m)).1 ∈ K
      rwa [← stateAt_succ]
    simp [namedTurn, hmem]
  have hstop : namedTurn ω K (F^[m + 1] (.inl a)) = F^[m + 1] (.inl a) := by
    rw [hlast]
    have hmem : (reverseState (stateAt ω a m)).1 ∈ K := by
      change (step ω (stateAt ω a m)).1 ∈ K
      rwa [← stateAt_succ]
    simp [namedTurn, hmem]
  have hprev (k : ℕ) (hk : 0 < k) (hkm : k < m + 1) :
      namedTurn ω K (F^[k] (.inl a)) ≠ F^[k] (.inl a) := by
    rw [htrace k (by omega)]
    exact namedTurn_inl_ne_of_not_mem ω K _ (havoid k hk (by omega))
  rw [namedReturn_eq_of_witness ω c K (.inl a) (m + 1) (by omega) hstop hprev]
  exact congrArg (fun z => some (m + 1, z)) hlast

/-- For every witnessed zero-cut return on the actual retained
hierarchy, the exhausting marked volumes with locally vanishing cuts
eventually have the identical named endpoint and route length. -/
theorem zeroCutNamedReturn_eventually_eq {B b : ℕ} [NeZero B]
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ x, ∀ᶠ n in atTop, cuts n x = false)
    (a : State d) (m : ℕ)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits)
    (hhit : (stateAt ω a (m + 1)).1 ∈
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits) :
    ∀ᶠ n in atTop,
      namedReturn ω (finiteBoxCut (CutVolume.mk (digitRootBox B digits n) (cuts n)))
        (finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
          (cuts n) n : Set (Site d)) (.inl a) =
        some (m + 1, .inl (reverseState (stateAt ω a m))) := by
  let V n := CutVolume.mk (digitRootBox B digits n) (cuts n)
  let core n := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
    (cuts n) n
  let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
  have hcore (x : Site d) : ∀ᶠ n in atTop, x ∈ core n ↔ x ∈ K :=
    zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion mark ω hb
      digits cuts hex hcuts x
  have hkeep (k : Fin (m + 1)) :
      ∀ᶠ n in atTop, finiteBoxCut (V n) (physicalBond (stateAt ω a k)) = false := by
    let s := stateAt ω a k
    filter_upwards [hcuts (physicalBond s), hex s.1, hex (reverseState s).1] with n hc hx hy
    have hall : ∀ x ∈ physicalBond s, x ∈ (V n).sites := by
      intro x hx'
      rcases Sym2.mem_iff.mp hx' with h | h
      · exact h.symm ▸ hx
      · exact h.symm ▸ hy
    change finiteBoxCut (V n) (physicalBond s) = false
    simp only [finiteBoxCut, ite_eq_left hall]
    exact hc
  have htests (k : Fin (m + 1)) : ∀ᶠ n in atTop,
      0 < k.val → (stateAt ω a k).1 ∉ core n :=
    (hcore (stateAt ω a k).1).mono fun _ h hk hm =>
      havoid k hk (by have := k.isLt; omega) (h.mp hm)
  filter_upwards [eventually_all.mpr hkeep, eventually_all.mpr htests,
    hcore (stateAt ω a (m + 1)).1] with n hn ht hh
  exact namedReturn_of_frozen_firstHit ω (finiteBoxCut (V n)) (core n : Set (Site d)) a m
    (fun k hk => hn ⟨k, by omega⟩) (fun k hk hm => ht ⟨k, by omega⟩ hk) (hh.mpr hhit)

/-- At a retained departure on a nonreturning ray the stable named
return is realized by an actual finite oriented jump. -/
theorem zeroCutPhysicalJump_eventually_eq {B b : ℕ} [NeZero B]
    (hb : 0 < b) (lineCap trailCap incompleteCap expansion : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ x, ∀ᶠ n in atTop, cuts n x = false)
    (a : State d) (ha : Nonreturning ω a) (m : ℕ)
    (hstart : a.1 ∈
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits)
    (hhit : (stateAt ω a (m + 1)).1 ∈
      zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits) :
    ∀ᶠ n in atTop,
      let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
      let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
        (cuts n) n
      ∃ e : V.Jump ω K, finiteDartName V e.val.val = .inl a ∧
        (V.alternating ω K).length e = m + 1 ∧
        finiteDartName V (V.reverseJump ω K e).val.val = .inl (reverseState (stateAt ω a m)) := by
  have hc := zeroCutMarkedGridCore_eventually lineCap trailCap incompleteCap expansion mark ω hb
    digits cuts hex hcuts a.1
  have hr := zeroCutNamedReturn_eventually_eq (B := B) hb lineCap trailCap incompleteCap expansion
    mark ω digits cuts hex hcuts a m havoid hhit
  filter_upwards [hex a.1, hc, hr] with n hn hcore hreturn
  let V := CutVolume.mk (digitRootBox B digits n) (cuts n)
  let K := finiteMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion mark ω digits
    (cuts n) n
  have hactive := active_of_nonreturning ω (keptBonds_finite V.sites V.cuts) ha
  obtain ⟨e,he⟩ := active_siteJump_name V ω K a hn (hcore.mpr hstart) hactive
  have h := namedReturn_finiteBoxCut V ω K e
  rw [he, hreturn] at h
  exact ⟨e, he, (congrArg Prod.fst (Option.some.inj h)).symm,
    (congrArg Prod.snd (Option.some.inj h)).symm⟩

/-- A spatially normalized rooted long-jump tail tending to zero
rules out a missed core on every actual infinite ray simultaneously. -/
theorem ae_zeroCut_frozen_firstHit_of_normalized_tail {B b : ℕ} [NeZero B]
    (hb : 1 < b) (p : ℝ) (lineCap trailCap incompleteCap expansion : ℝ)
    (bound : State d → ℕ → ℝ≥0∞) (hvanish : ∀ a, (⨅ R, bound a R) = 0)
    (hbound : ∀ a R, ∀ᶠ n in atTop,
      ((gridDigitLaw b d).prod (markedEnvironmentLaw d p))
        (rootedZeroCutLongJump (B := B) lineCap trailCap incompleteCap expansion a R n) ≤ bound a R) :
    ∀ᵐ z ∂(gridDigitLaw b d).prod (markedEnvironmentLaw d p), ∀ a : State d,
      Nonreturning (fun x => (z.2 x).2) a →
      ∃ m : ℕ, (stateAt (fun x => (z.2 x).2) a (m + 1)).1 ∈
        zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
          (fun x => (z.2 x).1) (fun x => (z.2 x).2) (fun j k => z.1 (j,k)) ∧
        ∀ k, 0 < k → k ≤ m → (stateAt (fun x => (z.2 x).2) a k).1 ∉
          zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
            (fun x => (z.2 x).1) (fun x => (z.2 x).2) (fun j k => z.1 (j,k)) := by
  let μ := (gridDigitLaw b d).prod (markedEnvironmentLaw d p)
  have hzero (a : State d) : μ
      (rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a) = 0 := by
    refine bot_unique ?_
    change _ ≤ (0 : ℝ≥0∞)
    rw [← hvanish a]
    exact le_iInf fun R => measure_rootedZeroCutMiss_le (B := B) hb p
      lineCap trailCap incompleteCap expansion a R (bound a R) (hbound a R)
  have hgood : ∀ᵐ z ∂μ, ∀ a : State d,
      z ∉ rootedZeroCutMiss (B := B) lineCap trailCap incompleteCap expansion a :=
    ae_all_iff.mpr fun a => ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hzero a)
  filter_upwards [hgood] with z hz a ha
  let ω : Environment d := fun x => (z.2 x).2
  let K := zeroCutMarkedGridCore (B := B) lineCap trailCap incompleteCap expansion
    (fun x => (z.2 x).1) ω (fun j k => z.1 (j,k))
  have hh : ∃ m, (stateAt ω a (m + 1)).1 ∈ K := by
    by_contra! hn
    apply hz a
    exact ⟨ha, fun k hk => by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact hn j⟩
  refine ⟨Nat.find hh, Nat.find_spec hh, ?_⟩
  intro k hk hm h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hj := Nat.find_min' hh h
  omega

end LorentzMirror.Homogenization

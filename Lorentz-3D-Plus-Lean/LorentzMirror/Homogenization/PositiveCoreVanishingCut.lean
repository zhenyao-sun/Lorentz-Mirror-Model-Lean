import LorentzMirror.Homogenization.PositiveObservedCore
import LorentzMirror.Homogenization.ZeroCutReturn

open Filter Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {b B d : ℕ} [NeZero b] [NeZero B]

set_option maxHeartbeats 700000 in
/-- Local stabilization also holds after taking the infinite-volume
core at each positive cut configuration. The diagonal uses the same
exhausting boxes that define the positive core. -/
theorem positiveCore_eventually_eq_zeroCore
    (L M K slope : ℝ) (mark : Site d → Bool) (ω : Environment d)
    (digits : Fin d → ℕ → Fin b) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (x : Site d) :
    ∀ᶠ n in atTop,
      (∀ᶠ j in atTop, x ∈ finiteMarkedGridCore (B := B) L M K slope mark ω digits (cuts n) j) ↔
        x ∈ zeroCutMarkedGridCore (B := B) L M K slope mark ω digits := by
  classical
  let F (c : PhysicalBond d → Bool) (j : ℕ) : Prop :=
    x ∈ finiteMarkedGridCore (B := B) L M K slope mark ω digits c j
  let G : Prop := x ∈ zeroCutMarkedGridCore (B := B) L M K slope mark ω digits
  change ∀ᶠ n in atTop, (∀ᶠ j in atTop, F (cuts n) j) ↔ G
  by_contra h
  have hf : ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ n, ¬((∀ᶠ j in atTop, F (cuts (r n)) j) ↔ G) :=
    extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨r,hr,hrbad⟩ := hf
  have hbad (n J : ℕ) : ∃ j ≥ J, ¬ (F (cuts (r n)) j ↔ G) := by
    by_cases hg : G
    · have hn : ¬ (∀ᶠ j in atTop, F (cuts (r n)) j) :=
        fun he => hrbad n ⟨fun _ => hg,fun _ => he⟩
      obtain ⟨j,hj,hfalse⟩ := (frequently_atTop.mp (not_eventually.mp hn)) J
      exact ⟨j,hj,fun hi => hfalse (hi.mpr hg)⟩
    · have he : ∀ᶠ j in atTop, F (cuts (r n)) j := by
        by_contra hn
        exact hrbad n ⟨fun hf => False.elim (hn hf),fun hg' => False.elim (hg hg')⟩
      obtain ⟨j,hj,htrue⟩ := ((eventually_ge_atTop J).and he).exists
      exact ⟨j,hj,fun hi => hg (hi.mp htrue)⟩
  choose H hH using hbad
  let t : ℕ → ℕ := Nat.rec (H 0 0) (fun n j => H (n+1) (j+1))
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self _).trans_le (hH (n+1) (t n+1)).1
  have htw (n : ℕ) : ¬ (F (cuts (r n)) (t n) ↔ G) := by
    cases n with
    | zero => exact (hH 0 0).2
    | succ n => exact (hH (n+1) (t n+1)).2
  let c' (j : ℕ) : PhysicalBond d → Bool :=
    @ite (PhysicalBond d → Bool) (j ∈ Set.range t) (Classical.propDecidable _)
      (cuts (r (Function.invFun t j))) (fun _ => false)
  have heq (n : ℕ) : c' (t n) = cuts (r n) := by
    simp only [c',ite_eq_left (Set.mem_range_self n), Function.leftInverse_invFun ht.injective n]
  have hc' (e : PhysicalBond d) : ∀ᶠ j in atTop, c' j e = false := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hr.tendsto_atTop.eventually (hcuts e))
    apply eventually_atTop.mpr
    refine ⟨t N,fun (j : ℕ) (hj : t N ≤ j) => ?_⟩
    rcases Classical.em (j ∈ Set.range t) with h | h
    · obtain ⟨n,rfl⟩ := h
      rw [heq]
      exact hN n (ht.le_iff_le.mp hj)
    · simp [c',h]
  have hlocal := ht.tendsto_atTop.eventually
    (zeroCutMarkedGridCore_eventually (B := B) L M K slope mark ω (NeZero.pos b)
      digits c' hex hc' x)
  have hall := hlocal.and (Eventually.of_forall htw)
  obtain ⟨n,hn,hnb⟩ := hall.exists
  exact hnb (by simpa only [Function.comp_apply,heq] using hn)

/-- The identical named first-return head survives on the actual
infinite positive cores once the finitely many bonds on its uncut
witness are cut-free. -/
theorem positiveCore_namedReturn_eventually_eq
    (L M K slope : ℝ) (mark : Site d → Bool) (ω : Environment d)
    (digits : Fin d → ℕ → Fin b) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false) (a : State d) (m : ℕ)
    (havoid : ∀ k, 0 < k → k ≤ m → (stateAt ω a k).1 ∉
      zeroCutMarkedGridCore (B := B) L M K slope mark ω digits)
    (hhit : (stateAt ω a (m+1)).1 ∈ zeroCutMarkedGridCore (B := B) L M K slope mark ω digits) :
    ∀ᶠ n in atTop,
      namedReturn ω (cuts n) {x | ∀ᶠ j in atTop, x ∈ finiteMarkedGridCore (B := B)
          L M K slope mark ω digits (cuts n) j} (.inl a) =
        some (m+1,.inl (reverseState (stateAt ω a m))) := by
  have hK (x : Site d) := positiveCore_eventually_eq_zeroCore (B := B)
    L M K slope mark ω digits cuts hex hcuts x
  have hkeep : ∀ᶠ n in atTop, ∀ k : Fin (m+1), cuts n (physicalBond (stateAt ω a k)) = false :=
    eventually_all.mpr fun k => hcuts _
  have hpath : ∀ᶠ n in atTop, ∀ k : Fin (m+1), _ :=
    eventually_all.mpr fun k => hK (stateAt ω a k).1
  filter_upwards [hkeep,hpath,hK (stateAt ω a (m+1)).1] with n hn hp hh
  apply namedReturn_of_frozen_firstHit
  · intro k hk
    exact hn ⟨k,by omega⟩
  · intro k hk hm hkm
    exact havoid k hk hm ((hp ⟨k,by omega⟩).mp hkm)
  · exact hh.mpr hhit

end LorentzMirror.Homogenization

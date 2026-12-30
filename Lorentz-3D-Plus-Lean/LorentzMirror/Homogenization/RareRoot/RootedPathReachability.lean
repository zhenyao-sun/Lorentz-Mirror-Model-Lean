import LorentzMirror.Homogenization.RareRoot.GroundedChargeChartLimit

open LorentzMirror.Moments LorentzMirror.Retention
open Filter MeasureTheory Set
open scoped Classical unitInterval

namespace LorentzMirror.Homogenization

variable {d : ℕ}

private theorem full_namedTurn_involutive (ω : Environment d) :
    Function.Involutive (namedTurn ω ∅) := by
  intro a
  cases a with
  | inl p => simp [namedTurn,(ω p.1).property.1 p.2]
  | inr t => rfl

private theorem namedStep_if_full_interior (ω : Environment d) (cut : PhysicalBond d → Bool)
    (K : Set (Site d)) (a : PhysicalDart d) (p : State d)
    (hp : namedStep ω cut ∅ a = .inl p) :
    namedStep ω cut K a = if p.1 ∈ K then namedTurn ω ∅ (.inl p) else .inl p := by
  cases h : namedCross cut a with
  | inr t => simp [namedStep,h,namedTurn] at hp
  | inl q =>
    have hq : (q.1,ω q.1 q.2) = p := by simpa [namedStep,h,namedTurn] using hp
    subst p
    simp [namedStep,h,namedTurn,(ω q.1).property.1 q.2]

private theorem namedTurn_not_fixed_interior (ω : Environment d) (K : Set (Site d))
    (a : State d) (ha : a.1 ∉ K) :
    namedTurn ω K (.inl a) ≠ .inl a := by
  intro h
  have he : ω a.1 a.2 = a.2 := by
    simp only [namedTurn,ite_eq_right ha,Sum.inl.injEq] at h
    exact congrArg Prod.snd h
  exact (ω a.1).property.2 a.2 he

/-- A physical path segment between successive retained hits is
exactly the first-return jump read by the infinite named chart.
The fully paired trace gives the departure dart at the next hit.
The exposed jump ends at its matched arrival dart. -/
theorem namedReturn_of_full_segment_to_core (ω : Environment d)
    (cut : PhysicalBond d → Bool) (K : Set (Site d)) (a : PhysicalDart d)
    (n : ℕ) (hn : 0 < n) (p : State d)
    (hstop : (namedStep ω cut ∅)^[n] a = .inl p) (hp : p.1 ∈ K)
    (hprev : ∀ k, 0 < k → k < n →
      ∃ q : State d, (namedStep ω cut ∅)^[k] a = .inl q ∧ q.1 ∉ K) :
    namedReturn ω cut K a = some (n,namedTurn ω ∅ (.inl p)) := by
  have hag (k : ℕ) (hk : k < n) :
      (namedStep ω cut K)^[k] a = (namedStep ω cut ∅)^[k] a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨q,hq,hqK⟩ := hprev (k+1) (by omega) hk
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact (namedStep_if_full_interior ω cut K _ q
        (by simpa only [Function.iterate_succ_apply'] using hq)).trans (by simp [hq,hqK])
  have hlast : (namedStep ω cut K)^[n] a = namedTurn ω ∅ (.inl p) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply',hag k (by omega),
      namedStep_if_full_interior ω cut K _ p (by simpa only [Function.iterate_succ_apply'] using hstop),ite_eq_left hp]
  have hfixed : namedTurn ω K ((namedStep ω cut K)^[n] a) = (namedStep ω cut K)^[n] a := by
    rw [hlast]
    simp [namedTurn,hp]
  have he := namedReturn_eq_of_witness ω cut K a n hn hfixed fun k hk hkn => by
    obtain ⟨q,hq,hqK⟩ := hprev k hk hkn
    rw [hag k hkn,hq]
    exact namedTurn_not_fixed_interior ω K q hqK
  rwa [hlast] at he

private theorem exists_selectPhysicalPort (S : Finset (Port d)) (q : Port d) (hq : q ∈ S) :
    ∃ c : PortCoin d, selectPhysicalPort S c = some q := by
  classical
  by_contra! hf
  let Q := {c : PortCoin d // selectPhysicalPort S c = some q}
  let _ : IsEmpty Q := ⟨fun c => hf c.val c.property⟩
  have he := selectPhysicalPort_probability S q hq
  change (Nat.card Q : ℝ) / _ = _ at he
  rw [Nat.card_of_isEmpty] at he
  push_cast at he
  simp only [zero_div] at he
  exact (inv_ne_zero (by exact_mod_cast (Finset.card_pos.mpr ⟨q,hq⟩).ne')) he.symm

/-- Follow the fully paired physical trajectory from its actual first
cut to a prescribed retained hit. The first-return chart preserves
every intermediate retained hit. Positive-probability absorption
therefore propagates from the exiting source through the entire
oriented prefix. -/
theorem chartAbsorbs_of_full_forward_prefix (ω : Environment d)
    (cut : PhysicalBond d → Bool) (K : Set (Site d)) (forward : State d → Bool)
    (a : State d) (w : FullNamedPathWitness ω cut a) (ha : a.1 ∈ K)
    (hOut : ∀ j, 0 < j → j ≤ w.index → ∀ q : State d,
      (namedStep ω cut ∅)^[j] (.inr w.first) = .inl q → q.1 ∈ K →
      Retention.Active ω (infiniteKept cut) q ∧ forward q = true)
    (hAbs : chartAbsorbs (infinitePhysicalPortWalkChart ω cut K forward)
      (((namedReturn ω cut K (.inr w.first)).map Prod.snd).getD (.inr w.first))) :
    chartAbsorbs (infinitePhysicalPortWalkChart ω cut K forward) (namedTurn ω ∅ (.inl a)) := by
  let A := infinitePhysicalPortWalkChart ω cut K forward
  let P (j : ℕ) := (namedStep ω cut ∅)^[j] (.inr w.first)
  have hin (j : ℕ) (hj : 0 < j) (hji : j ≤ w.index) : ∃ q : State d, P j = .inl q := by
    cases he : P j with
    | inl q => exact ⟨q,rfl⟩
    | inr t =>
      exact (w.noEarlier j hj (hji.trans_lt w.onPath) (by change namedTurn ω ∅ (P j) = P j; rw [he]; rfl)).elim
  have hmain (j : ℕ) : ∀ q : State d, j ≤ w.index → P j = .inl q →
      q.1 ∈ K → chartAbsorbs A (namedTurn ω ∅ (.inl q)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro q hji hq hqK
      have hj : 0 < j := by
        by_contra! he
        have hj₀ : j = 0 := by omega
        rw [hj₀] at hq
        cases hq
      let E (k : ℕ) := 0 < k ∧ k ≤ j ∧
        (j-k = 0 ∨ ∃ r : State d, P (j-k) = .inl r ∧ r.1 ∈ K)
      have hE : ∃ k, E k := ⟨j,hj,le_rfl,Or.inl (Nat.sub_self _)⟩
      let k := Nat.find hE
      let i := j-k
      obtain ⟨hk,hkj,hi⟩ := Nat.find_spec hE
      have hij : i+k = j := Nat.sub_add_cancel hkj
      have hfull (t : ℕ) : (namedStep ω cut ∅)^[t] (P i) = P (i+t) := by
        unfold P
        rw [Nat.add_comm i t,Function.iterate_add_apply]
      have hi' (t : ℕ) (ht : 0 < t) (htk : t < k) :
          ∃ r : State d, (namedStep ω cut ∅)^[t] (P i) = .inl r ∧ r.1 ∉ K := by
        have hnext : i+t ≤ w.index := by omega
        obtain ⟨r,hr⟩ := hin (i+t) (by omega) hnext
        refine ⟨r,(hfull t).trans hr,fun hrK => ?_⟩
        have hjt : j-(k-t) = i+t := by omega
        have htry : E (k-t) := by
          refine ⟨by omega,by omega,Or.inr ⟨r,?_,hrK⟩⟩
          rwa [hjt]
        have hmin : k ≤ k-t := Nat.find_min' hE htry
        omega
      have hstop : (namedStep ω cut ∅)^[k] (P i) = .inl q :=
        (hfull k).trans (hij ▸ hq)
      have hret := namedReturn_of_full_segment_to_core ω cut K (P i) k hk q hstop hqK hi'
      rcases hi with hi | ⟨r,hr,hrK⟩
      · have hi₀ : i = 0 := hi
        have hfirst : P i = .inr w.first := by simp [hi₀,P]
        rw [hfirst] at hret
        simpa only [hret,Option.map_some,Option.getD_some] using hAbs
      · have hip : 0 < i := by
          by_contra! he
          have hi₀ : i = 0 := by omega
          change P i = .inl r at hr
          rw [hi₀] at hr
          cases hr
        have hprior := ih i (by omega) r (by omega) hr hrK
        have ho := hOut i hip (by omega) r hr hrK
        have hm : r.2 ∈ A.outgoing r.1 :=
          (mem_infinitePhysicalOutgoingPorts_iff ω cut K forward _ _).mpr ⟨hrK,ho⟩
        obtain ⟨coin,hcoin⟩ := exists_selectPhysicalPort _ _ hm
        rw [show P i = .inl r from hr] at hret
        have he : A.nextHead (namedTurn ω ∅ (.inl r)) coin = namedTurn ω ∅ (.inl q) := by
          rw [show namedTurn ω ∅ (.inl r) = .inl (r.1,ω r.1 r.2) by simp [namedTurn]]
          change (match selectPhysicalPort (A.outgoing r.1) coin with
            | none => (Sum.inl (r.1,ω r.1 r.2) : PhysicalDart d) | some p => A.jumpEnd (r.1,p)) = _
          rw [hcoin]
          change ((namedReturn ω cut K (.inl r)).map Prod.snd).getD (.inl r) = _
          simp only [hret,Option.map_some,Option.getD_some]
        exact he ▸ chartAbsorbs_nextHead A _ hprior coin
  exact hmain w.index a le_rfl w.visit ha

private theorem namedCross_twice_of_genuine (cut : PhysicalBond d → Bool) (a : PhysicalDart d)
    (ha : ∀ t, a = .inr t → cut (physicalBond t) = true) :
    namedCross cut (namedCross cut a) = a := by
  cases a with
  | inl p =>
    by_cases h : cut (physicalBond p) = true <;>
      simp [namedCross,h,physicalBond_reverseState,reverseState_reverseState]
  | inr t => simp [namedCross,ha t rfl]

private theorem namedStep_full_reverse_of_genuine (ω : Environment d)
    (cut : PhysicalBond d → Bool) (a : PhysicalDart d)
    (ha : ∀ t, a = .inr t → cut (physicalBond t) = true) :
    namedStep ω cut ∅ (namedTurn ω ∅ (namedStep ω cut ∅ a)) = namedTurn ω ∅ a := by
  change namedTurn ω ∅ (namedCross cut
    (namedTurn ω ∅ (namedTurn ω ∅ (namedCross cut a)))) = _
  rw [full_namedTurn_involutive ω, namedCross_twice_of_genuine cut a ha]

theorem FullNamedPathWitness.reverse_iterate
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) (j : ℕ) (hj : j ≤ w.length) :
    (namedStep ω cut ∅)^[j] (.inr w.last) =
      namedTurn ω ∅ ((namedStep ω cut ∅)^[w.length-j] (.inr w.first)) := by
  induction j with
  | zero => rw [Nat.sub_zero,Function.iterate_zero_apply,w.finish]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    have hidx : w.length-j = (w.length-(j+1))+1 := by omega
    rw [hidx,Function.iterate_succ_apply']
    apply namedStep_full_reverse_of_genuine
    intro t ht
    by_cases hp : w.length-(j+1) = 0
    · simp [hp] at ht
      subst t
      exact w.firstCut
    · have hlen := w.positive
      exact (w.noEarlier (w.length-(j+1)) (Nat.pos_of_ne_zero hp) (Nat.sub_lt hlen (Nat.succ_pos j)) (by rw [ht]; rfl)).elim

/-- A complete fully paired cut piece gives the exact reverse return
between the same physical terminal names. -/
theorem FullNamedPathWitness.namedReturn_reverse
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) :
    namedReturn ω cut ∅ (.inr w.last) = some (w.length,.inr w.first) := by
  have he : (namedStep ω cut ∅)^[w.length] (.inr w.last) = .inr w.first := by
    rw [w.reverse_iterate _ le_rfl,Nat.sub_self,Function.iterate_zero_apply]
    rfl
  have hr := namedReturn_eq_of_witness ω cut ∅ (.inr w.last) w.length w.positive
    (by rw [he]; rfl) (fun j hj hj' hf => by
      rw [w.reverse_iterate _ hj'.le,full_namedTurn_involutive ω] at hf
      exact w.noEarlier _ (by omega) (by omega) hf.symm)
  rwa [he] at hr

private theorem FullNamedPathWitness.namedReturn_forward
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) :
    namedReturn ω cut ∅ (.inr w.first) = some (w.length,.inr w.last) := by
  have he := namedReturn_eq_of_witness ω cut ∅ (.inr w.first) w.length w.positive
    (by rw [w.finish]; rfl) w.noEarlier
  rwa [w.finish] at he

theorem FullNamedPathWitness.terminals_ne_of_exhaustion
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) (boxes : ℕ → Finset (Site d))
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) : w.first ≠ w.last := by
  have hnear (j : Fin w.length) :
      ∀ᶠ n in atTop, ∀ v, (namedStep ω cut ∅)^[j.val] (.inr w.first) = .inl v →
        (reverseState v).1 ∈ boxes n := by
    cases he : (namedStep ω cut ∅)^[j.val] (.inr w.first) with
    | inr t => exact Eventually.of_forall fun _ _ hc => by contradiction
    | inl v =>
      filter_upwards [hex (reverseState v).1] with n hn u hu
      exact (Sum.inl.inj hu) ▸ hn
  have he : ∀ᶠ _n : ℕ in atTop, w.first ≠ w.last := by
    filter_upwards [hex w.first.1,eventually_all.mpr hnear] with n hn hs
    let V : CutVolume d := ⟨boxes n,cut⟩
    let t : V.Terminal := ⟨(⟨w.first.1,hn⟩,w.first.2),Or.inr w.firstCut⟩
    let e := V.terminalJump ω ∅ t
    have ht : finiteDartName V e.val.val = .inr w.first := rfl
    have hret := finiteFirstReturn_name_eq_of_witness V ω ∅ ∅ e w.length w.positive
      (by rw [ht]; exact fun j hj => hs ⟨j,hj⟩)
      (by simp) (by rw [ht,w.finish]; rfl) (by rw [ht]; exact w.noEarlier)
    intro h
    have hname := hret.2
    rw [ht,w.finish,← h,← ht] at hname
    exact V.reverseJump_ne ω ∅ e
      (Subtype.ext (Subtype.ext (finiteDartName_injective V hname)))
  exact he.exists.choose_spec

theorem FullNamedPathWitness.first_is_rootedSource
    {b : ℕ} [NeZero b] (z : RootedSignedSample b d) (rank : State d → ℕ)
    (hr : Function.Injective rank) (a : State d)
    (w : FullNamedPathWitness (sampleMatching z.1) (sampleCut z.1) a)
    (hw : sharedPathForward rank z.2 w.first w.last = true)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) :
    rootedOutgoingCutSource rank w.first z := by
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  refine ⟨w.firstCut,?_⟩
  rintro ⟨v,hv⟩
  have hhit : (namedStep ω cut ∅)^[v.index+1] (.inr v.first) = .inr w.first := by
    rw [Function.iterate_succ_apply',v.visit]
    simp [namedStep,namedCross,namedTurn,show cut (physicalBond w.first) = true from w.firstCut]
  have hlen : v.index+1 = v.length := by
    have hlt := v.onPath
    by_contra! he
    exact v.noEarlier (v.index+1) (by omega) (by omega) (by rw [hhit]; rfl)
  have hlast : v.last = w.first := Sum.inr.inj (v.finish.symm.trans (hlen ▸ hhit))
  have h₁ := w.namedReturn_forward
  have h₂ := v.namedReturn_reverse
  rw [hlast,h₁] at h₂
  have hfirst : v.first = w.last := (Sum.inr.inj (congrArg Prod.snd (Option.some.inj h₂))).symm
  rw [hfirst,hlast,sharedPathForward_reverse rank z.2 hr (w.terminals_ne_of_exhaustion boxes hex),hw] at hv
  contradiction

private theorem FullNamedPathWitness.active_at_visit
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) (j : ℕ) (hj : j ≤ w.index) (p : State d)
    (hp : (namedStep ω cut ∅)^[j] (.inr w.first) = .inl p) :
    Retention.Active ω (infiniteKept cut) p := by
  induction j generalizing p with
  | zero => cases hp
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at hp
    by_cases h : j = 0
    · subst j
      have hq : p = step ω (reverseState w.first) := by
        rw [Function.iterate_zero_apply] at hp
        have he : namedStep ω cut ∅ (.inr w.first) = .inl (step ω (reverseState w.first)) := by
          rcases w.first with ⟨x,v⟩
          simp [namedStep,namedCross,namedTurn,step,reverseState]
        exact Sum.inl.inj (hp.symm.trans he)
      rw [hq]
      apply active_step_any_kept
      refine Or.inl ⟨0,?_⟩
      rw [stateAt_zero,physicalBond_mem_infiniteKept,physicalBond_reverseState,w.firstCut]
      decide
    · cases he : (namedStep ω cut ∅)^[j] (.inr w.first) with
      | inr t => exact (w.noEarlier j (by omega) (by have := w.onPath; omega) (by rw [he]; rfl)).elim
      | inl q =>
        have hq := ih (by omega) q he
        rw [he] at hp
        by_cases hc : cut (physicalBond q) = true
        · simp [namedStep,namedCross,namedTurn,hc] at hp
        · have heq : step ω q = p := by simpa [namedStep,namedCross,namedTurn,hc,step,reverseState] using hp
          rw [← heq]
          exact active_step_any_kept ω _ q hq

/-- Every live retained site of the actual positive-rate signed chart
has almost-sure absorption, simultaneously for all incoming ports.
A full named cut path witnesses the source and the oriented prefix. -/
theorem ae_rootedWalk_absorbs_live_sites {B b : ℕ} [NeZero B] [NeZero b]
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let A := rootedInfiniteChart (B := B) L M K h rank z
      ∀ x : Site d, (A.outgoing x).Nonempty → ∀ q : Port d, chartAbsorbs A (.inl (x,q)) := by
  let μ := rootedSignedLaw b d p rate
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) μ γ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hex : ∀ᵐ z : RootedSignedSample b d ∂μ,
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n :=
    hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae hb (NeZero.pos B))
  filter_upwards [hex,ae_rootedWalk_conditionalAbsorption (B := B)
    L M K h rank hr hb p rate hpos] with z hz habs
  intro A x hx q
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let core := infiniteMarkedGridCore (B := B) L M K h (sampleMark z.1) ω (sampleDigits z.1) cut
  let fore := sharedInfiniteForward ω cut rank z.2
  let boxes := digitRootBox B (sampleDigits z.1)
  have hA : A = infinitePhysicalPortWalkChart ω cut core fore :=
    rootedInfiniteChart_eq_shared (B := B) L M K h rank z hr hz
  obtain ⟨r,hrx⟩ := hx
  have ha := (mem_infinitePhysicalOutgoingPorts_iff ω cut core fore x r).mp (hA ▸ hrx)
  obtain ⟨w,hw⟩ := (hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr (x,r) z boxes hz ha.2.1).mpr ha.2.2
  have hsrc := w.first_is_rootedSource z rank hr (x,r) hw boxes hz
  have hOut (j : ℕ) (hj : 0 < j) (hji : j ≤ w.index) (a : State d)
      (he : (namedStep ω cut ∅)^[j] (.inr w.first) = .inl a) :
      Active ω (infiniteKept cut) a ∧ fore a = true := by
    have hac := w.active_at_visit j hji a he
    let w' : FullNamedPathWitness ω cut a :=
      ⟨w.first,w.last,w.firstCut,w.lastCut,w.length,j,w.positive,hji.trans_lt w.onPath,he,w.finish,w.noEarlier⟩
    exact ⟨hac,(hasOutgoingPathWitness_iff_sharedInfiniteForward rank hr a z boxes hz hac).mp ⟨w',hw⟩⟩
  have hstart := habs w.first hsrc
  change chartAbsorbs A (rootedWalkSourceHead (B := B) L M K h w.first z) at hstart
  have hann := chartAbsorbs_of_full_forward_prefix ω cut core fore (x,r) w ha.1
    (fun j hj hji a he _ => hOut j hj hji a he) (hA ▸ hstart)
  have hread : chartAbsorbs A (.inl (x,ω x r)) := by
    rw [hA]
    simpa [namedTurn] using hann
  exact (chartAbsorbs_congr_incoming A x (ω x r) q ⟨r,hrx⟩).mp hread

theorem ae_rootedSigned_fullNamedWitness {b : ℕ} [NeZero b]
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      ∀ a, Active (sampleMatching z.1) (infiniteKept (sampleCut z.1)) a →
        Nonempty (FullNamedPathWitness (sampleMatching z.1) (sampleCut z.1) a) := by
  let ν := markedEnvironmentLaw d p
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure ν := by unfold ν markedEnvironmentLaw; infer_instance
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let D : Fin d × ℕ → Fin b := fun _ => 0
  let pick (z : MarkedCutSample d) : RootedSignedSample b d := ((D,z),fun _ => false)
  have hp : Measurable pick :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  let R : State d → ℕ := fun _ => 0
  let F (a : State d) : Set (MarkedCutSample d) := {z |
    Active (markedMatching z) (infiniteKept z.2) a →
      Nonempty (FullNamedPathWitness (markedMatching z) z.2 a)}
  have hF (a : State d) : MeasurableSet (F a) := by
    have he : F a =
      {z : MarkedCutSample d | Active (markedMatching z) (infiniteKept z.2) a}ᶜ ∪
        (pick ⁻¹' {z | hasOutgoingPathWitness R a z}) := by
      ext z
      simp only [F,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage,imp_iff_not_or]
      constructor
      · rintro (hn | hw)
        · exact Or.inl hn
        · obtain ⟨w⟩ := hw
          exact Or.inr ⟨w,by simp [R,pick,sharedPathForward]⟩
      · rintro (hn | ⟨w,_⟩)
        · exact Or.inl hn
        · exact Or.inr ⟨w⟩
    rw [he]
    exact (measurableSet_markedInfiniteActive a).compl.union
      (hp (measurableSet_hasOutgoingPathWitness R a))
  have hν : ∀ᵐ z ∂markedCutSampleLaw d p rate, ∀ a, z ∈ F a := by
    apply ae_all_iff.mpr
    intro a
    apply (Measure.ae_prod_iff_ae_ae (hF a)).mpr
    exact ae_of_all _ fun η => (all_active_fullNamedPathWitness_ae (fun x => (η x).2) rate hpos).mono
      fun cut hc => hc a
  have hprod : MeasurePreserving (fun z : RootedSignedSample b d => z.1.2)
      (rootedSignedLaw b d p rate) (markedCutSampleLaw d p rate) :=
    (measurePreserving_snd (μ := γ)).comp measurePreserving_fst
  exact hprod.quasiMeasurePreserving.ae hν

noncomputable def FullNamedPathWitness.reverseWitness
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) : FullNamedPathWitness ω cut (a.1,ω a.1 a.2) := by
  have hidx : 0 < w.index := by
    by_contra! h
    have h0 : w.index = 0 := by omega
    exact Sum.inr_ne_inl (by simpa only [h0,Function.iterate_zero_apply] using w.visit)
  refine ⟨w.last,w.first,w.lastCut,w.firstCut,w.length,w.length-w.index,w.positive,
    Nat.sub_lt w.positive hidx,?_,?_,?_⟩
  · rw [w.reverse_iterate _ (Nat.sub_le _ _),Nat.sub_sub_self w.onPath.le,w.visit]
    simp [namedTurn]
  · rw [w.reverse_iterate _ le_rfl,Nat.sub_self,Function.iterate_zero_apply]
    rfl
  · intro j hj hji he
    rw [w.reverse_iterate _ hji.le,full_namedTurn_involutive ω] at he
    exact w.noEarlier (w.length-j) (by omega) (by omega) he.symm

/-- At positive cut rate, every actual retained site has an outgoing
chart port and the walk from every such site is absorbed almost surely.
The source-to-site prefix is followed in the direction of the actual
shared sign, reversing the original cut piece if necessary. -/
theorem ae_rootedWalk_absorbs_all_core_sites {B b : ℕ} [NeZero B] [NeZero b]
    (L M K h : ℝ) (rank : State d → ℕ) (hr : Function.Injective rank)
    (hb : 1 < b) (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate,
      let A := rootedInfiniteChart (B := B) L M K h rank z
      ∀ x ∈ rootedInfiniteCore (B := B) L M K h z, ∀ q : Port d, chartAbsorbs A (.inl (x,q)) := by
  let μ := rootedSignedLaw b d p rate
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1) μ γ :=
    measurePreserving_fst.comp measurePreserving_fst
  have hex : ∀ᵐ z : RootedSignedSample b d ∂μ,
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n :=
    hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae hb (NeZero.pos B))
  filter_upwards [hex,ae_rootedSigned_fullNamedWitness (b := b) (d := d) p rate hpos,
    ae_rootedWalk_absorbs_live_sites (B := B) L M K h rank hr hb p rate hpos] with z hz hpaths habs
  intro A x hx q
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let boxes := digitRootBox B (sampleDigits z.1)
  let C := rootedInfiniteCore (B := B) L M K h z
  have hA : A = infinitePhysicalPortWalkChart ω cut C (fun a => decide (hasOutgoingPathWitness rank a z)) := rfl
  have hx' : x ∈ infiniteMarkedGridCore (B := B) L M K h (sampleMark z.1) ω (sampleDigits z.1) cut := hx
  obtain ⟨_,_,line,j,he,hl⟩ := hx'
  let a : State d := (x,line.axis,true)
  have ha : Active ω (infiniteKept cut) a := by
    change Active ω (infiniteKept cut) (x,line.axis,true)
    rw [← he]
    exact hl j true
  obtain ⟨w⟩ := hpaths a ha
  have hlive : (A.outgoing x).Nonempty := by
    rw [hA]
    by_cases hw : sharedPathForward rank z.2 w.first w.last = true
    · exact ⟨a.2,(mem_infinitePhysicalOutgoingPorts_iff ω cut C _ x a.2).mpr
        ⟨hx,ha,decide_eq_true ⟨w,hw⟩⟩⟩
    · let v := w.reverseWitness
      have hq := v.active_at_visit v.index le_rfl (a.1,ω a.1 a.2) v.visit
      have hv : sharedPathForward rank z.2 v.first v.last = true := by
        change sharedPathForward rank z.2 w.last w.first = true
        rw [sharedPathForward_reverse rank z.2 hr (w.terminals_ne_of_exhaustion boxes hz)]
        simpa using hw
      exact ⟨ω a.1 a.2,(mem_infinitePhysicalOutgoingPorts_iff ω cut C _ x (ω a.1 a.2)).mpr
        ⟨hx,hq,decide_eq_true ⟨v,hv⟩⟩⟩
  exact habs x hlive q

theorem FullNamedPathWitness.last_eq_of_cut
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a) (ha : cut (physicalBond a) = true) : w.last = a := by
  have he : (namedStep ω cut ∅)^[w.index+1] (.inr w.first) = .inr a := by
    rw [Function.iterate_succ_apply',w.visit]
    simp [namedStep,namedCross,namedTurn,ha]
  have h : w.index+1 = w.length := by
    have hj := w.onPath
    by_contra! hn
    exact w.noEarlier (w.index+1) (by omega) (by omega) (by rw [he]; rfl)
  exact Sum.inr.inj (w.finish.symm.trans (h ▸ he))

/-- The actual terminal jump at the first cut of an oriented complete
piece has the shared forward sign on sufficiently large finite boxes,
independently of which core is exposed. -/
theorem FullNamedPathWitness.eventually_first_terminal_forward
    {ω : Environment d} {cut : PhysicalBond d → Bool} {a : State d}
    (w : FullNamedPathWitness ω cut a)
    (rank : State d → ℕ) (hr : Function.Injective rank) (bits : State d → Bool)
    (boxes : ℕ → Finset (Site d)) (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n)
    (core : ℕ → Finset (Site d))
    (hw : sharedPathForward rank bits w.first w.last = true) :
    ∀ᶠ n in atTop,
      let V : CutVolume d := ⟨boxes n,cut⟩
      let O := V.orientationFromSigns ω (core n) (sharedPhysicalPathSigns V ω rank hr bits)
      ∃ e : V.Arrow ω (core n) O, physicalArrowName V ω (core n) O e = .inr w.first := by
  have hnear (j : Fin w.length) :
      ∀ᶠ n in atTop, ∀ v, (namedStep ω cut ∅)^[j.val] (.inr w.first) = .inl v →
        (reverseState v).1 ∈ boxes n := by
    cases he : (namedStep ω cut ∅)^[j.val] (.inr w.first) with
    | inr t => exact Eventually.of_forall fun _ _ hc => by contradiction
    | inl v =>
      filter_upwards [hex (reverseState v).1] with n hn u hu
      exact (Sum.inl.inj hu) ▸ hn
  filter_upwards [hex w.first.1,eventually_all.mpr hnear] with n hn hs
  let V : CutVolume d := ⟨boxes n,cut⟩
  let t : V.Terminal := ⟨(⟨w.first.1,hn⟩,w.first.2),Or.inr w.firstCut⟩
  let e := V.terminalJump ω (core n) t
  let j := V.terminalJump ω ∅ t
  have hj : finiteDartName V j.val.val = .inr w.first := rfl
  have hh := forward_eq_sharedPathForward_of_witness V ω (core n) rank hr bits e j
    w.first w.last 0 w.length w.positive w.positive hj rfl w.finish
    (fun k hk => hs ⟨k,hk⟩) w.noEarlier
  exact ⟨⟨e,hh.trans hw⟩,rfl⟩

/-- Every actual outgoing cut source is eventually an outgoing terminal
arrow in the finite rooted graph on the common signed sample. -/
theorem ae_rootedOutgoingCutSource_eventually_finiteArrow
    {B b : ℕ} [NeZero B] [NeZero b] (L M K h : ℝ)
    (rank : State d → ℕ) (hr : Function.Injective rank) (hb : 1 < b)
    (p : ℝ) (rate : I) (hpos : 0 < (rate : ℝ)) :
    ∀ᵐ z ∂rootedSignedLaw b d p rate, ∀ a, rootedOutgoingCutSource rank a z →
      ∀ᶠ n in atTop,
        let V : CutVolume d := ⟨digitRootBox B (sampleDigits z.1) n,sampleCut z.1⟩
        let C := finiteMarkedGridCore (B := B) L M K h (sampleMark z.1)
          (sampleMatching z.1) (sampleDigits z.1) (sampleCut z.1) n
        let O := V.orientationFromSigns (sampleMatching z.1) C
          (sharedPhysicalPathSigns V (sampleMatching z.1) rank hr z.2)
        ∃ e : V.Arrow (sampleMatching z.1) C O,
          physicalArrowName V (sampleMatching z.1) C O e = .inr a := by
  let γ := gridDigitLaw b d
  let _ : IsProbabilityMeasure γ := by unfold γ gridDigitLaw; infer_instance
  let _ : IsProbabilityMeasure (commonSignLaw d) := by unfold commonSignLaw; infer_instance
  let _ : IsProbabilityMeasure (markedEnvironmentLaw d p) := by unfold markedEnvironmentLaw; infer_instance
  have hD : MeasurePreserving (fun z : RootedSignedSample b d => z.1.1)
      (rootedSignedLaw b d p rate) γ := measurePreserving_fst.comp measurePreserving_fst
  have hex : ∀ᵐ z : RootedSignedSample b d ∂rootedSignedLaw b d p rate,
      ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (sampleDigits z.1) n :=
    hD.quasiMeasurePreserving.ae (digitRootBox_exhausts_ae hb (NeZero.pos B))
  filter_upwards [hex,ae_rootedSigned_fullNamedWitness (b := b) (d := d) p rate hpos] with z hx hw
  intro a ha
  let ω := sampleMatching z.1
  let cut := sampleCut z.1
  let boxes := digitRootBox B (sampleDigits z.1)
  let C := finiteMarkedGridCore (B := B) L M K h (sampleMark z.1) ω (sampleDigits z.1) cut
  have hac : Active ω (infiniteKept cut) a := Or.inl ⟨0,by
    rw [stateAt_zero,physicalBond_mem_infiniteKept,show cut (physicalBond a) = true from ha.1]
    decide⟩
  obtain ⟨w⟩ := hw a hac
  have hlast : w.last = a := w.last_eq_of_cut ha.1
  let v := w.reverseWitness
  have hW : sharedPathForward rank z.2 w.first w.last ≠ true := fun hs => ha.2 ⟨w,hs⟩
  have hV : sharedPathForward rank z.2 v.first v.last = true := by
    change sharedPathForward rank z.2 w.last w.first = true
    rw [sharedPathForward_reverse rank z.2 hr (w.terminals_ne_of_exhaustion boxes hx)]
    simpa using hW
  have he := v.eventually_first_terminal_forward rank hr z.2 boxes hx C hV
  exact he.mono (fun n hn => by simpa only [show v.first = a from hlast] using hn)

end LorentzMirror.Homogenization

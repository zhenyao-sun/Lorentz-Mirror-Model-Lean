import LorentzMirror.Homogenization.RareRoot.SplitReturns

open Filter Set
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {d B b : ℕ}

/-- Single distinguished cut on the original infinite lattice. -/
def plantedSingleCut (root : State d) (e : PhysicalBond d) : Bool :=
  forceRootCut (physicalBond root) (fun _ => false) e

@[simp] theorem plantedSingleCut_eq_true (root : State d) (e : PhysicalBond d) :
    plantedSingleCut root e = true ↔ e = physicalBond root := by
  by_cases he : e = physicalBond root <;> simp [plantedSingleCut,forceRootCut,he]

theorem plantedSingleCut_half (root a : State d) :
    plantedSingleCut root (physicalBond a) = true ↔ a = root ∨ a = reverseState root := by
  rw [plantedSingleCut_eq_true]
  rw [eq_comm]
  exact physicalBond_eq_iff

private theorem eventually_namedTurn {ι : Type*} (F : Filter ι) (ω : Environment d)
    (core : ι → Set (Site d)) (K : Set (Site d))
    (hcore : ∀ x, ∀ᶠ i in F, x ∈ core i ↔ x ∈ K) (a : PhysicalDart d) :
    ∀ᶠ i in F, namedTurn ω (core i) a = namedTurn ω K a := by
  cases a with
  | inl p => filter_upwards [hcore p.1] with i hi; simp [namedTurn,hi]
  | inr t => exact Eventually.of_forall fun _ => rfl

/-- Pointwise coupled cuts and retained membership preserve an arbitrary
known finite named return, including its exact length and terminal name. -/
theorem eventually_namedReturn_of_some {ι : Type*} (F : Filter ι) (ω : Environment d)
    (cut : ι → PhysicalBond d → Bool) (c : PhysicalBond d → Bool)
    (core : ι → Set (Site d)) (K : Set (Site d))
    (hcut : ∀ e, ∀ᶠ i in F, cut i e = c e)
    (hcore : ∀ x, ∀ᶠ i in F, x ∈ core i ↔ x ∈ K)
    (a t : PhysicalDart d) (m : ℕ) (hret : namedReturn ω c K a = some (m,t)) :
    ∀ᶠ i in F, namedReturn ω (cut i) (core i) a = some (m,t) := by
  let step := namedStep ω c K
  let iter (i : ι) := namedStep ω (cut i) (core i)
  have hstep (p : PhysicalDart d) : ∀ᶠ i in F, iter i p = step p := by
    have hcross : ∀ᶠ i in F, namedCross (cut i) p = namedCross c p := by
      cases p with
      | inl q => filter_upwards [hcut (physicalBond q)] with i hi; simp [namedCross,hi]
      | inr q => exact Eventually.of_forall fun _ => rfl
    filter_upwards [hcross,eventually_namedTurn F ω core K hcore (namedCross c p)] with i hc ht
    simpa [iter,step,namedStep,hc] using ht
  have hiter (j : ℕ) : ∀ᶠ i in F, (iter i)^[j] a = step^[j] a := by
    induction j with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ j ih =>
        filter_upwards [ih,hstep (step^[j] a)] with i hi hj
        simpa only [Function.iterate_succ_apply',hi] using hj
  have hturn (j : ℕ) : ∀ᶠ i in F,
      namedTurn ω (core i) ((iter i)^[j] a) = namedTurn ω K (step^[j] a) := by
    filter_upwards [hiter j,eventually_namedTurn F ω core K hcore (step^[j] a)] with i hi hj
    rwa [hi]
  have hex : ∃ j, 0 < j ∧ namedTurn ω K (step^[j] a) = step^[j] a := by
    by_contra hn
    simp [namedReturn,step,hn] at hret
  have hm : Nat.find hex = m ∧ step^[Nat.find hex] a = t := by
    change (if h : ∃ j, 0 < j ∧ namedTurn ω K (step^[j] a) = step^[j] a then
      some (Nat.find h,step^[Nat.find h] a) else none) = some (m,t) at hret
    simpa only [dite_eq_left hex,Option.some.injEq,Prod.mk.injEq] using hret
  have hl := Nat.find_spec hex
  rw [hm.1] at hl
  have hprev (j : ℕ) (hj : 0 < j) (hjm : j < m) :
      namedTurn ω K (step^[j] a) ≠ step^[j] a := fun ht =>
    Nat.find_min hex (hm.1 ▸ hjm) ⟨hj,ht⟩
  have hwindow (j : Fin (m+1)) : ∀ᶠ i in F,
      (iter i)^[j.val] a = step^[j.val] a ∧
      namedTurn ω (core i) ((iter i)^[j.val] a) = namedTurn ω K (step^[j.val] a) :=
    (hiter j).and (hturn j)
  filter_upwards [eventually_all.mpr hwindow] with i hi
  obtain ⟨he,ht⟩ := hi ⟨m,by omega⟩
  have hs : namedTurn ω (core i) ((iter i)^[m] a) = (iter i)^[m] a :=
    ht.trans (hl.2.trans he.symm)
  have hp (j : ℕ) (hj : 0 < j) (hjm : j < m) :
      namedTurn ω (core i) ((iter i)^[j] a) ≠ (iter i)^[j] a := by
    obtain ⟨he',ht'⟩ := hi ⟨j,by omega⟩
    rw [ht',he']
    exact hprev j hj hjm
  exact (namedReturn_eq_of_witness ω (cut i) (core i) a m hl.1 hs hp).trans
    (congrArg (fun z => some (m,z)) (he.trans (hm.1 ▸ hm.2)))

/-- In exhausting boxes the unique planted bond remains cut and any
specified other physical bond eventually has its original uncut status. -/
theorem finiteBoxCut_planted_eventually (root : State d)
    (boxes : ℕ → Finset (Site d)) (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ boxes n) (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (e : PhysicalBond d) :
    ∀ᶠ n in atTop, finiteBoxCut (CutVolume.mk (boxes n) (forceRootCut (physicalBond root) (cuts n))) e =
      plantedSingleCut root e := by
  refine Sym2.inductionOn e ?_
  intro a b
  filter_upwards [hex a,hex b,hcuts (s(a,b))] with n ha hb hc
  have hp : ∀ x ∈ s(a,b), x ∈ boxes n := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
  simp [finiteBoxCut,hp,plantedSingleCut,forceRootCut,hc]

/-- The finite boxes in the original Palm coupling have the exact
single-root named graph on any prescribed finite list of returns. -/
theorem plantedNamedWindow_eventually {I : Type*} [Finite I] [NeZero B]
    (hb : 0 < b) (L M K h : ℝ)
    (mark : Site d → Bool) (ω : Environment d) (digits : Fin d → ℕ → Fin b)
    (root : State d) (hroot : Nonreturning ω root)
    (cuts : ℕ → PhysicalBond d → Bool)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B digits n)
    (hcuts : ∀ e, ∀ᶠ n in atTop, cuts n e = false)
    (a t : I → PhysicalDart d) (m : I → ℕ)
    (hret : ∀ i, namedReturn ω (plantedSingleCut root)
      (zeroCutMarkedGridCore (B := B) L M K h mark ω digits) (a i) = some (m i,t i)) :
    ∀ᶠ n in atTop, ∀ i : I,
      let c := forceRootCut (physicalBond root) (cuts n)
      let V := CutVolume.mk (digitRootBox B digits n) c
      let C := finiteMarkedGridCore (B := B) L M K h mark ω digits c n
      namedReturn ω (finiteBoxCut V) (C : Set (Site d)) (a i) = some (m i,t i) := by
  apply eventually_all.mpr
  intro i
  exact eventually_namedReturn_of_some atTop ω _ _ _ _
    (finiteBoxCut_planted_eventually root (digitRootBox B digits) cuts hex hcuts)
    (finiteMarkedGridCore_forceEscapingRoot_eventually hb L M K h mark ω digits root hroot cuts hex hcuts)
    (a i) (t i) (m i) (hret i)

end LorentzMirror.Homogenization

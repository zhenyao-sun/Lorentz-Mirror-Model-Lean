module

public import Lorentz.RetentionSignLaws

@[expose] public section

namespace Lorentz.Geometry

open Function Filter

namespace PastRetention

variable {ω : Config} {e : Dart}

/-- The outward orientation used to leave the midpoint. -/
def outward (P : PastRetention ω e) (n : ℕ) : Dart := (orbit ω e (P.time n)).reverse

theorem outward_zero (P : PastRetention ω e) : P.outward 0 = e.reverse := by
  simp [outward, P.zero, orbit]

theorem outward_joined (P : PastRetention ω e) (j : ℕ) :
    (P.outward j).head = (P.outward (j+1)).tail := by
  change (orbit ω e (P.time j)).reverse.head = (orbit ω e (P.time (j+1))).head
  rw [Dart.head_reverse, P.joined]

theorem outward_no_backtrack (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (j : ℕ) :
    (P.outward (j+1)).direction ≠ (P.outward j).direction.opposite := by
  intro h
  have he : P.outward (j+1) = (P.outward j).reverse :=
    Dart.ext (P.outward_joined j).symm h
  have h' := congrArg Dart.bond he
  simp only [outward, Dart.bond_reverse] at h'
  exact (P.decreasing j).ne (hb h')

def keptBonds (P : PastRetention ω e) : Set (Finset Dart) :=
  {b | ∃ k, (orbit ω e (P.time k)).bond = b}

def fullHalfBonds (ω : Config) (e : Dart) : Set (Finset Dart) :=
  {b | ∃ i : ℤ, i ≤ 0 ∧ (orbit ω e i).bond = b}

theorem keptBonds_subset (P : PastRetention ω e) :
    P.keptBonds ⊆ fullHalfBonds ω e := by
  rintro b ⟨j,rfl⟩
  exact ⟨P.time j, (P.time_le j).trans (by omega), rfl⟩

theorem gap_bonds_subset (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (j : ℕ) {d : Dart}
    (hd : d.bond ∈ (P.gapTrail hb j).bonds) : d.bond ∈ fullHalfBonds ω e := by
  obtain ⟨i,hi,hd⟩ := P.mem_gapTrail_bonds.mp hd
  exact ⟨i, hi.2.le.trans ((P.time_le j).trans (by omega)), hd⟩

theorem opposite_outward_disjoint (P : PastRetention ω e)
    (Q : PastRetention ω e.reverse)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (k j : ℕ) :
    (P.outward k).bond ∉ (Q.gapTrail (CutRetentions.reverse_orbit_bond_injective hb) j).bonds := by
  intro h
  obtain ⟨i,hi,he⟩ := Q.mem_gapTrail_bonds.mp h
  have hh := orbit_reverse_geometry ω e (-i)
  simp only [neg_neg] at hh
  rw [← hh, outward, Dart.bond_reverse, Dart.bond_reverse] at he
  have hEq := hb he
  have ha := P.time_le k
  have hq := Q.time_le j
  unfold inGap at hi
  omega

end PastRetention

/-- The local transverse probe reads a straight passage and one
specified bond set. For a single closed contour this is exactly 04d's
alternating-port crossing bit. -/
noncomputable def crossingProbe (p : ℕ → Dart) (B : Set (Finset Dart)) (n : ℕ) : ZMod 2 := by
  classical
  exact if (p (n+1)).direction = (p n).direction ∧
    (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∈ B then 1 else 0

theorem crossingProbe_contour (p : ℕ → Dart) (C : ClosedBondTrail) (n : ℕ) :
    crossingProbe p (↑C.bonds) n = C.passageCross (p n) (p (n+1)) := by
  classical
  unfold crossingProbe ClosedBondTrail.passageCross ClosedBondTrail.portBit
  by_cases h : (p (n+1)).direction = (p n).direction <;> simp [h]

/-- Row-wise additivity before summing over the retained opposite
half. The contour term is the unique owner of the probed bond,
with zero contribution from all omitted trails when it is kept. -/
theorem PastRetention.probe_partition {ω : Config} {e : Dart} (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (p : ℕ → Dart) (n : ℕ) :
    crossingProbe p (fullHalfBonds ω e) n = crossingProbe p P.keptBonds n +
      ∑ᶠ j, (P.gapTrail hb j).passageCross (p n) (p (n+1)) := by
  classical
  let d : Dart := ⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩
  have hd : ∀ j, d.bond ∈ (P.gapTrail hb j).bonds → d.bond ∈ fullHalfBonds ω e :=
    fun j => P.gap_bonds_subset hb j
  by_cases hs : (p (n+1)).direction = (p n).direction
  · change (if _ ∧ d.bond ∈ _ then 1 else 0) = _
    by_cases hfull : d.bond ∈ fullHalfBonds ω e
    · have hfull' := hfull
      obtain ⟨i,hi,he⟩ := hfull'
      rcases P.bond_partition hb hi with ⟨k,hk⟩ | ⟨k,hgap,huniq⟩
      · have hkeep : d.bond ∈ P.keptBonds := ⟨k, (congrArg (fun i => (orbit ω e i).bond) hk).trans he⟩
        dsimp [d] at hkeep
        have hnone (j : ℕ) : d.bond ∉ (P.gapTrail hb j).bonds := by
          rw [← he, ← hk]
          exact P.kept_bond_not_in_gap hb k j
        simp [crossingProbe, hs, hfull, hkeep, ClosedBondTrail.passageCross, ClosedBondTrail.portBit,
          show ∀ j, (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉
            (P.gapTrail hb j).bonds from hnone]
      · have hkeep : d.bond ∉ P.keptBonds := by
          rintro ⟨j,hj⟩
          have hh := hb (hj.trans he.symm)
          rw [← hh] at hgap
          exact P.kept_bond_not_in_gap hb j k hgap
        dsimp [d] at hkeep
        have hnone (j : ℕ) (hj : j ≠ k) :
            (P.gapTrail hb j).passageCross (p n) (p (n+1)) = 0 := by
          have h : d.bond ∉ (P.gapTrail hb j).bonds := by
            rw [← he]
            exact fun hm => hj (huniq j hm)
          simp [ClosedBondTrail.passageCross, ClosedBondTrail.portBit, hs, show
            (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉
              (P.gapTrail hb j).bonds from h]
        rw [finsum_eq_single _ k hnone]
        have hk : d.bond ∈ (P.gapTrail hb k).bonds := he ▸ hgap
        simp [crossingProbe, ClosedBondTrail.passageCross, ClosedBondTrail.portBit, hs, hfull,
          hkeep, show (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∈
            (P.gapTrail hb k).bonds from hk]
    · have hkeep : d.bond ∉ P.keptBonds := fun h => hfull (P.keptBonds_subset h)
      dsimp [d] at hkeep
      have hnone (j : ℕ) : d.bond ∉ (P.gapTrail hb j).bonds := fun h => hfull (hd j h)
      simp [crossingProbe, ClosedBondTrail.passageCross, ClosedBondTrail.portBit, hs, hfull,
        hkeep, show ∀ j, (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉
          (P.gapTrail hb j).bonds from hnone]
  · simp [crossingProbe, ClosedBondTrail.passageCross, hs]

private theorem finsum_prefix_comm (A : ℕ → ℕ → ZMod 2) (N : ℕ)
    (hA : ∀ n, (support (A n)).Finite) :
    (∑ᶠ j, ∑ n ∈ Finset.range N, A n j) = ∑ n ∈ Finset.range N, ∑ᶠ j, A n j := by
  classical
  let I := (Finset.range N).biUnion fun n => (hA n).toFinset
  have hsub (n : ℕ) (hn : n ∈ Finset.range N) : support (A n) ⊆ (↑I : Set ℕ) := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨n,hn,(hA n).mem_toFinset.mpr hj⟩
  have hbig : support (fun j => ∑ n ∈ Finset.range N, A n j) ⊆ (↑I : Set ℕ) := by
    intro j hj
    by_contra h
    exact hj (Finset.sum_eq_zero fun n hn => by
      by_contra ha
      exact h (hsub n hn ha))
  rw [finsum_eq_finsetSum_of_support_subset _ hbig, Finset.sum_comm]
  exact Finset.sum_congr rfl fun n hn =>
    (finsum_eq_finsetSum_of_support_subset _ (hsub n hn)).symm

/-- Replacing the other physical half-ray by a retention subtracts
exactly the sum of the indices of its actual omitted intervals. Only
a uniform finite bound on probes meeting the full half is needed.
In the unique-ray application this comes from the finite-contact
property of the fixed opposite retention. -/
theorem PastRetention.crossing_sum_add_omissions {ω : Config} {cut : Dart}
    (P : PastRetention ω cut.reverse)
    (hb : Injective fun i : ℤ => (orbit ω cut.reverse i).bond)
    (p : ℕ → Dart) (hstart : p 0 = cut.reverse) (hproper : EscapingDartWalk p)
    (hjoin : ∀ n, (p n).head = (p (n+1)).tail)
    (hne : ∀ n, (p (n+1)).direction ≠ (p n).direction.opposite)
    (hdis : ∀ j n, (p n).bond ∉ (P.gapTrail hb j).bonds)
    (N : ℕ) (hN : ∀ n ≥ N, crossingProbe p (fullHalfBonds ω cut.reverse) n = 0) :
    (∑ᶠ n, crossingProbe p P.keptBonds n) +
      (∑ᶠ j, (P.gapTrail hb j).index (leftDualFace cut)) =
      ∑ᶠ n, crossingProbe p (fullHalfBonds ω cut.reverse) n := by
  classical
  let A := fun n j => (P.gapTrail hb j).passageCross (p n) (p (n+1))
  have hAzero (n : ℕ) (hn : N ≤ n) (j : ℕ) : A n j = 0 := by
    unfold A
    rw [← crossingProbe_contour]
    unfold crossingProbe at *
    by_cases hs : (p (n+1)).direction = (p n).direction
    · have hnoth : (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉
          fullHalfBonds ω cut.reverse := by simpa [hs] using hN n hn
      simp [hs, show ¬ _ from fun h => hnoth (P.gap_bonds_subset hb j h)]
    · simp [hs]
  have hrow (n : ℕ) : (support (A n)).Finite := by
    let d : Dart := ⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩
    by_cases hm : ∃ j, A n j ≠ 0
    · obtain ⟨k,hk⟩ := hm
      have hmem (j : ℕ) (hj : A n j ≠ 0) : d.bond ∈ (P.gapTrail hb j).bonds := by
        by_contra hn
        apply hj
        simp [A, ClosedBondTrail.passageCross, ClosedBondTrail.portBit, show
          (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉
            (P.gapTrail hb j).bonds from hn]
      obtain ⟨i,hi,he⟩ := P.mem_gapTrail_bonds.mp (hmem k hk)
      apply (Set.finite_singleton k).subset
      intro j hj
      obtain ⟨l,hl,he'⟩ := P.mem_gapTrail_bonds.mp (hmem j hj)
      have hl' : P.inGap j i := (hb (he'.trans he.symm)) ▸ hl
      exact P.inGap_unique hl' hi
    · apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
      intro j hj
      exact False.elim (hm ⟨j,hj⟩)
  have hcol (j : ℕ) : ∑ n ∈ Finset.range N, A n j = (P.gapTrail hb j).index (leftDualFace cut) := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      ((P.gapTrail hb j).cut_index_eventually_eq_intersections cut p hstart hproper hjoin hne (hdis j))
    have heq := hk (max k N) (le_max_left _ _)
    change (∑ n ∈ Finset.range (max k N), A n j) = _ at heq
    rw [← heq]
    exact Finset.sum_subset (Finset.range_mono (le_max_right _ _)) (fun n _ hn =>
      hAzero n (by simpa using hn) j)
  have hsubFull : support (crossingProbe p (fullHalfBonds ω cut.reverse)) ⊆
      (↑(Finset.range N) : Set ℕ) := by
    intro n hn
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hn (hN n h)))
  have hsubKept : support (crossingProbe p P.keptBonds) ⊆ (↑(Finset.range N) : Set ℕ) := by
    intro n hn
    apply Finset.mem_range.mpr
    by_contra! h
    by_cases hs : (p (n+1)).direction = (p n).direction
    · have hf : (⟨(p (n+1)).tail, (p n).direction.quarterTurn⟩ : Dart).bond ∉
          fullHalfBonds ω cut.reverse := by
        simpa [crossingProbe, hs] using hN n h
      exact hn (by simp [crossingProbe, hs, show ¬ _ from fun hh => hf (P.keptBonds_subset hh)])
    · exact hn (by simp [crossingProbe, hs])
  rw [finsum_eq_finsetSum_of_support_subset _ hsubFull,
    finsum_eq_finsetSum_of_support_subset _ hsubKept]
  have heq : (fun j => (P.gapTrail hb j).index (leftDualFace cut)) =
      fun j => ∑ n ∈ Finset.range N, A n j := funext fun j => (hcol j).symm
  rw [heq, finsum_prefix_comm A N hrow, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => (P.probe_partition hb p n).symm

/-- Both endpoints of every bond on the original physical half. The
endpoint of the cut is included, even if the half has no later visit
to that site. -/
def fullHalfVertices (ω : Config) (e : Dart) : Set Vertex :=
  {x | ∃ i : ℤ, i ≤ 0 ∧
    (x = (orbit ω e i).tail ∨ x = (orbit ω e i).head)}

theorem PastRetention.probe_support_bounded {ω : Config} {cut : Dart}
    (P : PastRetention ω cut) (contacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω cut j).tail ∈ sites}.Finite)
    (hcontacts : ∀ j, (P.outward j).tail ∈ fullHalfVertices ω cut.reverse →
      (P.outward j).tail ∈ contacts) :
    ∃ N : ℕ, ∀ n ≥ N, crossingProbe P.outward (fullHalfBonds ω cut.reverse) n = 0 := by
  have hp : EscapingDartWalk P.outward :=
    escaping_reverse_subsequence hvisits (orbit_head_geometry ω cut) P.decreasing
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp contacts)
  refine ⟨N,?_⟩
  intro n hn
  classical
  unfold crossingProbe
  apply ite_eq_right
  rintro ⟨_,i,hi,hbond⟩
  have he := (Dart.bond_eq_iff _ _).mp hbond
  have hmem : (P.outward (n+1)).tail ∈ fullHalfVertices ω cut.reverse := by
    rcases he with he | he
    · exact ⟨i,hi,Or.inl (congrArg Dart.tail he).symm⟩
    · exact ⟨i,hi,Or.inr (by rw [he, Dart.head_reverse])⟩
  exact hN (n+1) (Nat.le_succ_of_le hn) (hcontacts (n+1) hmem)

noncomputable def PastRetention.omittedIndex {ω : Config} {e : Dart} (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (f : Vertex) : ZMod 2 :=
  ∑ᶠ j, (P.gapTrail hb j).index f

/-- For fixed actual retained past, replacing the retained future by
another retention preserves its crossing parity plus the indices of
the future omissions. Each sum is evaluated at the original left
face of the marked cut. -/
theorem PastRetention.future_replacement {ω : Config} {cut : Dart}
    (P : PastRetention ω cut) (Q Q' : PastRetention ω cut.reverse)
    (hb : Injective fun i : ℤ => (orbit ω cut i).bond) (contacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω cut j).tail ∈ sites}.Finite)
    (hcontacts : ∀ j, (P.outward j).tail ∈ fullHalfVertices ω cut.reverse →
      (P.outward j).tail ∈ contacts) :
    (∑ᶠ n, crossingProbe P.outward Q.keptBonds n) +
      Q.omittedIndex (CutRetentions.reverse_orbit_bond_injective hb) (leftDualFace cut) =
    (∑ᶠ n, crossingProbe P.outward Q'.keptBonds n) +
      Q'.omittedIndex (CutRetentions.reverse_orbit_bond_injective hb) (leftDualFace cut) := by
  obtain ⟨N,hN⟩ := P.probe_support_bounded contacts hvisits hcontacts
  have hp : EscapingDartWalk P.outward :=
    escaping_reverse_subsequence hvisits (orbit_head_geometry ω cut) P.decreasing
  exact (Q.crossing_sum_add_omissions _ _ P.outward_zero hp P.outward_joined
    (P.outward_no_backtrack hb) (fun j n => P.opposite_outward_disjoint Q hb n j) N hN).trans
    (Q'.crossing_sum_add_omissions _ _ P.outward_zero hp P.outward_joined
      (P.outward_no_backtrack hb) (fun j n => P.opposite_outward_disjoint Q' hb n j) N hN).symm

end Lorentz.Geometry

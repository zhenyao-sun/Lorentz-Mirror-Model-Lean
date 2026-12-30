module

public import Lorentz.RetentionSharedPassage

@[expose] public section

namespace Lorentz.Geometry

open Function

def PastRetention.rebase {ω : Config} {e f : Dart}
    (h : e = f) (P : PastRetention ω e) : PastRetention ω f := h ▸ P

private theorem PastRetention.rebase_kept {ω : Config} {e f : Dart}
    (h : e = f) (P : PastRetention ω e) (i : ℤ) :
    (P.rebase h).kept i ↔ P.kept i := by
  cases h
  rfl

private theorem PastRetention.rebase_omittedIndex {ω : Config} {e f : Dart}
    (h : e = f) (P : PastRetention ω e)
    (hb : Injective fun i : ℤ => (orbit ω f i).bond) (x : Vertex) :
    (P.rebase h).omittedIndex hb x = P.omittedIndex (h.symm ▸ hb) x := by
  cases h
  rfl

private theorem PastRetention.omittedIndex_cut_reverse {ω : Config} {e : Dart}
    (P : PastRetention ω e) (hb : Injective fun i : ℤ => (orbit ω e i).bond) :
    P.omittedIndex hb (leftDualFace e.reverse) = P.omittedIndex hb (leftDualFace e) := by
  unfold PastRetention.omittedIndex
  apply congrArg finsum
  funext j
  have hcut : e.bond ∉ (P.gapTrail hb j).bonds := by
    simpa [P.zero,orbit] using P.kept_bond_not_in_gap hb 0 j
  have h := (P.gapTrail hb j).index_left_reverse e
  rw [ite_eq_right hcut] at h
  rw [← add_zero ((P.gapTrail hb j).index (leftDualFace e.reverse)), ← h,
    add_left_comm,zmodTwo_add_self,add_zero]

namespace CutRetentions

variable {ω : Config} {e : Dart}

/-- Reversal exchanges the two geometric half-retentions. -/
def swap (R : CutRetentions ω e) : CutRetentions ω e.reverse :=
  ⟨R.future, R.past.rebase (Dart.reverse_reverse e).symm⟩

theorem swap_retainedTime (R : CutRetentions ω e) (i : ℤ) :
    R.swap.retainedTime i ↔ R.retainedTime (-i) := by
  unfold retainedTime swap
  rw [PastRetention.rebase_kept, neg_neg, or_comm]

/-- The part of the sign exponent that uses the chosen retentions.
The checkerboard and the permanent physical contour term depend on
the cut and the configuration alone. -/
noncomputable def pairCorrection (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) : ZMod 2 :=
  (∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 0 z) +
    R.future.omittedIndex (reverse_orbit_bond_injective hb) (leftDualFace e) +
    R.past.omittedIndex hb (leftDualFace e)

theorem pairCorrection_swap (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) :
    R.swap.pairCorrection (reverse_orbit_bond_injective hb) = R.pairCorrection hb := by
  unfold pairCorrection
  have hset : {i | R.swap.retainedTime i} = {i | R.retainedTime (-i)} :=
    Set.ext fun i => R.swap_retainedTime i
  have hc :
      (∑ᶠ z, cutCrossingBit (RetainedCrossing ω e.reverse {i | R.retainedTime (-i)}) 0 z) =
      ∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 0 z := by
    simpa only [Set.mem_ofPred_eq] using retainedCrossing_finsum_reverse ω e {i | R.retainedTime i}
  rw [hset, hc]
  rw [show R.swap.future = R.past.rebase (Dart.reverse_reverse e).symm from rfl,
    PastRetention.rebase_omittedIndex, PastRetention.omittedIndex_cut_reverse]
  have h := R.future.omittedIndex_cut_reverse (reverse_orbit_bond_injective hb)
  rw [Dart.reverse_reverse] at h
  rw [show R.swap.past.omittedIndex (reverse_orbit_bond_injective hb) (leftDualFace e.reverse) =
    R.future.omittedIndex (reverse_orbit_bond_injective hb) (leftDualFace e) from h.symm]
  abel

private theorem reverse_visit_cap (ω : Config) (e : Dart)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω e a).tail = (orbit ω e c).tail →
      (orbit ω e b).tail = (orbit ω e c).tail → a = b) :
    ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω e.reverse a).tail = (orbit ω e.reverse c).tail →
      (orbit ω e.reverse b).tail = (orbit ω e.reverse c).tail → a = b := by
  have hh (i : ℤ) : (orbit ω e.reverse i).tail = (orbit ω e (1-i)).tail := by
    simpa only [show ∀ i : ℤ, 1-(1-i) = i from fun i => by omega] using
      reverse_visit_vertex ω e (1-i)
  intro a b c ha hb hac hbc
  rw [hh,hh] at hac hbc
  have h := hcap (1-a) (1-b) (1-c) (by omega) (by omega) hac hbc
  omega

/-- Keeping the actual past fixed makes the corrected exponent
independent of the chosen future retention. -/
theorem pairCorrection_replace_future (P : PastRetention ω e)
    (Q Q' : PastRetention ω e.reverse)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω e a).tail = (orbit ω e c).tail →
      (orbit ω e b).tail = (orbit ω e c).tail → a = b)
    (contacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω e j).tail ∈ sites}.Finite)
    (hcontacts : ∀ j, (P.outward j).tail ∈ fullHalfVertices ω e.reverse →
      (P.outward j).tail ∈ contacts) :
    (⟨P,Q⟩ : CutRetentions ω e).pairCorrection hb =
      (⟨P,Q'⟩ : CutRetentions ω e).pairCorrection hb := by
  have h := P.future_replacement_midpoint Q Q' hb contacts hvisits hcontacts
  change (∑ᶠ n, midpointCrossingProbe e (⟨P,Q⟩ : CutRetentions ω e).past.outward
    (⟨P,Q⟩ : CutRetentions ω e).future.keptBonds n) + _ =
    (∑ᶠ n, midpointCrossingProbe e (⟨P,Q'⟩ : CutRetentions ω e).past.outward
      (⟨P,Q'⟩ : CutRetentions ω e).future.keptBonds n) + _ at h
  rw [(⟨P,Q⟩ : CutRetentions ω e).midpoint_probe_eq_crossing_count hb hcap,
    (⟨P,Q'⟩ : CutRetentions ω e).midpoint_probe_eq_crossing_count hb hcap] at h
  exact congrArg (fun z => z + P.omittedIndex hb (leftDualFace e)) h

/-- Two arbitrary admissible choices of the retentions give the
same corrected exponent. The finite-contact inputs are needed only
for the fixed past of the first pair and the fixed future of the
second pair in the two replacement steps. -/
theorem pairCorrection_independent (R S : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω e a).tail = (orbit ω e c).tail →
      (orbit ω e b).tail = (orbit ω e c).tail → a = b)
    (pastContacts futureContacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω e j).tail ∈ sites}.Finite)
    (hvisitsRev : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω e.reverse j).tail ∈ sites}.Finite)
    (hpast : ∀ j, (R.past.outward j).tail ∈ fullHalfVertices ω e.reverse →
      (R.past.outward j).tail ∈ pastContacts)
    (hfuture : ∀ j, (S.future.outward j).tail ∈ fullHalfVertices ω e →
      (S.future.outward j).tail ∈ futureContacts) :
    R.pairCorrection hb = S.pairCorrection hb := by
  let T : CutRetentions ω e := ⟨R.past,S.future⟩
  have hRT : R.pairCorrection hb = T.pairCorrection hb :=
    pairCorrection_replace_future R.past R.future S.future hb hcap pastContacts hvisits hpast
  have hTS : T.swap.pairCorrection (reverse_orbit_bond_injective hb) =
      S.swap.pairCorrection (reverse_orbit_bond_injective hb) :=
    pairCorrection_replace_future S.future T.swap.future S.swap.future
      (reverse_orbit_bond_injective hb) (reverse_visit_cap ω e hcap) futureContacts hvisitsRev
      (by simpa only [Dart.reverse_reverse] using hfuture)
  exact hRT.trans ((T.pairCorrection_swap hb).symm.trans (hTS.trans (S.pairCorrection_swap hb)))

private theorem finsum_two_ranges {α β γ : Type*} (F : α → ZMod 2)
    (l : β → α) (r : γ → α) (hl : Injective l) (hr : Injective r)
    (hdis : Disjoint (Set.range l) (Set.range r))
    (hcover : Set.range l ∪ Set.range r = Set.univ) (hF : (support F).Finite) :
    (∑ᶠ i, F i) = (∑ᶠ i, F (l i)) + ∑ᶠ i, F (r i) := by
  rw [← finsum_mem_range hl, ← finsum_mem_range hr,
    ← finsum_mem_union' hdis (hF.inter_of_right _) (hF.inter_of_right _),
    hcover, finsum_mem_univ]

/-- The contour sum is the permanent physical circuit contribution
plus the two genuine omitted-interval contributions. The support
condition here applies only to this one face. -/
theorem contour_sum_decompose (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (x : Vertex)
    (hfinite : (support fun c => (R.contours hb c).index x).Finite) :
    (∑ᶠ c, (R.contours hb c).index x) =
      (∑ᶠ c : PhysicalContour ω, c.trail.index x) +
        (R.future.omittedIndex (reverse_orbit_bond_injective hb) x + R.past.omittedIndex hb x) := by
  classical
  let F := fun c => (R.contours hb c).index x
  have hd : Disjoint (Set.range (Sum.inl : PhysicalContour ω → PhysicalContour ω ⊕ Bool × ℕ))
      (Set.range (Sum.inr : Bool × ℕ → PhysicalContour ω ⊕ Bool × ℕ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    cases hb
  have hc : Set.range (Sum.inl : PhysicalContour ω → PhysicalContour ω ⊕ Bool × ℕ) ∪
      Set.range (Sum.inr : Bool × ℕ → PhysicalContour ω ⊕ Bool × ℕ) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (a | b)
    · exact Or.inl ⟨a,rfl⟩
    · exact Or.inr ⟨b,rfl⟩
  change (∑ᶠ c, F c) = _
  rw [finsum_two_ranges F Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective hd hc hfinite]
  let l : ℕ → Bool × ℕ := fun n => (true,n)
  let r : ℕ → Bool × ℕ := fun n => (false,n)
  have hl : Injective l := fun _ _ h => congrArg Prod.snd h
  have hr : Injective r := fun _ _ h => congrArg Prod.snd h
  have hd' : Disjoint (Set.range l) (Set.range r) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases h
  have hc' : Set.range l ∪ Set.range r = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨b,n⟩
    cases b
    · exact Or.inr ⟨n,rfl⟩
    · exact Or.inl ⟨n,rfl⟩
  have hf : (support (F ∘ (Sum.inr : Bool × ℕ → _))).Finite :=
    hfinite.preimage Sum.inr_injective.injOn
  exact congrArg (fun v : ZMod 2 => (∑ᶠ c : PhysicalContour ω, c.trail.index x) + v)
    (finsum_two_ranges _ _ _ hl hr hd' hc' hf)

noncomputable def physicalRetentionSignBit (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) : ZMod 2 :=
  retentionSignBit (R.contours hb) e
    (∑ᶠ z, cutCrossingBit (RetainedCrossing ω e {i | R.retainedTime i}) 0 z)

theorem physicalRetentionSignBit_eq (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hF : (support fun c => (R.contours hb c).index (leftDualFace e)).Finite) :
    R.physicalRetentionSignBit hb = faceCheckerBit (leftDualFace e) + R.pairCorrection hb +
      ∑ᶠ c : PhysicalContour ω, c.trail.index (leftDualFace e) := by
  unfold physicalRetentionSignBit retentionSignBit pairCorrection
  rw [R.contour_sum_decompose hb _ hF]
  abel

/-- The actual sign bit is independent of both admissible retained
halves on configurations with the stated finite-contact and
finite contour support inputs. -/
theorem physicalRetentionSignBit_independent (R S : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond)
    (hcap : ∀ a b c : ℤ, a ≠ c → b ≠ c →
      (orbit ω e a).tail = (orbit ω e c).tail →
      (orbit ω e b).tail = (orbit ω e c).tail → a = b)
    (pastContacts futureContacts : Finset Vertex)
    (hvisits : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω e j).tail ∈ sites}.Finite)
    (hvisitsRev : ∀ sites : Finset Vertex, {j : ℤ | (orbit ω e.reverse j).tail ∈ sites}.Finite)
    (hpast : ∀ j, (R.past.outward j).tail ∈ fullHalfVertices ω e.reverse →
      (R.past.outward j).tail ∈ pastContacts)
    (hfuture : ∀ j, (S.future.outward j).tail ∈ fullHalfVertices ω e →
      (S.future.outward j).tail ∈ futureContacts)
    (hR : (support fun c => (R.contours hb c).index (leftDualFace e)).Finite)
    (hS : (support fun c => (S.contours hb c).index (leftDualFace e)).Finite) :
    R.physicalRetentionSignBit hb = S.physicalRetentionSignBit hb := by
  rw [R.physicalRetentionSignBit_eq hb hR, S.physicalRetentionSignBit_eq hb hS,
    R.pairCorrection_independent S hb hcap pastContacts futureContacts hvisits hvisitsRev hpast hfuture]

/-- Reversal swaps the concrete retained halves, preserves the
physical contour contribution, and negates the resulting sign. -/
theorem physicalRetentionSignBit_swap (R : CutRetentions ω e)
    (hb : Injective fun i : ℤ => (orbit ω e i).bond) (he : ¬ Periodic ω e)
    (hR : (support fun c => (R.contours hb c).index (leftDualFace e)).Finite)
    (hSwap : (support fun c => (R.swap.contours (reverse_orbit_bond_injective hb) c).index
      (leftDualFace e.reverse)).Finite) :
    R.swap.physicalRetentionSignBit (reverse_orbit_bond_injective hb) =
      R.physicalRetentionSignBit hb + 1 := by
  have hsame (c : PhysicalContour ω) :
      c.trail.index (leftDualFace e.reverse) = c.trail.index (leftDualFace e) := by
    have hh := c.trail.index_left_reverse e
    rw [ite_eq_right (no_physicalContour_owner he c)] at hh
    rw [← add_zero (c.trail.index (leftDualFace e.reverse)), ← hh, add_left_comm,
      zmodTwo_add_self, add_zero]
  rw [R.swap.physicalRetentionSignBit_eq _ hSwap, R.physicalRetentionSignBit_eq hb hR,
    R.pairCorrection_swap hb, faceCheckerBit_reverse]
  simp only [hsame]
  abel

end CutRetentions
end Lorentz.Geometry

import LorentzMirror.Escape.RootLate.FlightNeighborRows

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ} {region : Finset (Site d)}

noncomputable def blockedTimes (L : ExteriorLinks ↥region d)
    (a : GridState region) (listed : Finset (ProbeLine d)) (times : Finset ℕ) : Finset ℕ :=
  times.filter fun t => ∃ q, straightArrival L a t = some q ∧
    ∃ out : Port d, out.1 ≠ q.2.1 ∧ incidenceLine (q.1,out) ∈ listed

private theorem fragment_blockedTimes_card (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ region, x ∈ keep) (listed : Finset (ProbeLine d))
    {a c b : GridState region} (offset k : ℕ)
    (hc : straightArrival (physicalExteriorLinksWithin region ω keep) a offset = some c)
    (hfrag : straightFragment c k b) :
    let L := physicalExteriorLinksWithin region ω keep
    (blockedTimes L a listed (Finset.Icc offset (offset+k))).card ≤ listed.card := by
  intro L
  let I := Fin (k+1)
  let f : I ↪ Site d := (Fin.valEmbedding).trans (flightPosition c)
  let S := Finset.univ.filter fun i : I => ∃ v ∈ listed, (incidenceLine c).axis ≠ v.axis ∧ v.Contains (f i)
  have hon (i : I) : (incidenceLine c).Contains (f i) := by
    intro j hj
    change j ≠ c.2.1 at hj
    change (c.1.val + i.val • c.2.opposite.displacement) j =
      Function.update c.1.val c.2.1 0 j
    simp [Port.displacement,Function.update_of_ne hj,hj]
  have hS : S.card ≤ listed.card := probeFragment_forbidden_count (incidenceLine c) f hon listed
  refine (Finset.card_le_card (t := S.image (fun i => offset+i.val)) ?_).trans
    (Finset.card_image_le.trans hS)
  intro t ht
  obtain ⟨htRange,q,hq,out,haxis,hout⟩ := Finset.mem_filter.mp ht
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp htRange
  let j : I := ⟨t-offset,by omega⟩
  have hj : offset+j.val = t := by dsimp [j]; omega
  obtain ⟨r,hr⟩ := straightFragment_prefix hfrag (show j.val ≤ k by dsimp [j]; omega)
  have hlink := liveStraightArrival_of_fragment ω keep hkeep hr
  have hq' : straightArrival L c j.val = some q := by
    rw [← hj,straightArrival_add,hc] at hq
    exact hq
  have hrq : r = q := Option.some.inj (hlink.symm.trans hq')
  subst r
  apply Finset.mem_image.mpr
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,incidenceLine (q.1,out),hout,?_,?_⟩,hj⟩
  · exact ((congrArg Prod.fst (straightFragment_geometry hr).1).symm ▸ haxis).symm
  · change (incidenceLine (q.1,out)).Contains (c.1.val + j.val • c.2.opposite.displacement)
    rw [← (straightFragment_geometry hr).2]
    exact incidenceLine_contains _

/-- A physical short flight has at most two candidate transverse
turns for each listed row. -/
theorem actualShortFlight_blockedTimes_card (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (a : GridState (gridRegion low forward B)) (listed : Finset (ProbeLine d))
    (cutoff : ℕ) (hc : cutoff < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (blockedTimes L a listed (Finset.range (cutoff+1))).card ≤ 2*listed.card := by
  intro L
  let live := fun t : ℕ => (straightArrival L a t).isSome = true
  let alive := (Finset.range (cutoff+1)).filter live
  have h0 : 0 ∈ alive := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩
  let n := alive.max' ⟨0,h0⟩
  have hn := Finset.max'_mem alive ⟨0,h0⟩
  have hn' : n ≤ cutoff := by
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    omega
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hn).2
  let S := blockedTimes L a listed (Finset.range (cutoff+1))
  have hS : S ⊆ blockedTimes L a listed (Finset.Icc 0 n) := by
    intro t ht
    obtain ⟨hr,q,hq,hh⟩ := Finset.mem_filter.mp ht
    have ht' : t ∈ alive := Finset.mem_filter.mpr ⟨hr,by simp [live,hq]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,Finset.le_max' _ _ ht'⟩,q,hq,hh⟩
  have hcard : S.card ≤ 2*listed.card := by
    rcases shortPhysicalFlight_fragments low forward ω keep hkeep a b n (by omega) hb with h |
      ⟨k,j,before,after,hkj,hbefore,hout,hlink,hin,hafter⟩
    · have hh := fragment_blockedTimes_card ω keep hkeep listed 0 n
        (show straightArrival L a 0 = some a from rfl) h
      simp only [Nat.zero_add] at hh
      exact (Finset.card_le_card hS).trans (hh.trans (by omega))
    · have hfr := fragment_blockedTimes_card ω keep hkeep listed 0 k
        (show straightArrival L a 0 = some a from rfl) hbefore
      have hbefore' := liveStraightArrival_of_fragment ω keep hkeep hbefore
      have ha : straightArrival L a (k+1) = some after := by
        rw [straightArrival,hbefore']
        exact hlink
      have hs := fragment_blockedTimes_card ω keep hkeep listed (k+1) j ha hafter
      have hsplit : blockedTimes L a listed (Finset.Icc 0 n) ⊆
          blockedTimes L a listed (Finset.Icc 0 k) ∪ blockedTimes L a listed (Finset.Icc (k+1) (k+1+j)) := by
        intro t ht
        obtain ⟨htR,htP⟩ := Finset.mem_filter.mp ht
        obtain ⟨_,htN⟩ := Finset.mem_Icc.mp htR
        by_cases h : t ≤ k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,h⟩,htP⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,htP⟩)
      simp only [Nat.zero_add] at hfr
      change (blockedTimes L a listed (Finset.Icc 0 k)).card ≤ listed.card at hfr
      change (blockedTimes L a listed (Finset.Icc (k+1) (k+1+j))).card ≤ listed.card at hs
      exact ((Finset.card_le_card (hS.trans hsplit)).trans (Finset.card_union_le _ _)).trans (by omega)
  exact hcard

/-- For a real short flight, all potentially forbidden transverse
turns have total fresh mass at most twice the number of listed rows
times the one-step turn rate upper bound. -/
theorem actualShortFlight_blockedTurn_charge (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ x ∈ gridRegion low forward B, x ∈ keep)
    (a : GridState (gridRegion low forward B)) (listed : Finset (ProbeLine d))
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (cutoff : ℕ) (hc : cutoff < B) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (∑ t ∈ blockedTimes L a listed (Finset.range (cutoff+1)), firstTurnMass L a p t) ≤
      2*listed.card*p := by
  intro L
  let S := blockedTimes L a listed (Finset.range (cutoff+1))
  have hcard : S.card ≤ 2*listed.card :=
    actualShortFlight_blockedTimes_card low forward ω keep hkeep a listed cutoff hc
  calc
    _ ≤ ∑ _ ∈ S, p := Finset.sum_le_sum fun t _ => firstTurnMass_le L a hp t
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hp.1

end LorentzMirror.Escape.RootLate

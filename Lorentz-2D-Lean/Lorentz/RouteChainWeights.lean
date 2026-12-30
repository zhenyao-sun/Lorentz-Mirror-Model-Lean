module

public import Lorentz.RouteChainContact

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery
open scoped ENNReal BigOperators

/-- An inverse reads the marked leftovers in reverse joining order. At each
stage the newly recovered field is used to read the earlier labels. -/
noncomputable def routeChainCandidates {inside : Finset Vertex} (carrier : CutStub inside)
    (out : Config) : List (CutStub inside) → Finset Config
  | [] => {out}
  | fresh :: earlier => by
    classical
    exact (oneSwitchCandidates fresh out (terminalSites carrier out)).biUnion fun mid ↦
      routeChainCandidates carrier mid earlier

theorem routeChainCandidates_card_le {inside : Finset Vertex} (carrier : CutStub inside)
    (out : Config) (leftovers : List (CutStub inside)) :
    (routeChainCandidates carrier out leftovers).card ≤ 2 ^ leftovers.length := by
  classical
  induction leftovers generalizing out with
  | nil => simp [routeChainCandidates]
  | cons fresh earlier ih =>
    rw [routeChainCandidates]
    calc
      _ ≤ ∑ mid ∈ oneSwitchCandidates fresh out (terminalSites carrier out),
          (routeChainCandidates carrier mid earlier).card := Finset.card_biUnion_le
      _ ≤ ∑ _mid ∈ oneSwitchCandidates fresh out (terminalSites carrier out),
          2 ^ earlier.length := Finset.sum_le_sum fun mid _ ↦ ih mid
      _ ≤ 2 ^ (fresh :: earlier).length := by
        rw [Finset.sum_const, nsmul_eq_mul, List.length_cons, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (oneSwitchCandidates_card_le _ _ _)

theorem mem_routeChainCandidates_cons {inside : Finset Vertex} {carrier fresh : CutStub inside}
    {out mid ω : Config} {earlier : List (CutStub inside)}
    (hmid : mid ∈ oneSwitchCandidates fresh out (terminalSites carrier out))
    (hω : ω ∈ routeChainCandidates carrier mid earlier) :
    ω ∈ routeChainCandidates carrier out (fresh :: earlier) := by
  classical
  exact Finset.mem_biUnion.mpr ⟨mid, hmid, hω⟩

/-- An assembled route is identified by its continuing start and the
ordered leftover starts. This bound uses the actual first-contact inverse. -/
abbrev RouteChainRecord (inside : Finset Vertex) :=
  Config × (CutStub inside × List (CutStub inside))

theorem routeChain_weighted_count {inside sites : Finset Vertex}
    (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ)
    (inputs outputs : Finset (RouteChainRecord inside))
    (map : RouteChainRecord inside → RouteChainRecord inside)
    (changed : RouteChainRecord inside → Finset Vertex)
    (hmap : ∀ r ∈ inputs, map r ∈ outputs)
    (hchanged : ∀ r ∈ inputs, changed r ⊆ sites ∧ (changed r).card ≤ n)
    (hagree : ∀ r ∈ inputs, ∀ v ∉ changed r, r.1 v = (map r).1 v)
    (hlabels : ∀ r ∈ inputs, (map r).2 = r.2)
    (hlen : ∀ r ∈ inputs, r.2.2.length = n)
    (hpre : ∀ r ∈ inputs, r.1 ∈ routeChainCandidates r.2.1 (map r).1 r.2.2) :
    (∑ r ∈ inputs, iidLaw q hq (patternCylinder sites r.1)) ≤
      (2 * finiteEnergy q) ^ n * ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites o.1) := by
  classical
  have hfiber (o : RouteChainRecord inside) (_ : o ∈ outputs) :
      (inputs.filter fun r ↦ map r = o).card ≤ 2 ^ n := by
    by_cases hnil : (inputs.filter fun r ↦ map r = o) = ∅
    · simp [hnil]
    have hnonempty := Finset.nonempty_iff_ne_empty.mpr hnil
    obtain ⟨r, hr⟩ := hnonempty
    obtain ⟨hrIn, hrOut⟩ := Finset.mem_filter.mp hr
    have hov : o.2.2.length = n := by rw [← hrOut, hlabels r hrIn, hlen r hrIn]
    rw [← hov]
    apply le_trans ?_ (routeChainCandidates_card_le o.2.1 o.1 o.2.2)
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨haIn, haOut⟩ := Finset.mem_filter.mp ha
      have hlabel : o.2 = a.2 := (congrArg Prod.snd haOut).symm.trans (hlabels a haIn)
      rw [hlabel, ← haOut]
      exact hpre a haIn
    · intro a ha b hb hab
      obtain ⟨haIn, haOut⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbIn, hbOut⟩ := Finset.mem_filter.mp hb
      apply Prod.ext hab
      rw [← hlabels a haIn, ← hlabels b hbIn, haOut, hbOut]
  have h := sum_patternCylinder_le_of_bounded_preimages q hq sites changed inputs outputs map
    Prod.fst Prod.fst n (2 ^ n) hmap (fun r hr ↦ (hchanged r hr).1)
    (fun r hr ↦ (hchanged r hr).2) hagree hfiber
  simpa only [mul_pow, Nat.cast_pow, Nat.cast_ofNat] using h

/-- Indexed form of the route count. The input index may carry a filling
and a tuple of starts in different local cuts. -/
theorem routeChain_weighted_count_indexed {inside sites : Finset Vertex} {ι : Type*}
    (q : ℝ) (hq : 0 < q ∧ q < 1) (n : ℕ)
    (inputs : Finset ι) (outputs : Finset (RouteChainRecord inside))
    (old out : ι → RouteChainRecord inside) (changed : ι → Finset Vertex)
    (hinj : Set.InjOn old ↑inputs)
    (hmap : ∀ r ∈ inputs, out r ∈ outputs)
    (hchanged : ∀ r ∈ inputs, changed r ⊆ sites ∧ (changed r).card ≤ n)
    (hagree : ∀ r ∈ inputs, ∀ v ∉ changed r, (old r).1 v = (out r).1 v)
    (hlabels : ∀ r ∈ inputs, (out r).2 = (old r).2)
    (hlen : ∀ r ∈ inputs, (old r).2.2.length = n)
    (hpre : ∀ r ∈ inputs, (old r).1 ∈ routeChainCandidates (old r).2.1 (out r).1 (old r).2.2) :
    (∑ r ∈ inputs, iidLaw q hq (patternCylinder sites (old r).1)) ≤
      (2 * finiteEnergy q) ^ n * ∑ o ∈ outputs, iidLaw q hq (patternCylinder sites o.1) := by
  classical
  have hfiber (o : RouteChainRecord inside) (_ : o ∈ outputs) :
      (inputs.filter fun r ↦ out r = o).card ≤ 2 ^ n := by
    by_cases hnil : (inputs.filter fun r ↦ out r = o) = ∅
    · simp [hnil]
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hnil
    obtain ⟨hrIn, hrOut⟩ := Finset.mem_filter.mp hr
    have hov : o.2.2.length = n := by rw [← hrOut, hlabels r hrIn, hlen r hrIn]
    rw [← hov]
    apply le_trans ?_ (routeChainCandidates_card_le o.2.1 o.1 o.2.2)
    apply Finset.card_le_card_of_injOn (fun r ↦ (old r).1)
    · intro a ha
      obtain ⟨haIn, haOut⟩ := Finset.mem_filter.mp ha
      have hlabel : o.2 = (old a).2 := (congrArg Prod.snd haOut).symm.trans (hlabels a haIn)
      rw [hlabel, ← haOut]
      exact hpre a haIn
    · intro a ha b hb hab
      obtain ⟨haIn, haOut⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbIn, hbOut⟩ := Finset.mem_filter.mp hb
      apply hinj haIn hbIn (Prod.ext hab ?_)
      rw [← hlabels a haIn, ← hlabels b hbIn, haOut, hbOut]
  have h := sum_patternCylinder_le_of_bounded_preimages q hq sites changed inputs outputs out
    (fun r ↦ (old r).1) Prod.fst n (2 ^ n) hmap (fun r hr ↦ (hchanged r hr).1)
    (fun r hr ↦ (hchanged r hr).2) hagree hfiber
  simpa only [mul_pow, Nat.cast_pow, Nat.cast_ofNat] using h

end Lorentz.Geometry

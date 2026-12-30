import LorentzMirror.Escape.RootLate.TrialSites
import LorentzMirror.Escape.RootLate.TrialWeight

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace LorentzMirror.Escape.RootLate

open Coefficient

variable {d : ℕ} (axis : Fin d ≃ Fin d) (x : Site d) (forward : Fin d → Bool)
  (len : Fin d → ℕ) (h : ∀ j, 0 < len j)

def turnSite (j : Fin d) : Site d := alongTrial axis x forward len h j (len j)

private def turnQuery {len : Fin d → ℕ} (h : ∀ j, 0 < len j) (j : Fin d) :
    FlightQuery len := ⟨j, ⟨len j - 1, by have := h j; omega⟩⟩

private theorem turnSite_eq_query (j : Fin d) :
    turnSite axis x forward len h j = querySite axis x forward len h (turnQuery h j) := by
  unfold turnSite querySite turnQuery
  rw [Nat.sub_add_cancel (h j)]

theorem turnSite_injective : Function.Injective (turnSite axis x forward len h) := by
  intro a b he
  rw [turnSite_eq_query,turnSite_eq_query] at he
  exact congrArg Sigma.fst (querySite_inj axis x forward len h he)

theorem turnSite_ne_seed (j : Fin d) : turnSite axis x forward len h j ≠ x := by
  rw [turnSite_eq_query]
  exact querySite_ne_seed axis x forward len h _

def flightBlanks : Finset (Site d) :=
  (Finset.univ.filter (fun q : FlightQuery len => q.2.val + 1 < len q.1)).image
    (querySite axis x forward len h)

theorem mem_flightBlanks_iff (z : Site d) :
    z ∈ flightBlanks axis x forward len h ↔
      ∃ j k, 0 < k ∧ k < len j ∧ alongTrial axis x forward len h j k = z := by
  constructor
  · intro hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨q.1,q.2.val+1,Nat.succ_pos _,(Finset.mem_filter.mp hq).2,rfl⟩
  · rintro ⟨j,k,hk,hkl,rfl⟩
    let q : FlightQuery len := ⟨j,⟨k-1,by omega⟩⟩
    have he : k-1+1 = k := by omega
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [q,he]⟩,
      by simp [querySite,q,he]⟩

theorem not_mem_flightBlanks_seed : x ∉ flightBlanks axis x forward len h := by
  intro hz
  obtain ⟨q,_,he⟩ := Finset.mem_image.mp hz
  exact querySite_ne_seed axis x forward len h q he

theorem not_mem_flightBlanks_turn (j : Fin d) :
    turnSite axis x forward len h j ∉ flightBlanks axis x forward len h := by
  intro hz
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hz
  rw [turnSite_eq_query] at he
  have hh := querySite_inj axis x forward len h he
  subst q
  have hc := (Finset.mem_filter.mp hq).2
  change len j - 1 + 1 < len j at hc
  have := h j
  omega

def trialMarkedSites : Finset (Site d) :=
  insert x (Finset.univ.image (turnSite axis x forward len h))

theorem trialMarkedSites_card : (trialMarkedSites axis x forward len h).card = d+1 := by
  have hx : x ∉ Finset.univ.image (turnSite axis x forward len h) := by
    intro hm
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    exact turnSite_ne_seed axis x forward len h j he
  rw [trialMarkedSites,Finset.card_insert_of_notMem hx,
    Finset.card_image_of_injective _ (turnSite_injective axis x forward len h),Finset.card_univ,Fintype.card_fin]

theorem trialMarkedSites_disjoint_blanks :
    Disjoint (trialMarkedSites axis x forward len h) (flightBlanks axis x forward len h) := by
  rw [Finset.disjoint_left]
  intro z hz hb
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact not_mem_flightBlanks_seed axis _ forward len h hb
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact not_mem_flightBlanks_turn axis x forward len h j hb

theorem flightBlanks_card_le : (flightBlanks axis x forward len h).card ≤ ∑ j, len j := by
  rw [← querySite_card axis x forward len h]
  apply Finset.card_le_card
  exact Finset.image_subset_image (Finset.filter_subset _ _)

variable (incoming : Port d) (first : Fin d)

private noncomputable def trialPair (z : Site d) : Port d × Port d :=
  if h' : ∃ j, turnSite axis x forward len h j = z then
    let j := Classical.choose h'
    ((trialPort axis forward j).opposite,trialPort axis forward (trialNext j))
  else (incoming.opposite,trialPort axis forward first)

private theorem trialPair_seed :
    trialPair axis x forward len h incoming first x = (incoming.opposite,trialPort axis forward first) := by
  have hh : ¬ ∃ j, turnSite axis x forward len h j = x := fun ⟨j,hj⟩ => turnSite_ne_seed axis x forward len h j hj
  simp [trialPair,hh]

private theorem trialPair_turn (j : Fin d) :
    trialPair axis x forward len h incoming first (turnSite axis x forward len h j) =
      ((trialPort axis forward j).opposite,trialPort axis forward (trialNext j)) := by
  have hh : ∃ i, turnSite axis x forward len h i = turnSite axis x forward len h j := ⟨j,rfl⟩
  have he := turnSite_injective axis x forward len h (Classical.choose_spec hh)
  simp [trialPair,hh,he]

noncomputable def turnConstraint (z : Site d) : Set (MarkedSite d) :=
  markedPair (trialPair axis x forward len h incoming first z).1
    (trialPair axis x forward len h incoming first z).2

theorem trialEvent_eq_cylinders :
    trialEvent axis x forward incoming first len h =
      Set.pi (trialMarkedSites axis x forward len h : Set (Site d))
        (turnConstraint axis x forward len h incoming first) ∩
      Set.pi (flightBlanks axis x forward len h : Set (Site d)) (fun _ => blank d) := by
  ext η
  constructor
  · intro hη
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa only [turnConstraint,trialPair_seed] using hη.1
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
        change η (turnSite axis x forward len h j) ∈
          turnConstraint axis x forward len h incoming first (turnSite axis x forward len h j)
        rw [turnConstraint,trialPair_turn]
        exact hη.2.1 j
    · intro z hz
      obtain ⟨j,k,hk,hkl,rfl⟩ := (mem_flightBlanks_iff axis x forward len h z).mp hz
      exact hη.2.2 j k hk hkl
  · rintro ⟨hF,hB⟩
    refine ⟨?_,?_,?_⟩
    · simpa only [turnConstraint,trialPair_seed] using
        hF x (Finset.mem_insert_self _ _)
    · intro j
      have ht := hF (turnSite axis x forward len h j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      change η (turnSite axis x forward len h j) ∈
        turnConstraint axis x forward len h incoming first (turnSite axis x forward len h j) at ht
      rw [turnConstraint,trialPair_turn] at ht
      exact ht
    · intro j k hk hkl
      exact hB _ ((mem_flightBlanks_iff axis x forward len h _).mpr ⟨j,k,hk,hkl,rfl⟩)

/-- Exact successful-vector weight under the actual latent iid law given a
fixed positive-mass record and then the observed seed flag. Already known
blank sites are omitted from the new product. -/
theorem trialEvent_weight_given_seed {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (S : Finset (Site d)) (A : Site d → Set (MarkedSite d)) (hA : ∀ z, MeasurableSet (A z))
    (hfresh : Disjoint S (trialMarkedSites axis x forward len h))
    (hknown : ∀ z ∈ S, z ∈ flightBlanks axis x forward len h → A z ⊆ blank d)
    (hfirst : trialPort axis forward first ≠ incoming.opposite)
    (hturn : ∀ j, trialPort axis forward (trialNext j) ≠ (trialPort axis forward j).opposite)
    (hpos : 0 < (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A)).toReal) :
    (markedEnvironmentLaw d p
        (Set.pi (S : Set (Site d)) A ∩ trialEvent axis x forward incoming first len h)).toReal /
      (markedEnvironmentLaw d p (Set.pi (S : Set (Site d)) A ∩ {η | (η x).1 = true})).toReal =
      (2*(d:ℝ)-1)⁻¹ ^ (d+1) * p^d * (1-p)^((flightBlanks axis x forward len h \ S).card) := by
  let F := trialMarkedSites axis x forward len h
  let D := flightBlanks axis x forward len h
  let B := D \ S
  let P := trialPair axis x forward len h incoming first
  have hx : x ∉ S := fun hs => (Finset.disjoint_left.mp hfresh) hs (Finset.mem_insert_self _ _)
  have hS : Disjoint S B := Finset.disjoint_sdiff
  have hFB : Disjoint F B :=
    (trialMarkedSites_disjoint_blanks axis x forward len h).mono_right Finset.sdiff_subset
  have hab : ∀ z ∈ F, (P z).2 ≠ (P z).1 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simpa only [P,trialPair_seed] using hfirst
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      simpa only [P,trialPair_turn] using hturn j
  have he : Set.pi (S : Set (Site d)) A ∩ trialEvent axis x forward incoming first len h =
      Set.pi (S : Set (Site d)) A ∩
        (Set.pi (F : Set (Site d)) (fun z => markedPair (P z).1 (P z).2) ∩
          Set.pi (B : Set (Site d)) (fun _ => blank d)) := by
    rw [trialEvent_eq_cylinders]
    ext η
    constructor
    · rintro ⟨hs,hf,hb⟩
      exact ⟨hs,hf,fun z hz => hb z (Finset.mem_sdiff.mp hz).1⟩
    · rintro ⟨hs,hf,hb⟩
      refine ⟨hs,hf,?_⟩
      intro z hz
      by_cases hm : z ∈ S
      · exact hknown z hm hz (hs z hm)
      · exact hb z (Finset.mem_sdiff.mpr ⟨hz,hm⟩)
  rw [he]
  exact trialCylinder_weight_given_seed hp S F B x hx hFB hfresh hS A hA
    (fun z => (P z).1) (fun z => (P z).2) hab (trialMarkedSites_card axis x forward len h)
    hpos (Nat.zero_lt_of_lt first.isLt)

end LorentzMirror.Escape.RootLate

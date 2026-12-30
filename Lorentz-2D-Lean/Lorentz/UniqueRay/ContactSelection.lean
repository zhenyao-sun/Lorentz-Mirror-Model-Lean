module

public import Lorentz.UniqueRay.TagRetention

@[expose] public section

namespace Lorentz.UniqueRay

open MeasureTheory
open scoped ENNReal

private def extendContactFilling (read : Finset Vertex) (pattern : Filling read)
    (outside : (↥(↑read : Set Vertex)ᶜ) → Pairing × Bool) : FlaggedConfig :=
  fun x ↦ if hx : x ∈ read then (pattern ⟨x, hx⟩, false) else outside ⟨x, hx⟩

private theorem measurable_extendContactFilling (read : Finset Vertex) (pattern : Filling read) :
    Measurable (extendContactFilling read pattern) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ read
  · simp [extendContactFilling, hx]
  · simpa [extendContactFilling, hx] using
      (measurable_pi_apply (⟨x, hx⟩ : ↥(↑read : Set Vertex)ᶜ) (X := fun _ ↦ Pairing × Bool))

/-- A contact selection may read all physical pairings and flags away from
its selected sites. If changing only selected flags leaves the selection
fixed, the all-off penalty is exponential in the number selected. -/
theorem flaggedLaw_selected_all_off_le
    (q rate : ℝ) (sites : Finset Vertex) (hq : 0 < q ∧ q < 1)
    (hrate : 0 ≤ rate) (hrateUpper : rate / 3 ≤ 1)
    (hsmall : ∀ b : Pairing, rate / 3 ≤ (pairingWeight q b).toReal)
    (select : FlaggedConfig → Option (Finset Vertex))
    (hm : ∀ read, MeasurableSet {ω | select ω = some read}) (k : ℕ)
    (hsize : ∀ ω read, select ω = some read → read ⊆ sites ∧ k ≤ read.card)
    (hstable : ∀ ω ω' read, select ω = some read →
      (∀ x ∈ read, (ω x).1 = (ω' x).1) →
      (∀ x ∉ read, ω x = ω' x) → select ω' = some read) :
    flaggedLaw q rate sites hq hrate hsmall
      {ω | ∃ read, select ω = some read ∧ ∀ x ∈ read, (ω x).2 = false} ≤
      ENNReal.ofReal ((1 - rate / 3) ^ k) := by
  classical
  let Reads := {S : Finset Vertex // S ⊆ sites ∧ k ≤ S.card}
  let Records := Σ read : Reads, Filling read.val
  let record (i : Records) : ContactReadRecord :=
    { read := i.1.val
      pattern := fill i.1.val i.2 (fun _ ↦ .straight)
      exterior := (extendContactFilling i.1.val i.2) ⁻¹' {ω | select ω = some i.1.val}
      measurable_exterior := (hm i.1.val).preimage (measurable_extendContactFilling i.1.val i.2) }
  have hevent (i : Records) (ω : FlaggedConfig) :
      ω ∈ (record i).event ↔ select ω = some i.1.val ∧
        ∀ x : ↥i.1.val, (ω x).1 = i.2 x := by
    change ((∀ x ∈ i.1.val, (ω x).1 = fill i.1.val i.2 (fun _ ↦ .straight) x) ∧
      select (extendContactFilling i.1.val i.2 ((↑i.1.val : Set Vertex)ᶜ.domRestrict ω)) =
        some i.1.val) ↔ _
    let ω' := extendContactFilling i.1.val i.2 ((↑i.1.val : Set Vertex)ᶜ.domRestrict ω)
    have hOutside (x : Vertex) (hx : x ∉ i.1.val) : ω' x = ω x := by
      simp [ω', extendContactFilling, hx, Set.domRestrict]
    constructor
    · rintro ⟨hpat, hsel⟩
      have hpat' (x : ↥i.1.val) : (ω x).1 = i.2 x := by
        simpa [fill, x.property] using hpat x x.property
      refine ⟨hstable ω' ω i.1.val hsel ?_ hOutside, hpat'⟩
      intro x hx
      simpa [ω', extendContactFilling, hx] using (hpat' ⟨x, hx⟩).symm
    · rintro ⟨hsel, hpat⟩
      refine ⟨fun x hx ↦ ?_, hstable ω ω' i.1.val hsel ?_ (fun x hx ↦ (hOutside x hx).symm)⟩
      · simpa [fill, hx] using hpat ⟨x, hx⟩
      · intro x hx
        simpa [ω', extendContactFilling, hx] using hpat ⟨x, hx⟩
  have hdis : Pairwise (fun i j : Records ↦ Disjoint (record i).event (record j).event) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    obtain ⟨hSi, hpi⟩ := (hevent i ω).mp hi
    obtain ⟨hSj, hpj⟩ := (hevent j ω).mp hj
    have hreads : i.1 = j.1 := Subtype.ext (Option.some.inj (hSi.symm.trans hSj))
    obtain ⟨read, fi⟩ := i
    obtain ⟨other, fj⟩ := j
    change read = other at hreads
    subst other
    apply hij
    congr 1
    funext x
    exact (hpi x).symm.trans (hpj x)
  have hsub : {ω | ∃ read, select ω = some read ∧ ∀ x ∈ read, (ω x).2 = false} ⊆
      ⋃ i : Records, (record i).allOff := by
    rintro ω ⟨read, hsel, hoff⟩
    let i : Records := ⟨⟨read, hsize ω read hsel⟩, fun x ↦ (ω x).1⟩
    have hi := (hevent i ω).mpr ⟨hsel, fun _ ↦ rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    refine ⟨?_, hi.2⟩
    intro x hx
    exact Prod.ext (hi.1 x hx) (hoff x hx)
  exact (measure_mono hsub).trans
    (flaggedLaw_adapted_all_off_le q rate sites hq hrate hrateUpper hsmall record k
      (fun i ↦ i.1.property.1) (fun i ↦ i.1.property.2) hdis)

end Lorentz.UniqueRay

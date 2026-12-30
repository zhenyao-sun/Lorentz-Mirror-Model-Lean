module

public import Lorentz.Transport.RetainedCircuitArc
public import Lorentz.Transport.ContactMultiplicity

@[expose] public section

namespace Lorentz.Transport

open Exposure Surgery Geometry Network Network.PhysicalEnergy UniqueRay
open scoped Classical

/-- A restored field and site can still support two circuit tags. The
inverse count retains this factor and uses the actual physical degree. -/
theorem restoredCircuitRepresentatives_card_le {output : Config} (code : Dart ↪ ℕ)
    (records : Finset (RestoredContact output × Dart))
    (candidates : Finset Config)
    (hfield : ∀ z ∈ records, z.1.old ∈ candidates)
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site) :
    records.card ≤ 2 * candidates.card := by
  let fields := records.image (fun z ↦ z.1.old)
  have hbound (old : Config) (ho : old ∈ fields) :
      (records.filter fun z ↦ z.1.old = old).card ≤ 2 := by
    obtain ⟨j,hj,hOld⟩ := Finset.mem_image.mp ho
    let T := records.filter fun z ↦ z.1.old = old
    let C := (T.image Prod.snd).filter fun tag ↦ CircuitRepresentative code old tag ∧
      ∃ f ∈ circuitTrace old tag, f.head = j.1.site
    have hcontact (z : RestoredContact output × Dart) (hz : z ∈ T) : z.1 = j.1 :=
      RestoredContact.old_injective ((Finset.mem_filter.mp hz).2.trans hOld.symm)
    have hh : Set.MapsTo (Prod.snd : RestoredContact output × Dart → Dart) ↑T (C : Set Dart) := by
      intro z hz
      have hc := hcircuits z (Finset.mem_filter.mp hz).1
      rw [hcontact z hz, hOld] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,hc⟩
    have hi : Set.InjOn (Prod.snd : RestoredContact output × Dart → Dart)
        (T : Set (RestoredContact output × Dart)) := by
      intro p hp q hq h
      exact Prod.ext ((hcontact p hp).trans (hcontact q hq).symm) h
    exact (Finset.card_le_card_of_injOn Prod.snd hh hi).trans
      (circuitRepresentatives_at_vertex_card_le code old C j.1.site
        (fun _ h ↦ (Finset.mem_filter.mp h).2.1) (fun _ h ↦ (Finset.mem_filter.mp h).2.2))
  have hf : fields ⊆ candidates := by
    intro old ho
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ho
    exact hfield z hz
  calc
    records.card = ∑ old ∈ fields, (records.filter fun z ↦ z.1.old = old).card :=
      Finset.card_eq_sum_card_image _ records
    _ ≤ ∑ _ ∈ fields, 2 := Finset.sum_le_sum hbound
    _ = 2 * fields.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hf)

theorem restoredTransportCircuits_card_le {output : Config} (code : Dart ↪ ℕ)
    (inside active : Finset Vertex) (cap : ℕ) (records : Finset (RestoredContact output × Dart))
    (candidates : Finset Config)
    (hfield : ∀ z ∈ records, z.1.old ∈ candidates)
    (hcircuits : ∀ z ∈ records, z.2 ∈ transportCircuits code inside active z.1.old cap ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site) :
    records.card ≤ 2 * candidates.card :=
  restoredCircuitRepresentatives_card_le code records candidates hfield (fun z hz ↦
    ⟨(Finset.mem_filter.mp (hcircuits z hz).1).2.1,(hcircuits z hz).2⟩)

/-- At a fixed completed output and fixed stub, one extra factor two
accounts for the circuit tag before weighting any clock records. -/
theorem restoredTransportCircuits_card_le_stub {cut : Finset Vertex} (stub : CutStub cut)
    (output : Config) (depth : CutLine) (code : Dart ↪ ℕ) (inside active : Finset Vertex) (cap : ℕ)
    (records : Finset (RestoredContact output × Dart))
    (hfield : ∀ z ∈ records, z.1.old ∈ depthStubCircuitCandidates stub output depth)
    (hcircuits : ∀ z ∈ records, z.2 ∈ transportCircuits code inside active z.1.old cap ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site) :
    records.card ≤ 8 :=
  (restoredTransportCircuits_card_le code inside active cap records _ hfield hcircuits).trans
    (Nat.mul_le_mul_left _ (depthStubCircuitCandidates_card_le stub output depth))

/-- On a fixed output, sum the actual star charges from all selected
physical old circuits. The marked-head inverse controls the
multiplicity at the vertex where the star is evaluated. -/
theorem restoredTransport_output_star_le (r v : ℕ) (hv : 530 ≤ v) (output : Config)
    (code : Dart ↪ ℕ) (inside active : Finset Vertex) (cap : ℕ)
    (geo : PhysicalEnergy.Geometry) (axis : Bool) (records : Finset (RestoredContact output × Dart))
    (hcircuits : ∀ z ∈ records, z.2 ∈ transportCircuits code inside active z.1.old cap ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site)
    (hmarked : ∀ z ∈ records, ∀ k : Active inside active,
      k ∈ contactArcHeads inside active (circuitTrace z.1.old z.2) →
        z.1.old ∈ transportPassageCandidates r v output k.val) :
    let u := minimizer (inside := inside) (active := active) geo axis output
    (∑ z ∈ records, ∑ k ∈ contactArcHeads inside active (circuitTrace z.1.old z.2),
      activeStar output u k) ≤ (4 * (256 * (transportLineBound * 8)) : ℕ) *
        subtracted geo axis output u := by
  intro u
  let K := 256 * (transportLineBound * 8)
  let f (k : Active inside active) := activeStar output u k
  let A (z : RestoredContact output × Dart) := contactArcHeads inside active (circuitTrace z.1.old z.2)
  let S (k : Active inside active) := records.filter fun z ↦ k ∈ A z
  have hbound (k : Active inside active) : (S k).card ≤ 2 * K := by
    exact (restoredTransportCircuits_card_le code inside active cap (S k) _
      (fun z hz ↦ hmarked z (Finset.mem_filter.mp hz).1 k (Finset.mem_filter.mp hz).2)
      (fun z hz ↦ hcircuits z (Finset.mem_filter.mp hz).1)).trans
        (Nat.mul_le_mul_left _ (transportPassageCandidates_card_le r v hv output k.val))
  have hf (k : Active inside active) : 0 ≤ f k := by
    unfold f activeStar stepSq
    exact Finset.sum_nonneg (fun _ _ ↦ add_nonneg (by split <;> positivity) (by split <;> positivity))
  have hsum : (∑ z ∈ records, ∑ k ∈ A z, f k) =
      ∑ k : Active inside active, ((S k).card : ℝ) * f k := by
    have he (z : RestoredContact output × Dart) :
        (∑ k ∈ A z, f k) = ∑ k, if k ∈ A z then f k else 0 := by
      simp only [A, contactArcHeads, Finset.sum_filter, Finset.mem_univ, true_and, Finset.mem_filter]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (∑ z ∈ records, ∑ k ∈ A z, f k) ≤ _
  rw [hsum]
  have hsize : (∑ k, ((S k).card : ℝ) * f k) ≤ (2 * (K : ℝ)) * ∑ k, f k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hbound k) (hf k))
  refine hsize.trans ?_
  have hD : (∑ k, f k) ≤ 2 * subtracted geo axis output u := activeStars_le_subtracted geo axis output u
  calc
    _ ≤ (2 * (K : ℝ)) * (2 * subtracted geo axis output u) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by simp only [K, Nat.cast_mul, Nat.cast_ofNat]; ring

end Lorentz.Transport

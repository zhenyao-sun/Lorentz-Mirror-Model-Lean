module

public import Lorentz.Transport.RetainedCircuitInverse
public import Lorentz.Transport.CircuitOrientation
public import Lorentz.CollisionRankProbability

@[expose] public section

namespace Lorentz.Transport

open Exposure Geometry Function Network Network.ExposedWire UniqueRay
open scoped Classical

/-- Back in physical coordinates, the inverse catalogue at one head
includes the four possible oriented supporting lines. -/
noncomputable def orientedPassageCandidates (r v : ℕ) (output : Config) (y : Vertex) : Finset Config :=
  Finset.univ.biUnion fun turn : Fin 4 ↦
    (transportPassageCandidates r v ((rotateConfig^[turn.val]) output)
      ((rotateVertex^[turn.val]) y)).image (unrotateConfig^[turn.val])

theorem orientedPassageCandidates_card_le (r v : ℕ) (hv : 530 ≤ v) (output : Config) (y : Vertex) :
    (orientedPassageCandidates r v output y).card ≤ 4 * (256 * (transportLineBound * 8)) := by
  unfold orientedPassageCandidates
  refine (Finset.card_biUnion_le_card_mul _ _ (256 * (transportLineBound * 8))
    (fun k _ ↦ Finset.card_image_le.trans ?_)).trans ?_
  · exact transportPassageCandidates_card_le r v hv _ _
  · simp

theorem mem_orientedPassageCandidates (r v : ℕ) (output old : Config) (y : Vertex) (turn : Fin 4)
    (h : (rotateConfig^[turn.val]) old ∈ transportPassageCandidates r v ((rotateConfig^[turn.val]) output)
      ((rotateVertex^[turn.val]) y)) : old ∈ orientedPassageCandidates r v output y :=
  Finset.mem_biUnion.mpr ⟨turn,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨(rotateConfig^[turn.val]) old,h,unrotate_iterate_rotate_iterate old turn.val⟩⟩

/-- The weighted response budget is counted at fixed entering physical
incidences. Their arrival head selects the inverse catalogue. A tag is
charged at most twice for each recovered field and site, regardless of
which activity mask made the pair admissible. -/
theorem orientedResponseIncidence_card_le (r v : ℕ) (hv : 530 ≤ v) (output : Config)
    (code : Dart ↪ ℕ) (inside active : Finset Vertex)
    (records : Finset (RestoredContact output × Dart))
    (entry : RestoredContact output × Dart → Incidence (Wires inside active output))
    (hcircuits : ∀ z ∈ records, CircuitRepresentative code z.1.old z.2 ∧
      ∃ f ∈ circuitTrace z.1.old z.2, f.head = z.1.site)
    (hentry : ∀ z ∈ records, ∃ y : ↥(inside ∩ active),
      (exterior output).arrive (entry z) = .inl y ∧ z.1.old ∈ orientedPassageCandidates r v output y.val)
    (d : Incidence (Wires inside active output)) :
    (records.filter fun z ↦ entry z = d).card ≤ 2 * (4 * (256 * (transportLineBound * 8))) := by
  let S := records.filter fun z ↦ entry z = d
  change S.card ≤ _
  cases hdy : (exterior output).arrive d with
  | inl y =>
    have hc : ∀ z ∈ S, z.1.old ∈ orientedPassageCandidates r v output y.val := by
      intro z hz
      obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨a,ha,hm⟩ := hentry z hz
      rw [he,hdy] at ha
      simpa only [Sum.inl.inj ha] using hm
    exact (restoredCircuitRepresentatives_card_le code S _ hc (fun z hz ↦
      hcircuits z (Finset.mem_filter.mp hz).1)).trans
        (Nat.mul_le_mul_left _ (orientedPassageCandidates_card_le r v hv output y.val))
  | inr y =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨a,ha,_⟩ := hentry z hz
      rw [he,hdy] at ha
      cases ha
    simp [he]

end Lorentz.Transport

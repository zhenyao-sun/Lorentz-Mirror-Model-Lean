import LorentzMirror.Homogenization.SignedErgodicity.EndpointMidpoint

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention CutVolume DirectedNetwork

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (s : V.PathSigns ω) (core : Finset (Site d))
  (flags : V.sites → Bool) (hblank : ∀ x, flags x = false → ω x.val = Matching.straight d)
  (hcore : ∀ x : V.sites, x.val ∈ core → flags x = true)

local notation "B" => V.exposureBoxOrientation ω s
local notation "C" => V.exposureCompression ω s core flags hblank
local notation "W" => V.exposure_feasible ω s core flags hblank
local notation "known" => V.exposureKnown ω core
local notation "N" => V.directed ω core (V.orientationFromSigns ω core s)
local notation "J" => V.exposureJumpLabelEquiv ω s core flags hblank hcore

include hcore in
/-- Transfer both selected physical endpoint charges, with their own
half-edge errors, to the actual compressed fair posterior. -/
theorem fairProfile_selectedSamePathPairs_le_endpointCharges (p : ℝ)
    (hpos : fairProfileLaw V.sites V.cuts p
      (Finset.univ.map ((B).compressedFairProfile flags (known) (W))) ≠ 0)
    (region : Finset (Site d)) (A : ℝ) (hA : 0 ≤ A)
    (hOld : ∀ u : V.Interior ω core → ℝ,
      (∑ x, (N).maskedIncidence (fun x => x.val.val ∈ region) x*u x)^2 ≤ A*(N).energy u) :
    let mass := ∑ x, (N).maskedIncidence (fun x => x.val.val ∈ region) x
    (∑ X : (C).graph.AcyclicAssignments × (B).InactiveCompletions flags (known),
      ((B).fairJointAtom flags (known) (W) p X).toReal *
        ((selectedSamePathPairs V (decodedFairEnvironment V ω s core flags hblank X) core region).card : ℝ)) ≤
      4*(2*mass+4*A) := by
  intro mass
  let G := (C).graph.supportGraph
  let U := G.groundedNetwork
  let i := physicalInteriorSupport V ω s core flags hblank hcore
  let keep (x : V.Interior ω core) := x.val.val ∈ region
  let keep' (x : (C).graph.OccupiedSite) := x.val ∈ region
  let lift (x : V.Interior ω core ⊕ V.Terminal) : (C).graph.OccupiedSite ⊕ Unit :=
    x.elim (fun y => .inl (i y)) (fun _ => .inr ())
  have htail (e : (C).Label) : U.tail e = lift ((N).tail (J e)) := by
    change (G.tail e).elim (.inr ()) Sum.inl = _
    rw [support_tail V ω s core flags hblank hcore]
    cases (N).tail (J e) <;> rfl
  have hhead (e : (C).Label) : U.head e = lift ((N).head (J e)) := by
    change (G.head e).elim (.inr ()) Sum.inl = _
    rw [support_head V ω s core flags hblank hcore]
    cases (N).head (J e) <;> rfl
  have hmask (x : V.Interior ω core ⊕ V.Terminal) : endpointMask keep' (lift x) = endpointMask keep x := by
    cases x <;> rfl
  have hlift (v : (C).graph.OccupiedSite → ℝ) (x : V.Interior ω core ⊕ V.Terminal) :
      zeroExtend v (lift x) = zeroExtend (v ∘ i) x := by
    cases x <;> rfl
  have hsum : ∑ e, ((endpointMask keep' (U.tail e))^2+(endpointMask keep' (U.head e))^2) = mass := by
    change _ = ∑ x, (N).maskedIncidence keep x
    rw [← (N).endpointMask_square_sum keep]
    apply Fintype.sum_equiv (J) _ _
    intro e
    rw [htail,hhead,hmask,hmask]
  have hmass : 0 ≤ mass := by
    change 0 ≤ ∑ x, (N).maskedIncidence keep x
    rw [← (N).endpointMask_square_sum keep]
    exact Finset.sum_nonneg (fun e _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have htest (v : (C).graph.OccupiedSite → ℝ) :
      (∑ e, (endpointMask keep' (U.tail e)*zeroExtend v (U.tail e)+
        endpointMask keep' (U.head e)*zeroExtend v (U.head e)))^2 ≤ A*U.energy v := by
    have he : ∑ e, (endpointMask keep' (U.tail e)*zeroExtend v (U.tail e)+
        endpointMask keep' (U.head e)*zeroExtend v (U.head e)) =
        ∑ e, (endpointMask keep ((N).tail e)*zeroExtend (v ∘ i) ((N).tail e)+
          endpointMask keep ((N).head e)*zeroExtend (v ∘ i) ((N).head e)) := by
      apply Fintype.sum_equiv (J) _ _
      intro e
      rw [htail,hhead,hmask,hmask,hlift,hlift]
    rw [he, (N).endpointMask_old_test keep (v ∘ i),groundedEnergy_eq,support_physical_energy V ω s core flags hblank hcore]
    exact hOld (v ∘ i)
  have hw (e : (C).Label) : reportedEndpointWeight (C).graph region e =
      endpointMask keep' (U.tail e)+endpointMask keep' (U.head e) := by
    unfold reportedEndpointWeight
    congr 1
    · have ht (x : (C).graph.OccupiedSite) : (G.tail e = some x) ↔ (C).graph.tail e = some x.val :=
        (C).graph.support_tail_iff e x
      have hr (x : Site d) (hx : (C).graph.tail e = some x) : ∃ y : (C).graph.OccupiedSite, y.val = x :=
        ⟨⟨x,fun hn => hn e hx⟩,rfl⟩
      cases h : G.tail e with
      | none =>
        have hn : ¬ ∃ x ∈ region, (C).graph.tail e = some x := by
          rintro ⟨x,_,hx⟩
          obtain ⟨y,rfl⟩ := hr x hx
          have hy := (ht y).mpr hx
          rw [h] at hy
          cases hy
        simp [hn,U,ArrowGraph.groundedNetwork,h,endpointMask]
      | some x =>
        have he : (C).graph.tail e = some x.val := (ht x).mp h
        simp [he,U,ArrowGraph.groundedNetwork,h,endpointMask,keep']
    · have ht (x : (C).graph.OccupiedSite) : (G.head e = some x) ↔ (C).graph.head e = some x.val :=
        (C).graph.support_head_iff e x
      cases h : G.head e with
      | none =>
        have hn : ¬ ∃ x ∈ region, (C).graph.head e = some x := by
          rintro ⟨x,_,hx⟩
          -- Every head of an actual supported arrow is represented in the support graph.
          have he := supportSite_head V ω s core flags hblank hcore e
          rw [hx] at he
          cases hN : (N).head (J e) with
          | inr z => simp [supportSite,hN] at he
          | inl z =>
            have h' := support_head V ω s core flags hblank hcore e
            rw [h,hN] at h'
            cases h'
        simp [hn,U,ArrowGraph.groundedNetwork,h,endpointMask]
      | some x =>
        have he : (C).graph.head e = some x.val := (ht x).mp h
        simp [he,U,ArrowGraph.groundedNetwork,h,endpointMask,keep']
  apply fairProfile_selectedSamePathPairs_le_dual V ω s core flags hblank hcore p hpos region (2*mass+4*A)
    (by positivity)
  intro pot
  simp_rw [hw]
  rw [← G.groundedNetwork_subdivided_energy]
  have h := U.midpoint_square_of_endpoint_test (fun e => endpointMask keep' (U.tail e))
    (fun e => endpointMask keep' (U.head e)) A hA htest pot
  rwa [hsum] at h

end LorentzMirror.Affine.Raw

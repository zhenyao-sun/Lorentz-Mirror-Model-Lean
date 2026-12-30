module

public import Lorentz.Transport.ContactRoute

@[expose] public section

namespace Lorentz.Transport

open Geometry Surgery

/-- The inverse at a specified physical head needs only the rounded
supporting row. The tangential coordinate is recovered with the old circuit. -/
def transportCutAtIndex (r v : ℕ) (j : Fin 256) (k : ℤ) : Finset Vertex :=
  let s := transportRouteUnit v j
  (square 0 (r + 7 * s)).filter fun z ↦ k * (s : ℤ) < z.2

theorem transportSupportCut_eq_atIndex (r v : ℕ) (j : Fin 256) (near : Vertex) :
    transportSupportCut r near (transportRouteUnit v j) =
      transportCutAtIndex r v j (-externalLineIndex (-near.2) (transportRouteUnit v j)) := by
  ext z
  rw [transportSupportCut, transportCutAtIndex, Finset.mem_filter, Finset.mem_filter]
  simp only [lowerSupportRow, neg_mul]

def transportLineBound : ℕ := 1 + 6 * 2 ^ 524

noncomputable def transportMarkedLines (v : ℕ) (j : Fin 256) (y : Vertex) : Finset ℤ :=
  insertionLineIndices (y.2 : ℝ) 0 (transportRouteUnit v j : ℝ) (3 * (2 : ℝ) ^ v)

theorem transportMarkedLines_card_le (v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (y : Vertex) :
    (transportMarkedLines v j y).card ≤ transportLineBound := by
  have hS : 0 < (transportRouteUnit v j : ℝ) := by
    rw [transportRouteUnit_eq v j hv]
    push_cast
    positivity
  have hpow : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ 524 * (transportRouteUnit v j : ℝ) := by
    rw [transportRouteUnit_eq v j hv]
    push_cast
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hcast : ((transportLineBound : ℕ) : ℝ) = 1 + 6 * (2 : ℝ) ^ 524 := by
    unfold transportLineBound
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hReal : ((transportMarkedLines v j y).card : ℝ) ≤ (transportLineBound : ℝ) := by
    rw [hcast]
    refine (insertionLineIndices_card_le (coordinate := (y.2 : ℝ))
      (offset := 0) (radius := 3 * (2 : ℝ) ^ v) hS (by positivity)).trans ?_
    have hdiv : 2 * (3 * (2 : ℝ) ^ v) / (transportRouteUnit v j : ℝ) ≤ 6 * (2 : ℝ) ^ 524 :=
      (div_le_iff₀ hS).mpr (by linarith only [hpow])
    linarith only [hdiv]
  exact Nat.cast_le.mp hReal

theorem transportMarkedLines_mem (v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (near y : Vertex)
    (hd : |(y.2 : ℝ) - near.2| ≤ 2 * (2 : ℝ) ^ v) :
    -externalLineIndex (-near.2) (transportRouteUnit v j) ∈ transportMarkedLines v j y := by
  let s := transportRouteUnit v j
  have hs : 0 < s := by rw [show s = _ from transportRouteUnit_eq v j hv]; positivity
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsm : (s : ℝ) ≤ (2 : ℝ) ^ (v-14) := by
    rw [show s = _ from transportRouteUnit_eq v j hv]
    push_cast
    have hj := j.isLt
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : 2 * (s : ℝ) ≤ (2 : ℝ) ^ v := by
    have hstep : (v-14)+1 ≤ v := by omega
    calc
      _ ≤ (2 : ℝ) ^ (v-14) * 2 := by linarith only [hsm]
      _ = (2 : ℝ) ^ ((v-14)+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hstep
  obtain ⟨hbelow,habove⟩ := lowerSupportRow_margin near.2 s hs
  have hbelow' : (s : ℝ) < (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) := by exact_mod_cast hbelow
  have habove' : (near.2 : ℝ) - (lowerSupportRow near.2 s : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast habove
  have hdist := abs_le.mp hd
  unfold transportMarkedLines
  rw [mem_insertionLineIndices_iff hsR, zero_add, abs_le]
  have hrow : ((lowerSupportRow near.2 s : ℤ) : ℝ) =
      (-(externalLineIndex (-near.2) s : ℤ) : ℝ) * (s : ℝ) := by
    simp [lowerSupportRow]
  simp only [Int.cast_neg]
  rw [← hrow]
  exact ⟨by linarith only [hdist.2,habove',hsmall], by linarith only [hdist.1,hbelow',hsR,hsmall]⟩

/-- A fixed output and marked physical head admit uniformly many old
pairing fields over the entire rounded catalog. The many possible
tangential positions add no factor to this inverse count. -/
noncomputable def transportPassageCandidates (r v : ℕ) (output : Config) (y : Vertex) :
    Finset Config := by
  classical
  exact Finset.univ.biUnion fun j : Fin 256 ↦
    (transportMarkedLines v j y).biUnion fun k ↦
      passageHeadCircuitCandidates (transportCutAtIndex r v j k) output y

theorem transportPassageCandidates_card_le (r v : ℕ) (hv : 530 ≤ v)
    (output : Config) (y : Vertex) :
    (transportPassageCandidates r v output y).card ≤ 256 * (transportLineBound * 8) := by
  classical
  unfold transportPassageCandidates
  refine (Finset.card_biUnion_le_card_mul _ _ (transportLineBound * 8) (fun j _ ↦ ?_)).trans ?_
  · exact (Finset.card_biUnion_le_card_mul _ _ 8 (fun k _ ↦
      passageHeadCircuitCandidates_card_le (transportCutAtIndex r v j k) output y)).trans
      (Nat.mul_le_mul_right 8 (transportMarkedLines_card_le v hv j y))
  · simp

theorem mem_transportPassageCandidates (r v : ℕ) (hv : 530 ≤ v) (j : Fin 256) (near y : Vertex)
    (hd : |(y.2 : ℝ) - near.2| ≤ 2 * (2 : ℝ) ^ v) (output old : Config)
    (hold : old ∈ passageHeadCircuitCandidates
      (transportSupportCut r near (transportRouteUnit v j)) output y) :
    old ∈ transportPassageCandidates r v output y := by
  classical
  unfold transportPassageCandidates
  rw [transportSupportCut_eq_atIndex] at hold
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨_, transportMarkedLines_mem v hv j near y hd, hold⟩⟩

theorem transportRestoredContacts_card_le (r v : ℕ) (hv : 530 ≤ v) (output : Config) (y : Vertex)
    (records : Finset (RestoredContact output))
    (hrecords : ∀ a ∈ records, a.old ∈ transportPassageCandidates r v output y) :
    records.card ≤ 256 * (transportLineBound * 8) :=
  (Finset.card_le_card_of_injOn RestoredContact.old hrecords
    RestoredContact.old_injective.injOn).trans (transportPassageCandidates_card_le r v hv output y)

end Lorentz.Transport

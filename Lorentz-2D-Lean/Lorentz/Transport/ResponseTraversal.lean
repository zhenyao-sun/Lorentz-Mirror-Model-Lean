module

public import Lorentz.Transport.ResponseArc

@[expose] public section

namespace Lorentz.Transport

open Exposure Network Network.ExposedWire

variable {inside active : Finset Vertex}

theorem physicalForward_depart (ω : Config) {d : Incidence (Wires inside active ω)}
    {v : ↥(inside ∩ active)} (h : (exterior ω).arrive d = .inl v) (c : Fin 3) :
    (exterior ω).depart (actualForward ω d c) = .inl v := by
  rw [depart_exterior]
  simp only [actualForward, h, Equiv.apply_symm_apply, endVertex_eq_inl_iff]
  rfl

theorem physicalForward_reverse (ω : Config) {d : Incidence (Wires inside active ω)}
    {v : ↥(inside ∩ active)} (h : (exterior ω).arrive d = .inl v) (c : Fin 3) :
    actualForward ω (Exterior.reverseDart (actualForward ω d c)) c = Exterior.reverseDart d := by
  have ha : (exterior ω).arrive (Exterior.reverseDart (actualForward ω d c)) = .inl v := by
    rw [Exterior.arrive_reverse]
    exact physicalForward_depart ω h c
  apply (endEquiv ω).injective
  have hlast : ((endEquiv ω (Exterior.reverseDart (actualForward ω d c))).other ω) =
      endEquiv ω (actualForward ω d c) := by rw [endEquiv_reverse, WireEnd.other_other]
  have hForward (e : Incidence (Wires inside active ω))
      (he : (exterior ω).arrive e = .inl v) :
      endEquiv ω (actualForward ω e c) =
        activeEnd v ((pairingColor c).mate ((endEquiv ω e).other ω).dart.direction) := by
    simp only [actualForward, he, Equiv.apply_symm_apply]
  rw [hForward _ ha, hlast]
  have hdir : (endEquiv ω (actualForward ω d c)).dart.direction =
      (pairingColor c).mate ((endEquiv ω d).other ω).dart.direction := by
    simp only [actualForward, h, Equiv.apply_symm_apply]
    rfl
  rw [hdir, Pairing.mate_mate, endEquiv_reverse]
  apply WireEnd.dart_injective
  exact Dart.ext
    ((endVertex_eq_inl_iff ((endEquiv ω d).other ω) v).mp ((arrive_exterior ω d).symm.trans h)).symm
    rfl

theorem responseRun_eq_of_simple (ω : Config) (color : ExposedVertex inside active → Fin 3)
    (d : ℕ → Incidence (Wires inside active ω)) (v : ℕ → ↥(inside ∩ active)) (n : ℕ)
    (hhead : ∀ k ≤ n, (exterior ω).arrive (d k) = .inl (v k))
    (hforward : ∀ k < n, actualForward ω (d k) (color (.inl (v k))) = d (k+1))
    (hsimple : ∀ i j, i < j → j ≤ n → v i ≠ v j) :
    ∀ k ≤ n, (portTrace ω).trace.run ⟨d 0, ∅⟩ color k =
      ⟨d k, (Finset.range k).image (fun j ↦ Sum.inl (v j))⟩ := by
  classical
  intro k
  induction k with
  | zero => intro _; simp [TraceNetwork.run]
  | succ k ih =>
    intro hk
    rw [TraceNetwork.run, ih (by omega)]
    have hv : (.inl (v k) : ExposedVertex inside active) ∉
        (Finset.range k).image (fun j ↦ Sum.inl (v j)) := by
      intro hh
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hh
      exact hsimple j k (Finset.mem_range.mp hj) (by omega) (Sum.inl.inj he)
    have hf : (portTrace ω).trace.freshHead
        ⟨d k, (Finset.range k).image (fun j ↦ Sum.inl (v j))⟩ = some (.inl (v k)) := by
      unfold TraceNetwork.freshHead
      change Option.filter (fun a ↦ decide (a ∉ (Finset.range k).image (fun j ↦ Sum.inl (v j))))
        (activeHead ω (d k)) = _
      rw [show activeHead ω (d k) = some (.inl (v k)) from by simp [activeHead, hhead k (by omega)]]
      simp only [Option.filter_some, decide_eq_true_eq, hv, not_false_eq_true, ite_true]
    simp only [TraceNetwork.step, TraceNetwork.advance, chosenColor, hf, Option.elim]
    change (⟨actualForward ω (d k) (color (.inl (v k))), _⟩ :
      TraceNetwork.State (ExposedVertex inside active) (Incidence (Wires inside active ω))) = _
    rw [hforward k (by omega), Finset.range_add_one, Finset.image_insert]

/-- A physical simple active passage and its two boundary wires give the
two full fixed-start traversals. The reverse registration is computed by
the old directions of the same named wires and uses the same completion. -/
noncomputable def physicalResponseArc_of_traversal (ω : Config) (color : ExposedVertex inside active → Fin 3)
    (d : ℕ → Incidence (Wires inside active ω)) (v : ℕ → ↥(inside ∩ active)) (n : ℕ)
    (hhead : ∀ k ≤ n, (exterior ω).arrive (d k) = .inl (v k))
    (hforward : ∀ k ≤ n, actualForward ω (d k) (color (.inl (v k))) = d (k+1))
    (hsimple : ∀ i j, i < j → j ≤ n → v i ≠ v j) :
    PhysicalResponseArc ω color := by
  let rev (k : ℕ) := Exterior.reverseDart (d (n + 1 - k))
  let vr (k : ℕ) := v (n-k)
  have hrevHead (k : ℕ) (hk : k ≤ n) : (exterior ω).arrive (rev k) = .inl (vr k) := by
    dsimp only [rev]
    rw [Exterior.arrive_reverse, show n + 1 - k = (n-k) + 1 by omega,
      ← hforward (n-k) (by omega)]
    exact physicalForward_depart ω (hhead _ (by omega)) _
  have hrevForward (k : ℕ) (hk : k < n) :
      actualForward ω (rev k) (color (.inl (vr k))) = rev (k + 1) := by
    dsimp only [rev, vr]
    rw [show n + 1 - k = (n-k) + 1 by omega, show n + 1 - (k+1) = n-k by omega,
      ← hforward (n-k) (by omega)]
    exact physicalForward_reverse ω (hhead _ (by omega)) _
  have hrevSimple (i j : ℕ) (hij : i < j) (hj : j ≤ n) : vr i ≠ vr j :=
    (hsimple (n-j) (n-i) (by omega) (by omega)).symm
  have hleft (k : ℕ) (hk : k ≤ n) : responseArrival ω (d 0) color k = .inl (v k) := by
    rw [responseArrival, responseRun_eq_of_simple ω color d v n hhead
      (fun j hj ↦ hforward j hj.le) hsimple k hk]
    exact hhead k hk
  have hright (k : ℕ) (hk : k ≤ n) : responseArrival ω (rev 0) color k = .inl (vr k) := by
    rw [responseArrival, responseRun_eq_of_simple ω color rev vr n hrevHead hrevForward hrevSimple k hk]
    exact hrevHead k hk
  refine ⟨d 0, rev 0, n, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhead 0 (by omega)]
    rfl
  · rw [hrevHead 0 (by omega)]
    rfl
  · rw [hleft n le_rfl, hrevHead 0 (by omega)]
    simp [vr]
  · rw [hright n le_rfl, hhead 0 (by omega)]
    simp [vr]
  · intro j hj
    rw [hleft j hj, hright (n-j) (Nat.sub_le _ _)]
    simp [vr, Nat.sub_sub_self hj]

end Lorentz.Transport

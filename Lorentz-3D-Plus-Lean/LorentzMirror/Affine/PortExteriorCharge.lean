import LorentzMirror.Affine.RegisteredTrailGraph
import LorentzMirror.Affine.ExteriorNormalized
import LorentzMirror.Affine.AdaptiveExteriorFibre

open scoped Classical ENNReal

namespace LorentzMirror.Affine.Raw

open Moments MeasureTheory

variable {d : ℕ} (V : CutVolume d) (ω : Environment d) (erased : Finset (Site d))

/-- Once every registered port pair has its certified physical route,
an extra route can only use two dangling ports. This identifies the
port-level success test with the selector already used by the forcing
and same-path multiplicity estimates. -/
theorem selectedExteriorPorts_eq_dangling (registered allowed : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω erased a b) :
    selectedExteriorPorts V ω erased (fun a b => allowed a b ∧ ¬registered a b) =
      selectedDangling V ω erased (fun a => ∃ b, registered a b) allowed := by
  unfold selectedExteriorPorts selectedDangling
  congr 1
  ext xy
  obtain ⟨x,y⟩ := xy
  simp only [mem_danglingPairs, Finset.mem_filter]
  change ((x,y) ∈ exteriorPairs V ω erased (fun _ _ => True) ∧
      allowed x y ∧ ¬registered x y) ↔
    (¬ ∃ b, registered x b) ∧ (¬ ∃ b, registered y b) ∧ allowed x y ∧ ErasedRoute V ω erased x y
  constructor
  · rintro ⟨hpair, ha, hn⟩
    have he : ErasedRoute V ω erased x y := (Finset.mem_filter.mp hpair).2.2.2.2
    refine ⟨?_, ?_, ha, he⟩
    · rintro ⟨z, hz⟩
      exact hn (he.endpoint_unique V (hcert x z hz) ▸ hz)
    · rintro ⟨z, hz⟩
      have he' := (he.reverse V).endpoint_unique V (hcert y z hz)
      exact hn (hsym _ _ (he' ▸ hz))
  · rintro ⟨hx, _, ha, he⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha, fun h => hx ⟨y,h⟩⟩
    exact ⟨he.departure_mem_window V ω erased,
      (he.reverse V).departure_mem_window V ω erased, trivial, he⟩

/-- The actual selected port witness in one connected registered window
forces a physical circuit with the original walk-length budget. -/
theorem portExterior_circuit_of_tree_walk (registered allowed : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω erased a b)
    {x y : V.PortAt}
    (h : selectedExteriorPorts V ω erased (fun a b => allowed a b ∧ ¬registered a b) = some (x,y))
    (w : (interiorGraph V ω erased (fun a => ∃ b, registered a b)).Walk x.1 y.1) :
    ∃ n ≤ w.length + 1, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
      (C.sites i, C.leave i) = y := by
  rw [selectedExteriorPorts_eq_dangling V ω erased registered allowed hsym hcert] at h
  exact selectedDangling_circuit h w

/-- The realized cross-window selector charges the same labelled endpoint
pair used in the normalized cross-window estimate. For a fixed sampled
face the conditions concern the actual sampled endpoint and its two
bounded discovery walks, and preserve diagonal pairs. -/
theorem crossWindowLink_of_portExterior (core region : Finset (Site d))
    (registered allowed : V.PortAt → V.PortAt → Prop)
    (hsym : ∀ a b, registered a b → registered b a)
    (hcert : ∀ a b, registered a b → ErasedRoute V ω erased a b)
    {axis : Fin d} {plane : ℤ} (r t : FaceRoot V axis plane) (k : ℕ)
    {x y : V.PortAt}
    (h : selectedExteriorPorts V ω erased (fun a b => allowed a b ∧ ¬registered a b) = some (x,y))
    (hx : x.1.val ∈ core) (hy : y.1.val ∈ core) (ha : V.Active ω (.inl x))
    (hxr : x.1.val ∈ region) (hyr : y.1.val ∈ region)
    (hr : r.endpoint₁.1 ∈ treeBall (ω := ω) (erased := erased) (fun a => ∃ b, registered a b) x.1 k ∨
      r.endpoint₂.1 ∈ treeBall (ω := ω) (erased := erased) (fun a => ∃ b, registered a b) x.1 k)
    (ht : t.endpoint₁.1 ∈ treeBall (ω := ω) (erased := erased) (fun a => ∃ b, registered a b) y.1 k ∨
      t.endpoint₂.1 ∈ treeBall (ω := ω) (erased := erased) (fun a => ∃ b, registered a b) y.1 k) :
    CrossWindowLink (ω := ω) (erased := erased) (core := core) (fun a => ∃ b, registered a b) region k r t := by
  rw [selectedExteriorPorts_eq_dangling V ω erased registered allowed hsym hcert] at h
  obtain ⟨hnx, hny, _, he⟩ := selectedDangling_sound h
  exact ⟨x,y,he,hnx,hny,hx,hy,ha,hxr,hyr,hr,ht⟩

/-- The adaptive report event for a selected extra route whose endpoints
are joined by a short registered walk. The walk and all registrations may
depend on the entire stopped transcript and the frozen exterior. -/
noncomputable def adaptivePortSelfLink (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (cell : Finset (Site d)) (L : ℕ)
    (register allowed : (Site d → Bool × Matching d) → V.PortAt → V.PortAt → Prop) :
    Set (Site d → Bool × Matching d) :=
  {η |
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let E := transcriptErased cutoff s flags
    let field := fun x => (η x).2
    transcriptFootprint cutoff s flags ⊆ V.sites ∧ (∀ x ∈ E, (η x).1 = true) ∧
    (∀ a b, register η a b → register η b a) ∧
    (∀ a b, register η a b → ErasedRoute V field E a b) ∧
    ∃ x y : V.PortAt,
      selectedExteriorPorts V field E (fun a b => allowed η a b ∧ ¬register η a b) = some (x,y) ∧
      y.1.val ∈ cell ∧
      ∃ w : (interiorGraph V field E (fun a => ∃ b, register η a b)).Walk x.1 y.1,
        w.length + 1 ≤ L}

/-- Charge the port-level same-window failure to the actual defect event,
with the exact exponential factor and no independence of the witness. -/
theorem adaptivePortSelfLink_charge (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d)
    (K : ℕ) (hc : 1 < cutoff) (cell : Finset (Site d)) (L : ℕ)
    (register allowed : (Site d → Bool × Matching d) → V.PortAt → V.PortAt → Prop)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (adaptivePortSelfLink V cutoff lo₁ lo₂ normal K hc cell L register allowed) ≤ μ (windowDefect V cell) := by
  intro μ
  have hsub : adaptivePortSelfLink V cutoff lo₁ lo₂ normal K hc cell L register allowed ⊆
      adaptiveForceable V cutoff lo₁ lo₂ normal K hc cell L := by
    intro η h
    obtain ⟨hfit, hmarks, hsym, hcert, x, y, hsel, hy, w, hw⟩ := h
    obtain ⟨n, hn, C, i, hi⟩ :=
      portExterior_circuit_of_tree_walk V _ _ _ _ hsym hcert hsel w
    have hi' := congrArg (fun p : V.PortAt => p.1.val) hi
    exact ⟨hfit, hmarks, n, hn.trans hw, C, i, by rwa [hi']⟩
  exact (mul_le_mul' le_rfl (measure_mono hsub)).trans
    (adaptiveForceable_charge V cutoff lo₁ lo₂ normal K hc cell L hp hp1)

end LorentzMirror.Affine.Raw

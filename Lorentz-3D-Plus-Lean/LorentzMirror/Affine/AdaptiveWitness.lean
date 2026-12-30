import LorentzMirror.Affine.RawFootprintBound
import LorentzMirror.Affine.ExteriorNormalized

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

def registeredTranscriptPorts (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (flags : List Bool) (x : V.PortAt) : Prop :=
  let s := initial lo₁ lo₂ normal K
  transcriptChildPorts cutoff s K flags V x ∨
    ∃ lo, (lo = lo₁ ∨ lo = lo₂) ∧ ∃ upper, transcriptMidpointPort cutoff s K flags lo normal upper x

theorem verified_midpoint_registry (V : CutVolume d) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (η : Site d → Bool × Matching d)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d)
    (lo : Site d) (hlo : lo = lo₁ ∨ lo = lo₂) :
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let E := transcriptErased cutoff s flags
    let reg := registeredTranscriptPorts V cutoff lo₁ lo₂ normal K flags
    Intact V (transcriptFootprint cutoff s flags) →
    (replay cutoff s flags).failed = false →
    ∃ root : FaceRoot V normal (lo normal),
      root.bond = lo ∧ reg root.endpoint₁ ∧ reg root.endpoint₂ ∧
      ErasedRoute V (fun x => (η x).2) E root.endpoint₁ root.endpoint₂ := by
  dsimp only
  let s := initial lo₁ lo₂ normal K
  let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
  intro hintact hsucc
  obtain ⟨r, hr, _, _, _, _, ha, hb, he⟩ :=
    physical_midpoint_root V cutoff lo₁ lo₂ normal K hc flags η hfield
      (stoppedTranscript_report _ _ _ _ _ _ _) hintact (stoppedTranscript_stops _ _ _ _ _ _ _) hsucc lo hlo
  exact ⟨r, hr, Or.inr ⟨lo, hlo, false, ha⟩, Or.inr ⟨lo, hlo, true, hb⟩, he⟩

theorem interiorGraph_congr {V : CutVolume d} {erased : Finset (Site d)} {ω ζ : Environment d}
    {reg : V.PortAt → Prop} (h : ∀ x ∈ V.sites, x ∉ erased → ω x = ζ x) :
    interiorGraph V ω erased reg = interiorGraph V ζ erased reg := by
  ext a b
  simp only [interiorGraph, ErasedRoute.congr h]

/-- A vertex is near this face root if it has a registered walk of
length at most K from one of the two exact midpoint marks. -/
def NearMidpoint {V : CutVolume d} {axis : Fin d} {plane : ℤ}
    (G : SimpleGraph (VolumeSite V)) (K : ℕ) (r : FaceRoot V axis plane) (x : VolumeSite V) : Prop :=
  (∃ w : G.Walk r.endpoint₁.1 x, w.length ≤ K) ∨
  (∃ w : G.Walk r.endpoint₂.1 x, w.length ≤ K)

theorem midpoint_self_link_circuit {V : CutVolume d} {erased : Finset (Site d)}
    {ω : Environment d} {reg : V.PortAt → Prop} {axis : Fin d} {plane : ℤ}
    (r : FaceRoot V axis plane) (K : ℕ)
    (hreg₁ : reg r.endpoint₁) (hreg₂ : reg r.endpoint₂)
    (hcentral : ErasedRoute V ω erased r.endpoint₁ r.endpoint₂) {x y : V.PortAt}
    (hleft : NearMidpoint (interiorGraph V ω erased reg) K r x.1)
    (hright : NearMidpoint (interiorGraph V ω erased reg) K r y.1)
    (hx : ¬reg x) (hy : ¬reg y) (hout : ErasedRoute V ω erased y x) :
    ∃ n ≤ 2 * K + 2, ∃ C : ExteriorCircuit V ω erased n, ∃ i : Fin n,
      (C.sites i, C.leave i) = y := by
  let G := interiorGraph V ω erased reg
  have hjoin {x y : VolumeSite V} (a b : V.PortAt)
      (ha : reg a) (hb : reg b) (he : ErasedRoute V ω erased a b)
      (u : G.Walk a.1 x) (v : G.Walk b.1 y) (hu : u.length ≤ K) (hv : v.length ≤ K) :
      ∃ w : G.Walk x y, w.length ≤ 2 * K + 1 := by
    by_cases h : a.1 = b.1
    · use u.reverse.append (v.copy h.symm rfl)
      simp [SimpleGraph.Walk.length_append]
      omega
    · have hstep : G.Adj a.1 b.1 := ⟨h, a.2, b.2, ha, hb, he⟩
      use (u.reverse.concat hstep).append v
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_reverse]
      omega
  obtain ⟨w, hw⟩ : ∃ w : G.Walk x.1 y.1, w.length ≤ 2 * K + 1 := by
    rcases hleft with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases hright with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨u.reverse.append v, by simp [SimpleGraph.Walk.length_append]; omega⟩
    · exact hjoin _ _ hreg₁ hreg₂ hcentral u v hu hv
    · exact hjoin _ _ hreg₂ hreg₁ (hcentral.reverse V) u v hu hv
    · exact ⟨u.reverse.append v, by simp [SimpleGraph.Walk.length_append]; omega⟩
  obtain ⟨n, hn, C, i, hi⟩ := circuit_of_tree_walk w hx hy hout
  exact ⟨n, hn.trans (Nat.succ_le_succ hw), C, i, hi⟩

/-- Turn a selected physical self-link of a completed midpoint window
into a chargeable sample of the actual adaptive exterior experiment. -/
theorem witnessed_adaptive_self_link {V : CutVolume d} {cutoff K : ℕ}
    {lo₁ lo₂ : Site d} {normal : Fin d} (hc : 1 < cutoff)
    (η : Site d → Bool × Matching d) (window : Finset (Site d))
    (lo : Site d) (hlo : lo = lo₁ ∨ lo = lo₂)
    (hfield : ∀ x, (η x).1 = false → (η x).2 = Matching.straight d) :
    let s := initial lo₁ lo₂ normal K
    let flags := stoppedTranscript cutoff lo₁ lo₂ normal K hc (fun x => (η x).1)
    let E := transcriptErased cutoff s flags
    let reg := registeredTranscriptPorts V cutoff lo₁ lo₂ normal K flags
    let G := interiorGraph V (fun x => (η x).2) E reg
    Intact V (transcriptFootprint cutoff s flags) →
    (replay cutoff s flags).failed = false →
    (∀ r : FaceRoot V normal (lo normal), r.bond = lo →
      reg r.endpoint₁ → reg r.endpoint₂ →
      ErasedRoute V (fun x => (η x).2) E r.endpoint₁ r.endpoint₂ →
      ∃ x y : V.PortAt, y.1.val ∈ window ∧ NearMidpoint G K r x.1 ∧ NearMidpoint G K r y.1 ∧
        ¬reg x ∧ ¬reg y ∧ ErasedRoute V (fun z => (η z).2) E y x) →
    η ∈ adaptiveForceable V cutoff lo₁ lo₂ normal K hc window (2 * K + 2) := by
  dsimp only
  intro hi hsuccess hw
  obtain ⟨r, hr, hreg₁, hreg₂, hcentral⟩ :=
    verified_midpoint_registry V cutoff lo₁ lo₂ normal K hc η hfield lo hlo hi hsuccess
  obtain ⟨x, y, hy, hxnear, hynear, hx, hyreg, he⟩ := hw r hr hreg₁ hreg₂ hcentral
  obtain ⟨n, hn, C, i, hCi⟩ :=
    midpoint_self_link_circuit r K hreg₁ hreg₂ hcentral hxnear hynear hx hyreg he
  refine ⟨fun x h => (hi x h).choose, erased_marks_of_physical ?_ (stoppedTranscript_report _ _ _ _ _ _ _),
    n, hn, C, i, ?_⟩
  · simp [initial]
  · have h := congrArg (fun p : V.PortAt => p.1.val) hCi
    exact h.symm ▸ hy

/-- Actual adaptive self-link reports are bounded by the retained-cell
defect estimate even though the erased set varies from report to report. -/
theorem adaptive_forceable_retained_mass (V : CutVolume d) {B : ℕ} {corner : Site d}
    (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ) (hc : 1 < cutoff)
    (corners : Finset (Site d)) (hcell : ∀ c ∈ corners, CutVolume.cellSites c B ⊆ V.sites)
    (hcorner : corner ∈ corners) (cap : ℕ) (L : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (G : Set (Site d → Bool × Matching d)) (hG : MeasurableSet G)
    (hcap : ∀ η ∈ G, ∀ line ∈ incompleteLines (fun x => (η x).2) (hcell corner hcorner),
      (markedLineSites (fun x => (η x).1) line corner).card ≤ cap) :
    let μ := Retention.markedEnvironmentLaw d p
    ENNReal.ofReal ((1 / (2 * (d : ℝ) - 1)) ^ L) *
      μ (adaptiveForceable V cutoff lo₁ lo₂ normal K hc (CutVolume.cellSites corner B) L) ≤
      (∫⁻ η in G, ((incompleteLines (fun x => (η x).2) (hcell corner hcorner)).card : ℝ≥0∞) *
        (cap : ℝ≥0∞) ∂μ) + μ Gᶜ :=
  (adaptiveForceable_charge V cutoff lo₁ lo₂ normal K hc _ L hp hp1).trans
    (retained_window_defect_measure V corners hcell hcorner normal cap p G hG hcap)

end LorentzMirror.Affine.Raw

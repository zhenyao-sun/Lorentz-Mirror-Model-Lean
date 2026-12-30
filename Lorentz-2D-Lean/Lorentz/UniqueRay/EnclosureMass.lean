module

public import Lorentz.UniqueRay.ClosedIndex

@[expose] public section

namespace Lorentz.UniqueRay

open Filter MeasureTheory Geometry
open scoped Classical ENNReal Topology

def RemoteOddInterval (e : Dart) (face : Vertex) (r : ℕ) : Set Config :=
  {ω | ¬ Periodic ω e ∧ ∃ (i : ℤ) (n : ℕ),
    (orbit ω e i).tail = (orbit ω e (i + n)).tail ∧
    Disjoint (walkVertices (orbitWalk ω e i n)) (square 0 r) ∧
    eastRayIndex (orbitWalk ω e i n) face ≠ 0}

def RemoteOddCircuit (face : Vertex) (r : ℕ) : Set Config :=
  {ω | ∃ (d : Dart) (n : ℕ), orbit ω d (n : ℤ) = d ∧
    Disjoint (walkVertices (orbitWalk ω d 0 n)) (square 0 r) ∧
    eastRayIndex (orbitWalk ω d 0 n) face ≠ 0}

def AnnularOddCircuit (face : Vertex) (r R : ℕ) : Set Config :=
  {ω | ∃ (d : Dart) (n : ℕ), orbit ω d (n : ℤ) = d ∧
    Disjoint (walkVertices (orbitWalk ω d 0 n)) (square 0 r) ∧
    walkVertices (orbitWalk ω d 0 n) ⊆ square 0 R ∧
    eastRayIndex (orbitWalk ω d 0 n) face ≠ 0}

private theorem measurableSet_orbitWalk_eq (e : Dart) (i : ℤ) (n : ℕ) (l : List Dart) :
    MeasurableSet {ω | orbitWalk ω e i n = l} := by
  unfold orbitWalk
  generalize List.range n = indices
  induction indices generalizing l with
  | nil => by_cases h : l = [] <;> simp [h]
  | cons j rest ih =>
    cases l with
    | nil => simp
    | cons d ds =>
      simpa only [List.map_cons, List.cons.injEq, Set.ofPred_and] using
        (measurableSet_eq_fun (measurable_orbit e (i + j)) measurable_const).inter (ih ds)

theorem measurableSet_remoteOddInterval (e : Dart) (f : Vertex) (r : ℕ) :
    MeasurableSet (RemoteOddInterval e f r) := by
  have he : RemoteOddInterval e f r = {ω | Periodic ω e}ᶜ ∩
      ⋃ i : ℤ, ⋃ n : ℕ, ⋃ l : List Dart,
        {ω | (orbit ω e i).tail = (orbit ω e (i + n)).tail} ∩
        ({ω | orbitWalk ω e i n = l} ∩
          {ω : Config | Disjoint (walkVertices l) (square 0 r) ∧ eastRayIndex l f ≠ 0}) := by
    ext ω
    simp only [RemoteOddInterval, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨he, i, n, h, hd, hp⟩
      exact ⟨he, i, n, _, h, rfl, hd, hp⟩
    · rintro ⟨he, i, n, l, h, rfl, hd, hp⟩
      exact ⟨he, i, n, h, hd, hp⟩
  rw [he]
  refine (measurableSet_periodic _).compl.inter (MeasurableSet.iUnion fun i ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun l ↦ ?_)
  have htail (t : ℤ) := (measurable_of_countable Dart.tail).comp (measurable_orbit e t)
  exact (measurableSet_eq_fun (htail i) (htail (i + n))).inter
    ((measurableSet_orbitWalk_eq e i n l).inter
      (by by_cases h : Disjoint (walkVertices l) (square 0 r) ∧ eastRayIndex l f ≠ 0 <;> simp [h]))

/-- Remote closed intervals of a fixed surviving ray have vanishing
odd-index probability, including walks that revisit vertices. -/
theorem LastRayHypotheses.tendsto_measure_remoteOddInterval {q : ℝ} {hq : 0 < q ∧ q < 1}
    (h : LastRayHypotheses q hq) (e : Dart) (face : Vertex) :
    Tendsto (fun r ↦ iidLaw q hq (RemoteOddInterval e face r)) atTop (𝓝 0) := by
  have hmono : Antitone (RemoteOddInterval e face) := by
    intro r t hrt ω hω
    obtain ⟨he, i, n, hclose, hDis, hOdd⟩ := hω
    refine ⟨he, i, n, hclose, hDis.mono_right ?_, hOdd⟩
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square] at hx ⊢
    omega
  have hnull : iidLaw q hq (⋂ r, RemoteOddInterval e face r) = 0 := by
    have hAE : ∀ᵐ ω ∂iidLaw q hq, ω ∉ ⋂ r, RemoteOddInterval e face r := by
      filter_upwards [h.ae_remote_orbitWalk_index_zero e face] with ω hω hall
      have he := (Set.mem_iInter.mp hall 0).1
      obtain ⟨r, hr⟩ := hω he
      obtain ⟨_, i, n, hclose, hDis, hOdd⟩ := Set.mem_iInter.mp hall r
      exact hOdd (hr i n hclose hDis)
    have hz := ae_iff.mp hAE
    have he : {ω | ¬ ω ∉ ⋂ r, RemoteOddInterval e face r} = ⋂ r, RemoteOddInterval e face r := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_not]
    rwa [he] at hz
  have hlim := tendsto_measure_iInter_atTop (μ := iidLaw q hq)
    (fun r ↦ (measurableSet_remoteOddInterval e face r).nullMeasurableSet)
    hmono ⟨0, measure_ne_top _ _⟩
  simpa [hnull, Function.comp_def] using hlim

theorem remoteOddCircuit_eq_iUnion (face : Vertex) (r : ℕ) :
    RemoteOddCircuit face r = ⋃ R : ℕ, AnnularOddCircuit face r R := by
  ext ω
  constructor
  · rintro ⟨d, n, hc, hd, ho⟩
    let vertices := walkVertices (orbitWalk ω d 0 n)
    let R := vertices.sup fun x ↦ (Geometry.supRadius 0 x).toNat
    refine Set.mem_iUnion.mpr ⟨R, d, n, hc, hd, ?_, ho⟩
    intro x hx
    rw [← Geometry.supRadius_le_iff_mem_square]
    have hle : (Geometry.supRadius 0 x).toNat ≤ R :=
      Finset.le_sup (f := fun x ↦ (Geometry.supRadius 0 x).toNat) hx
    omega
  · intro h
    obtain ⟨R, d, n, hc, hd, _, ho⟩ := Set.mem_iUnion.mp h
    exact ⟨d, n, hc, hd, ho⟩

/-- Probability reduction for the enclosure step. The input is a
sectional insertion estimate with a fixed error tolerance and a
finite multiplier uniform in both annulus radii. -/
theorem LastRayHypotheses.ae_no_unbounded_enclosingCircuits_of_insertion {q : ℝ}
    {hq : 0 < q ∧ q < 1} (h : LastRayHypotheses q hq) (e : Dart) (f : Vertex)
    (hinsert : ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ≥0∞) (rMin : ℕ), C ≠ ∞ ∧
      ∀ r ≥ rMin, ∀ R : ℕ, iidLaw q hq ({ω | Periodic ω e}ᶜ ∩ AnnularOddCircuit f r R) ≤
        ENNReal.ofReal ε + C * iidLaw q hq (RemoteOddInterval e f r)) :
    ∀ᵐ ω ∂iidLaw q hq, ¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r := by
  let μ := iidLaw q hq
  let bad := {ω | Periodic ω e}ᶜ ∩ ⋂ r, RemoteOddCircuit f r
  have hcut (ε : ℝ) (hε : 0 < ε) : μ bad ≤ ENNReal.ofReal (ε + ε) := by
    obtain ⟨C, rMin, hC, hb⟩ := hinsert ε hε
    have hLim := h.tendsto_measure_remoteOddInterval e f
    have hMul := (ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp hLim
    have hMul' : Tendsto (fun r ↦ C * μ (RemoteOddInterval e f r)) atTop (𝓝 0) := by
      simpa [Function.comp_def, μ] using hMul
    obtain ⟨r, hrMin, hr⟩ := ((eventually_ge_atTop rMin).and
      (hMul'.eventually_lt_const (ENNReal.ofReal_pos.mpr hε))).exists
    let A (R : ℕ) := {ω | Periodic ω e}ᶜ ∩ AnnularOddCircuit f r R
    have hmono : Monotone A := by
      intro R T hRT ω hω
      obtain ⟨he, d, n, hcl, hDis, hIn, ho⟩ := hω
      refine ⟨he, d, n, hcl, hDis, ?_, ho⟩
      intro x hx
      have hv := hIn hx
      rw [← Geometry.supRadius_le_iff_mem_square] at hv ⊢
      omega
    have hSub : bad ⊆ ⋃ R, A R := by
      rintro ω ⟨he, hAll⟩
      have ha := Set.mem_iInter.mp hAll r
      rw [remoteOddCircuit_eq_iUnion] at ha
      obtain ⟨R, ha⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨R, he, ha⟩
    refine (measure_mono hSub).trans ?_
    rw [hmono.measure_iUnion]
    apply iSup_le
    intro R
    exact (hb r hrMin R).trans (by rw [ENNReal.ofReal_add hε.le hε.le]; exact add_le_add le_rfl hr.le)
  have hNull : μ bad = 0 := by
    by_contra hne
    have hp := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hh := hcut ((μ bad).toReal / 4) (by positivity)
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rw [ENNReal.toReal_ofReal (by positivity)] at hh'
    linarith
  apply ae_iff.mpr
  have he : {ω | ¬ (¬ Periodic ω e → ω ∉ ⋂ r : ℕ, RemoteOddCircuit f r)} = bad := by
    ext ω
    simp [bad]
  rwa [he]


theorem measurableSet_annularOddCircuit (f : Vertex) (r R : ℕ) :
    MeasurableSet (AnnularOddCircuit f r R) := by
  have he : AnnularOddCircuit f r R = ⋃ d : Dart, ⋃ n : ℕ, ⋃ l : List Dart,
      {ω | orbit ω d (n : ℤ) = d} ∩ ({ω | orbitWalk ω d 0 n = l} ∩
        {ω : Config | Disjoint (walkVertices l) (square 0 r) ∧
          walkVertices l ⊆ square 0 R ∧ eastRayIndex l f ≠ 0}) := by
    ext ω
    simp only [AnnularOddCircuit, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨d, n, hd, hOut, hIn, hOdd⟩
      exact ⟨d, n, _, hd, rfl, hOut, hIn, hOdd⟩
    · rintro ⟨d, n, _, hd, rfl, hOut, hIn, hOdd⟩
      exact ⟨d, n, hd, hOut, hIn, hOdd⟩
  rw [he]
  exact MeasurableSet.iUnion fun d ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun l ↦
    (measurableSet_eq_fun (measurable_orbit d n) measurable_const).inter
      ((measurableSet_orbitWalk_eq d 0 n l).inter
        (by by_cases h : Disjoint (walkVertices l) (square 0 r) ∧
          walkVertices l ⊆ square 0 R ∧ eastRayIndex l f ≠ 0 <;> simp [h]))

end Lorentz.UniqueRay

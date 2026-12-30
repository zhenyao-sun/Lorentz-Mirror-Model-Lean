import LorentzMirror.Affine.AdaptiveExteriorFibre
import LorentzMirror.Moments.FiniteMoments
import Mathlib.Data.Int.Interval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace LorentzMirror.Affine.Raw

open Moments

variable {d : ℕ}

def Nearby (a x : Site d) (R : ℕ) : Prop :=
  ∀ i, |x i - a i| ≤ (R : ℤ)

theorem Nearby.mono {a x : Site d} {R S : ℕ} (h : Nearby a x R) (hRS : R ≤ S) :
    Nearby a x S := fun i => (h i).trans (by exact_mod_cast hRS)

theorem nearby_reach_ray {a x : Site d} (v : Port d) (n R : ℕ) (h : Nearby a x R) :
    Nearby a (raySite x v n) (R + n) := by
  intro i
  have hi := abs_le.mp (h i)
  apply abs_le.mpr
  simp only [raySite, Nat.cast_add]
  split
  · split <;> omega
  · omega

theorem nearby_displacement (a : Site d) (v : Port d) : Nearby a (a + v.displacement) 1 := by
  intro i
  by_cases hi : i = v.1
  · cases h : v.2 <;> norm_num [Port.displacement, hi, h]
  · norm_num [Port.displacement, hi]

def BoundedQueue (lo₁ lo₂ : Site d) (K cutoff : ℕ) (s : SearchState d) : Prop :=
  WithinCutoff cutoff s.pending ∧
    (∀ t ∈ s.pending, t.depth ≤ K ∧ ∃ a, (a = lo₁ ∨ a = lo₂) ∧
      Nearby a t.anchor ((K - t.depth) * cutoff + 1)) ∧
    ∀ x ∈ s.discoveries, ∃ a, (a = lo₁ ∨ a = lo₂) ∧ Nearby a x ((K + 1) * cutoff + 1)

theorem boundedQueue_site {lo₁ lo₂ : Site d} {K cutoff : ℕ} {s : SearchState d}
    (h : BoundedQueue lo₁ lo₂ K cutoff s) {t : RayTask d} (ht : t ∈ s.pending) :
    ∃ a, (a = lo₁ ∨ a = lo₂) ∧ Nearby a t.site ((K + 1) * cutoff + 1) := by
  obtain ⟨_, a, ha, hd⟩ := h.2.1 _ ht
  have hcut := h.1 t ht
  refine ⟨a, ha, (nearby_reach_ray t.direction t.distance _ hd).mono ?_⟩
  have hmul := Nat.mul_le_mul_right cutoff (Nat.sub_le K t.depth)
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem boundedQueue_step {lo₁ lo₂ : Site d} {K cutoff : ℕ}
    (hc : 1 < cutoff) (s : SearchState d) (b : Bool) (h : BoundedQueue lo₁ lo₂ K cutoff s) :
    BoundedQueue lo₁ lo₂ K cutoff (recordFlag cutoff s b) := by
  refine ⟨recordFlag_withinCutoff cutoff hc s b h.1, ?_, ?_⟩
  · intro q hq
    cases hp : s.pending with
    | nil => simp [recordFlag, hp] at hq
    | cons t ts =>
      have hhead := h.2.1 t (by rw [hp]; exact List.mem_cons_self)
      have hrest (r : RayTask d) (hr : r ∈ ts) :=
        h.2.1 r (by rw [hp]; exact List.mem_cons_of_mem _ hr)
      cases b
      · by_cases hb : t.distance + 1 ≥ cutoff
        · simp [recordFlag, hp, hb] at hq
        · simp only [recordFlag, hp, Bool.false_eq_true, ite_false, ite_eq_right hb] at hq
          rcases List.mem_cons.mp hq with rfl | hr
          · exact hhead
          · exact hrest q hr
      · by_cases hb : conflicts t s
        · simp [recordFlag, hp, hb] at hq
        · simp only [recordFlag, hp, ite_true, ite_eq_right hb] at hq
          rcases List.mem_append.mp hq with hq | hq
          · exact hrest q hq
          · obtain ⟨hK, a, ha, hd⟩ := hhead
            have hcut := h.1 t (by rw [hp]; exact List.mem_cons_self)
            cases hdep : t.depth with
            | zero => simp [RayTask.children, hdep] at hq
            | succ n =>
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp (by simpa only [RayTask.children, hdep] using hq)
              refine ⟨by change n ≤ K; omega, a, ha, ?_⟩
              change Nearby a t.site ((K - n) * cutoff + 1)
              apply (nearby_reach_ray t.direction t.distance _ hd).mono
              have hstep : K - n = (K - t.depth) + 1 := by omega
              rw [hstep, Nat.add_mul, Nat.one_mul]
              omega
  · intro x hx
    cases hp : s.pending with
    | nil => exact h.2.2 _ (by simpa [recordFlag, hp] using hx)
    | cons t ts =>
      cases b
      · by_cases he : t.distance + 1 ≥ cutoff <;>
          exact h.2.2 _ (by simpa [recordFlag, hp, he] using hx)
      · by_cases he : conflicts t s
        · exact h.2.2 _ (by simpa [recordFlag, hp, he] using hx)
        · simp only [recordFlag, hp, ite_true, ite_eq_right he, List.mem_append] at hx
          rcases hx with hx | hx
          · exact h.2.2 _ hx
          · obtain rfl := List.mem_singleton.mp hx
            exact boundedQueue_site h (by rw [hp]; exact List.mem_cons_self)

theorem boundedQueue_replay {lo₁ lo₂ : Site d} {K cutoff : ℕ}
    (hc : 1 < cutoff) (s : SearchState d) (h : List Bool) (hs : BoundedQueue lo₁ lo₂ K cutoff s) :
    BoundedQueue lo₁ lo₂ K cutoff (replay cutoff s h) := by
  induction h generalizing s with
  | nil => exact hs
  | cons b h ih => exact ih _ (boundedQueue_step hc s b hs)

theorem boundedQueue_initial (lo₁ lo₂ : Site d) (normal : Fin d) (K cutoff : ℕ)
    (hc : 1 < cutoff) : BoundedQueue lo₁ lo₂ K cutoff (initial lo₁ lo₂ normal K) := by
  refine ⟨?_, ?_, by simp [initial]⟩
  · intro t ht
    rw [(initial_task_data lo₁ lo₂ normal K ht).2]
    omega
  · intro t ht
    simp [initial] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, lo₁, Or.inl rfl, by simp [Nearby]⟩
    · exact ⟨le_rfl, lo₁, Or.inl rfl, by simpa using nearby_displacement lo₁ (normal, true)⟩
    · exact ⟨le_rfl, lo₂, Or.inr rfl, by simp [Nearby]⟩
    · exact ⟨le_rfl, lo₂, Or.inr rfl, by simpa using nearby_displacement lo₂ (normal, true)⟩

/-- Finite max-norm box given by all integer offset tuples. -/
def inspectionBox (a : Site d) (R : ℕ) : Finset (Site d) :=
  Finset.univ.image fun t : Fin d → Fin (2 * R + 1) => fun i => a i + (t i : ℤ) - R

theorem mem_inspectionBox {a x : Site d} {R : ℕ} : x ∈ inspectionBox a R ↔ Nearby a x R := by
  constructor
  · rintro hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    intro i
    have ht : ((t i).val : ℤ) < (2 * R + 1 : ℕ) := by exact_mod_cast (t i).isLt
    change |a i + (t i : ℤ) - R - a i| ≤ (R : ℤ)
    apply abs_le.mpr
    omega
  · intro hx
    let t (i : Fin d) : Fin (2 * R + 1) :=
      ⟨(x i - a i + R).toNat, by have hi := abs_le.mp (hx i); omega⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
    ext i
    have hi := abs_le.mp (hx i)
    change a i + ((x i - a i + R).toNat : ℤ) - R = x i
    omega

theorem inspectionBox_card (a : Site d) (R : ℕ) :
    (inspectionBox a R).card ≤ (2 * R + 1)^d := by
  exact Finset.card_image_le.trans_eq (by simp)

def inspectionRegion (lo₁ lo₂ : Site d) (R : ℕ) : Finset (Site d) :=
  inspectionBox lo₁ R ∪ inspectionBox lo₂ R

/-- The radius is uniform over flag fields and volume. The proof uses
the actual depth of every queued task and only active queries. -/
theorem stopped_footprint_subset (cutoff : ℕ) (lo₁ lo₂ : Site d) (normal : Fin d) (K : ℕ)
    (hc : 1 < cutoff) (f : Site d → Bool) :
    transcriptFootprint cutoff (initial lo₁ lo₂ normal K)
      (stoppedTranscript cutoff lo₁ lo₂ normal K hc f) ⊆
      inspectionRegion lo₁ lo₂ ((K + 1) * cutoff + 1) := by
  let s := initial lo₁ lo₂ normal K
  let h := stoppedTranscript cutoff lo₁ lo₂ normal K hc f
  intro x hx
  change x ∈ transcriptFootprint cutoff s h at hx
  obtain ⟨a, ha, hclose⟩ : ∃ a, (a = lo₁ ∨ a = lo₂) ∧ Nearby a x ((K + 1) * cutoff + 1) := by
    rcases Finset.mem_union.mp hx with hh | hh
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
      have he := stoppedTranscript_no_dummy cutoff lo₁ lo₂ normal K hc f j (Finset.mem_range.mp hj)
      cases hp : (replay cutoff s (h.take j)).pending with
      | nil => exact (he hp).elim
      | cons t rest =>
        have hb := boundedQueue_replay hc s (h.take j) (boundedQueue_initial lo₁ lo₂ normal K cutoff hc)
        simpa [query, hp] using boundedQueue_site hb (by rw [hp]; exact List.mem_cons_self)
    · exact (boundedQueue_replay hc s h (boundedQueue_initial lo₁ lo₂ normal K cutoff hc)).2.2
        _ (List.mem_toFinset.mp hh)
  rcases ha with rfl | rfl
  · exact Finset.mem_union_left _ (mem_inspectionBox.mpr hclose)
  · exact Finset.mem_union_right _ (mem_inspectionBox.mpr hclose)

/-- The inspection region and its one-bond shell lie inside the cut volume.
This is the exact boundary exclusion used to compare the raw uncut and
finite cut exposures. -/
def HasShell (sites F : Finset (Site d)) : Prop :=
  F ⊆ sites ∧ ∀ x ∈ F, ∀ v : Port d, x + v.displacement ∈ sites

theorem shellBond_mem (sites F : Finset (Site d)) (hs : HasShell sites F)
    (a : (↥F) × Port d) : physicalBond (a.1.val, a.2) ∈ internalBonds sites := by
  classical
  unfold internalBonds
  exact Finset.mem_image.mpr ⟨(⟨a.1.val, hs.1 a.1.property⟩, a.2),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2 _ a.1.property _⟩, rfl⟩

theorem cut_flag_probability (sites : Finset (Site d)) (rate : I) (e : ↥(internalBonds sites)) :
    cutLaw sites rate {c | c e = true} = ENNReal.ofReal (rate : ℝ) := by
  let m : Measure Bool := Ber(true, false, rate)
  have hm : (cutLaw sites rate).map (fun c => c e) = m :=
    (measurePreserving_eval (fun _ : ↥(internalBonds sites) => m) e).map_eq
  have hmap := Measure.map_apply (μ := cutLaw sites rate) (measurable_pi_apply e)
    (measurableSet_singleton true)
  rw [hm, bernoulliMeasure_apply_of_mem_of_notMem rate (measurableSet_singleton true)
    (Set.mem_singleton true) (by decide : false ∉ ({true} : Set Bool))] at hmap
  rw [← unitInterval.coe_toNNReal rate, ENNReal.ofReal_coe_nnreal]
  exact hmap.symm

/-- Uniform per-window probability of an interfering physical cut. The
union bound counts at most 2d incident bonds per site, including the shell. -/
theorem local_cut_failure_le (sites F : Finset (Site d)) (hs : HasShell sites F) (rate : I) :
    cutLaw sites rate {c | ¬Intact (sampleVolume sites c) F} ≤
      (F.card : ℝ≥0∞) * (2 * d : ℕ) * ENNReal.ofReal (rate : ℝ) := by
  classical
  let ev (a : (↥F) × Port d) :=
    {c : CutSample sites | c ⟨physicalBond (a.1.val, a.2), shellBond_mem sites F hs a⟩ = true}
  have hsub : {c | ¬Intact (sampleVolume sites c) F} ⊆ ⋃ a, ev a := by
    intro c hc
    change ¬Intact (sampleVolume sites c) F at hc
    unfold Intact at hc
    push Not at hc
    obtain ⟨x, hx, hfail⟩ := hc
    obtain ⟨v, hv⟩ := hfail (hs.1 hx)
    rcases hv with hn | hf
    · exact (hn (hs.2 x hx v)).elim
    · let a : (↥F) × Port d := (⟨x, hx⟩, v)
      have he := shellBond_mem sites F hs a
      exact Set.mem_iUnion.mpr ⟨a, by simpa [ev, a, sampleVolume, CutVolume.PortAt.state, he] using hf⟩
  calc
    _ ≤ cutLaw sites rate (⋃ a, ev a) := measure_mono hsub
    _ ≤ ∑ a, cutLaw sites rate (ev a) := measure_iUnion_fintype_le _ _
    _ = _ := by
      simp only [ev, cut_flag_probability, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Port, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat, mul_assoc, mul_comm (2 : ℝ≥0∞) (d : ℝ≥0∞)]

/-- Under the face boundary exclusion, the non-intact event of the actual
stopped transcript is bounded uniformly in volume and in the flag field. -/
theorem stopped_cut_failure_le (sites : Finset (Site d)) (cutoff : ℕ) (lo₁ lo₂ : Site d)
    (normal : Fin d) (K : ℕ) (hc : 1 < cutoff) (f : Site d → Bool) (rate : I)
    (hs : HasShell sites (inspectionRegion lo₁ lo₂ ((K + 1) * cutoff + 1))) :
    let s := initial lo₁ lo₂ normal K
    let F := transcriptFootprint cutoff s (stoppedTranscript cutoff lo₁ lo₂ normal K hc f)
    cutLaw sites rate {c | ¬Intact (sampleVolume sites c) F} ≤
      (2 * (2 * ((K + 1) * cutoff + 1) + 1)^d : ℕ) * (2 * d : ℕ) *
        ENNReal.ofReal (rate : ℝ) := by
  dsimp only
  let region := inspectionRegion lo₁ lo₂ ((K + 1) * cutoff + 1)
  have hsub := stopped_footprint_subset cutoff lo₁ lo₂ normal K hc f
  have hcard : region.card ≤ 2 * (2 * ((K + 1) * cutoff + 1) + 1)^d := by
    unfold region inspectionRegion
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (inspectionBox_card _ _) (inspectionBox_card _ _)).trans_eq
        (two_mul _).symm)
  calc
    _ ≤ cutLaw sites rate {c | ¬Intact (sampleVolume sites c) region} := measure_mono (by
      intro c hbad hgood
      exact hbad (fun x hx => hgood x (hsub hx)))
    _ ≤ (region.card : ℝ≥0∞) * (2 * d : ℕ) * ENNReal.ofReal (rate : ℝ) :=
      local_cut_failure_le sites region hs rate
    _ ≤ _ := by gcongr

end LorentzMirror.Affine.Raw

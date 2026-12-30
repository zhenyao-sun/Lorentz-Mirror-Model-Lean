import LorentzMirror.Affine.ProjectedResidual
import LorentzMirror.Moments.FiniteMoments
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators unitInterval

namespace LorentzMirror.Affine

open Moments DirectedNetwork

namespace CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (core : Finset (Site d))
  (O : V.Orientation ω core)

/-- Each physical boundary jump can be assigned a distinct labelled
terminal. Its two ends may both be terminals, including opposite cut tips. -/
theorem boundaryEdges_card_le :
    ((V.directed ω core O).boundaryEdges).card ≤ Fintype.card V.Terminal := by
  let G := V.directed ω core O
  let S := G.boundaryEdges
  have ht (e : S) : ∃ t : V.Terminal, G.tail e.val = .inr t ∨ G.head e.val = .inr t := by
    have he : G.HasTerminal e.val := by
      simpa only [S,boundaryEdges,Finset.mem_filter,Finset.mem_univ,true_and] using e.property
    rcases he with ⟨t,h⟩ | ⟨t,h⟩
    · exact ⟨t,Or.inl h⟩
    · exact ⟨t,Or.inr h⟩
  choose f hf using ht
  have hi : Function.Injective f := by
    intro e g h
    let t := f e
    have he : G.tail e.val = .inr t ∨ G.head e.val = .inr t := hf e
    have hg : G.tail g.val = .inr t ∨ G.head g.val = .inr t := by
      change G.tail g.val = .inr (f e) ∨ G.head g.val = .inr (f e)
      rw [h]; exact hf g
    rcases he with he | he <;> rcases hg with hg | hg
    · exact Subtype.ext (Subtype.ext (((V.tail_terminal_iff ω core O t e.val).mp he).trans
        ((V.tail_terminal_iff ω core O t g.val).mp hg).symm))
    · have ht₁ : O.forward (V.terminalJump ω core t) = true := by
        rw [← (V.tail_terminal_iff ω core O t e.val).mp he]
        exact e.val.property
      have ht₂ := g.val.property
      rw [(V.head_terminal_iff ω core O t g.val).mp hg, O.reverse_forward, ht₁] at ht₂
      contradiction
    · have ht₁ : O.forward (V.terminalJump ω core t) = true := by
        rw [← (V.tail_terminal_iff ω core O t g.val).mp hg]
        exact g.val.property
      have ht₂ := e.val.property
      rw [(V.head_terminal_iff ω core O t e.val).mp he, O.reverse_forward, ht₁] at ht₂
      contradiction
    · exact Subtype.ext (Subtype.ext (((V.head_terminal_iff ω core O t e.val).mp he).trans
        ((V.head_terminal_iff ω core O t g.val).mp hg).symm))
  simpa using Fintype.card_le_of_injective f hi

/-- Grounded boundary jumps contribute their actual weights, with the
eighth-moment variant obtainable by applying the same comparison twice. -/
theorem boundaryWeight_sq_le_terminalCount (w : V.Arrow ω core O → ℝ) :
    (∑ e ∈ (V.directed ω core O).boundaryEdges, (w e)^2)^2 ≤
      (Fintype.card V.Terminal : ℝ) * ∑ e, (w e)^4 := by
  let S := (V.directed ω core O).boundaryEdges
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun e => (w e)^2)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,← pow_mul] at h
  apply h.trans
  exact mul_le_mul
    (by exact_mod_cast boundaryEdges_card_le V ω core O)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => by rw [pow_mul]; exact sq_nonneg _))
    (Finset.sum_nonneg fun e _ => by rw [pow_mul]; exact sq_nonneg _) (Nat.cast_nonneg _)

end CutVolume

/-- Boundary ports of a deterministic set of sites, before any cuts are
sampled. The same count includes every original exterior terminal. -/
noncomputable def exteriorPortCount {d : ℕ} (sites : Finset (Site d)) : ℕ :=
  ((Finset.univ : Finset (sites × Port d)).filter
    (fun a => a.1.val + a.2.displacement ∉ sites)).card

private theorem bond_mem_internal_of_port {d : ℕ} (sites : Finset (Site d)) (a : sites × Port d)
    (h : a.1.val + a.2.displacement ∈ sites) : physicalBond (a.1.val,a.2) ∈ internalBonds sites :=
  Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

private theorem cut_flag_integral {d : ℕ} (sites : Finset (Site d)) (rate : I)
    (e : internalBonds sites) :
    (∫ z : CutSample sites, if z e then (1 : ℝ) else 0 ∂cutLaw sites rate) = (rate : ℝ) := by
  have hm : Measurable (fun z : CutSample sites => z e) := measurable_pi_apply e
  rw [← integral_map hm.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun b : Bool => if b then (1 : ℝ) else 0)
      ((cutLaw sites rate).map (fun z => z e)))]
  rw [cutLaw, Measure.pi_map_eval]
  simp [integral_bernoulliMeasure]

/-- The finite cut law has the exact expected terminal count. Each
interior half-port contributes the cut rate of its physical bond, and
each exterior port contributes one. Shared cuts need no independence
between their two terminal incidences. -/
theorem expected_terminal_count {d : ℕ} (sites : Finset (Site d)) (rate : I) :
    (∫ c : CutSample sites, (Fintype.card (sampleVolume sites c).Terminal : ℝ) ∂cutLaw sites rate) =
      (exteriorPortCount sites : ℝ) +
        (rate : ℝ) * ((sites.card * (2*d) - exteriorPortCount sites : ℕ) : ℝ) := by
  classical
  let ext := (Finset.univ : Finset (sites × Port d)).filter
    (fun a => a.1.val + a.2.displacement ∉ sites)
  let inside := (Finset.univ : Finset (sites × Port d)).filter
    (fun a => a.1.val + a.2.displacement ∈ sites)
  let portTerm (c : CutSample sites) (a : sites × Port d) : ℝ :=
    if (sampleVolume sites c).IsTerminated a then 1 else 0
  have hcount (c : CutSample sites) :
      (Fintype.card (sampleVolume sites c).Terminal : ℝ) = ∑ a, portTerm c a := by
    rw [Fintype.card_subtype,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : (sampleVolume sites c).IsTerminated a <;> simp [h,portTerm]
  simp_rw [hcount]
  have hint (a : sites × Port d) : Integrable (fun c => portTerm c a) (cutLaw sites rate) :=
    (SimpleFunc.ofFinite _).integrable_of_isFiniteMeasure
  rw [integral_finsetSum _ (fun a _ => hint a)]
  have hi (a : sites × Port d) :
      (∫ c, portTerm c a ∂cutLaw sites rate) =
        if a.1.val + a.2.displacement ∈ sites then (rate : ℝ) else 1 := by
    by_cases ha : a.1.val + a.2.displacement ∈ sites
    · have he := bond_mem_internal_of_port sites a ha
      have ht (c : CutSample sites) : ((sampleVolume sites c).IsTerminated a) ↔ c ⟨_,he⟩ = true := by
        change (a.1.val + a.2.displacement ∉ sites ∨
          (if h : physicalBond (a.1.val,a.2) ∈ internalBonds sites then c ⟨_,h⟩ else false) = true) ↔ _
        simp [ha,he]
      simpa only [ha,ite_true,portTerm,ht] using cut_flag_integral sites rate ⟨_,he⟩
    · have ht (c : CutSample sites) : (sampleVolume sites c).IsTerminated a := Or.inl ha
      simp [portTerm,ht,ha]
  simp_rw [hi]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (sites × Port d))
    (fun a => a.1.val + a.2.displacement ∈ sites)
    (fun a => if a.1.val + a.2.displacement ∈ sites then (rate : ℝ) else 1)
  have hinside : (∑ a ∈ inside, if a.1.val + a.2.displacement ∈ sites then (rate : ℝ) else 1) =
      (rate : ℝ) * inside.card := by
    calc
      _ = ∑ _a ∈ inside, (rate : ℝ) := Finset.sum_congr rfl fun a ha => ite_eq_left (Finset.mem_filter.mp ha).2
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hext : (∑ a ∈ ext, if a.1.val + a.2.displacement ∈ sites then (rate : ℝ) else 1) = ext.card := by
    calc
      _ = ∑ _a ∈ ext, (1 : ℝ) := Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.mem_filter.mp ha).2
      _ = _ := by simp [nsmul_eq_mul]
  change (∑ a : sites × Port d, if a.1.val + a.2.displacement ∈ sites then (rate : ℝ) else 1) = _
  rw [← hpart]
  change (∑ a ∈ inside, _) + (∑ a ∈ ext, _) = _
  rw [hinside,hext,add_comm]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (sites × Port d)))
    (p := fun a => a.1.val + a.2.displacement ∈ sites)
  have hp : Fintype.card (Port d) = 2*d := by simp [Port,Fintype.card_prod,Nat.mul_comm]
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_coe,hp] at hc
  change inside.card + ext.card = _ at hc
  have hcard : inside.card = sites.card * (2*d) - ext.card := by omega
  rw [hcard]
  rfl

end LorentzMirror.Affine

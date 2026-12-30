module

public import Lorentz.AxialSeed.Boundary
public import Lorentz.RankedSeedBridge.RankCorrespondence
import Mathlib.Tactic

@[expose] public section

namespace Lorentz.AxialSeed

open Classical Function MeasureTheory Lorentz.BackwardMoments Lorentz.Geometry
  Lorentz.LocalCounts Lorentz.RankedSeedBridge Lorentz.Surgery

/-- The destination strip has the exact integer cuts used by the
canonical backward-rank count. -/
def rankStripCut (u : ℕ) : Finset Vertex :=
  axialRectangle (-((2^u : ℕ) : ℤ)) (2^u : ℕ) (-((2^u / 32 : ℕ) : ℤ)) (2^u / 32 : ℕ)

noncomputable def rankStripStarts (u : ℕ) (ω : Config) : Finset (CutStub (rankStripCut u)) :=
  Finset.univ.filter (fun a ↦ crossesGates (-((2^u : ℕ) : ℤ)) (2^u : ℕ) (a.trace ω))

theorem mem_rankStripCut (u : ℕ) (x : Vertex) :
    x ∈ rankStripCut u ↔
      -((2^u : ℕ) : ℤ) ≤ x.1 ∧ x.1 ≤ (2^u : ℕ) ∧ |x.2| ≤ ((2^u / 32 : ℕ) : ℤ) := by
  simp [rankStripCut, axialRectangle, abs_le, and_assoc]

private theorem rankStripCut_subset (u : ℕ) : rankStripCut u ⊆ middleCut u := by
  intro x hx
  rw [mem_rankStripCut] at hx
  have hw : ((2^u / 32 : ℕ) : ℤ) ≤ ((2^u : ℕ) : ℤ) := by exact_mod_cast Nat.div_le_self (2^u) 32
  simpa [middleCut, abs_le] using
    (show -((2^u : ℕ) : ℤ) ≤ x.1 ∧ x.1 ≤ ((2^u : ℕ) : ℤ) ∧
      -((2^u : ℕ) : ℤ) ≤ x.2 ∧ x.2 ≤ ((2^u : ℕ) : ℤ) from
        ⟨hx.1,hx.2.1,by linarith [(abs_le.mp hx.2.2).1],(abs_le.mp hx.2.2).2.trans hw⟩)

private theorem stripStarts_transport (u : ℕ) (ω : Config) (a : rankStripStarts u ω) :
    ∃ b ∈ stripStubs u ω, a.val.dart = b.dart ∧ a.val.trace ω = b.trace ω := by
  let R : ℤ := ((2^u : ℕ) : ℤ)
  let r : ℤ := ((2^u / 32 : ℕ) : ℤ)
  let A := a.val
  let d := (successor ω)^[A.exitIndex ω] A.dart
  have ha := terminal_head?_eq A ω
  have hd := terminal_last A ω
  obtain ⟨first,last,hfirst,hlast,hleft,hright⟩ := (Finset.mem_filter.mp a.property).2
  have he₀ := Option.some.inj (ha.symm.trans hfirst)
  have he₁ := Option.some.inj (hd.symm.trans hlast)
  subst first
  subst last
  change A.dart.tail.1 < -R at hleft
  change R < d.head.1 at hright
  have hhead := (mem_rankStripCut u A.dart.head).mp A.head_inside
  have ht := CutStub.iterate_tail_inside A ω _ (A.exitIndex_pos ω) le_rfl
  have htail := (mem_rankStripCut u d.tail).mp ht
  have hx₀ : A.dart.tail.1 = -R-1 ∧ A.dart.tail.2 = A.dart.head.2 := by
    change -R ≤ A.dart.head.1 ∧ A.dart.head.1 ≤ R ∧ |A.dart.head.2| ≤ r at hhead
    cases hh : A.dart.direction <;> simp_all [Dart.head, Direction.step] <;> omega
  have hx₁ : d.head.1 = R+1 ∧ d.head.2 = d.tail.2 := by
    change -R ≤ d.tail.1 ∧ d.tail.1 ≤ R ∧ |d.tail.2| ≤ r at htail
    cases hh : d.direction <;>
      simp only [Dart.head, hh, Direction.step, Prod.fst_add, Prod.snd_add] at hright ⊢ <;> omega
  have hOut (x : Vertex) (hx : x.1 < -R ∨ R < x.1) : x ∉ middleCut u := by
    intro hm
    have hh := (mem_square _ _ _).mp hm
    have hh' : -R ≤ x.1 ∧ x.1 ≤ R ∧ -R ≤ x.2 ∧ x.2 ≤ R := by simpa [R] using hh
    omega
  let B : CutStub (middleCut u) :=
    ⟨A.dart,rankStripCut_subset u A.head_inside,hOut _ (Or.inl hleft)⟩
  have hTrace : A.trace ω = B.trace ω := by
    apply eq_cutTrace_of_follows_exit B ω _ ha (A.trace_follows ω)
    · intro i hi
      apply rankStripCut_subset u
      rw [A.trace_getElem]
      exact A.head_before_exitIndex ω (by simpa using hi)
    · exact ⟨d,hd,hOut _ (Or.inr hright)⟩
  refine ⟨B, (mem_stripStubs u ω B).mpr ⟨⟨hx₀.1,d,?_,hx₁.1⟩,?_⟩,rfl,hTrace⟩
  · rwa [← hTrace]
  · intro e he
    rw [← hTrace] at he
    have ht₀ : |e.tail.2| ≤ r := by
      rcases terminal_tail_mem_or_first A ω he with rfl | hi
      · rw [hx₀.2]
        exact hhead.2.2
      · exact ((mem_rankStripCut u _).mp hi).2.2
    have hh₀ : |e.head.2| ≤ r := by
      have hrebuild := List.dropLast_append_getLast? d (show d ∈ (A.trace ω).getLast? from hd)
      rw [← hrebuild, List.mem_append] at he
      rcases he with he | he
      · exact ((mem_rankStripCut u _).mp (terminal_dropLast_head_inside A ω he)).2.2
      · have he' : e = d := List.mem_singleton.mp he
        rw [he',hx₁.2]
        exact htail.2.2
    exact ⟨ht₀,hh₀⟩

/-- Every correctly cut axial destination crossing contributes to the
actual canonical strip statistic used in the backward argument. -/
theorem rankStripCount_le_canonical (u : ℕ) (ω : Config) :
    ((rankStripStarts u ω).card : ℝ) ≤ stripCount u ω := by
  choose b hb hd _ using stripStarts_transport u ω
  have hi : Injective b := by
    intro x y h
    apply Subtype.ext
    apply stub_eq_of_dart_eq
    rw [hd x,hd y,h]
  unfold stripCount
  exact_mod_cast (show (rankStripStarts u ω).card ≤ (stripStubs u ω).card from by
    simpa only [Fintype.card_coe, Finset.card_univ] using
      Finset.card_le_card_of_injOn b (s := (Finset.univ : Finset (rankStripStarts u ω)))
        (fun a _ ↦ hb a) hi.injOn)

theorem mean_rankStrip_le_canonical (q : ℝ) (hq : 0 < q ∧ q < 1) (u : ℕ) :
    (∫ ω, ((rankStripStarts u ω).card : ℝ) ∂iidLaw q hq) ≤
      ∫ ω, stripCount u ω ∂iidLaw q hq :=
  integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (integrable_stripCount u _) (ae_of_all _ (rankStripCount_le_canonical u))

end Lorentz.AxialSeed

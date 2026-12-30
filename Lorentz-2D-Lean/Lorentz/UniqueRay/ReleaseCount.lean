module

public import Lorentz.UniqueRay.GapDeletion

@[expose] public section

namespace Lorentz.UniqueRay

open scoped ENNReal Classical

/-- A lost tagged dart, together with the two unchanged boundary darts
of its directed exploration. -/
structure AnchoredGap (ω : Config) (root last tag : Dart) (flags : Finset Vertex) where
  reference : Dart
  nonperiodic : ¬ Periodic ω reference
  lo : ℤ
  hi : ℤ
  mark : ℤ
  root_eq : orbit ω reference (lo - 1) = root
  last_eq : orbit ω reference (hi - 1) = last
  tag_eq : orbit ω reference mark = tag
  gap : ↥(extractedOmittedIntervals ω reference lo hi flags).gaps
  before_mark : gap.val.1 ≤ mark
  after_mark : mark < gap.val.2

namespace AnchoredGap

variable {ω : Config} {root last tag : Dart} {flags : Finset Vertex}

noncomputable def deleted (g : AnchoredGap ω root last tag flags) :
    OmittedIntervals ω g.reference :=
  let data := extractedOmittedIntervals ω g.reference g.lo g.hi flags
  data.restrict {g.gap.val} (Finset.singleton_subset_iff.mpr g.gap.property)

def base (g : AnchoredGap ω root last tag flags) : Vertex :=
  (orbit ω g.reference g.gap.val.1).tail

noncomputable def released (g : AnchoredGap ω root last tag flags) : Config :=
  g.deleted.field

theorem base_flagged (g : AnchoredGap ω root last tag flags) : g.base ∈ flags :=
  (extractedGapPairs_closed g.gap.property).1

theorem released_eq_of_ne_base (g : AnchoredGap ω root last tag flags) (x : Vertex)
    (hx : x ≠ g.base) : g.released x = ω x := by
  unfold AnchoredGap.released OmittedIntervals.field
  refine dite_eq_right ?_
  rintro ⟨p, hp⟩
  have he : p.val = g.gap.val := Finset.mem_singleton.mp p.property
  apply hx
  change (orbit ω g.reference p.val.1).tail = x at hp
  rw [he] at hp
  exact hp.symm

theorem released_ne_base (g : AnchoredGap ω root last tag flags) :
    g.released g.base ≠ ω g.base :=
  g.deleted.field_ne_at_base g.nonperiodic ⟨g.gap.val, Finset.mem_singleton_self _⟩

theorem decode (g : AnchoredGap ω root last tag flags) :
    decodeReleasedBase g.released root tag
      (releasedLengthThrough g.released root last) flags = some g.base := by
  have H := decodeReleasedBase_between_eq g.nonperiodic g.gap g.before_mark g.after_mark
  change decodeReleasedBase g.released (orbit ω g.reference (g.lo - 1))
    (orbit ω g.reference g.mark)
    (releasedLengthThrough g.released (orbit ω g.reference (g.lo - 1))
      (orbit ω g.reference (g.hi - 1))) flags = some g.base at H
  rw [g.root_eq, g.last_eq, g.tag_eq] at H
  exact H

theorem released_periodic_touch (g : AnchoredGap ω root last tag flags) :
    Periodic g.released tag ∧
      ∃ n : ℕ, ((successor g.released)^[n] tag).tail ∈ flags := by
  let p : ↥g.deleted.gaps := ⟨g.gap.val, Finset.mem_singleton_self _⟩
  have hp := g.deleted.periodic_of_removed g.nonperiodic ⟨p, g.before_mark, g.after_mark⟩
  change Periodic g.released (orbit ω g.reference g.mark) at hp
  rw [g.tag_eq] at hp
  refine ⟨hp, ?_⟩
  have hmem : orbit ω g.reference g.gap.val.1 ∈
      (orbit ω g.reference) '' Set.Ico p.val.1 p.val.2 :=
    ⟨p.val.1, ⟨le_rfl, g.deleted.ordered p p.property⟩, rfl⟩
  rw [← g.deleted.forwardOrbit_of_inside_gap_eq g.nonperiodic p g.before_mark g.after_mark] at hmem
  obtain ⟨j, hj⟩ := hmem
  have hh : ((successor g.released)^[j] (orbit ω g.reference g.mark)).tail = g.base :=
    congrArg Dart.tail hj
  rw [g.tag_eq] at hh
  exact ⟨j, hh.symm ▸ g.base_flagged⟩

end AnchoredGap

/-- Within a class with fixed directed boundary data, releasing a lost
tag gives at most two inverse configurations. Both original weights
agree with the released weight at fixed flags. -/
theorem anchoredGap_release_sum_le (q rate : ℝ) (sites flags : Finset Vertex)
    (root last tag : Dart) (sources : Finset Config) (release : Config → Config)
    (hsource : ∀ ω ∈ sources, ∃ g : AnchoredGap ω root last tag flags, g.released = release ω) :
    ∑ ω ∈ sources, ENNReal.ofReal (fillingMass q rate sites flags ω) ≤
      2 * ∑ ω ∈ sources.image release, ENNReal.ofReal (fillingMass q rate sites flags ω) := by
  have h :=
    Surgery.sum_le_of_bounded_preimages sources (sources.image release) release
      (fun ω ↦ ENNReal.ofReal (fillingMass q rate sites flags ω))
      (fun ω ↦ ENNReal.ofReal (fillingMass q rate sites flags ω)) 1 2
      (fun ω hω ↦ Finset.mem_image_of_mem _ hω)
  simp only [one_mul, Nat.cast_ofNat, mul_one] at h
  apply h
  · intro ω hω
    obtain ⟨g, hg⟩ := hsource ω hω
    rw [← hg]
    refine le_of_eq (congrArg ENNReal.ofReal (fillingMass_eq_of_agree_unflagged ?_))
    intro x _ hx
    exact (g.released_eq_of_ne_base x (fun h ↦ hx (h.symm ▸ g.base_flagged))).symm
  · intro out hout
    obtain ⟨ω₀, hω₀, hr₀⟩ := Finset.mem_image.mp hout
    obtain ⟨g₀, hg₀⟩ := hsource ω₀ hω₀
    let base := g₀.base
    have hdecode : decodeReleasedBase out root tag
        (releasedLengthThrough out root last) flags = some base := by
      rw [← hr₀, ← hg₀]
      exact g₀.decode
    have hprops (ω : Config) (hω : ω ∈ sources.filter fun i ↦ release i = out) :
        ω base ≠ out base ∧ ∀ x, x ≠ base → ω x = out x := by
      obtain ⟨ha, hOut⟩ := Finset.mem_filter.mp hω
      obtain ⟨g, hg⟩ := hsource ω ha
      have hh := g.decode
      rw [hg, hOut, hdecode] at hh
      have hb : g.base = base := Option.some.inj hh.symm
      rw [← hOut, ← hg, ← hb]
      exact ⟨g.released_ne_base.symm, fun x hx ↦ (g.released_eq_of_ne_base x hx).symm⟩
    have hcap := Finset.card_le_card_of_injOn (s := sources.filter fun i ↦ release i = out)
      (t := Finset.univ.erase (out base)) (fun ω : Config ↦ ω base)
      (fun ω hω ↦ Finset.mem_erase.mpr ⟨(hprops ω hω).1, Finset.mem_univ _⟩)
      (by
        intro ω hω ω' hω' he
        funext x
        by_cases h : x = base
        · rwa [h]
        · exact ((hprops ω hω).2 x h).trans ((hprops ω' hω').2 x h).symm)
    exact hcap.trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)

end Lorentz.UniqueRay

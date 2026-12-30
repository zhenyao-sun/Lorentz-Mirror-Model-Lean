import LorentzMirror.Homogenization.RareRoot.PlantedSplitTopology
import LorentzMirror.Homogenization.RareRoot.PhysicalCubePacking

open LorentzMirror.Moments LorentzMirror.Retention MeasureTheory Filter
open scoped Classical Topology

namespace LorentzMirror.Homogenization

variable {d n b B : ℕ} [NeZero B]

/-- The physical core slot comes from the Euclidean remainder
in its grid cell, so different retained vertices have distinct slots. -/
def retainedSiteSlot (x : Site d) : Site d × (Fin d → Fin B) :=
  (gridCellIndex B x, fun i => ⟨((x i) % (B:ℤ)).toNat,by
    have hB : (0:ℤ) < B := by exact_mod_cast NeZero.pos B
    have h₁ := Int.emod_nonneg (x i) hB.ne'
    have h₂ := Int.emod_lt_of_pos (x i) hB
    exact_mod_cast (show (((x i % (B:ℤ)).toNat : ℕ) : ℤ) < B by rwa [Int.toNat_of_nonneg h₁])⟩)

@[simp] theorem retainedSlotSite_retainedSiteSlot (x : Site d) :
    retainedSlotSite B (retainedSiteSlot (B := B) x).1 (retainedSiteSlot (B := B) x).2 = x := by
  funext i
  change ((B:ℤ) * (x i / (B:ℤ))) + ((x i % (B:ℤ)).toNat : ℤ) = x i
  have hp : (0:ℤ) < B := by exact_mod_cast NeZero.pos B
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  rw [Int.mul_comm]
  exact Int.ediv_mul_add_emod _ _

theorem retainedSiteSlot_injective : Function.Injective (retainedSiteSlot (B := B) (d := d)) := by
  intro x y h
  have he := congrArg (fun t : Site d × (Fin d → Fin B) => retainedSlotSite B t.1 t.2) h
  simpa only [retainedSlotSite_retainedSiteSlot] using he

/-- The realized original anchor field on all coarse cells. -/
noncomputable def originalAnchorValue (L M K h : ℝ) (z : AnchorGeometrySample b d)
    (u : Site d → ℂ) (q : Site d) : ℂ :=
  u (((zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) (fun y => (z.2 y).2)
    (anchorGeometryDigits z) q).map Prod.snd).getD (gridCellCorner B q))

/-- Sum the exact grid and core-slot charges appearing in the
split-graph exclusion. Only the two actual sources are extra terms. -/
theorem physicalSplitChargeWindow_le_height (hb : 3 ≤ b)
    (L M K h : ℝ) (hcap : 2*K < B) (hsize : K+1 < B) (hpos : 0 < h)
    (z : AnchorGeometrySample b (n+3)) (radius j : ℕ)
    (hex : ∀ y, ∀ᶠ k in atTop, y ∈ digitRootBox B (anchorGeometryDigits z) k)
    (hstraight : ∀ y, (z.2 y).1 = false → (z.2 y).2 = Matching.straight (n+3))
    (hselect : ∀ e ∈ exclusionCubeEdges 0 radius, ∃ word,
      selectOriginalAnchorRoute (B := B) L M K h z e.1 e.2 = some word)
    (hgood : ∀ e ∈ exclusionCubeEdges 0 radius, z ∉ originalAnchorHeightBad (B := B) L M K h e.1 j ∪
      originalAnchorHeightBad (B := B) L M K h (e.1 + Port.displacement (e.2,true)) j)
    (u : Site (n+3) → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (henergy : OriginalAxialEnergyBound (fun a => (z.2 a).2)
      (zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
        (fun a => (z.2 a).2) (anchorGeometryDigits z)) u E)
    (D : ℝ) (hD : 0 ≤ D) (hu : ∀ x, ‖u x‖ ≤ D)
    (terminal : Bool → ℂ) (ht : ∀ s, ‖terminal s‖ ≤ D) :
    let core := zeroCutMarkedGridCore (B := B) L M K h (fun a => (z.2 a).1)
      (fun a => (z.2 a).2) (anchorGeometryDigits z)
    let g := originalAnchorValue (B := B) L M K h z u
    let U : core ⊕ Bool → ℂ := Sum.elim (fun x => u x.val) terminal
    let cell := splitRootCell B core
    let proper := splitRootCell_radius_proper (B := B) core
    (∑ e ∈ physicalCubeChargeWindow cell proper 0 radius, physicalCubeCharge U g cell e) ≤
      2*E * (((25*(B:ℝ))^(n+3) * ((n+3 : ℕ) : ℝ)) + (9*(B:ℝ)^2)^(n+3)) *
        (b : ℝ)^(2*(n+3)*j) + 8*D^2 := by
  intro core g U cell proper
  let full := ((proper (exclusionCellRadius (0 : Site (n+3)) + radius + 1)).toFinset.filter
    (fun v => cellWithin radius (cell v) 0))
  let split (s : core ⊕ Bool) := ‖U s - g (cell s)‖^2
  let live := full.preimage (Sum.inl : core → core ⊕ Bool) Sum.inl_injective.injOn
  let F := live.image (fun x : core => retainedSiteSlot (B := B) x.val)
  have hF : ∀ e ∈ F, retainedSlotSite B e.1 e.2 ∈ core := by
    rintro e he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    simpa using x.property
  have hfi : Function.Injective (fun x : core => retainedSiteSlot (B := B) x.val) :=
    retainedSiteSlot_injective.comp Subtype.val_injective
  have hsum :
      ∑ x ∈ live, split (.inl x) = ∑ e ∈ F, ‖u (retainedSlotSite B e.1 e.2) - g e.1‖^2 := by
    rw [Finset.sum_image fun a _ b _ h => hfi h]
    apply Finset.sum_congr rfl
    intro x _
    change ‖u x.val - g (retainedSiteSlot (B := B) x.val).1‖^2 = _
    rw [retainedSlotSite_retainedSiteSlot]
  have hg (q : Site (n+3)) : ‖g q‖ ≤ D := hu _
  have hs (s : Bool) : split (.inr s) ≤ 4*D^2 := by
    have he : ‖terminal s - g 0‖ ≤ 2*D := (norm_sub_le _ _).trans (by linarith [ht s,hg 0])
    change ‖terminal s - g 0‖^2 ≤ 4*D^2
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
  have hfull :
      ∑ v ∈ full, split v ≤ (∑ x ∈ live, split (.inl x)) + 8*D^2 := by
    let src := full.preimage (Sum.inr : Bool → core ⊕ Bool) Sum.inr_injective.injOn
    have he : full = live.disjSum src := by
      ext v
      cases v <;> simp [live,src]
    rw [he,Finset.sum_disjSum]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun s _ => hs s).trans ?_)
    have hcard : src.card ≤ 2 := by simpa using Finset.card_le_univ src
    rw [Finset.sum_const,nsmul_eq_mul]
    have hcast : (src.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith only [mul_le_mul_of_nonneg_right hcast (show 0 ≤ 4*D^2 by positivity)]
  have hh := originalAnchoredCharge_le_height hb L M K h hcap hsize hpos z
    (exclusionCubeEdges 0 radius) F j hex hstraight hselect hgood hF u E hE henergy
  change (∑ e ∈ exclusionCubeEdges 0 radius, ‖g (e.1+Port.displacement (e.2,true))-g e.1‖^2) +
    (∑ e ∈ F, ‖u (retainedSlotSite B e.1 e.2)-g e.1‖^2) ≤ _ at hh
  rw [physicalCubeChargeWindow,Finset.sum_disjSum]
  change (∑ e ∈ exclusionCubeEdges 0 radius, ‖g (e.1+Port.displacement (e.2,true))-g e.1‖^2) +
    (∑ v ∈ full, split v) ≤ _
  grw [hfull,hsum]
  rw [← add_assoc]
  exact add_le_add hh le_rfl

end LorentzMirror.Homogenization

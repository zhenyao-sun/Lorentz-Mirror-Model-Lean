import LorentzMirror.Escape.Retention.ClippedKillingDecay

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical

variable {d : ℕ} {width : Fin d → ℕ}

/-- Integer coordinates of an indexed clipped rectangle. A reversed
axis is enumerated from its upper face. -/
def clippedSite (lower : Site d) (positive : Fin d → Bool) (x : ClippedGrid width) : Site d :=
  fun i => lower i + if positive i then ((x i).val : ℤ) else (width i : ℤ)-1-(x i).val

theorem clippedSite_injective (lower : Site d) (positive : Fin d → Bool) :
    Function.Injective (clippedSite (width := width) lower positive) := by
  intro a b he
  funext i
  apply Fin.ext
  have h := congrFun he i
  change lower i + (if positive i then ((a i).val : ℤ) else (width i : ℤ)-1-(a i).val) =
    lower i + (if positive i then ((b i).val : ℤ) else (width i : ℤ)-1-(b i).val) at h
  split at h <;> omega

/-- Relabel the outward ports by the chosen signs of the rectangle
coordinates. This relabeling commutes with reversal. -/
def clippedPort (positive : Fin d → Bool) (v : Port d) : Port d :=
  (v.1,if positive v.1 then v.2 else !v.2)

@[simp] theorem clippedPort_opposite (positive : Fin d → Bool) (v : Port d) :
    clippedPort positive v.opposite = (clippedPort positive v).opposite := by
  rcases v with ⟨i,s⟩
  cases h : positive i <;> cases s <;> simp [clippedPort,Port.opposite,h]

theorem clippedSite_positive_step (lower : Site d) (positive : Fin d → Bool)
    (i : Fin d) (x : ClippedGrid width) (hi : (x i).val+1 < width i) :
    clippedSite lower positive (Function.update x i ⟨(x i).val+1,hi⟩) =
      clippedSite lower positive x + (clippedPort positive (i,true)).displacement := by
  funext j
  by_cases hj : j = i
  · subst j
    cases h : positive i <;> simp [clippedSite,clippedPort,Port.displacement,h] <;> omega
  · simp [clippedSite,clippedPort,Port.displacement,Function.update_of_ne hj,hj]

/-- A port points outside exactly when its neighboring location is
absent from the clipped rectangle. -/
def ClippedBoundary (lower : Site d) (positive : Fin d → Bool) (a : ClippedGrid width × Port d) : Prop :=
  ¬ ∃ y : ClippedGrid width, clippedSite lower positive y =
    clippedSite lower positive a.1 + (clippedPort positive a.2).displacement

/-- The only free links in a clipped box are the boundary links.
Unmatched boundary ports are the killing arms. A live link
arrives at a boundary half-port pointing back outside. -/
structure ClippedExteriorReport (lower : Site d) (positive : Fin d → Bool) where
  link : (ClippedGrid width × Port d) → Option (ClippedGrid width × Port d)
  unique : ∀ {a b x}, link a = some x → link b = some x → a = b
  target_boundary : ∀ {a x}, link a = some x → ClippedBoundary lower positive x

namespace ClippedExteriorReport

variable {lower : Site d} {positive : Fin d → Bool}
    (report : ClippedExteriorReport (width := width) lower positive)

private noncomputable def stepLink (a : ClippedGrid width × Port d) :
    Option (ClippedGrid width × Port d) :=
  if h : ∃ y : ClippedGrid width, clippedSite lower positive y =
    clippedSite lower positive a.1 + (clippedPort positive a.2).displacement
  then some (h.choose,a.2.opposite) else report.link a

private theorem internal_target_not_boundary {a : ClippedGrid width × Port d}
    {y : ClippedGrid width} (h : clippedSite lower positive y =
      clippedSite lower positive a.1 + (clippedPort positive a.2).displacement) :
    ¬ClippedBoundary lower positive (y,a.2.opposite) := by
  intro hh
  apply hh
  refine ⟨a.1,?_⟩
  change clippedSite lower positive a.1 = clippedSite lower positive y +
      (clippedPort positive a.2.opposite).displacement
  rw [clippedPort_opposite,Port.displacement_opposite,h,add_neg_cancel_right]

/-- Complete the fixed exterior with the exact nearest-neighbor steps
inside the clipped rectangle. The resulting fresh operator has the
required partial-injection property. -/
noncomputable def exteriorLinks : ExteriorLinks (ClippedGrid width) d where
  move := report.stepLink
  injective_on_live := by
    intro a b x ha hb
    unfold stepLink at ha hb
    split at ha
    · rename_i hai
      have he := Option.some.inj ha
      have hnx : ¬ClippedBoundary lower positive x :=
        he ▸ internal_target_not_boundary hai.choose_spec
      split at hb
      · rename_i hbi
        have hf := Option.some.inj hb
        have hport : a.2 = b.2 := by
          have hp := congrArg Prod.snd (he.trans hf.symm)
          have hh := congrArg Port.opposite hp
          simpa using hh
        have hs := congrArg (fun q : ClippedGrid width × Port d => clippedSite lower positive q.1)
          (he.trans hf.symm)
        change clippedSite lower positive hai.choose = clippedSite lower positive hbi.choose at hs
        rw [hai.choose_spec,hbi.choose_spec,hport] at hs
        exact Prod.ext (clippedSite_injective lower positive (add_right_cancel hs)) hport
      · exact (hnx (report.target_boundary hb)).elim
    · split at hb
      · rename_i hbi
        have hnx : ¬ClippedBoundary lower positive x :=
          Option.some.inj hb ▸ internal_target_not_boundary hbi.choose_spec
        exact (hnx (report.target_boundary ha)).elim
      · exact report.unique ha hb

theorem exteriorLinks_internal :
    report.exteriorLinks.ClippedInteriorSteps := by
  intro i x hi
  let y := Function.update x i ⟨(x i).val+1,hi⟩
  have hy := clippedSite_positive_step lower positive i x hi
  have hex : ∃ y : ClippedGrid width, clippedSite lower positive y =
    clippedSite lower positive x + (clippedPort positive (i,true)).displacement := ⟨y,hy⟩
  change report.stepLink (x,(i,true)) = some (y,(i,false))
  unfold stepLink
  rw [dif_pos hex]
  exact congrArg some (Prod.ext (clippedSite_injective lower positive (hex.choose_spec.trans hy.symm)) rfl)

theorem exteriorLinks_kills {a : ClippedGrid width × Port d}
    (ha : ClippedBoundary lower positive a) (hl : report.link a = none) :
    report.exteriorLinks.move a = none := by
  change report.stepLink a = none
  rw [stepLink,dif_neg ha,hl]

end ClippedExteriorReport

end LorentzMirror.Retention

namespace LorentzMirror.Retention

open ExteriorLinks
open scoped Classical

variable {d : ℕ} {width : Fin d → ℕ}

theorem clippedBoundary_at_first (lower : Site d) (positive : Fin d → Bool)
    (i : Fin d) (x : ClippedGrid width) (hi : (x i).val = 0) :
    ClippedBoundary lower positive (x,(i,false)) := by
  rintro ⟨y,hy⟩
  have he := congrFun hy i
  cases h : positive i <;> simp [clippedSite,clippedPort,Port.displacement,h,hi] at he <;> omega

theorem clippedBoundary_at_last (lower : Site d) (positive : Fin d → Bool)
    (i : Fin d) (x : ClippedGrid width) (hi : (x i).val+1 = width i) :
    ClippedBoundary lower positive (x,(i,true)) := by
  rintro ⟨y,hy⟩
  have he := congrFun hy i
  have hj := (y i).isLt
  cases h : positive i <;> simp [clippedSite,clippedPort,Port.displacement,h] at he <;> omega

namespace ClippedExteriorReport

variable {lower : Site d} {positive : Fin d → Bool}
    (report : ClippedExteriorReport (width := width) lower positive)

/-- Fixed-exterior fresh survival for the physical clipped rectangle
with enough killing arms on a prescribed face. Both physical signs of
the face are covered by the coordinate orientation. The block
threshold is of order `(B*p)^3/p`, uniformly when the side lengths
are at most `3*B`. -/
theorem clippedFresh_survival_at_scale (B : ℕ) (hwidth : ∀ i, 0 < width i)
    (hclip : ∀ i, width i ≤ 3*B) (hd : 2 ≤ d) (p κ : ℝ)
    (hp : p ∈ Set.Icc 0 1) (hκ : 0 < κ) (hBp : 1 ≤ (B : ℝ)*p)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (harms : κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ rows.card)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      report.link (Function.update x i j,(i,true)) = none)
    (m k : ℕ) (mass : ClippedGrid width × Port d → ℝ) :
    let α := (3 : ℝ)^(d-1)/κ
    let C := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*C*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, mass x * (report.exteriorLinks.forwardApply p)^[2*m*k] (fun _ => 1) x) ≤
      countNorm mass * ((1/2 : ℝ)^k * Real.sqrt (Fintype.card (ClippedGrid width × Port d) : ℝ)) := by
  intro α C hm
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hB : 0 < B := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hBp
    linarith only [hBp]
  have hr := ExteriorLinks.clippedArmRatio_le B hwidth hclip i z rows hne hrows κ ((B : ℝ)*p)
    hκ (by linarith) hB harms
  let θ := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
  have hr' : θ ≤ α*((B : ℝ)*p) := by simpa [θ,α,div_mul_eq_mul_div] using hr
  have hcost : 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ ≤ C*((B : ℝ)*p) := by
    dsimp [C]
    have h₁ := mul_le_mul_of_nonneg_left hBp (show 0 ≤ 2+16*(d : ℝ)^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 32*(d : ℝ)^2+16*(d : ℝ) by positivity)
    nlinarith only [h₁,h₂]
  refine report.exteriorLinks.clippedFresh_survival_mass (3*B) hwidth hclip hd p hp
    (by push_cast; linarith only [hBp]) report.exteriorLinks_internal i z rows hne hrows ?_ m k mass ?_
  · intro x hx j hj
    apply report.exteriorLinks_kills ?_ (hkill x hx j hj)
    apply clippedBoundary_at_last
    simpa using hj
  · change 440*(2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ)*((3*B : ℕ) : ℝ)^2*p ≤ _
    refine le_trans ?_ hm
    push_cast
    have H := mul_le_mul_of_nonneg_right hcost
      (show 0 ≤ 440*(3*(B : ℝ))^2*p by have := hp.1; positivity)
    nlinarith only [H]

end ClippedExteriorReport

end LorentzMirror.Retention

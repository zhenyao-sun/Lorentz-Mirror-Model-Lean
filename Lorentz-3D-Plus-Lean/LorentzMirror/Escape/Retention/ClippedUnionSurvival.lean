import LorentzMirror.Escape.Retention.ClippedExteriorGeometry

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}

/-- A face worth of certified armed rows in each clipped rectangle.
The global links can take a live departure directly from one
rectangle to another. -/
structure UnionArmedRows (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d) where
  axis : I → Fin d
  sign : I → Bool
  coordinate : ∀ j, Fin (width j (axis j))
  rows : ∀ j, Finset (ClippedGrid (width j))
  nonempty : ∀ j, (rows j).Nonempty
  representative : ∀ j, ∀ x ∈ rows j, x (axis j) = coordinate j
  step : ∀ j, ∀ x ∈ rows j, ∀ (k : Fin (width j (axis j))) (hk : k.val+1 < width j (axis j)),
    L.move (⟨j, Function.update x (axis j) (signedClippedRowIndex (sign j) _ k)⟩,(axis j,sign j)) =
      some (⟨j, Function.update x (axis j) (signedClippedRowIndex (sign j) _ ⟨k.val+1,hk⟩)⟩,
        (axis j,!(sign j)))
  kill : ∀ j, ∀ x ∈ rows j, ∀ k : Fin (width j (axis j)), k.val+1 = width j (axis j) →
    L.move (⟨j, Function.update x (axis j) (signedClippedRowIndex (sign j) _ k)⟩,(axis j,sign j)) = none

/-- The global links agree with nearest-neighbor motion strictly
inside each box. Positively orient the prescribed face in each box. -/
def UnionInteriorSteps (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d) : Prop :=
  ∀ j (i : Fin d) (x : ClippedGrid (width j)) (hx : (x i).val+1 < width j i),
    L.move (⟨j,x⟩,(i,true)) =
      some (⟨j,Function.update x i ⟨(x i).val+1,hx⟩⟩,(i,false))

private theorem sum_clipped_union (F : (Σ j, ClippedGrid (width j)) × Port d → ℝ) :
    (∑ x, F x) = ∑ j, ∑ x : ClippedGrid (width j) × Port d, F (⟨j,x.1⟩,x.2) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma]

/-- Summing the local estimates controls global mass by the angular
and transport defects of the actual cross-box kernel. -/
theorem clippedUnion_coercivity (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d)
    (W : ℕ) (hwidth : ∀ j i, 0 < width j i) (hW : ∀ j i, width j i ≤ W)
    (hstep : L.UnionInteriorSteps) (arm : L.UnionArmedRows)
    (θ : ℝ) (hθ : ∀ j, (Fintype.card (ClippedGrid (width j)) : ℝ) /
      ((armedClippedSites (arm.axis j) (arm.rows j)).card : ℝ) ≤ θ)
    (f : (Σ j, ClippedGrid (width j)) × Port d → ℝ) (a : (Σ j, ClippedGrid (width j)) → ℝ) :
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    (∑ x, (f x)^2) ≤ C * ((∑ x, (f x-a x.1)^2) +
      (W : ℝ)^2*(∑ x, (f x-L.forwardPull f x)^2)) := by
  intro C
  let F (j : I) (x : ClippedGrid (width j) × Port d) := f (⟨j,x.1⟩,x.2)
  let G (j : I) (x : ClippedGrid (width j) × Port d) := L.forwardPull f (⟨j,x.1⟩,x.2)
  let A (j : I) (x : ClippedGrid (width j)) := a ⟨j,x⟩
  let E (j : I) := (∑ x, (F j x-A j x.1)^2) + (W : ℝ)^2*(∑ x, (F j x-G j x)^2)
  have hE (j : I) : 0 ≤ E j := by
    unfold E
    positivity
  have h (j : I) : (∑ x, (F j x)^2) ≤ C * E j := by
    have hinner : ClippedPullSteps (F j) (G j) := by
      intro i x hx
      unfold F G
      rw [L.forwardPull_eq_move,hstep j i x hx]
      simp [Port.opposite]
    have hrow (x : ClippedGrid (width j)) (hx : x ∈ arm.rows j)
        (k : Fin (width j (arm.axis j))) (hk : k.val+1 < width j (arm.axis j)) :
        G j (Function.update x (arm.axis j) (signedClippedRowIndex (arm.sign j) _ k),
          (arm.axis j,arm.sign j)) =
        F j (Function.update x (arm.axis j) (signedClippedRowIndex (arm.sign j) _ ⟨k.val+1,hk⟩),
          (arm.axis j,arm.sign j)) := by
      unfold G F
      rw [L.forwardPull_eq_move,arm.step j x hx k hk]
      simp [Port.opposite]
    have hkill (x : ClippedGrid (width j)) (hx : x ∈ arm.rows j)
        (k : Fin (width j (arm.axis j))) (hk : k.val+1 = width j (arm.axis j)) :
        G j (Function.update x (arm.axis j) (signedClippedRowIndex (arm.sign j) _ k),
          (arm.axis j,arm.sign j)) = 0 := by
      unfold G
      rw [L.forwardPull_eq_move,arm.kill j x hx k hk]
      rfl
    refine (clipped_signed_arm_coercivity_of_pull W (hwidth j) (hW j) (F j) (G j) hinner
      (arm.axis j) (arm.sign j) (arm.coordinate j) (arm.rows j) (arm.nonempty j) (arm.representative j)
      hrow hkill (A j)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hE j)
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left (hθ j) (sq_nonneg (d : ℝ)),
      mul_le_mul_of_nonneg_left (hθ j) (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
  calc
    _ = ∑ j, ∑ x, (F j x)^2 := sum_clipped_union _
    _ ≤ ∑ j, C*E j := Finset.sum_le_sum fun j _ => h j
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      unfold E
      rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_clipped_union
        (fun x => (f x-a x.1)^2),sum_clipped_union (fun x => (f x-L.forwardPull f x)^2)]

/-- Fixed-exterior exponential survival across a union of clipped
rectangles, with no restriction on live cross-box links. -/
theorem clippedUnion_block_decay (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d)
    (W : ℕ) (hwidth : ∀ j i, 0 < width j i) (hW : ∀ j i, width j i ≤ W)
    (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (hb : 1 ≤ (W : ℝ)*p)
    (hstep : L.UnionInteriorSteps) (arm : L.UnionArmedRows)
    (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : ∀ j, (Fintype.card (ClippedGrid (width j)) : ℝ) /
      ((armedClippedSites (arm.axis j) (arm.rows j)).card : ℝ) ≤ θ)
    (m k : ℕ) (f : (Σ j, ClippedGrid (width j)) × Port d → ℝ) :
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    440*C*(W : ℝ)^2*p ≤ ((m+1 : ℕ) : ℝ) →
    countNorm ((L.forwardApply p)^[2*m*k] f) ≤ (1/2 : ℝ)^k * countNorm f := by
  intro C hm
  let R := 220*C*(W : ℝ)^2*p
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ 1+2*θ by positivity),
      mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) hθ0]
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hR' : 0 ≤ 110*C*(W : ℝ)^2*p := by have hp0 := hp.1; positivity
  have hR : 0 ≤ R := by dsimp [R]; have hp0 := hp.1; positivity
  refine L.fresh_block_decay_of_potential hp R hR ?_ m k (by linarith only [hm]) f
  intro N f
  have H := L.freshPotential_norm_le_of_resolvent p hp _ hR'
    (fun g => L.forward_resolvent_of_coercivity W hd p C hp hb hC g
      (L.clippedUnion_coercivity W hwidth hW hstep arm θ hθ g
        (fun x => (∑ v : Port d, g (x,v))/(Fintype.card (Port d) : ℝ)))) f N
  exact H.trans_eq (by unfold countNorm R; ring)

/-- Uniform block survival at scale `(B*p)^3/p` on any finite
union of clipped triple boxes with the prescribed number of arms
in each box. The count norm refers to the full surviving mass. -/
theorem clippedUnion_survival_at_scale
    (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d)
    (B : ℕ) (hwidth : ∀ j i, 0 < width j i) (hclip : ∀ j i, width j i ≤ 3*B)
    (hd : 2 ≤ d) (p κ : ℝ) (hp : p ∈ Set.Icc 0 1) (hκ : 0 < κ)
    (hBp : 1 ≤ (B : ℝ)*p) (hstep : L.UnionInteriorSteps) (arm : L.UnionArmedRows)
    (harms : ∀ j, κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ (arm.rows j).card)
    (m k : ℕ) (mass : (Σ j, ClippedGrid (width j)) × Port d → ℝ) :
    let α := (3 : ℝ)^(d-1)/κ
    let C := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*C*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, mass x * (L.forwardApply p)^[2*m*k] (fun _ => 1) x) ≤
      countNorm mass * ((1/2 : ℝ)^k * Real.sqrt
        (Fintype.card ((Σ j, ClippedGrid (width j)) × Port d) : ℝ)) := by
  intro α C hm
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hB : 0 < B := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hBp
    linarith only [hBp]
  let θ := α*((B : ℝ)*p)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; have hp0 := hp.1; positivity
  have hθ (j : I) : (Fintype.card (ClippedGrid (width j)) : ℝ) /
      ((armedClippedSites (arm.axis j) (arm.rows j)).card : ℝ) ≤ θ := by
    have h := clippedArmRatio_le B (hwidth j) (hclip j) (arm.axis j) (arm.coordinate j)
      (arm.rows j) (arm.nonempty j) (arm.representative j) κ ((B : ℝ)*p)
      hκ (by linarith) hB (harms j)
    simpa [θ,α,div_mul_eq_mul_div] using h
  have hcost : 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ ≤ C*((B : ℝ)*p) := by
    dsimp [C,θ]
    have h₁ := mul_le_mul_of_nonneg_left hBp (show 0 ≤ 2+16*(d : ℝ)^2 by positivity)
    nlinarith only [h₁]
  have hb : 1 ≤ ((3*B : ℕ) : ℝ)*p := by push_cast; linarith only [hBp]
  have hblock : 440*(2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ)*((3*B : ℕ) : ℝ)^2*p ≤
      ((m+1 : ℕ) : ℝ) := by
    refine le_trans ?_ hm
    push_cast
    have H := mul_le_mul_of_nonneg_right hcost
      (show 0 ≤ 440*(3*(B : ℝ))^2*p by have := hp.1; positivity)
    nlinarith only [H]
  have h := L.clippedUnion_block_decay (3*B) hwidth hclip hd p hp hb hstep arm θ hθ0 hθ m k
    (fun _ => 1) hblock
  have he : countNorm (fun _ : (Σ j, ClippedGrid (width j)) × Port d => (1 : ℝ)) =
      Real.sqrt (Fintype.card ((Σ j, ClippedGrid (width j)) × Port d) : ℝ) := by simp [countNorm]
  rw [he] at h
  exact (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ mass
    ((L.forwardApply p)^[2*m*k] (fun _ => 1))).trans
    (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))

/-- Survival for a subprobability mass whose atoms are at most
`A / card I`. The number of boxes cancels against this atom bound.
This applies to the unnormalized mass after a selection test. -/
theorem clippedUnion_survival_of_atom_cap
    (L : ExteriorLinks (Σ j, ClippedGrid (width j)) d) [Nonempty I]
    (B : ℕ) (hwidth : ∀ j i, 0 < width j i) (hclip : ∀ j i, width j i ≤ 3*B)
    (hd : 2 ≤ d) (p κ : ℝ) (hp : p ∈ Set.Icc 0 1) (hκ : 0 < κ)
    (hBp : 1 ≤ (B : ℝ)*p) (hstep : L.UnionInteriorSteps) (arm : L.UnionArmedRows)
    (harms : ∀ j, κ*(B : ℝ)^(d-1)/((B : ℝ)*p) ≤ (arm.rows j).card)
    (m k : ℕ) (mass : (Σ j, ClippedGrid (width j)) × Port d → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hn : ∀ x, 0 ≤ mass x) (hM : ∑ x, mass x ≤ 1)
    (hcap : ∀ x, mass x ≤ A/(Fintype.card I : ℝ)) :
    let α := (3 : ℝ)^(d-1)/κ
    let C := 2+16*(d : ℝ)^2*(1+2*α)+16*(d : ℝ)*α
    3960*C*(B : ℝ)^3*p^2 ≤ ((m+1 : ℕ) : ℝ) →
    (∑ x, mass x * (L.forwardApply p)^[2*m*k] (fun _ => 1) x) ≤
      (1/2 : ℝ)^k * Real.sqrt (A*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) := by
  intro α C hm
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcap0 := div_nonneg hA hcard.le
  have hmass : countNorm mass ≤ Real.sqrt (A/(Fintype.card I : ℝ)) := by
    unfold countNorm
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ x, (A/(Fintype.card I : ℝ))*mass x := Finset.sum_le_sum fun x _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hcap x) (hn x)
      _ = (A/(Fintype.card I : ℝ)) * ∑ x, mass x := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hM hcap0
  have hvolume (j : I) : Fintype.card (ClippedGrid (width j)) ≤ (3*B)^d := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    refine (Finset.prod_le_prod (fun i _ => hclip j i)).trans_eq ?_
    simp
  have hsize : Fintype.card ((Σ j, ClippedGrid (width j)) × Port d) ≤
      Fintype.card I * (3*B)^d * (2*d) := by
    rw [Fintype.card_prod,Fintype.card_sigma,show Fintype.card (Port d) = 2*d by simp [Port,mul_comm]]
    apply Nat.mul_le_mul_right
    exact (Finset.sum_le_sum (fun j _ => hvolume j)).trans_eq (by simp)
  have hs : (Fintype.card ((Σ j, ClippedGrid (width j)) × Port d) : ℝ) ≤
      (Fintype.card I : ℝ)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ) := by exact_mod_cast hsize
  have hsqrt := Real.sqrt_le_sqrt hs
  have hnrm := mul_le_mul hmass hsqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcancel : A/(Fintype.card I : ℝ) *
      ((Fintype.card I : ℝ)*((3*B : ℕ) : ℝ)^d*(2*d : ℝ)) =
      A*((3*B : ℕ) : ℝ)^d*(2*d : ℝ) := by field_simp
  rw [← Real.sqrt_mul hcap0,hcancel] at hnrm
  calc
    _ ≤ _ := L.clippedUnion_survival_at_scale B hwidth hclip hd p κ hp hκ hBp hstep arm harms m k mass hm
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hnrm (by positivity)

end LorentzMirror.Retention.ExteriorLinks

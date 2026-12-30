import LorentzMirror.Escape.Retention.ClippedSpatialVariance

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d : ℕ} {width : Fin d → ℕ} (links : ExteriorLinks (ClippedGrid width) d)

private theorem sum_positive_ports_le (f : ClippedGrid width × Port d → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ i : Fin d, ∑ x : ClippedGrid width, f (x,(i,true))) ≤ ∑ x, f x := by
  let e : (Fin d × ClippedGrid width) ↪ (ClippedGrid width × Port d) :=
    ⟨fun q => (q.2,(q.1,true)),fun x y h => Prod.ext
      (congrArg (fun q : ClippedGrid width × Port d => q.2.1) h)
      (congrArg Prod.fst h)⟩
  calc
    _ = ∑ a : Fin d × ClippedGrid width, f (e a) :=
      (Fintype.sum_prod_type (fun a : Fin d × ClippedGrid width => f (e a))).symm
    _ ≤ _ := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

private theorem sum_one_port_le (f : ClippedGrid width × Port d → ℝ)
    (hf : ∀ x, 0 ≤ f x) (v : Port d) :
    (∑ x : ClippedGrid width, f (x,v)) ≤ ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun x _ =>
    Finset.single_le_sum (fun y _ => hf (x,y)) (Finset.mem_univ v)

/-- The mass in a finite physical clipped rectangular box is bounded by its
angular variance and transport energy when its prescribed face rows
end in killing arms. The ratio is the full volume divided by the
volume of those rows. -/
theorem clipped_signed_arm_coercivity_of_pull (W : ℕ) (hwidth : ∀ i, 0 < width i)
    (hW : ∀ i, width i ≤ W) (f g : ClippedGrid width × Port d → ℝ) (hstep : ClippedPullSteps f g)
    (i : Fin d) (sign : Bool) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (hrow : ∀ x ∈ rows, ∀ (j : Fin (width i)) (hj : j.val+1 < width i),
      g (Function.update x i (signedClippedRowIndex sign _ j),(i,sign)) =
        f (Function.update x i (signedClippedRowIndex sign _ ⟨j.val+1,hj⟩),(i,sign)))
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      g (Function.update x i (signedClippedRowIndex sign _ j),(i,sign)) = 0)
    (a : ClippedGrid width → ℝ) :
    let ratio := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
    (∑ x, (f x)^2) ≤
      (2+16*(d : ℝ)^2*(1+2*ratio)+16*(d : ℝ)*ratio) *
        ((∑ x, (f x-a x.1)^2) +
          (W : ℝ)^2*(∑ x, (f x-g x)^2)) := by
  intro θ
  have hN : (armedClippedSites i rows).Nonempty :=
    ⟨Function.update hne.choose i z,Finset.mem_image.mpr
      ⟨(hne.choose,z),Finset.mem_product.mpr ⟨hne.choose_spec,Finset.mem_univ _⟩,rfl⟩⟩
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let A := ∑ x, (f x-a x.1)^2
  let T := ∑ x, (f x-g x)^2
  let X := A + (W : ℝ)^2*T
  have hX : A ≤ X := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hA := sum_positive_ports_le (fun x => (f x-a x.1)^2) (fun _ => sq_nonneg _)
  have hT := sum_positive_ports_le (fun x => (f x-g x)^2) (fun _ => sq_nonneg _)
  have hvar : (∑ x, (a x-(∑ y,a y)/(Fintype.card (ClippedGrid width) : ℝ))^2) ≤
      4*(d : ℝ)*X := by
    refine (clipped_spatial_variance_of_pull hwidth f g hstep a).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ j : Fin d, ((∑ x, (f (x,(j,true))-a x)^2) +
          (W : ℝ)^2*(∑ x, (f (x,(j,true))-g (x,(j,true)))^2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hwl : (width j : ℝ) ≤ W := by exact_mod_cast hW j
        have hs := pow_le_pow_left₀ (Nat.cast_nonneg (width j)) hwl 2
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add hA (mul_le_mul_of_nonneg_left hT (sq_nonneg _))
  have harm : (∑ x ∈ armedClippedSites i rows, (a x)^2) ≤ 2*X := by
    have he := clipped_signed_armed_rows_mass_of_pull f g i sign z rows hrows hrow hkill a
    have ha := sum_one_port_le (fun x => (f x-a x.1)^2) (fun _ => sq_nonneg _) (i,sign)
    have ht := sum_one_port_le (fun x => (f x-g x)^2) (fun _ => sq_nonneg _) (i,sign)
    refine he.trans ?_
    calc
      _ ≤ 2*A + (2*(W : ℝ)^2)*T := by
        apply add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        have hwl : (width i : ℝ) ≤ W := by exact_mod_cast hW i
        have hw := pow_le_pow_left₀ (Nat.cast_nonneg (width i)) hwl 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) ht
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 2*X := by unfold X; ring
  have ha : (∑ x, (a x)^2) ≤ (1+2*θ)*(4*(d : ℝ)*X) + 2*θ*(2*X) :=
    (sq_mass_le_variance_and_arm_rows a _ hN).trans
      (add_le_add (mul_le_mul_of_nonneg_left hvar (by positivity))
        (mul_le_mul_of_nonneg_left harm (by positivity)))
  have hsplit (x : ClippedGrid width × Port d) : (f x)^2 ≤ 2*(f x-a x.1)^2+2*(a x.1)^2 := by
    nlinarith only [sq_nonneg (f x-2*a x.1)]
  calc
    _ ≤ ∑ x, (2*(f x-a x.1)^2+2*(a x.1)^2) := Finset.sum_le_sum fun x _ => hsplit x
    _ = 2*A+4*(d : ℝ)*(∑ x, (a x)^2) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      simp [Port,Fintype.card_prod,← Finset.mul_sum]
      ring
    _ ≤ 2*X+4*(d : ℝ)*((1+2*θ)*(4*(d : ℝ)*X)+2*θ*(2*X)) :=
      add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
        (mul_le_mul_of_nonneg_left ha (by positivity))
    _ = _ := by ring


/-- The positive-face case of the signed-arm estimate. -/
theorem clipped_arm_coercivity_of_pull (W : ℕ) (hwidth : ∀ i, 0 < width i)
    (hW : ∀ i, width i ≤ W) (f g : ClippedGrid width × Port d → ℝ) (hstep : ClippedPullSteps f g)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      g (Function.update x i j,(i,true)) = 0)
    (a : ClippedGrid width → ℝ) :
    let ratio := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
    (∑ x, (f x)^2) ≤
      (2+16*(d : ℝ)^2*(1+2*ratio)+16*(d : ℝ)*ratio) *
        ((∑ x, (f x-a x.1)^2) +
          (W : ℝ)^2*(∑ x, (f x-g x)^2)) := by
  apply clipped_signed_arm_coercivity_of_pull W hwidth hW f g hstep i true z rows hne hrows ?_ ?_ a
  · intro x hx j hj
    have hinner : ((Function.update x i j) i).val+1 < width i := by simpa using hj
    simpa [signedClippedRowIndex,Function.update_idem] using hstep i (Function.update x i j) hinner
  · simpa [signedClippedRowIndex] using hkill

/-- The one-box coercivity estimate using its actual links. -/
theorem clipped_arm_coercivity (W : ℕ) (hwidth : ∀ i, 0 < width i)
    (hW : ∀ i, width i ≤ W) (hstep : links.ClippedInteriorSteps)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      links.move (Function.update x i j,(i,true)) = none)
    (f : ClippedGrid width × Port d → ℝ) (a : ClippedGrid width → ℝ) :
    let ratio := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
    (∑ x, (f x)^2) ≤
      (2+16*(d : ℝ)^2*(1+2*ratio)+16*(d : ℝ)*ratio) *
        ((∑ x, (f x-a x.1)^2) +
          (W : ℝ)^2*(∑ x, (f x-links.forwardPull f x)^2)) :=
  clipped_arm_coercivity_of_pull W hwidth hW f (links.forwardPull f)
    (ClippedInteriorSteps.pullSteps links hstep f) i z rows hne hrows
    (fun x hx j hj => by rw [links.forwardPull_eq_move,hkill x hx j hj]; rfl) a


end LorentzMirror.Retention.ExteriorLinks

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d : ℕ} {width : Fin d → ℕ} (links : ExteriorLinks (ClippedGrid width) d)

/-- Convert a bound on angular and transport defects to a fresh
resolvent bound. The angular dissipation and residual belong to
the same global kernel. -/
theorem forward_resolvent_of_coercivity {ι : Type*} [Fintype ι] (kernel : ExteriorLinks ι d)
    (W : ℕ) (hd : 2 ≤ d) (p C : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hb : 1 ≤ (W : ℝ)*p) (hC : 1 ≤ C) (f : ι × Port d → ℝ)
    (hmass : (∑ x, (f x)^2) ≤ C *
      ((∑ x, (f x-(∑ v : Port d, f (x.1,v))/(Fintype.card (Port d) : ℝ))^2) +
        (W : ℝ)^2*(∑ x, (f x-kernel.forwardPull f x)^2))) :
    Real.sqrt (∑ x, (f x)^2) ≤ 110*C*(W : ℝ)^2*p *
      Real.sqrt (∑ x, (f x-kernel.forwardApply p f x)^2) := by
  let K := C*(W : ℝ)^2*p
  let X := ∑ x, (f x)^2
  let Y := ∑ x, (f x-kernel.forwardApply p f x)^2
  let F := Real.sqrt X
  let R := Real.sqrt Y
  have hC0 : 0 ≤ C := by linarith
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : F^2 = X := Real.sq_sqrt hX0
  have hR : R^2 = Y := Real.sq_sqrt hY0
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) hp.1
  have hBp : 1 ≤ ((W : ℝ)*p)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hb 2
  let a (x : ι) := (∑ v : Port d, f (x,v))/(Fintype.card (Port d) : ℝ)
  let A := ∑ x, (f x-a x.1)^2
  let T := ∑ x, (f x-kernel.forwardPull f x)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have henergy : p^2*A+T ≤ 6*Y+104*p*F*R := kernel.forward_energy_le_residual hd p hp f
  have hX : X ≤ C*(W : ℝ)^2*(6*Y+104*p*F*R) := by
    refine (hmass.trans ?_).trans (mul_le_mul_of_nonneg_left henergy (mul_nonneg hC0 (sq_nonneg _)))
    apply le_trans ?_ (show C*(W : ℝ)^2*(p^2*A+T) ≤ _ from le_rfl)
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC0
    nlinarith only [mul_le_mul_of_nonneg_right hBp hA]
  have hK2 : C*(W : ℝ)^2 ≤ K^2 := by
    have h1 : 1 ≤ C*((W : ℝ)*p)^2 := one_le_mul_of_one_le_of_one_le hC hBp
    nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC0 (sq_nonneg (W : ℝ)))]
  have hscalar : F^2 ≤ 6*(K*R)^2+104*(K*R)*F := by
    have h := mul_le_mul_of_nonneg_right hK2 hY0
    dsimp [K] at h ⊢
    rw [← hF,← hR] at hX
    rw [← hR] at h
    nlinarith only [hX,h]
  have hs : F ≤ 110*(K*R) := by
    by_contra! hn
    have hKR : 0 ≤ K*R := mul_nonneg hK hR0
    have hlt : 0 < F := by linarith
    have hle : K*R ≤ F := by linarith
    have hprod := mul_le_mul_of_nonneg_left hle hKR
    have hp' := mul_lt_mul_of_pos_right hn hlt
    nlinarith only [hscalar,hprod,hp']
  change F ≤ 110*C*(W : ℝ)^2*p*R
  simpa only [K,mul_assoc] using hs

/-- Resolvent estimate for the actual fixed-exterior fresh walk in a
clipped rectangular cell with a set of armed rows on a face. The operator is the
physical scattering law followed by its prescribed exterior transport. -/
theorem clipped_arm_resolvent (W : ℕ) (hwidth : ∀ i, 0 < width i)
    (hW : ∀ i, width i ≤ W) (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hb : 1 ≤ (W : ℝ)*p) (hstep : links.ClippedInteriorSteps)
    (i : Fin d) (z : Fin (width i)) (rows : Finset (ClippedGrid width)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = z)
    (hkill : ∀ x ∈ rows, ∀ j : Fin (width i), j.val+1 = width i →
      links.move (Function.update x i j,(i,true)) = none)
    (f : ClippedGrid width × Port d → ℝ) :
    let θ := (Fintype.card (ClippedGrid width) : ℝ) / ((armedClippedSites i rows).card : ℝ)
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    Real.sqrt (∑ x, (f x)^2) ≤ 110*C*(W : ℝ)^2*p *
      Real.sqrt (∑ x, (f x-links.forwardApply p f x)^2) := by
  intro θ C
  let a (x : ClippedGrid width) := (∑ v : Port d, f (x,v))/(Fintype.card (Port d) : ℝ)
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ 1+2*θ by positivity),
      mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) hθ]
  apply links.forward_resolvent_of_coercivity W hd p C hp hb hC f
  exact links.clipped_arm_coercivity W hwidth hW hstep i z rows hne hrows hkill f a

end LorentzMirror.Retention.ExteriorLinks

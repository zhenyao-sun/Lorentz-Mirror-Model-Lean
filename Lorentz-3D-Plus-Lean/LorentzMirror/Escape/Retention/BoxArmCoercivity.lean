import LorentzMirror.Escape.Retention.BoxSpatialVariance

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d B : ℕ} (links : ExteriorLinks (IndexedBox d B) d)

private theorem sum_positive_ports_le (f : IndexedBox d B × Port d → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ i : Fin d, ∑ x : IndexedBox d B, f (x,(i,true))) ≤ ∑ x, f x := by
  let e : (Fin d × IndexedBox d B) ↪ (IndexedBox d B × Port d) :=
    ⟨fun q => (q.2,(q.1,true)),fun x y h => Prod.ext
      (congrArg (fun q : IndexedBox d B × Port d => q.2.1) h)
      (congrArg Prod.fst h)⟩
  calc
    _ = ∑ a : Fin d × IndexedBox d B, f (e a) :=
      (Fintype.sum_prod_type (fun a : Fin d × IndexedBox d B => f (e a))).symm
    _ ≤ _ := by
      rw [← Finset.sum_map]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

private theorem sum_one_port_le (f : IndexedBox d B × Port d → ℝ)
    (hf : ∀ x, 0 ≤ f x) (i : Fin d) :
    (∑ x : IndexedBox d B, f (x,(i,true))) ≤ ∑ x, f x :=
  (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => hf _) (Finset.mem_univ i)).trans
    (sum_positive_ports_le f hf)

/-- The mass in a finite physical cubical box is bounded by its
angular variance and transport energy when its prescribed face rows
end in killing arms. The ratio is the full volume divided by the
volume of those rows. -/
theorem box_arm_coercivity [NeZero B] (hstep : links.BoxInteriorSteps)
    (i : Fin d) (rows : Finset (IndexedBox d B)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = 0)
    (hkill : ∀ x ∈ rows, ∀ j : Fin B, j.val+1 = B →
      links.move (Function.update x i j,(i,true)) = none)
    (f : IndexedBox d B × Port d → ℝ) (a : IndexedBox d B → ℝ) :
    let ratio := (Fintype.card (IndexedBox d B) : ℝ) / ((armedBoxSites i rows).card : ℝ)
    (∑ x, (f x)^2) ≤
      (2+16*(d : ℝ)^2*(1+2*ratio)+16*(d : ℝ)*ratio) *
        ((∑ x, (f x-a x.1)^2) +
          (B : ℝ)^2*(∑ x, (f x-links.forwardPull f x)^2)) := by
  intro θ
  have hN : (armedBoxSites i rows).Nonempty :=
    ⟨Function.update hne.choose i 0,Finset.mem_image.mpr
      ⟨(hne.choose,0),Finset.mem_product.mpr ⟨hne.choose_spec,Finset.mem_univ _⟩,rfl⟩⟩
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  let A := ∑ x, (f x-a x.1)^2
  let T := ∑ x, (f x-links.forwardPull f x)^2
  let X := A + (B : ℝ)^2*T
  have hX : A ≤ X := le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hA := sum_positive_ports_le (fun x => (f x-a x.1)^2) (fun _ => sq_nonneg _)
  have hT := sum_positive_ports_le (fun x => (f x-links.forwardPull f x)^2) (fun _ => sq_nonneg _)
  have hvar : (∑ x, (a x-(∑ y,a y)/(Fintype.card (IndexedBox d B) : ℝ))^2) ≤
      4*(d : ℝ)*X := by
    refine (links.box_spatial_variance hstep f a).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hA (mul_le_mul_of_nonneg_left hT (sq_nonneg _))) (by positivity)
  have harm : (∑ x ∈ armedBoxSites i rows, (a x)^2) ≤ 2*X := by
    have he := links.box_armed_rows_mass hstep i rows hrows hkill f a
    have ha := sum_one_port_le (fun x => (f x-a x.1)^2) (fun _ => sq_nonneg _) i
    have ht := sum_one_port_le (fun x => (f x-links.forwardPull f x)^2) (fun _ => sq_nonneg _) i
    refine he.trans ?_
    calc
      _ ≤ 2*A + (2*(B : ℝ)^2)*T := add_le_add
        (mul_le_mul_of_nonneg_left ha (by norm_num)) (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = 2*X := by unfold X; ring
  have ha : (∑ x, (a x)^2) ≤ (1+2*θ)*(4*(d : ℝ)*X) + 2*θ*(2*X) :=
    (sq_mass_le_variance_and_arm_rows a _ hN).trans
      (add_le_add (mul_le_mul_of_nonneg_left hvar (by positivity))
        (mul_le_mul_of_nonneg_left harm (by positivity)))
  have hsplit (x : IndexedBox d B × Port d) : (f x)^2 ≤ 2*(f x-a x.1)^2+2*(a x.1)^2 := by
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

end LorentzMirror.Retention.ExteriorLinks

namespace LorentzMirror.Retention.ExteriorLinks

open scoped Classical BigOperators

variable {d B : ℕ} (links : ExteriorLinks (IndexedBox d B) d)

/-- Resolvent estimate for the actual fixed-exterior fresh walk in a
cubical cell with a set of armed rows on a face. The operator is the
physical scattering law followed by its prescribed exterior transport. -/
theorem box_arm_resolvent [NeZero B] (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc 0 1)
    (hb : 1 ≤ (B : ℝ)*p) (hstep : links.BoxInteriorSteps)
    (i : Fin d) (rows : Finset (IndexedBox d B)) (hne : rows.Nonempty)
    (hrows : ∀ x ∈ rows, x i = 0)
    (hkill : ∀ x ∈ rows, ∀ j : Fin B, j.val+1 = B →
      links.move (Function.update x i j,(i,true)) = none)
    (f : IndexedBox d B × Port d → ℝ) :
    let θ := (Fintype.card (IndexedBox d B) : ℝ) / ((armedBoxSites i rows).card : ℝ)
    let C := 2+16*(d : ℝ)^2*(1+2*θ)+16*(d : ℝ)*θ
    Real.sqrt (∑ x, (f x)^2) ≤ 110*C*(B : ℝ)^2*p *
      Real.sqrt (∑ x, (f x-links.forwardApply p f x)^2) := by
  intro θ C
  let a (x : IndexedBox d B) := (∑ v : Port d, f (x,v))/(Fintype.card (Port d) : ℝ)
  let K := C*(B : ℝ)^2*p
  let X := ∑ x, (f x)^2
  let Y := ∑ x, (f x-links.forwardApply p f x)^2
  let F := Real.sqrt X
  let R := Real.sqrt Y
  let A := ∑ x, (f x-a x.1)^2
  let T := ∑ x, (f x-links.forwardPull f x)^2
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hC : 1 ≤ C := by
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (show 0 ≤ 1+2*θ by positivity),
      mul_nonneg hd0 hθ]
  have hC0 : 0 ≤ C := by linarith
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : F^2 = X := Real.sq_sqrt hX0
  have hR : R^2 = Y := Real.sq_sqrt hY0
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) hp.1
  have hBp : 1 ≤ ((B : ℝ)*p)^2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hb 2
  have hmass : X ≤ C*(A+(B : ℝ)^2*T) :=
    links.box_arm_coercivity hstep i rows hne hrows hkill f a
  have henergy : p^2*A+T ≤ 6*Y+104*p*F*R := links.forward_energy_le_residual hd p hp f
  have hX : X ≤ C*(B : ℝ)^2*(6*Y+104*p*F*R) := by
    refine (hmass.trans ?_).trans (mul_le_mul_of_nonneg_left henergy (mul_nonneg hC0 (sq_nonneg _)))
    apply le_trans ?_ (show C*(B : ℝ)^2*(p^2*A+T) ≤ _ from le_rfl)
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC0
    nlinarith only [mul_le_mul_of_nonneg_right hBp hA]
  have hK2 : C*(B : ℝ)^2 ≤ K^2 := by
    have h1 : 1 ≤ C*((B : ℝ)*p)^2 := one_le_mul_of_one_le_of_one_le hC hBp
    nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC0 (sq_nonneg (B : ℝ)))]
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
  change F ≤ 110*C*(B : ℝ)^2*p*R
  simpa only [K,mul_assoc] using hs

end LorentzMirror.Retention.ExteriorLinks

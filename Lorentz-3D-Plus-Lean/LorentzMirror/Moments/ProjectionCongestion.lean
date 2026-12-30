import LorentzMirror.Moments.RetainedProjection
import LorentzMirror.Moments.RouteEnergy
import Mathlib.Algebra.Order.Field.GeomSum

namespace LorentzMirror.Moments

open LorentzMirror.Retention
open scoped BigOperators Classical

variable {d : ℕ}

/-- The number of physical origins in a single ancestor block is at
most the volume of that block, for any clipping of the full grid. -/
theorem physicalAncestorBlock_card (b j : ℕ) (hb : 0 < b) (s : Finset (Site d)) (z : Site d)
    (hem : ∀ x ∈ s, (tileParent b)^[j] x = (tileParent b)^[j] z) :
    s.card ≤ (b ^ j) ^ d := by
  have hB : 0 < (b : ℤ) ^ j := pow_pos (by exact_mod_cast hb) _
  have hC : ((b ^ j : ℕ) : ℤ) = (b : ℤ) ^ j := by push_cast; rfl
  have h (x : s) (i : Fin d) : x.val i / (b : ℤ)^j = z i / (b : ℤ)^j := by
    simpa only [iterate_tileParent_apply] using congrFun (hem x.val x.property) i
  let tag (x : s) (i : Fin d) : Fin (b ^ j) :=
    ⟨(x.val i % (b : ℤ)^j).toNat, by have := Int.emod_lt_of_pos (x.val i) hB; omega⟩
  have hinj : Function.Injective tag := by
    intro x y he
    apply Subtype.ext
    funext i
    have him := congrArg Fin.val (congrFun he i)
    change (x.val i % (b : ℤ)^j).toNat = (y.val i % (b : ℤ)^j).toNat at him
    have hx := Int.emod_nonneg (x.val i) hB.ne'
    have hy := Int.emod_nonneg (y.val i) hB.ne'
    have hx' := Int.emod_add_mul_ediv (x.val i) ((b : ℤ)^j)
    have hy' := Int.emod_add_mul_ediv (y.val i) ((b : ℤ)^j)
    rw [h x i] at hx'
    rw [h y i] at hy'
    omega
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective tag hinj

/-- An oriented link of the full elementary grid. The port identifies
the label even when the same pair is also oriented the other way. -/
abbrev GridLink (d : ℕ) := Site d × Port d

def GridLink.head (f : GridLink d) : Site d := f.1 + f.2.displacement

private theorem card_links_with_tail {b j : ℕ} (hb : 0 < b) (links : Finset (GridLink d))
    (z : Site d) (h : ∀ f ∈ links, (tileParent b)^[j] f.1 = (tileParent b)^[j] z) :
    links.card ≤ 2 * d * ((b ^ j) ^ d) := by
  let src := links.image Prod.fst
  have hs : src.card ≤ (b ^ j) ^ d := by
    apply physicalAncestorBlock_card b j hb src z
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    exact h _ hf
  have hle : links ⊆ src ×ˢ (Finset.univ : Finset (Port d)) := fun f hf =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hf, Finset.mem_univ _⟩
  have hport : Fintype.card (Port d) = 2 * d := by simp [Port, mul_comm]
  calc
    links.card ≤ (src ×ˢ (Finset.univ : Finset (Port d))).card := Finset.card_le_card hle
    _ = (2 * d) * src.card := by rw [Finset.card_product, Finset.card_univ, hport, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hs

private theorem card_links_with_head {b j : ℕ} (hb : 0 < b) (links : Finset (GridLink d))
    (z : Site d) (h : ∀ f ∈ links, (tileParent b)^[j] f.head = (tileParent b)^[j] z) :
    links.card ≤ 2 * d * ((b ^ j) ^ d) := by
  let reverse (f : GridLink d) : GridLink d := (f.head, f.2.opposite)
  have hrev : Function.Involutive reverse := by
    intro f
    apply Prod.ext
    · change f.1 + f.2.displacement + f.2.opposite.displacement = f.1
      rw [Port.displacement_opposite, add_neg_cancel_right]
    · exact Port.opposite_opposite _
  have hc := card_links_with_tail hb (links.image reverse) z (j := j) (by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact h _ hg)
  rwa [Finset.card_image_of_injective _ hrev.injective] at hc

/-- At a fixed level, every original link whose projected route uses
a given retained link has an endpoint in the same ancestor block as
that retained link's tail. This bounds the number of such routes. -/
theorem projectionLevel_congestion {b j : ℕ} (hb : 0 < b)
    (links : Finset (GridLink d)) (z : Site d)
    (h : ∀ f ∈ links, (tileParent b)^[j] f.1 = (tileParent b)^[j] z ∨
      (tileParent b)^[j] f.head = (tileParent b)^[j] z) :
    links.card ≤ 4 * d * ((b ^ j) ^ d) := by
  let a := links.filter (fun f => (tileParent b)^[j] f.1 = (tileParent b)^[j] z)
  let c := links.filter (fun f => (tileParent b)^[j] f.head = (tileParent b)^[j] z)
  have ha := card_links_with_tail hb a z (j := j) (fun f hf => (Finset.mem_filter.mp hf).2)
  have hc := card_links_with_head hb c z (j := j) (fun f hf => (Finset.mem_filter.mp hf).2)
  have hsub : links ⊆ a ∪ c := by
    intro f hf
    exact Finset.mem_union.mpr ((h f hf).imp (fun he => Finset.mem_filter.mpr ⟨hf, he⟩)
      (fun he => Finset.mem_filter.mpr ⟨hf, he⟩))
  calc
    _ ≤ a.card + c.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ 2 * d * (b ^ j) ^ d + 2 * d * (b ^ j) ^ d := Nat.add_le_add ha hc
    _ = _ := by ring

/-- For physical grid routes confined to their original endpoint
ancestors, weighting depth (j) by (b^((2d+1)j)) controls the routed
energy. Signed coefficients have magnitude one on each simple route. -/
theorem projectedRouting_energy {E : Type*} [Fintype E]
    (b h : ℕ) (hb : 2 ≤ b) (links : Finset (GridLink d)) (level : links → ℕ)
    (hlevel : ∀ f, level f ≤ h) (z : E → Site d) (a : E → links → ℝ)
    (ha : ∀ e f, a e f ≠ 0 → (a e f) ^ 2 = 1)
    (hconf : ∀ e f, a e f ≠ 0 →
      (tileParent b)^[level f] f.val.1 = (tileParent b)^[level f] (z e) ∨
      (tileParent b)^[level f] f.val.head = (tileParent b)^[level f] (z e))
    (hlen : ∀ f, (∑ e, (a e f) ^ 2) ≤ 2 * (b : ℝ) ^ (d * level f))
    (flow : links → ℝ) :
    (∑ e, (∑ f, a e f * flow f) ^ 2) ≤
      16 * (d : ℝ) * ∑ f, (b : ℝ) ^ ((2 * d + 1) * level f) * (flow f) ^ 2 := by
  classical
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hb₂ : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  let w (f : links) := (b : ℝ)^((d + 1) * level f)
  have hw (f : links) : 0 < w f := pow_pos hb₀ _
  have hgroup (e : E) (j : ℕ) :
      (∑ f ∈ Finset.univ.filter (fun f : links => level f = j), (a e f)^2 / w f) ≤
        4 * (d : ℝ) * ((b : ℝ)⁻¹)^j := by
    let S := Finset.univ.filter (fun f : links => level f = j ∧ a e f ≠ 0)
    let U := S.image Subtype.val
    have hU : U.card ≤ 4 * d * ((b ^ j) ^ d) := by
      apply projectionLevel_congestion (by omega : 0 < b) U (z e)
      intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hf).2
      simpa only [he] using hconf e f hn
    have hS : S.card ≤ 4 * d * ((b ^ j) ^ d) := by
      simpa only [U, Finset.card_image_of_injective _ Subtype.val_injective] using hU
    have hsum :
        (∑ f ∈ Finset.univ.filter (fun f : links => level f = j), (a e f)^2 / w f) =
          (S.card : ℝ) / (b : ℝ)^((d + 1) * j) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun f : links => level f = j)) (fun f => a e f ≠ 0)]
      have hz : ∑ f ∈ (Finset.univ.filter (fun f : links => level f = j)).filter
          (fun f => ¬a e f ≠ 0), (a e f)^2 / w f = 0 := by
        exact Finset.sum_eq_zero (fun f hf => by
          have hz : a e f = 0 := not_not.mp (Finset.mem_filter.mp hf).2
          simp [hz])
      rw [hz, add_zero]
      have heq : (Finset.univ.filter (fun f : links => level f = j)).filter
          (fun f => a e f ≠ 0) = S := by simp [S, Finset.filter_filter]
      rw [heq]
      have heq' : (∑ f ∈ S, (a e f)^2 / w f) = ∑ _f ∈ S, (1 : ℝ) / (b : ℝ)^((d + 1) * j) :=
        Finset.sum_congr rfl (fun f hf => by
          obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hf).2
          rw [ha e f hn]
          simp [w, he])
      rw [heq', Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum]
    have hcast : (S.card : ℝ) ≤ 4 * (d : ℝ) * ((b : ℝ)^j)^d := by exact_mod_cast hS
    apply (div_le_iff₀ (pow_pos hb₀ _)).mpr
    have hm : ((b : ℝ)⁻¹)^j * (b : ℝ)^((d + 1) * j) = (b : ℝ)^(d * j) := by
      rw [add_mul, one_mul, pow_add, inv_pow]
      field_simp
    rw [mul_assoc, hm]
    simpa only [← pow_mul, Nat.mul_comm j d] using hcast
  have hcong (e : E) : ∑ f, (a e f)^2 / w f ≤ 8 * (d : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset links)) (t := Finset.range (h + 1))
      (fun f _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlevel f)))]
    calc
      _ ≤ ∑ j ∈ Finset.range (h + 1), 4 * (d : ℝ) * ((b : ℝ)⁻¹)^j :=
        Finset.sum_le_sum (fun j _ => hgroup e j)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have hsmall : (b : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hb₂
        have hgeo : (∑ i ∈ Finset.range (h + 1), ((b : ℝ)⁻¹)^i) ≤ 2 := by
          calc
            _ ≤ ∑ i ∈ Finset.range (h + 1), ((2 : ℝ)⁻¹)^i := Finset.sum_le_sum
              (fun i _ => pow_le_pow_left₀ (by positivity) hsmall i)
            _ ≤ _ := by
              rw [← Nat.Ico_zero_eq_range]
              have he := geom_sum_Ico_le_of_lt_one (m := 0) (n := h + 1)
                (x := ((2 : ℝ)⁻¹)) (by norm_num) (by norm_num)
              norm_num at he
              simpa [one_div] using he
        nlinarith [mul_le_mul_of_nonneg_left hgeo (show 0 ≤ 4 * (d : ℝ) by positivity)]
  calc
    _ ≤ (8 * (d : ℝ)) * ∑ f, w f * (flow f)^2 * ∑ e, (a e f)^2 :=
      routed_flow_energy a w flow _ (fun e f hf => (ha e f hf).ge) hw (by positivity) hcong
    _ ≤ _ := by
      calc
        _ ≤ (8 * (d : ℝ)) * ∑ f, w f * (flow f)^2 * (2 * (b : ℝ)^(d * level f)) := by
          gcongr with f
          exact hlen f
        _ = ∑ f, (8 * (d : ℝ)) * (w f * (flow f)^2 * (2 * (b : ℝ)^(d * level f))) := by
          rw [Finset.mul_sum]
        _ = ∑ f, (16 * (d : ℝ)) * ((b : ℝ) ^ ((2 * d + 1) * level f) * (flow f)^2) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [show (2 * d + 1) * level f = (d + 1) * level f + d * level f by ring, pow_add]
          dsimp [w]
          ring
        _ = _ := by rw [Finset.mul_sum]


/-- Testing the confined routes against the retained face drops gives
the weighted dual inequality for the projected differences. -/
theorem projectedRouting_dual {E : Type*} [Fintype E]
    (b h : ℕ) (hb : 2 ≤ b) (links : Finset (GridLink d)) (level : links → ℕ)
    (hlevel : ∀ f, level f ≤ h) (z : E → Site d) (a : E → links → ℝ)
    (ha : ∀ e f, a e f ≠ 0 → (a e f)^2 = 1)
    (hconf : ∀ e f, a e f ≠ 0 →
      (tileParent b)^[level f] f.val.1 = (tileParent b)^[level f] (z e) ∨
      (tileParent b)^[level f] f.val.head = (tileParent b)^[level f] (z e))
    (hlen : ∀ f, (∑ e, (a e f)^2) ≤ 2 * (b : ℝ)^(d * level f))
    (projected : Site d → ℝ) (drop : E → ℝ)
    (telescopes : ∀ f : links, projected f.val.head - projected f.val.1 = ∑ e, a e f * drop e)
    (flow : links → ℝ) :
    (∑ f : links, flow f * (projected f.val.head - projected f.val.1)) ^ 2 ≤
      (16 * (d : ℝ) * ∑ e, (drop e)^2) *
        ∑ f, (b : ℝ)^((2 * d + 1) * level f) * (flow f)^2 := by
  classical
  have hsum : (∑ f : links, flow f * (projected f.val.head - projected f.val.1)) =
      ∑ e, drop e * ∑ f, a e f * flow f := by
    simp only [telescopes, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  rw [hsum]
  calc
    _ ≤ (∑ e, (drop e)^2) * ∑ e, (∑ f, a e f * flow f)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      have h := projectedRouting_energy b h hb links level hlevel z a ha hconf hlen flow
      simpa only [mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end LorentzMirror.Moments

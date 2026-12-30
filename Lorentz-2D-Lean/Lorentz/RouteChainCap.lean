module

public import Lorentz.RouteChainAssembly
public import Lorentz.ExposureSwitchCap

@[expose] public section

namespace Lorentz.Geometry

open Lorentz.Surgery LocalCounts
open scoped ENNReal BigOperators

/-- A change at any finite set of sites adds at most two genuinely new
unoriented long terminal paths per site. -/
theorem longCount_le_of_agree_off (inside changed : Finset Vertex) (region : Set Point)
    (span : ℝ) (ω Ω : Config) (h : ∀ x ∉ changed, ω x = Ω x) :
    longCount inside region span Ω ≤ longCount inside region span ω + 2 * changed.card := by
  classical
  induction changed using Finset.induction_on generalizing Ω with
  | empty =>
    have he : Ω = ω := funext fun x ↦ (h x (by simp)).symm
    simp [he]
  | @insert v changed hv ih =>
    let mid := Function.update Ω v (ω v)
    have hmid (x : Vertex) (hx : x ∉ changed) : ω x = mid x := by
      by_cases he : x = v
      · simp [mid, he]
      · rw [show mid x = Ω x from Function.update_of_ne he _ _]
        exact h x (by simp [he, hx])
    have hr : Function.update mid v (Ω v) = Ω := by
      funext x
      by_cases he : x = v
      · simp [he]
      · simp [mid, Function.update_of_ne he]
    have hl := Exposure.longCount_update_le_add_two inside region span mid v (Ω v)
    rw [hr] at hl
    have hprev := ih mid hmid
    rw [Finset.card_insert_of_notMem hv]
    omega

private noncomputable def leftoverWords {α : Type*} (F : Finset α) (n : ℕ) : Finset (List α) :=
  open Classical in (Fintype.piFinset (fun _ : Fin n ↦ F)).image List.ofFn

private theorem mem_leftoverWords {α : Type*} (F : Finset α) {n : ℕ} {w : List α}
    (hn : w.length = n) (h : ∀ x ∈ w, x ∈ F) : w ∈ leftoverWords F n := by
  classical
  subst n
  have hm : w.get ∈ Fintype.piFinset (fun _ : Fin w.length ↦ F) :=
    Fintype.mem_piFinset.mpr fun i ↦ h _ (List.get_mem _ _)
  exact Finset.mem_image.mpr ⟨w.get, hm, List.ofFn_get w⟩

private theorem leftoverWords_card_le {α : Type*} (F : Finset α) (n : ℕ) :
    (leftoverWords F n).card ≤ F.card ^ n := by
  classical
  unfold leftoverWords
  exact Finset.card_image_le.trans_eq (Fintype.card_piFinset_const F n)

/-- Forget the ordered labels after counting inverse inputs. The actual
long cap puts each of the `n` leftovers in one oriented terminal list. -/
theorem routeChain_forget_leftovers {inside sites : Finset Vertex} {Z : Type*} [DecidableEq Z]
    (q : ℝ) (hq : 0 < q ∧ q < 1) (n cap : ℕ) (span : ℝ)
    (out : Finset (RouteChainRecord inside)) (result : Finset Z)
    (key : RouteChainRecord inside → Z) (field : Z → Config)
    (hkey : ∀ o ∈ out, key o ∈ result)
    (hfield : ∀ o ∈ out, field (key o) = o.1)
    (hUnique : ∀ a ∈ out, ∀ b ∈ out, key a = key b → a.2.2 = b.2.2 → a = b)
    (hlabels : ∀ o ∈ out, o.2.2.length = n ∧
      (∀ a ∈ o.2.2, spanTest Set.univ span (a.trace o.1)) ∧
      longCount inside Set.univ span o.1 ≤ cap) :
    (∑ o ∈ out, iidLaw q hq (patternCylinder sites o.1)) ≤
      ((2 * cap : ℕ) : ℝ≥0∞) ^ n * ∑ z ∈ result, iidLaw q hq (patternCylinder sites (field z)) := by
  classical
  have hFiber (z : Z) (_ : z ∈ result) : (out.filter fun o ↦ key o = z).card ≤ (2 * cap) ^ n := by
    let S := out.filter fun o ↦ key o = z
    by_cases hnonempty : S.Nonempty
    · let long := Finset.univ.filter fun a : CutStub inside ↦ spanTest Set.univ span (a.trace (field z))
      obtain ⟨o, ho⟩ := hnonempty
      have hfield' (a : RouteChainRecord inside) (ha : a ∈ S) : a.1 = field z := by
        obtain ⟨haOut, haEq⟩ := Finset.mem_filter.mp ha
        rw [← haEq, hfield a haOut]
      have hcap := (hlabels o (Finset.mem_filter.mp ho).1).2.2
      rw [hfield' o ho] at hcap
      have hcount : long.card ≤ 2 * cap := by
        change orientedWindowCount inside (spanTest Set.univ span) (field z) ≤ 2 * cap
        rw [orientedLongCount_eq]
        exact Nat.mul_le_mul_left _ hcap
      have hMap : Set.MapsTo (fun a : RouteChainRecord inside ↦ a.2.2) ↑S ↑(leftoverWords long n) := by
        intro a ha
        have h := hlabels a (Finset.mem_filter.mp ha).1
        apply mem_leftoverWords long h.1
        intro b hb
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [hfield' a ha] using h.2.1 b hb
      have hInj : Set.InjOn (fun a : RouteChainRecord inside ↦ a.2.2) ↑S := by
        intro a ha b hb he
        obtain ⟨ha₀, ha₁⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb₀, hb₁⟩ := Finset.mem_filter.mp hb
        exact hUnique a ha₀ b hb₀ (ha₁.trans hb₁.symm) he
      exact (Finset.card_le_card_of_injOn _ hMap hInj).trans
        ((leftoverWords_card_le _ _).trans (Nat.pow_le_pow_left hcount _))
    · simp [S, Finset.not_nonempty_iff_eq_empty.mp hnonempty]
  have h := sum_le_of_bounded_preimages out result key
    (fun o ↦ iidLaw q hq (patternCylinder sites o.1))
    (fun z ↦ iidLaw q hq (patternCylinder sites (field z))) 1 ((2 * cap) ^ n) hkey
    (by intro o ho; simp [hfield o ho]) hFiber
  simpa only [Nat.cast_pow, mul_one] using h

end Lorentz.Geometry

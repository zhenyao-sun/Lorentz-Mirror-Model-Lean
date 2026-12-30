import LorentzMirror.Homogenization.SignedErgodicity.WindowVariance
import LorentzMirror.Homogenization.SignedErgodicity.CollisionExhaustion

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

variable {d : ℕ}

/-- Assign a colliding pair of windows to a named pair of retained
incidences. A uniform charge cap per incidence bounds the ordered
window-pair load by its square, including witnesses shared by several
windows. -/
theorem windowCollision_card_le_coreCollision {ι : Type*}
    (I : Finset ι) (ω : Environment d) (win : ι → Finset (State d))
    (K : Set (Site d)) (S : Finset (State d)) (load : ℕ)
    (reach : ι → State d → Prop)
    (hload : ∀ a, (I.filter (fun i => reach i a)).card ≤ load)
    (choosePair : ∀ i ∈ I, ∀ j ∈ I, ZeroWindowCollision ω (win i) (win j) →
      ∃ a ∈ S, ∃ b ∈ S, a.1 ∈ K ∧ b.1 ∈ K ∧ Nonreturning ω a ∧ Nonreturning ω b ∧
        trajectoryBonds ω a = trajectoryBonds ω b ∧ reach i a ∧ reach j b) :
    ((I ×ˢ I).filter (fun ij => ZeroWindowCollision ω (win ij.1) (win ij.2))).card ≤
      load^2 * zeroCoreCollisionCount ω K S := by
  let pairs := (I ×ˢ I).filter (fun ij => ZeroWindowCollision ω (win ij.1) (win ij.2))
  let dst := (S ×ˢ S).filter (fun ab => ab.1.1 ∈ K ∧ ab.2.1 ∈ K ∧
    Nonreturning ω ab.1 ∧ Nonreturning ω ab.2 ∧ trajectoryBonds ω ab.1 = trajectoryBonds ω ab.2)
  have hex (ij : ι × ι) (hij : ij ∈ pairs) :
      ∃ ab ∈ dst, reach ij.1 ab.1 ∧ reach ij.2 ab.2 := by
    obtain ⟨hij,hcol⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    obtain ⟨a,ha,b,hb,hka,hkb,hna,hnb,he,hr,hq⟩ := choosePair _ hi _ hj hcol
    exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hka,hkb,hna,hnb,he⟩,hr,hq⟩
  choose map hmap hreach using hex
  by_cases hn : pairs.Nonempty
  swap
  · change pairs.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨ij₀,h₀⟩ := hn
  let f (ij : ι × ι) : State d × State d := if h : ij ∈ pairs then map ij h else map ij₀ h₀
  have hf (ij : ι × ι) (hij : ij ∈ pairs) : f ij ∈ dst := by
    simpa only [f,dif_pos hij] using hmap ij hij
  have ht (ab : State d × State d) : (pairs.filter (fun ij => f ij = ab)).card ≤ load^2 := by
    calc
      _ ≤ ((I.filter (fun i => reach i ab.1)) ×ˢ (I.filter (fun j => reach j ab.2))).card := by
        apply Finset.card_le_card
        intro ij hij
        obtain ⟨hp,he⟩ := Finset.mem_filter.mp hij
        have hs := (Finset.mem_filter.mp hp).1
        obtain ⟨hi,hj⟩ := Finset.mem_product.mp hs
        have hh := hreach ij hp
        rw [← show f ij = map ij hp by simp [f,hp],he] at hh
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hi,hh.1⟩,Finset.mem_filter.mpr ⟨hj,hh.2⟩⟩
      _ ≤ _ := by rw [Finset.card_product,pow_two]; exact Nat.mul_le_mul (hload _) (hload _)
  change pairs.card ≤ load^2*dst.card
  rw [Finset.card_eq_sum_card_fiberwise hf]
  calc
    _ ≤ ∑ _ab ∈ dst, load^2 := Finset.sum_le_sum fun ab _ => ht ab
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]

end LorentzMirror.Homogenization

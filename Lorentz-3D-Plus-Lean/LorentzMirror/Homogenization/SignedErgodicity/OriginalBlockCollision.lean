import LorentzMirror.Homogenization.SignedErgodicity.AnnealedAncestorPair
import LorentzMirror.Homogenization.SignedErgodicity.BlockAncestorCount

open MeasureTheory
open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Homogenization

open Moments Retention Affine.Raw
open Moments.CutVolume

private theorem collisionBlock_card {d : ℕ} (c : Site d) (R : ℕ) :
    (cellSites c R).card = R^d := by
  rw [cellSites,Finset.card_image_of_injective]
  · simp
  · intro u v he
    funext i
    apply Fin.ext
    have hi := congrFun he i
    exact_mod_cast add_left_cancel hi

set_option maxHeartbeats 900000 in
/-- Annealed count in a translated (b^k)-cell observation block
under the original marked matching law, with uniform constants in
the enclosing height and observation translation. -/
theorem originalBlockCollision_le {n B b top : ℕ} [NeZero B]
    (anchor cell : Site (n+3)) (p slope : ℝ)
    (a : Fin (n+3)) (hb : 3 ≤ b) (L sliceCap M h k : ℕ)
    (hhtop : h ≤ top) (hhk : h ≤ k)
    (hK : sliceCap < B) (hs : 2*((n+3 : ℕ) : ℝ) < slope)
    (hP : 0 < B^((n+3)-1)-2*(sliceCap*B^((n+3)-2)))
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (transverse : Fin (n+3) → Fin (n+3)) (hne : ∀ i, transverse i ≠ i)
    (cuts : CutSample (cellSites anchor (B*b^top))) :
    let d := n+3
    let V := sampleVolume (cellSites anchor (B*b^top)) cuts
    let region := cellSites (scaledCellCorner anchor B cell) (B*b^k)
    let P := B^(d-1)-2*(sliceCap*B^(d-2))
    let D : ℝ := (4*d : ℕ)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let A := 8*(L : ℝ)*(L+1)+128*(d : ℝ)^2*L*(L+1)^3/slope^2
    let F := 8*(L : ℝ)+128*(d : ℝ)^2*L*(L+1)^2/slope^2
    let G := (Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2*((10*F+20)/(P : ℝ))
    let N := ((B : ℝ)*(b : ℝ)^k)^d
    (∫ ξ, ((selectedSamePathPairs V (fun x => (ξ x).2)
      (fullBoxKineticCore anchor (by omega : 0 < b) L sliceCap M slope
        ((cellSites anchor (B*b^top)).restrict ξ,cuts)) region).card : ℝ) ∂markedEnvironmentLaw d p)/N^2 ≤
      (8*D+32*D^2*A)/N + 32*(D*2^d)^2*G*η^h := by
  intro d V region P D η A F G N
  let cells := cellSites cell (b^k)
  have hb₀ : 0 < b := by omega
  have hcover (i x : Site d) (hx : x ∈ region)
      (hi : x ∈ cellSites (scaledCellCorner anchor B i) B) : i ∈ cells :=
    block_cell_cover anchor cell i x (NeZero.pos B) hx hi
  have he := fullBox_integral_originalPairs anchor hb₀ L sliceCap M slope cuts region p
  have hf := fullBox_integral_ancestorPairs anchor p slope a hb L sliceCap M h
    hhtop hK hs hP hη transverse hne region cells hcover cuts
  dsimp only at he hf
  rw [he] at hf
  let Z := D*(B : ℝ)^d*((b : ℝ)^d)^h*(cells.image ((tileParent b)^[h])).card
  have hn : 0 < N := by
    dsimp [N]
    exact pow_pos (mul_pos (by exact_mod_cast (NeZero.pos B)) (pow_pos (by exact_mod_cast hb₀) _)) _
  have hreg : (region.card : ℝ) = N := by
    dsimp only [region,N]
    rw [collisionBlock_card]
    push_cast
    rfl
  have hzcap : Z ≤ D*2^d*N := by
    have hcount := block_ancestor_card_le cell hb₀ hhk (b := b)
    have hpow : (1 : ℝ) ≤ (b : ℝ)^(k-h) :=
      one_le_pow₀ (by exact_mod_cast hb₀)
    have hsize : ((cells.image ((tileParent b)^[h])).card : ℝ) ≤ (2*(b : ℝ)^(k-h))^d := by
      exact (by exact_mod_cast hcount : (_ : ℝ) ≤ ((b : ℝ)^(k-h)+1)^d).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) d)
    calc
      Z ≤ D*(B : ℝ)^d*((b : ℝ)^d)^h*(2*(b : ℝ)^(k-h))^d :=
        mul_le_mul_of_nonneg_left hsize (by dsimp [D]; positivity)
      _ = _ := by
        dsimp only [N]
        have hjoin : ((b : ℝ)^h)^d*((b : ℝ)^(k-h))^d = ((b : ℝ)^k)^d := by
          rw [← mul_pow,← pow_add,show h+(k-h) = k by omega]
        rw [mul_pow, mul_pow,← pow_mul, Nat.mul_comm d h, pow_mul (b : ℝ) h d]
        calc
          _ = D*(B : ℝ)^d*2^d*(((b : ℝ)^h)^d*((b : ℝ)^(k-h))^d) := by ring
          _ = _ := by rw [hjoin]; ring
  have hz0 : 0 ≤ Z := by dsimp [Z,D]; positivity
  have hG : 0 ≤ G := by dsimp [G,F]; positivity
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hzcap 2) (mul_nonneg hG (pow_nonneg hη0 h))
  apply (div_le_iff₀ (pow_pos hn 2)).mpr
  have hf' : (∫ ξ, ((selectedSamePathPairs V (fun x => (ξ x).2)
      (fullBoxKineticCore anchor hb₀ L sliceCap M slope ((cellSites anchor (B*b^top)).restrict ξ,cuts))
      region).card : ℝ) ∂markedEnvironmentLaw d p) ≤
      4*(2*D*region.card+4*(2*D^2*region.card*A+2*Z^2*(η^h*G))) := by
    convert hf using 1
    <;> dsimp [G,D,d,V,A,Z,F,η,P,cells,fullBoxKineticCore]
    <;> first | rfl | ring
  rw [hreg] at hf'
  refine hf'.trans ?_
  have hcancel : (8*D+32*D^2*A)/N*N^2 = (8*D+32*D^2*A)*N := by field_simp
  rw [add_mul,hcancel]
  nlinarith only [hsq]

end LorentzMirror.Homogenization

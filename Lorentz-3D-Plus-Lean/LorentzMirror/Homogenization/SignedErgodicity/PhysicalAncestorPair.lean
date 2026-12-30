import LorentzMirror.Homogenization.SignedErgodicity.PhysicalEndpointTransfer
import LorentzMirror.Homogenization.SignedErgodicity.AncestorMassCover

open scoped Classical BigOperators ENNReal

namespace LorentzMirror.Affine.Raw

open Moments Retention CutVolume DirectedNetwork

private theorem directed_energy_abs_le {I T E : Type*} [Fintype E]
    (G : DirectedNetwork I T E) (u : I → ℝ) :
    G.energy (fun x => |u x|) ≤ G.energy u := by
  have hz (t : I ⊕ T) : zeroExtend (fun x => |u x|) t = |zeroExtend u t| := by
    cases t <;> simp
  unfold energy energyPair
  apply Finset.sum_le_sum
  intro e _
  simp only [gradient,hz,← sq]
  have h := pow_le_pow_left₀
    (abs_nonneg (|zeroExtend u (G.head e)|-|zeroExtend u (G.tail e)|))
    (abs_abs_sub_abs_le_abs_sub (zeroExtend u (G.head e)) (zeroExtend u (G.tail e))) 2
  simpa only [sq_abs] using h

set_option maxHeartbeats 1400000 in
/-- The genuine same-path count in a positive physical report is bounded
by a local incidence cost and a decaying ancestor-mean cost. The
selected sites are covered by actual elementary cells. -/
theorem physicalAncestor_pair_budget {n B : ℕ} [NeZero B] {V : CutVolume (n+3)}
    {ω : Environment (n+3)} {mark : Site (n+3) → Bool}
    (b H : ℕ) (base : Site (n+3) → Prop) (root ghost : Site (n+3)) (axis : Fin (n+3))
    (X : PhysicalCellMeans V ω mark B (physicalTileFrontier b H base {root} H))
    (s : V.PathSigns ω) (flags : V.sites → Bool) (hflags : ∀ x, flags x = mark x.val)
    (h : ℕ) (hh : h ≤ H) (hb : 3 ≤ b)
    (hroot : physicalTileGood b base H root) (hface : axisStep root ghost axis)
    (volume : ∀ z ∈ V.sites, ∃ x : Site (n+3), (tileParent b)^[H] x ∈ ({root} : Finset _) ∧
      z ∈ cellSites (scaledCellCorner X.origin B x) B)
    (P : ℝ) (hP : 0 < P)
    (shared : ∀ (i j : ↥(physicalTileFrontier b H base {root} H)) q, j.val = GridLink.head (i.val,(q,true)) → P ≤ (X.sharedPorts i j q).card)
    (outer : ∀ (i : ↥(physicalTileFrontier b H base {root} H)) (v : Port (n+3)),
      (tileParent b)^[H] (GridLink.head (i.val,v)) ∉ ({root} : Finset _) →
      P ≤ (V.completeFacePorts ω (X.inside i) v.1).card)
    (slope : ℝ) (hslope : 0 < slope) (expand : X.Expands slope)
    (hη : ((2*(n+3) : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1)) < 1)
    (region cells : Finset (Site (n+3)))
    (cover : ∀ i : physicalTileFrontier b H base {root} H, ∀ x ∈ region, x ∈ cellSites (X.corner i) B → i.val ∈ cells)
    (p : ℝ) (hpos : let blank := fun x h => X.blank x.val ((hflags x).symm.trans h)
      fairProfileLaw V.sites V.cuts p (Finset.univ.map
        ((V.exposureBoxOrientation ω s).compressedFairProfile flags (V.exposureKnown ω X.core)
          (V.exposure_feasible ω s X.core flags blank))) ≠ 0) :
    let blank := fun x h => X.blank x.val ((hflags x).symm.trans h)
    let Q := V.exposureBoxOrientation ω s
    let C := V.exposureCompression ω s X.core flags blank
    let known := V.exposureKnown ω X.core
    let W := V.exposure_feasible ω s X.core flags blank
    let m := (X.maxMarks : ℝ)
    let d := n+3
    let D : ℝ := (4*d : ℕ)
    let η := ((2*d : ℕ) : ℝ)*((12+30*((n : ℝ)+6))/(b : ℝ)^(n+1))
    let L := (cells.image ((tileParent b)^[h])).card
    let A := 8*m*(m+1)+128*(d : ℝ)^2*m*(m+1)^3/slope^2
    let F := 8*m+128*(d : ℝ)^2*m*(m+1)^2/slope^2
    let M := η^h*(Real.sqrt ((b^d : ℕ) : ℝ)/(1-Real.sqrt η)+1)^2*((10*F+20)/P)
    let Z := D*(B : ℝ)^d*((b : ℝ)^d)^h*L
    (∑ z : (C).graph.AcyclicAssignments × (Q).InactiveCompletions flags (known),
      ((Q).fairJointAtom flags (known) (W) p z).toReal *
        ((selectedSamePathPairs V (decodedFairEnvironment V ω s X.core flags blank z)
          X.core region).card : ℝ)) ≤ 4*(2*D*region.card+4*(2*D^2*region.card*A+2*Z^2*M)) := by
  intro blank Q C known W m d D η L A F M Z
  let O := V.orientationFromSigns ω X.core s
  let N := V.directed ω X.core O
  have hmarked (x : V.sites) (hx : x.val ∈ X.core) : flags x = true := by
    simp only [PhysicalCellMeans.core,retainedCore,Finset.mem_filter] at hx
    exact (hflags x).trans hx.2.1
  let keep (x : V.Interior ω X.core) := x.val.val ∈ region
  let ch (x : V.Interior ω X.core) := (N).maskedIncidence keep x
  let points := (Finset.univ : Finset (V.Interior ω X.core)).filter keep
  have hcard : points.card ≤ region.card := by
    apply Finset.card_le_card_of_injOn (fun x : V.Interior ω X.core => x.val.val)
    · exact fun x hx => (Finset.mem_filter.mp hx).2
    · exact fun _ _ _ _ hx => Subtype.ext (Subtype.ext hx)
  have hch0 (x) : 0 ≤ ch x := by
    unfold ch maskedIncidence outDegree inDegree outFlux inFlux
    split
    · exact add_nonneg (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
        (Finset.sum_nonneg (fun _ _ => by split <;> norm_num))
    · exact le_rfl
  have hchD (x) : ch x ≤ D := by
    unfold ch maskedIncidence
    split
    · rw [← V.orientationFromSigns_balanced ω X.core s x]
      have hx := V.orientationFromSigns_outDegree_le ω X.core s x
      dsimp only [D,d]
      push_cast at hx ⊢
      dsimp only [N,O]
      linarith
    · dsimp [D]; positivity
  have hchOff (x) (hx : x ∉ points) : ch x = 0 := by
    have hnot : ¬ keep x := fun hk => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
    simp [ch,maskedIncidence,hnot]
  have hchSum : ∑ x, ch x ≤ D*region.card := by
    calc
      _ = ∑ x ∈ points, ch x := (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hchOff x hx)).symm
      _ ≤ ∑ _x ∈ points, D := Finset.sum_le_sum fun x _ => hchD x
      _ ≤ _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; gcongr
  have hchSq : ∑ x, (ch x)^2 ≤ D^2*region.card := by
    calc
      _ ≤ ∑ x, D*ch x := Finset.sum_le_sum fun x _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hchD x) (hch0 x)
      _ ≤ _ := by rw [← Finset.mul_sum,pow_two,mul_assoc]; exact mul_le_mul_of_nonneg_left hchSum (by positivity)
  obtain ⟨cell,hcell,hcount,hres⟩ := X.coreCellCharges O hslope expand
  let S := points.image cell
  have hS (i : ↥(physicalTileFrontier b H base {root} H)) (hi : i ∈ S) : i.val ∈ cells := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact cover _ _ (Finset.mem_filter.mp hx).2 (hcell x)
  have hL : (S.image (fun i : ↥(physicalTileFrontier b H base {root} H) => (tileParent b)^[h] i.val)).card ≤ L := by
    apply Finset.card_le_card
    rintro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨i.val,hS i hi,rfl⟩
  have hA : 0 ≤ A := by dsimp [A,m]; positivity
  have hM : 0 ≤ M := by dsimp [M,F,m,η]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z,D]; positivity
  have hOld (u : V.Interior ω X.core → ℝ) :
      (∑ x, ch x*u x)^2 ≤ (2*D^2*region.card*A+2*Z^2*M)*(N).energy u := by
    let v (x : V.Interior ω X.core) := |u x|
    let E := (N).energy v
    have hE : 0 ≤ E := (N).energy_nonneg _
    have hev : E ≤ (N).energy u := directed_energy_abs_le N u
    have hm (i : ↥(physicalTileFrontier b H base {root} H)) : 0 ≤ X.mean v i := by dsimp [PhysicalCellMeans.mean,v]; positivity
    let Wgt (i : ↥(physicalTileFrontier b H base {root} H)) := ∑ x ∈ points.filter (fun x => cell x = i), ch x
    have hW0 (i) : 0 ≤ Wgt i := Finset.sum_nonneg (fun x _ => hch0 x)
    have hW (i) : Wgt i ≤ D*(B : ℝ)^d := by
      calc
        _ ≤ ∑ _x ∈ points.filter (fun x => cell x = i), D := Finset.sum_le_sum (fun x _ => hchD x)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
          gcongr
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _) )).trans (hcount i)
    have hsum : (∑ x, ch x*X.mean v (cell x)) = ∑ i ∈ S, Wgt i*X.mean v i := by
      rw [← Finset.sum_subset (Finset.subset_univ points) (fun x _ hx => by rw [hchOff x hx,zero_mul]),
        ← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem cell hx)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    have hmean : (∑ x, ch x*X.mean v (cell x))^2 ≤ Z^2*M*E := by
      rw [hsum]
      have ha := physicalAncestorCoveredMeanGround b n H h hb hh base root ghost axis hroot hface
        S Wgt (D*(B : ℝ)^d) (fun i _ => ⟨hW0 i,hW i⟩) (by positivity) (X.mean v) hm hη
      have hpj := X.physicalProjection_comparison_energy b H {root} volume P hP shared outer O v hslope expand
      dsimp only at hpj ha
      refine ha.trans ?_
      have hη0 : 0 ≤ η := by dsimp [η]; positivity
      have hK : 0 ≤ η^h*(√((b^d : ℕ) : ℝ)/(1-√η)+1)^2 := by positivity
      have hpre := mul_le_mul_of_nonneg_left hpj
        (show 0 ≤ (D*(B:ℝ)^d*((b:ℝ)^d)^h*(S.image (fun i : ↥(physicalTileFrontier b H base {root} H) => (tileParent b)^[h] i.val)).card)^2 *
          (η^h*(√((b^d : ℕ) : ℝ)/(1-√η)+1)^2) by positivity)
      refine hpre.trans ?_
      change _ ≤ Z^2*((η^h*(√((b^d : ℕ) : ℝ)/(1-√η)+1)^2)*((10*F+20)/P))*E
      have hz : D*(B:ℝ)^d*((b:ℝ)^d)^h*
          ((S.image (fun i : ↥(physicalTileFrontier b H base {root} H) => (tileParent b)^[h] i.val)).card : ℝ) ≤ Z := by
        dsimp only [Z]
        gcongr
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ D*(B:ℝ)^d*((b:ℝ)^d)^h*
          ((S.image (fun i : ↥(physicalTileFrontier b H base {root} H) => (tileParent b)^[h] i.val)).card : ℝ)) hz 2
      have hh' := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ M*E)
      dsimp only [M,F,m,d,E] at hh' ⊢
      nlinarith only [hh']
    have hdev := (hres v ch).trans (mul_le_mul_of_nonneg_right hchSq (mul_nonneg hA hE))
    have hd : (∑ x, ch x*v x) =
        (∑ x, ch x*(v x-X.mean v (cell x)))+∑ x, ch x*X.mean v (cell x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have hs := sq_drop_le_two_grounded (∑ x, ch x*(v x-X.mean v (cell x)))
      (-(∑ x, ch x*X.mean v (cell x)))
    rw [sub_neg_eq_add,neg_sq,← hd] at hs
    have hpow : (∑ x, ch x*v x)^2 ≤ (2*D^2*region.card*A+2*Z^2*M)*E :=
      hs.trans (by nlinarith only [hmean,hdev])
    have habs : |∑ x, ch x*u x| ≤ ∑ x, ch x*v x :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by rw [abs_mul,abs_of_nonneg (hch0 x)]))
    have ha := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at ha
    exact ha.trans (hpow.trans (mul_le_mul_of_nonneg_left hev (by positivity)))
  exact (fairProfile_selectedSamePathPairs_le_endpointCharges V ω s X.core flags blank
    hmarked p hpos region _ (by positivity) hOld).trans
    (by
      change 4*(2*(∑ x, ch x)+4*(2*D^2*region.card*A+2*Z^2*M)) ≤ _
      linarith only [hchSum])

end LorentzMirror.Affine.Raw

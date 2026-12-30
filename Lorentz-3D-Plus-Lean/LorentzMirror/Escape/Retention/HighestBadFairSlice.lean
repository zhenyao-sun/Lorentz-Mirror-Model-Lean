import LorentzMirror.Escape.Retention.HighestBadGroundedCurrent
import LorentzMirror.Escape.Retention.OriginalSelectedWitnessHalf
import LorentzMirror.Escape.RootLate.WitnessLoadInstantiation
import LorentzMirror.Escape.RootLate.OriginalRetainedReports
import LorentzMirror.Moments.PhysicalFaceDensity

namespace LorentzMirror.Retention

open CurrentLevel ArrowGraph LorentzMirror.Escape.RootLate LorentzMirror.Escape.Coefficient
open LorentzMirror.Moments LorentzMirror.Moments.CutVolume MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators ProbabilityTheory

variable {n width : ℕ} [NeZero width] {V : CutVolume (n+3)}

/-- The exact high-level code determines all selectable bad cells.
On an original fair slice, any selected subfamily with the displayed
shortfall budget admits a successful distinct first-entry certificate
on at least half the original mass. -/
theorem highestBad_fairSlice_half
    (B : BoxOrientation V.sites ∅) (hcut : ∀ e, V.cut e = false)
    (flags : ↥V.sites → Bool) (known : ↥V.sites → Port (n+3) → Option (Port (n+3)))
    (hW : Nonempty (B.ActiveCompletions flags known))
    (A : B.ActiveCompletions flags known) (J : B.InactiveCompletions flags known)
    (η : MarkedEnvironment (n+3))
    (hω : matchingField η = B.extendField (B.complete A.val J.val))
    (hmark : ∀ i : ↥V.sites, flags i = (η i.val).1)
    (hblank : ∀ z, (η z).1 = false → matchingField η z = Matching.straight (n+3))
    (hknown : ∀ i v, v ∈ B.portMask i → known i v = none)
    (origin x root : Site (n+3)) (b h m M loss : ℕ) (hb : 3 ≤ b)
    (hvol : V.sites = rootTileSites b (h+m) width origin root)
    (hroot : (tileParent b)^[m] x = root)
    (hexpand α β : ℝ) (hM : 1 ≤ M) (hα : 0 < α) (hβ : 0 < β)
    (hh : α*(M:ℝ) ≤ hexpand)
    (hwidth : β*(width:ℝ)^(n+2) ≤ ((width^(n+2)-2*loss:ℕ):ℝ))
    (hgap : 2*(((2*(n+3) : ℕ) : ℝ)*((12+30*((n:ℝ)+6))/(b:ℝ)^(n+1))) < 1)
    (base : Site (n+3) → Prop)
    (hstrong : ∀ y, base y → rootCellGood (width := width) V origin η M loss hexpand y)
    (hbad : ¬physicalTileGood b base h x)
    (hgood : ∀ r, 0 < r → r ≤ m →
      physicalTileGood b base (h+r) ((tileParent b)^[r] x))
    (p : ℝ) (hpos : fairProfileLaw V.sites ∅ p (B.inactiveSlice flags known hW J) ≠ 0) :
    let D := (8*(100+1280*((n+3:ℕ):ℝ)^2/α^2)/β) * ((M:ℝ)/(width:ℝ)^(n+2))
    let budget := 2*(2*((2:ℝ)^h*groundedWitnessEnergyConstant b n+(2:ℝ)^h)*D +
      (2:ℝ)^h/(width:ℝ)^(n+2))
    ∃ code : BadWitnessCode b (n+3) h,
      (code.leaves h x).card = 2^h ∧
      (∀ y ∈ code.leaves h x, ¬base y ∧ cellSites (scaledCellCorner origin width y) width ⊆ V.sites) ∧
      ∀ selected ⊆ code.leaves h x, ∀ (_ : selected.Nonempty)
        (inside : Set (Site (n+3))) (_ : inside ⊆ (V.sites : Set _))
        (_ : ∀ y ∈ selected, (↑(cellSites (scaledCellCorner origin width y) width) : Set _) ⊆ inside)
        (k : ℕ) (_ : 4*budget*k/(selected.card:ℝ)^2 ≤ 1/2) (E : Set (FairProfile V.sites ∅)),
        (∀ Q : (B.physicalContactCompression flags known hW origin width).graph.AcyclicAssignments,
          let P := (B.physicalContactAssignments flags known hW origin width).symm Q
          (∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ B.erasedArrival inside,
            ∀ t, EndsAt (eraseAt (P.val.next B.graph) (B.erasedArrival inside))
              (source t).val (first t).val) →
          B.contactFairProfile flags known hW origin width (Q,J) ∈ E) →
        (1/2:ℝ≥0∞) ≤ (fairProfileLaw V.sites ∅ p)[E |
          (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))] := by
  classical
  intro D budget
  have hb₀ : 0 < b := by omega
  obtain ⟨ghost,hghost,points,leafs,hpoints,hleafs,hcard,bad,hbadinj,hpair,
    code,hcode,flow,hflow,hdiv,henergy⟩ :=
    exists_highestBad_groundedCurrent b n h m hb base x root hroot hbad hgood hgap
  let real := (fullTileSupport b {root} (h+m)).filter base
  have hc1 : (code.leaves h x).card = 2^h := by
    rw [← hcode,Finset.card_image_of_injOn hbadinj,hcard]
  have hc2 (y : Site (n+3)) (hy : y ∈ code.leaves h x) :
      ¬base y ∧ cellSites (scaledCellCorner origin width y) width ⊆ V.sites := by
    rw [← hcode] at hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hg,hbadz,hadj,hz'⟩ := hpair z hz
    have hyroot := (witness_leaf_classification hb₀ root ghost hghost base
      (hpoints (hleafs hz)) hz' hg hbadz hadj).1
    refine ⟨fun h => hbadz (Or.inl h),?_⟩
    intro v hv
    rw [hvol]
    exact (mem_rootTileSites_iff hb₀ (h+m) width origin root v).mpr
      ⟨bad z,Finset.mem_singleton.mpr hyroot,hv⟩
  refine ⟨code,hc1,hc2,?_⟩
  intro selected hsel hne inside hins hcover k hk E hcert
  have hhexpand : 0 < hexpand := (mul_pos hα (by exact_mod_cast (show 0 < M by omega))).trans_le hh
  have hmean := exists_physicalMeans_of_rootTests (real := real)
    V origin η M loss hexpand hM hhexpand (fun y hy => hstrong y (Finset.mem_filter.mp hy).2) hblank
  rw [hω] at hmean
  obtain ⟨X,hX,hmarks,hloss,hexp⟩ := hmean
  let K : ℝ := ((width^(n+2)-2*loss:ℕ):ℝ)
  have hwp : 0 < (width:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hK : 0 < K := (mul_pos hβ (pow_pos hwp _)).trans_le hwidth
  have hs (i j : real) (a : Fin (n+3)) : K ≤ (X.sharedPorts i j a).card := by
    dsimp [K]
    exact_mod_cast X.sharedPorts_of_faceLoss hloss i j a
  have ho (i : real) (a : Fin (n+3)) :
      K ≤ (V.completeFacePorts (B.extendField (B.complete A.val J.val)) (X.inside i) a).card := by
    dsimp [K]
    exact_mod_cast X.outerPorts_of_faceLoss hloss i a
  have hports (i : real) (a : Fin (n+3)) : K ≤ (Fintype.card (X.CompleteFace i a):ℝ) := by
    rw [Fintype.card_coe]
    exact ho i a
  let Gnd : Site (n+3) → ℝ := fun _ => 0
  have hcdiv (y : (positiveTileLevel points).Vertex) (hy : y.val ∈ real) :
      (positiveTileLevel points).divergence flow y = (if y.val ∈ leafs then 1 else 0) - Gnd y.val := by
    simpa [Gnd] using hdiv y hy
  have hsel' : selected ⊆ leafs.image bad := hcode.symm ▸ hsel
  have hcover' (y : Site (n+3)) (hy : y ∈ selected) :
      (↑(cellSites (scaledCellCorner X.origin width y) width) : Set _) ⊆ inside := hX.symm ▸ hcover y hy
  have hout := X.selectedWitness_firstEntry_shortfall B hcut flags known hW A J root ghost base
    hb₀ hghost rfl (hX.symm ▸ hvol) hmark hknown points leafs bad hpoints hleafs hbadinj hpair
    Gnd (fun _ _ => rfl) flow hflow hcdiv K M hexpand α β hK (by exact_mod_cast hM) hmarks
    hα hβ hh hwidth (fun i j a _ => hs i j a) (fun i v _ => ho i v.1) hports hexp
    (code.leaves h x) selected hcode hsel hne inside hins hcover' p k hpos
  let failed := Finset.univ.filter fun Q : (B.physicalContactCompression flags known hW X.origin width).graph.AcyclicAssignments =>
    let P := (B.physicalContactAssignments flags known hW X.origin width).symm Q
    ¬∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ B.erasedArrival inside,
      ∀ t, EndsAt (eraseAt (P.val.next B.graph) (B.erasedArrival inside)) (source t).val (first t).val
  have hbudget' : 2*(2*((positiveTileLevel points).energy flow+(leafs.card:ℝ))*D +
      (leafs.card:ℝ)/(width:ℝ)^(n+2)) ≤ budget := by
    have hD : 0 ≤ D := by dsimp [D]; positivity
    simp only [budget,hcard,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
  have htail : ((fairProfileLaw V.sites ∅ p)[
      (↑((failed ×ˢ {J}).map (B.contactFairProfile flags known hW X.origin width)) : Set (FairProfile V.sites ∅)) |
      (↑(B.inactiveSlice flags known hW J) : Set (FairProfile V.sites ∅))]).toReal ≤ 1/2 := by
    refine hout.trans (le_trans ?_ hk)
    have he : n+3-1 = n+2 := by omega
    simp only [he]
    gcongr
  apply B.inactiveSlice_half_of_failedContactAssignments flags known hW X.origin width
    p J hpos failed E htail
  intro Q hQ
  have hnext : ∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ B.erasedArrival inside,
      ∀ t, EndsAt (eraseAt (((B.physicalContactAssignments flags known hW X.origin width).symm Q).val.next B.graph)
        (B.erasedArrival inside)) (source t).val (first t).val := by
    simpa only [failed,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hQ
  have hcert' (o : Site (n+3)) (he : o = origin) :
      ∀ Q : (B.physicalContactCompression flags known hW o width).graph.AcyclicAssignments,
        let P := (B.physicalContactAssignments flags known hW o width).symm Q
        (∃ source : Fin (k+1) ↪ B.graph.Source, ∃ first : Fin (k+1) ↪ B.erasedArrival inside,
          ∀ t, EndsAt (eraseAt (P.val.next B.graph) (B.erasedArrival inside))
            (source t).val (first t).val) →
        B.contactFairProfile flags known hW o width (Q,J) ∈ E := by
    subst o
    exact hcert
  exact hcert' X.origin hX Q hnext

end LorentzMirror.Retention

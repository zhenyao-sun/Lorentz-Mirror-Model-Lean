import LorentzMirror.Escape.Retention.KillingPortsArmedRows
import LorentzMirror.Escape.Retention.ArmComparison
import LorentzMirror.Escape.Retention.PhysicalClippedExteriorReport

namespace LorentzMirror.Retention.ClippedUnionExterior

open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {d : ℕ} {width : I → Fin d → ℕ}
    {lower : I → Site d} {positive : I → Fin d → Bool}

/-- Killing ports on the physical boundary of one indexed box. -/
noncomputable def killingPorts (report : ClippedUnionExterior (width := width) lower positive)
    (j : I) : Finset (ClippedGrid (width j) × Port d) :=
  Finset.univ.filter fun a => ClippedBoundary (lower j) (positive j) a ∧
    report.link (⟨j,a.1⟩,a.2) = none

/-- Each killing port uses a separate boundary half-bond of the box. -/
theorem killingPorts_card_le (report : ClippedUnionExterior (width := width) lower positive)
    (j : I) (W : ℕ) (hW : ∀ i, width j i ≤ W) :
    (report.killingPorts j).card ≤ 2*d*W^(d-1) := by
  let siblingWidth (_ : Unit) := width j
  let siblingLo (_ : Unit) := lower j
  let siblingSign (_ : Unit) := positive j
  let Boundary := {a : (Σ t, ClippedGrid (siblingWidth t)) × Port d //
    ClippedBoundary (siblingLo a.1.1) (siblingSign a.1.1) (a.1.2,a.2)}
  let f (a : report.killingPorts j) : Boundary :=
    ⟨(⟨(),a.val.1⟩,a.val.2),(Finset.mem_filter.mp a.property).2.1⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun a : Boundary => ((a.val.1.2,a.val.2) : ClippedGrid (width j) × Port d)) h
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hc
  have hbound := union_boundary_card_le (lower := siblingLo) (positive := siblingSign) W (fun _ i => hW i)
  exact hc.trans (by simpa [Boundary,siblingWidth,siblingLo,siblingSign] using hbound)

/-- Every injectively selected first-entry arm is counted in its actual
box. The bound sums the exact killing half-port counts. -/
theorem card_le_sum_killingPorts (report : ClippedUnionExterior (width := width) lower positive)
    {J : Type*} [Fintype J] (port : J ↪ BoundaryLabel width)
    (hport : ∀ i, ClippedBoundary (lower (port i).1.1) (positive (port i).1.1)
      ((port i).1.2,(port i).2) ∧ report.link (port i) = none) :
    Fintype.card J ≤ ∑ j, (report.killingPorts j).card := by
  let S := (Finset.univ : Finset I).sigma (report.killingPorts)
  let f (i : J) : S :=
    ⟨⟨(port i).1.1,(port i).1.2,(port i).2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hport i⟩⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    apply port.injective
    exact congrArg (fun a : S => ((⟨a.val.1,a.val.2.1⟩ : Σ j, ClippedGrid (width j)),a.val.2.2)) h
  refine (Fintype.card_le_of_injective f hf).trans_eq ?_
  rw [Fintype.card_coe]
  exact Finset.card_sigma _ _

/-- Sum the actual port counts, then discard sparse boxes at the cost
of their threshold per box. The remaining boxes each have enough
ports to build a signed face certificate. -/
theorem richBoxes_killingPorts_card (report : ClippedUnionExterior (width := width) lower positive)
    (W : ℕ) (hW : ∀ j i, width j i ≤ W) {J : Type*} [Fintype J]
    (port : J ↪ BoundaryLabel width)
    (hport : ∀ i, ClippedBoundary (lower (port i).1.1) (positive (port i).1.1)
      ((port i).1.2,(port i).2) ∧ report.link (port i) = none)
    (threshold : ℝ) (hthreshold : 0 ≤ threshold) :
    (Fintype.card J:ℝ) ≤
      ((2*d*W^(d-1):ℕ):ℝ)*((Finset.univ.filter fun j =>
        threshold ≤ ((report.killingPorts j).card:ℝ)).card:ℝ) + (Fintype.card I:ℝ)*threshold := by
  have hsum : (Fintype.card J:ℝ) ≤ ∑ j, ((report.killingPorts j).card:ℝ) := by
    exact_mod_cast report.card_le_sum_killingPorts port hport
  have hh := armRich_card_mul_le (fun j => ((report.killingPorts j).card:ℝ))
    threshold ((2*d*W^(d-1):ℕ):ℝ) hthreshold
    (fun j => by exact_mod_cast report.killingPorts_card_le j W (hW j))
  simpa only [mul_comm (Fintype.card I:ℝ) threshold] using hsum.trans hh



/-- The selected first-entry ports in one box. Counting this family
keeps the individual exterior exit prefixes for restoring other
boxes after the rich subfamily is chosen. -/
noncomputable def firstEntryPorts {J : Type*} (port : J ↪ BoundaryLabel width) (j : I) :
    Finset (ClippedGrid (width j) × Port d) :=
  Finset.univ.filter fun a => ∃ i, port i = (⟨j,a.1⟩,a.2)

theorem firstEntryPorts_sum_card {J : Type*} [Fintype J] (port : J ↪ BoundaryLabel width) :
    (∑ j, (firstEntryPorts port j).card) = Fintype.card J := by
  let S := (Finset.univ : Finset I).sigma (firstEntryPorts port)
  let f (i : J) : S :=
    ⟨⟨(port i).1.1,(port i).1.2,(port i).2⟩,by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [firstEntryPorts,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨i,rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j h
    apply port.injective
    exact congrArg (fun a : S => ((⟨a.val.1,a.val.2.1⟩ : Σ j, ClippedGrid (width j)),a.val.2.2)) h
  have hs : Function.Surjective f := by
    rintro ⟨⟨j,x,v⟩,ha⟩
    have hm := (Finset.mem_sigma.mp ha).2
    simp only [firstEntryPorts,Finset.mem_filter,Finset.mem_univ,true_and] at hm
    obtain ⟨i,hi⟩ := hm
    refine ⟨i,Subtype.ext ?_⟩
    change (⟨(port i).1.1,(port i).1.2,(port i).2⟩ : Σ j, ClippedGrid (width j) × Port d) = _
    rw [hi]
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)
  rw [Fintype.card_coe, Finset.card_sigma] at hc
  exact hc.symm

theorem firstEntryPorts_subset_killingPorts (report : ClippedUnionExterior (width := width) lower positive)
    {J : Type*} (port : J ↪ BoundaryLabel width)
    (hport : ∀ i, ClippedBoundary (lower (port i).1.1) (positive (port i).1.1)
      ((port i).1.2,(port i).2) ∧ report.link (port i) = none) (j : I) :
    firstEntryPorts port j ⊆ report.killingPorts j := by
  intro a ha
  simp only [firstEntryPorts,Finset.mem_filter,Finset.mem_univ,true_and] at ha
  obtain ⟨i,hi⟩ := ha
  have hh := hport i
  rw [hi] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩

/-- At the physical triple side and the source threshold, a terminal
path count of order s B^(d-1)/(pB) forces a number of arm-rich boxes
of order s/(pB). The sign choice is independent for every rich box. -/
theorem richBoxes_card_lower_of_firstEntries
    (report : ClippedUnionExterior (width := width) lower positive)
    (B s : ℕ) (hB : 0 < B) (hd : 0 < d)
    (hW : ∀ j i, width j i ≤ 3*B) (hcount : Fintype.card I ≤ s)
    {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ)
    {J : Type*} [Fintype J] (port : J ↪ BoundaryLabel width)
    (hport : ∀ i, ClippedBoundary (lower (port i).1.1) (positive (port i).1.1)
      ((port i).1.2,(port i).2) ∧ report.link (port i) = none)
    (hpaths : 2*κ*s*(B:ℝ)^(d-1)/(p*B) ≤ Fintype.card J) :
    let threshold := κ*(B:ℝ)^(d-1)/(p*B)
    let rich := Finset.univ.filter fun j => threshold ≤ ((report.killingPorts j).card:ℝ)
    κ*s/(2*(d:ℝ)*(3:ℝ)^(d-1)*(p*B)) ≤ (rich.card:ℝ) := by
  intro threshold rich
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ht : 0 ≤ threshold := by dsimp [threshold]; positivity
  have hsum := report.richBoxes_killingPorts_card (3*B) hW port hport threshold ht
  have hn : (Fintype.card I:ℝ) ≤ s := by exact_mod_cast hcount
  have hm := mul_le_mul_of_nonneg_right hn ht
  have hc : (s:ℝ)*threshold ≤ (2*(d:ℝ)*(3:ℝ)^(d-1))*(B:ℝ)^(d-1)*rich.card := by
    have he : 2*(s:ℝ)*threshold ≤ (Fintype.card J:ℝ) := by
      dsimp [threshold]
      convert hpaths using 1 <;> ring
    change (Fintype.card J:ℝ) ≤ ((2*d*(3*B)^(d-1):ℕ):ℝ)*(rich.card:ℝ)+
      (Fintype.card I:ℝ)*threshold at hsum
    push_cast at hsum
    rw [mul_pow,← mul_assoc] at hsum
    nlinarith only [he,hsum,hm]
  have hpB : 0 < p*(B:ℝ) := mul_pos hp hB'
  have hbpow : 0 < (B:ℝ)^(d-1) := pow_pos hB' _
  have hdiv : 0 < 2*(d:ℝ)*(3:ℝ)^(d-1)*(p*B) := by positivity
  apply (div_le_iff₀ hdiv).mpr
  apply le_of_mul_le_mul_right _ hbpow
  have he := mul_le_mul_of_nonneg_right hc hpB.le
  have hterm : (s:ℝ)*threshold*(p*B) = κ*s*(B:ℝ)^(d-1) := by
    dsimp [threshold]
    field_simp [hp.ne',hB'.ne'] <;> ring
  rw [hterm] at he
  nlinarith only [he]

/-- The selected terminals themselves force a rich subfamily, so
every counted port retains its original exit-prefix witness. -/
theorem richBoxes_card_lower_of_selectedFirstEntries
    (report : ClippedUnionExterior (width := width) lower positive)
    (B s : ℕ) (hB : 0 < B) (hd : 0 < d)
    (hW : ∀ j i, width j i ≤ 3*B) (hcount : Fintype.card I ≤ s)
    {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ)
    {J : Type*} [Fintype J] (port : J ↪ BoundaryLabel width)
    (hport : ∀ i, ClippedBoundary (lower (port i).1.1) (positive (port i).1.1)
      ((port i).1.2,(port i).2) ∧ report.link (port i) = none)
    (hpaths : 2*κ*s*(B:ℝ)^(d-1)/(p*B) ≤ Fintype.card J) :
    let threshold := κ*(B:ℝ)^(d-1)/(p*B)
    let rich := Finset.univ.filter fun j => threshold ≤ ((firstEntryPorts port j).card:ℝ)
    κ*s/(2*(d:ℝ)*(3:ℝ)^(d-1)*(p*B)) ≤ (rich.card:ℝ) := by
  intro threshold rich
  have hB' : 0 < (B:ℝ) := Nat.cast_pos.mpr hB
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have ht : 0 ≤ threshold := by dsimp [threshold]; positivity
  have hsum (j : I) : ((firstEntryPorts port j).card:ℝ) ≤ (2*d*(3*B)^(d-1):ℕ) := by
    exact_mod_cast (Finset.card_le_card (report.firstEntryPorts_subset_killingPorts port hport j)).trans
      (report.killingPorts_card_le j (3*B) (hW j))
  have hbound := armRich_card_mul_le (fun j => ((firstEntryPorts port j).card:ℝ))
    threshold ((2*d*(3*B)^(d-1):ℕ):ℝ) ht hsum
  have heSum : (∑ j, ((firstEntryPorts port j).card:ℝ)) = (Fintype.card J:ℝ) := by
    exact_mod_cast firstEntryPorts_sum_card port
  rw [heSum,mul_comm threshold] at hbound
  clear hsum
  have hsum := hbound
  have hn : (Fintype.card I:ℝ) ≤ s := by exact_mod_cast hcount
  have hm := mul_le_mul_of_nonneg_right hn ht
  have hc : (s:ℝ)*threshold ≤ (2*(d:ℝ)*(3:ℝ)^(d-1))*(B:ℝ)^(d-1)*rich.card := by
    have he : 2*(s:ℝ)*threshold ≤ (Fintype.card J:ℝ) := by
      dsimp [threshold]
      convert hpaths using 1 <;> ring
    change (Fintype.card J:ℝ) ≤ ((2*d*(3*B)^(d-1):ℕ):ℝ)*(rich.card:ℝ)+
      (Fintype.card I:ℝ)*threshold at hsum
    push_cast at hsum
    rw [mul_pow,← mul_assoc] at hsum
    nlinarith only [he,hsum,hm]
  have hpB : 0 < p*(B:ℝ) := mul_pos hp hB'
  have hbpow : 0 < (B:ℝ)^(d-1) := pow_pos hB' _
  have hdiv : 0 < 2*(d:ℝ)*(3:ℝ)^(d-1)*(p*B) := by positivity
  apply (div_le_iff₀ hdiv).mpr
  apply le_of_mul_le_mul_right _ hbpow
  have he := mul_le_mul_of_nonneg_right hc hpB.le
  have hterm : (s:ℝ)*threshold*(p*B) = κ*s*(B:ℝ)^(d-1) := by
    dsimp [threshold]
    field_simp [hp.ne',hB'.ne'] <;> ring
  rw [hterm] at he
  nlinarith only [he]

end LorentzMirror.Retention.ClippedUnionExterior

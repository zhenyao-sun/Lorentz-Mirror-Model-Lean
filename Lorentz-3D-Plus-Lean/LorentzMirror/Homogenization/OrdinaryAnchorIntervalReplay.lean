import LorentzMirror.Homogenization.RareRoot.OriginalRouteSelector
import LorentzMirror.Homogenization.ZeroObservedBalance

open Filter MeasureTheory
open scoped Classical

namespace LorentzMirror.Homogenization

open LorentzMirror.Retention LorentzMirror.Moments

variable {b d B : ℕ} [NeZero b] [NeZero B]

/-- A selected original blank interval gives exactly the named
first hit in the ordinary observed uncut core. The proof uses the
original matching, and the same two endpoint port names as the
shared physical route selector. -/
theorem originalRouteLetter_observedZeroEndpoint (L M K slope : ℝ)
    (z : RootedZeroSignedSample b d) (q : Site d) (R : ℕ) (a : OriginalRouteLetter d)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits z.1) n)
    (hstraight : ∀ y, (z.1.2 y).1 = false → (z.1.2 y).2 = Matching.straight d)
    (ha : originalRouteLetterValid (B := B) L M K slope z.1 q R a) :
    observedZeroEndpoint (B := B) L M K slope (a.firstPort (gridCellCorner B q)) z =
      some (.inl (a.lastPort (gridCellCorner B q))) := by
  let home := gridCellCorner B q
  let N := a.2.2.1
  let ω : Environment d := fun y => (z.1.2 y).2
  let core := zeroSampleCore (B := B) L M K slope z.1
  let core' := zeroCutMarkedGridCore (B := B) L M K slope (fun y => (z.1.2 y).1) ω
    (anchorGeometryDigits z.1)
  have heq : core = core' := zeroSampleCore_eq_of_exhaustion L M K slope z.1 hex
  obtain ⟨hN,hstart,hend,_,hblank,_,_⟩ := ha
  have hlast : a.site home N ∈ core := by
    rw [heq]
    cases hside : a.2.2.2
    · simpa only [OriginalRouteLetter.entry,hside,Bool.false_eq_true,ite_false] using hstart
    · simpa only [OriginalRouteLetter.exit,hside,ite_true] using hend
  have hnext (k : ℕ) : a.site home k + Port.displacement (a.2.1,true) = a.site home (k+1) := by
    simp only [OriginalRouteLetter.site,Nat.cast_succ,add_zsmul,one_zsmul,add_assoc]
  have htrace (k : ℕ) (hk : k < N) :
      stateAt ω (a.firstPort home) k = (a.site home k,a.2.1,true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stateAt_succ,ih (by omega),step]
      change (a.site home k + Port.displacement (a.2.1,true),_) = _
      have hs : ω (a.site home (k+1)) = Matching.straight d :=
        hstraight _ (hblank (k+1) (by omega) hk)
      rw [hnext,hs]
      rfl
  let m := N-1
  have hm : m+1 = N := by dsimp [m,N] at *; omega
  have hmN : m < N := by omega
  have hit : (stateAt ω (a.firstPort home) (m+1)).1 ∈ core := by
    rw [stateAt_succ,htrace _ hmN]
    change a.site home m + Port.displacement (a.2.1,true) ∈ core
    rwa [hnext,hm]
  have havoid (k : ℕ) (hk : 0 < k) (hk' : k ≤ m) :
      (stateAt ω (a.firstPort home) k).1 ∉ core := by
    rw [htrace k (by omega),heq]
    intro hcore
    have hmark := hcore.1
    exact Bool.false_ne_true ((hblank k hk (by omega)).symm.trans hmark)
  have hreturn := namedReturn_of_frozen_firstHit ω (fun _ => false) core
    (a.firstPort home) m (fun _ _ => rfl) havoid hit
  rw [htrace _ hmN] at hreturn
  have hrev : reverseState ((a.site home m,a.2.1,true) : State d) = a.lastPort home := by
    change (a.site home m + Port.displacement (a.2.1,true),Port.opposite (a.2.1,true)) = _
    rw [hnext,hm]
    rfl
  rw [hrev] at hreturn
  unfold observedZeroEndpoint zeroCurrentEndpoint
  change (namedReturn ω (fun _ => false) core (.inl (a.firstPort home))).map Prod.snd = _
  rw [hreturn]
  rfl


/-- Each selected original word integrates the actual uncut incidence
gradient with the required sign on backward traversals. The named
port is the increasing endpoint used by the ordinary-law load count. -/
theorem originalRouteWord_potentialDifference (L M K slope : ℝ)
    (z : RootedZeroSignedSample b d) (q : Site d) (R : ℕ)
    (hex : ∀ x, ∀ᶠ n in atTop, x ∈ digitRootBox B (anchorGeometryDigits z.1) n)
    (hstraight : ∀ y, (z.1.2 y).1 = false → (z.1.2 y).2 = Matching.straight d)
    (F : Site d → ℝ) (w : State d → ℝ)
    (hw : ∀ a t : State d,
      a.2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2) (zeroSampleCore (B := B) L M K slope z.1) a.1 →
      observedZeroEndpoint (B := B) L M K slope a z = some (.inl t) →
      w a = F t.1 - F a.1)
    (a₁ a₂ : Site d) (word : OriginalRouteWord d)
    (ha : originalRouteEligible (B := B) L M K slope z.1 q R a₁ a₂ word) :
    F a₂ - F a₁ = (word.map (fun a =>
      if a.2.2.2 then w (a.firstPort (gridCellCorner B q)) else - w (a.firstPort (gridCellCorner B q)))).sum := by
  let home := gridCellCorner B q
  obtain ⟨hjoin,hnodup,hvalid⟩ := ha
  clear hnodup
  induction word generalizing a₁ with
  | nil =>
    have he : a₁ = a₂ := hjoin
    simp [he]
  | cons a word ih =>
    have hjoin' : a.entry home = a₁ ∧ originalRouteJoins home (a.exit home) word a₂ := hjoin
    obtain ⟨rfl,htail⟩ := hjoin'
    have hv := hvalid a (List.mem_cons_self)
    have hE := originalRouteLetter_observedZeroEndpoint L M K slope z q R a hex hstraight hv
    have hactive : (a.firstPort home).2 ∈ zeroCurrentPorts (fun y => (z.1.2 y).2)
        (zeroSampleCore (B := B) L M K slope z.1) (a.firstPort home).1 := by
      have hv' := hv
      unfold originalRouteLetterValid at hv'
      dsimp only at hv'
      have hfirst : (a.firstPort home).1 ∈ zeroSampleCore (B := B) L M K slope z.1 := by
        rw [zeroSampleCore_eq_of_exhaustion L M K slope z.1 hex]
        cases hs : a.2.2.2
        · simpa [OriginalRouteLetter.firstPort,OriginalRouteLetter.exit,home,hs] using hv'.2.2.1
        · simpa [OriginalRouteLetter.firstPort,OriginalRouteLetter.entry,home,hs] using hv'.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfirst,hv'.2.2.2.2.2.1⟩
    have hW := hw (a.firstPort home) (a.lastPort home) hactive hE
    have hdiff : F (a.exit home) - F (a.entry home) =
        if a.2.2.2 then w (a.firstPort home) else -w (a.firstPort home) := by
      cases hside : a.2.2.2
      · simp [OriginalRouteLetter.entry,OriginalRouteLetter.exit,OriginalRouteLetter.firstPort,
          OriginalRouteLetter.lastPort,hside] at hW ⊢
        rw [hW]
        ring
      · simpa [OriginalRouteLetter.entry,OriginalRouteLetter.exit,OriginalRouteLetter.firstPort,
          OriginalRouteLetter.lastPort,hside] using hW.symm
    have hi := ih (a.exit home) htail (fun c hc => hvalid c (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons,List.sum_cons]
    rw [← hdiff,← hi]
    ring

end LorentzMirror.Homogenization

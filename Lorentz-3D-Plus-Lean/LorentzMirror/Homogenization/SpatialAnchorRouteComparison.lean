import LorentzMirror.Homogenization.RareRoot.SelectedRouteCutReplay
import LorentzMirror.Homogenization.SpatialCycleTest
import LorentzMirror.Moments.OldSubnetworkEnergy

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B] [NeZero b]

private theorem norm_sub_le_originalRouteSum (u : Site d → ℂ) (cost : OriginalRouteLetter d → ℝ)
    (home x y : Site d) (w : OriginalRouteWord d) (hw : originalRouteJoins home x w y)
    (hcost : ∀ a ∈ w, ‖u (a.entry home) - u (a.exit home)‖ ≤ cost a) :
    ‖u x - u y‖ ≤ (w.map cost).sum := by
  induction w generalizing x with
  | nil =>
    change x = y at hw
    simp [hw]
  | cons a rest ih =>
    obtain ⟨hx, hrest⟩ := hw
    have ht := ih (a.exit home) hrest (fun v hv => hcost v (List.mem_cons_of_mem _ hv))
    have hs := hcost a (by simp)
    rw [← hx]
    change ‖u (a.entry home) - u y‖ ≤ cost a + (rest.map cost).sum
    rw [show u (a.entry home) - u y =
      (u (a.entry home) - u (a.exit home)) + (u (a.exit home) - u y) by ring]
    exact (norm_add_le _ _).trans (add_le_add hs ht)

theorem groundedPhysicalHarmonicWalk_at_originalPort
    (V : CutVolume d) (ω : Environment d) (C : Finset (Site d)) (s : V.PathSigns ω)
    (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (p : Port d)
    (e : V.Jump ω C) (a : State d) (he : finiteDartName V e.val.val = .inl a) :
    groundedPhysicalHarmonicWalk V ω C s f (V.activeTail ω C e) =
      chartGroundedWalkMean (physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)) f (.inl (a.1,p)) := by
  cases h : e.val.val with
  | inr t => simp [h,finiteDartName] at he
  | inl q =>
    obtain ⟨v,hv,hq⟩ := CutVolume.activeTail_of_port e q h
    have hname : q.state = a := by simpa [h,finiteDartName] using he
    have hvsite : v.val.val = a.1 := (congrArg Subtype.val hq).trans (congrArg Prod.fst hname)
    rw [hv,← hvsite]
    exact physicalHarmonicWalk_interior V ω C s f zero_le_one hf v p

/-- The actual original-simple comparison route charges only the named
post-cut gradients. An interrupted original interval is charged at its
two nearest physical cuts by the checked replay bound. -/
theorem selectedOriginalAnchorRoute_finite_grounded_comparison (L M K h : ℝ)
    (z : AnchorGeometrySample b d) (q : Site d) (i : Fin d) (w : OriginalRouteWord d)
    (hsel : selectOriginalAnchorRoute (B := B) L M K h z q i = some w)
    (V : CutVolume d) (C : Finset (Site d))
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hC : ∀ x ∈ C, (z.2 x).1 = true)
    (hblank : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d)
    (hsites : ∀ a ∈ w, ∀ n ≤ a.2.2.1, a.site (gridCellCorner B q) n ∈ V.sites)
    (hcore : ∀ a ∈ w, a.entry (gridCellCorner B q) ∈ C ∧ a.exit (gridCellCorner B q) ∈ C) :
    let home := gridCellCorner B q
    let ω := fun y => (z.2 y).2
    let u := groundedPhysicalHarmonicWalk V ω C s f
    let A := physicalPortWalkChart V ω C (V.orientationFromSigns ω C s)
    let v (x : Site d) := chartGroundedWalkMean A f (.inl (x,(i,true)))
    ∃ m₁ m₂ x y cost,
      zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) ω (anchorGeometryDigits z) q = some (m₁,x) ∧
      zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) ω (anchorGeometryDigits z)
        (q + Port.displacement (i,true)) = some (m₂,y) ∧
      ‖v x - v y‖ ≤ (w.map cost).sum ∧
      ∀ a ∈ w, ∃ ha : originalRouteLetterValid (B := B) L M K h z q (2*b^max m₁ m₂) a,
        ∃ cert : AxialIntervalInVolume V ω C (originalRouteLetterInterval L M K h ha),
          cost a = ∑ e ∈ cert.labels, unorderedJumpNorm V ω C u e := by
  intro home ω u A v
  obtain ⟨m₁,m₂,x,y,hx,hy,hword⟩ :=
    (selectOriginalAnchorRoute_some_iff L M K h z q i w).mp hsel |>.1
  have valid (a : OriginalRouteLetter d) (ha : a ∈ w) := hword.2.2 a ha
  let cert (a : OriginalRouteLetter d) (ha : a ∈ w) :=
    Classical.choice (originalRouteLetter_cutCertificate L M K h (valid a ha) V C
      (hsites a ha) (hcore a ha).1 (hcore a ha).2)
  let cost (a : OriginalRouteLetter d) : ℝ := if ha : a ∈ w then
    ∑ e ∈ (cert a ha).labels, unorderedJumpNorm V ω C u e else 0
  refine ⟨m₁,m₂,x,y,cost,hx,hy,norm_sub_le_originalRouteSum v cost home x y w hword.1 ?_,?_⟩
  · intro a ha
    let t := cert a ha
    have h₁ := groundedPhysicalHarmonicWalk_at_originalPort V ω C s f hf (i,true)
      t.left _ t.left_name
    have h₂ := groundedPhysicalHarmonicWalk_at_originalPort V ω C s f hf (i,true)
      t.right _ t.right_name
    have hfirst := originalRouteLetterInterval_site L M K h (valid a ha) 0
    have hlast := originalRouteLetterInterval_site L M K h (valid a ha) a.2.2.1
    rw [OriginalAxialInterval.site_zero] at hfirst
    have hbound := t.grounded_norm_le hC hblank s f
    change ‖u (V.activeTail ω C t.left) - u (V.activeTail ω C t.right)‖ ≤ _ at hbound
    change u (V.activeTail ω C t.left) = v _ at h₁
    change u (V.activeTail ω C t.right) = v _ at h₂
    rw [h₁,h₂] at hbound
    have hleft : (originalRouteLetterInterval L M K h (valid a ha)).left.1 = a.site home 0 := hfirst
    have hright : (originalRouteLetterInterval L M K h (valid a ha)).right.1 =
        a.site home a.2.2.1 := hlast
    change ‖v _ - v _‖ ≤ _ at hbound
    rw [hleft,hright] at hbound
    rw [show cost a = ∑ e ∈ t.labels, unorderedJumpNorm V ω C u e from dite_eq_left ha]
    cases hb : a.2.2.2 <;>
      simpa [OriginalRouteLetter.entry,OriginalRouteLetter.exit,hb,norm_sub_rev] using hbound
  · intro a ha
    exact ⟨valid a ha,cert a ha,dite_eq_left ha⟩

end LorentzMirror.Homogenization

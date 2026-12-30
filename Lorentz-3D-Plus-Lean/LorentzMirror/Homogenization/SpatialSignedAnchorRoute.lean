import LorentzMirror.Homogenization.SpatialAnchorRouteComparison

open scoped Classical BigOperators

namespace LorentzMirror.Homogenization

open LorentzMirror.Moments LorentzMirror.Moments.CutVolume LorentzMirror.Retention

variable {d B b : ℕ} [NeZero B] [NeZero b]

section SignedJump

variable {V : CutVolume d} {ω : Environment d} {C : Finset (Site d)}

/-- The actual directed arrow on the unordered reversal pair of a
named jump. The start name is thereby chosen by the original sign. -/
noncomputable def orientedRouteArrow (O : V.Orientation ω C) (e : V.Jump ω C) :
    V.Arrow ω C O :=
  if h : O.forward e = true then ⟨e,h⟩ else
    ⟨V.reverseJump ω C e,by rw [O.reverse_forward,Bool.eq_false_iff.mpr h]; rfl⟩

/-- The sign for traversing a named jump along or against its actual
arrow in a signed line integral. -/
def orientedRouteSign (O : V.Orientation ω C) (e : V.Jump ω C) : ℂ :=
  if O.forward e then 1 else -1

theorem orientedRouteSign_mul_scaledIncrement
    (O : V.Orientation ω C) (u : V.Interior ω C ⊕ V.Terminal → ℂ)
    (e : V.Jump ω C) (ε : ℝ) :
    let G := V.directed ω C O
    let arrow := orientedRouteArrow O e
    orientedRouteSign O e * ((u (G.head arrow) - u (G.tail arrow)) / (ε : ℂ)) =
      (u (V.activeTail ω C (V.reverseJump ω C e)) - u (V.activeTail ω C e)) / (ε : ℂ) := by
  intro G arrow
  change orientedRouteSign O e *
    ((u (V.activeTail ω C (V.reverseJump ω C arrow.val)) - u (V.activeTail ω C arrow.val)) / (ε : ℂ)) = _
  by_cases h : O.forward e = true
  · simp [arrow,orientedRouteArrow,orientedRouteSign,h]
  · simp [arrow,orientedRouteArrow,orientedRouteSign,h,← neg_div,neg_sub]

variable {mark : Site d → Bool} {I : OriginalAxialInterval mark}

/-- The signed line integral over one original interval. If it is
broken, both physical jumps to the two grounded terminal half-bonds
are included with opposite traversal signs. -/
noncomputable def AxialIntervalInVolume.signedScaledIncrement
    (a : AxialIntervalInVolume V ω C I) (O : V.Orientation ω C)
    (u : V.Interior ω C ⊕ V.Terminal → ℂ) (ε : ℝ) : ℂ :=
  let G := V.directed ω C O
  let v e := let arrow := orientedRouteArrow O e
    orientedRouteSign O e * ((u (G.head arrow) - u (G.tail arrow)) / (ε : ℂ))
  if V.reverseJump ω C a.left = a.right then v a.left else v a.left - v a.right

theorem AxialIntervalInVolume.signedScaledIncrement_eq
    (a : AxialIntervalInVolume V ω C I) (hC : ∀ x ∈ C, mark x = true)
    (hs : ∀ x, mark x = false → ω x = Matching.straight d)
    (O : V.Orientation ω C) (u : V.Interior ω C ⊕ V.Terminal → ℂ)
    (hu : ∀ t, u (.inr t) = 0) (ε : ℝ) :
    a.signedScaledIncrement O u ε =
      (u (V.activeTail ω C a.right) - u (V.activeTail ω C a.left)) / (ε : ℂ) := by
  simp only [AxialIntervalInVolume.signedScaledIncrement,orientedRouteSign_mul_scaledIncrement]
  by_cases h : V.reverseJump ω C a.left = a.right
  · rw [if_pos h,h]
  · obtain ⟨t,t',hl,hr⟩ := (a.alternatives hC hs).resolve_left h
    rw [if_neg h,hl,hr,activeTail_terminalJump,activeTail_terminalJump,hu,hu,
      ← sub_div]
    congr 1
    ring

end SignedJump

/-- Telescoping normalized potential differences along the whole
ordered route word, independently of the presence of interrupted
intervals in its physical realization. -/
theorem originalRoute_sum_scaledIncrements_eq
    (u : Site d → ℂ) (cost : OriginalRouteLetter d → ℂ) (ε : ℝ)
    (home x y : Site d) (w : OriginalRouteWord d) (hw : originalRouteJoins home x w y)
    (hcost : ∀ a ∈ w, cost a = (u (a.exit home) - u (a.entry home)) / (ε : ℂ)) :
    (w.map cost).sum = (u y - u x) / (ε : ℂ) := by
  induction w generalizing x with
  | nil =>
    change x = y at hw
    simp [hw]
  | cons a rest ih =>
    obtain ⟨hx,hrest⟩ := hw
    have ht := ih (a.exit home) hrest (fun v hv => hcost v (List.mem_cons_of_mem _ hv))
    have hs := hcost a (by simp)
    rw [← hx]
    change cost a + (rest.map cost).sum = _
    rw [hs,ht,← add_div]
    congr 1
    ring


set_option maxHeartbeats 650000 in
/-- The selected route compares the actual two uncut anchors by an
exact signed sum of named post-cut arrows, with the (1/ε) scaling
in every term. The certificate decides whether an interval uses the
joined arrow or the two real terminal arrows. -/
theorem selectedOriginalAnchorRoute_finite_scaled_integral (L M K h : ℝ)
    (z : AnchorGeometrySample b d) (q : Site d) (i : Fin d) (w : OriginalRouteWord d)
    (hsel : selectOriginalAnchorRoute (B := B) L M K h z q i = some w)
    (V : CutVolume d) (C : Finset (Site d))
    (s : V.PathSigns (fun y => (z.2 y).2)) (f : State d → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (ε : ℝ)
    (hC : ∀ x ∈ C, (z.2 x).1 = true)
    (hblank : ∀ x, (z.2 x).1 = false → (z.2 x).2 = Matching.straight d)
    (hsites : ∀ a ∈ w, ∀ n ≤ a.2.2.1, a.site (gridCellCorner B q) n ∈ V.sites)
    (hcore : ∀ a ∈ w, a.entry (gridCellCorner B q) ∈ C ∧ a.exit (gridCellCorner B q) ∈ C) :
    let home := gridCellCorner B q
    let ω := fun y => (z.2 y).2
    let O := V.orientationFromSigns ω C s
    let u := groundedPhysicalHarmonicWalk V ω C s f
    let A := physicalPortWalkChart V ω C O
    let v (x : Site d) := chartGroundedWalkMean A f (.inl (x,(i,true)))
    ∃ m₁ m₂ x y cost,
      zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) ω (anchorGeometryDigits z) q = some (m₁,x) ∧
      zeroCutAnchor (B := B) L M K h (fun y => (z.2 y).1) ω (anchorGeometryDigits z)
        (q + Port.displacement (i,true)) = some (m₂,y) ∧
      (w.map cost).sum = (v y - v x) / (ε : ℂ) ∧
      ∀ a ∈ w, ∃ ha : originalRouteLetterValid (B := B) L M K h z q (2*b^max m₁ m₂) a,
        ∃ cert : AxialIntervalInVolume V ω C (originalRouteLetterInterval L M K h ha),
          cost a = if a.2.2.2 then cert.signedScaledIncrement O u ε
            else -cert.signedScaledIncrement O u ε := by
  intro home ω O u A v
  obtain ⟨m₁,m₂,x,y,hx,hy,hword⟩ :=
    (selectOriginalAnchorRoute_some_iff L M K h z q i w).mp hsel |>.1
  have valid (a : OriginalRouteLetter d) (ha : a ∈ w) := hword.2.2 a ha
  let cert (a : OriginalRouteLetter d) (ha : a ∈ w) :=
    Classical.choice (originalRouteLetter_cutCertificate L M K h (valid a ha) V C
      (hsites a ha) (hcore a ha).1 (hcore a ha).2)
  let cost (a : OriginalRouteLetter d) : ℂ := if ha : a ∈ w then
    if a.2.2.2 then (cert a ha).signedScaledIncrement O u ε
    else -(cert a ha).signedScaledIncrement O u ε else 0
  refine ⟨m₁,m₂,x,y,cost,hx,hy,?_,?_⟩
  · apply originalRoute_sum_scaledIncrements_eq v cost ε home x y w hword.1
    intro a ha
    let t := cert a ha
    have h₁ := groundedPhysicalHarmonicWalk_at_originalPort V ω C s f hf (i,true)
      t.left _ t.left_name
    have h₂ := groundedPhysicalHarmonicWalk_at_originalPort V ω C s f hf (i,true)
      t.right _ t.right_name
    have hinc := t.signedScaledIncrement_eq hC hblank O u (fun _ => rfl) ε
    change u (V.activeTail ω C t.left) = v _ at h₁
    change u (V.activeTail ω C t.right) = v _ at h₂
    rw [h₁,h₂] at hinc
    have hfirst := originalRouteLetterInterval_site L M K h (valid a ha) 0
    have hlast := originalRouteLetterInterval_site L M K h (valid a ha) a.2.2.1
    rw [OriginalAxialInterval.site_zero] at hfirst
    have hleft : (originalRouteLetterInterval L M K h (valid a ha)).left.1 = a.site home 0 := hfirst
    have hright : (originalRouteLetterInterval L M K h (valid a ha)).right.1 = a.site home a.2.2.1 := hlast
    change t.signedScaledIncrement O u ε = (v _ - v _) / (ε : ℂ) at hinc
    rw [hleft,hright] at hinc
    rw [show cost a = (if a.2.2.2 then t.signedScaledIncrement O u ε
      else -t.signedScaledIncrement O u ε) from dite_eq_left ha,hinc]
    cases hb' : a.2.2.2 <;> simp [OriginalRouteLetter.entry,OriginalRouteLetter.exit,hb',← neg_div,neg_sub]
  · intro a ha
    exact ⟨valid a ha,cert a ha,dite_eq_left ha⟩

end LorentzMirror.Homogenization

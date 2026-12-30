import LorentzMirror.Escape.RootLate.PostSeedFresh
import LorentzMirror.Escape.RootLate.GridRouting
import LorentzMirror.Escape.RootLate.SelectedTrialPhysical

open scoped Classical BigOperators

namespace LorentzMirror.Escape.RootLate

open Retention

variable {d B : ℕ}

/-- Oriented coordinates relabel the killed physical fresh kernel.
The original ports and the killing arms are preserved. -/
theorem gridExteriorLinks_kernel (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (p : ℝ) (x y : Grid d B × Port d) :
    let e := Equiv.prodCongr (gridSiteEquiv (B := B) low forward) (Equiv.refl (Port d))
    (gridExteriorLinks low forward ω keep).kernel p x y =
      (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).kernel p (e x) (e y) := by
  intro e
  unfold ExteriorLinks.kernel
  apply Finset.sum_congr rfl
  intro b _
  have he : (gridExteriorLinks low forward ω keep).move (x.1,b) = some y ↔
      (physicalExteriorLinksWithin (gridRegion low forward B) ω keep).move ((e x).1,b) =
        some (e y) := by
    change ((physicalRouteWithin (gridRegion low forward B) ω keep ((e x).1,b)).map e.symm = some y) ↔
      physicalRouteWithin (gridRegion low forward B) ω keep ((e x).1,b) = some (e y)
    cases hh : physicalRouteWithin (gridRegion low forward B) ω keep ((e x).1,b) with
    | none => simp
    | some r =>
      change some (e.symm r) = some y ↔ some r = some (e y)
      simp [Equiv.symm_apply_eq]
  by_cases hy : (gridExteriorLinks low forward ω keep).move (x.1,b) = some y
  · rw [if_pos hy,if_pos (he.mp hy)]
    rfl
  · rw [if_neg hy,if_neg (fun h => hy (he.mpr h))]

theorem gridExteriorLinks_mass_iterate (low : Site d) (forward : Fin d → Bool)
    (ω : Environment d) (keep : Set (Site d)) (p : ℝ)
    (mass : GridState (gridRegion low forward B) → ℝ) (n : ℕ) :
    let e := Equiv.prodCongr (gridSiteEquiv (B := B) low forward) (Equiv.refl (Port d))
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    let G := gridExteriorLinks low forward ω keep
    ∀ x, (propagateMass (G.kernel p))^[n] (mass ∘ e) x =
      (propagateMass (L.kernel p))^[n] mass (e x) := by
  intro e L G x
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    unfold propagateMass
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro y _
    change (propagateMass (G.kernel p))^[n] (mass ∘ e) y * G.kernel p y x =
      (propagateMass (L.kernel p))^[n] mass (e y) * L.kernel p (e y) (e x)
    rw [ih]
    exact congrArg (fun k => (propagateMass (L.kernel p))^[n] mass (e y) * k)
      (gridExteriorLinks_kernel low forward ω keep p y x)

/-- The retained-arm decay estimate acts on the exact physical
endpoint measure in the weighted seeded continuation. -/
theorem physical_postSeed_fresh_bound (hd : 2 ≤ d) (hB : 0 < B)
    (low : Site d) (forward : Fin d → Bool) (ω : Environment d) (keep : Set (Site d))
    (hkeep : ∀ z ∈ gridRegion low forward B, z ∈ keep)
    (j : Fin d) (arms : Finset (Row hB j))
    (hkill : ∀ r ∈ arms, (gridExteriorLinks low forward ω keep).move
      (rowPoint hB j ((routedPhysicalGrid hB low forward ω keep hkeep).order j) r ⟨B-1,by omega⟩,
        ((routedPhysicalGrid hB low forward ω keep hkeep).port j).opposite) = none)
    {p α κ S H : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α)
    (hκ : 0 < κ) (hS : 0 ≤ S) (hH : 1024*rootResolventConstant d κ+2 ≤ H)
    (hm : 1 ≤ p*B) (hm' : p*B ≤ 2*H^4) (hcoverage : κ/(p*B) ≤ α)
    (hground : α * Fintype.card (Grid d B) ≤
      (RoutedRows.groundSites hB j arms).card)
    (mass : GridState (gridRegion low forward B) → ℝ) (hmass : ∀ x, 0 ≤ mass x ∧ mass x ≤ S*p^d)
    (htotal : ∑ x, mass x ≤ 1) :
    let L := physicalExteriorLinksWithin (gridRegion low forward B) ω keep
    (∑ y, (propagateMass (L.kernel p))^[⌈H^14/p⌉₊] mass y) ≤
      (1/2:ℝ)^⌊H⌋₊ * (Real.sqrt (S*(2*d)) * 2^d * H^(4*d)) := by
  intro L
  let e := Equiv.prodCongr (gridSiteEquiv (B := B) low forward) (Equiv.refl (Port d))
  have ht : ∑ x, (mass ∘ e) x ≤ 1 := by
    change (∑ x, mass (e x)) ≤ 1
    rwa [Equiv.sum_comp e mass]
  have h := postSeed_fresh_bound hd hB (gridExteriorLinks low forward ω keep)
    (routedPhysicalGrid hB low forward ω keep hkeep) j arms hkill hp hα hκ hS hH hm hm'
    hcoverage hground (mass ∘ e) (fun x => hmass (e x)) ht
  let clock := ⌈H^14/p⌉₊
  change (∑ y, (propagateMass ((gridExteriorLinks low forward ω keep).kernel p))^[clock]
    (mass ∘ e) y) ≤ _ at h
  have he (y : Grid d B × Port d) :
      (propagateMass ((gridExteriorLinks low forward ω keep).kernel p))^[clock] (mass ∘ e) y =
        (propagateMass (L.kernel p))^[clock] mass (e y) :=
    gridExteriorLinks_mass_iterate low forward ω keep p mass clock y
  simp_rw [he] at h
  rw [Equiv.sum_comp e (fun y => (propagateMass (L.kernel p))^[clock] mass y)] at h
  exact h

/-- Every admissible farther-face seed has a physical straight
continuation throughout the prescribed short-flight cap. -/
theorem fartherSeed_continuation_cap_room (hd : 0 < d) (axis : Fin d ≃ Fin d)
    (lo hi : ℤ) (x : Site d) (hx : inCoordinateBox lo hi x) (length cap : ℕ)
    (hwidth : 6*((2*length+1:ℕ):ℤ) ≤ hi-lo) (hcap : 3*(cap:ℤ) ≤ hi-lo)
    (len : Fin d → ℕ) (hpos : ∀ j, 0 < len j) (hlen : ∀ j, len j ≤ 2*length) :
    let forward := fartherAxisSigns axis lo hi x
    let first : Fin d := ⟨0,hd⟩
    let v := trialPort axis forward first
    ∀ n ≤ cap, inCoordinateBox lo hi (seedEndpoint x axis forward len + (n+1) • v.displacement) := by
  intro forward first v n hn
  obtain ⟨hsite,hroom⟩ := trialContinuation_room hd axis lo hi x hx length hwidth len hpos hlen
  let a := seedEndpoint x axis forward len + v.displacement
  have ha : inCoordinateBox lo hi a := by
    dsimp [a]
    rw [seedEndpoint_eq_corner axis x forward len hpos]
    exact hsite
  have hb : (if forward first then hi-a (axis first) else a (axis first)-lo)*3 ≥ hi-lo := by
    dsimp [a]
    rw [seedEndpoint_eq_corner axis x forward len hpos]
    exact hroom
  have hn' : (n:ℤ) ≤ cap := by exact_mod_cast hn
  have he : seedEndpoint x axis forward len + (n+1) • v.displacement = a+n • v.displacement := by
    dsimp [a]
    rw [succ_nsmul]
    abel
  rw [he]
  intro i
  have hai := ha i
  by_cases he : i = axis first
  · subst i
    cases hv : forward first <;> simp [hv] at hb
    all_goals
      change lo ≤ a (axis first)+n • v.displacement (axis first) ∧
        a (axis first)+n • v.displacement (axis first) ≤ hi
      simp [v,trialPort,Port.displacement,hv]
      omega
  · change lo ≤ a i+n • v.displacement i ∧ a i+n • v.displacement i ≤ hi
    simpa [v,trialPort,Port.displacement,he] using hai

end LorentzMirror.Escape.RootLate

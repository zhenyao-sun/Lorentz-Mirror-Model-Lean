import LorentzMirror.Affine.ExteriorSignBridge

open scoped Classical

namespace LorentzMirror.Affine.Raw

open Moments Affine.CutVolume

variable {d : ℕ} (V : Moments.CutVolume d) (ω : Environment d) (window : Finset (Site d))

theorem fullPathLabel_of_windowTrail {a b : V.Jump ω window}
    (h : Relation.ReflTransGen (WindowSuccessor V ω window) a b) :
    fullPathLabel V ω window a = fullPathLabel V ω window b := by
  unfold fullPathLabel
  simp only [pathEntry_of_windowTrail V ω window h]

theorem referenceSign_of_windowTrail {a b : V.Jump ω window}
    (h : Relation.ReflTransGen (WindowSuccessor V ω window) a b) :
    referenceSign V ω window a = referenceSign V ω window b := by
  unfold referenceSign
  rw [pathEntry_of_windowTrail V ω window h]

/-- The physical orientation of a directed scan is the canonical path
coin, flipped exactly when the directed entry is the opposite of the
canonical entry. -/
theorem forward_eq_orientCoin (e : V.Jump ω window) (coins : V.PathCoins ω) :
    (V.orientationFromSigns ω window (V.signsOfCoins ω coins)).forward e =
      orientCoin (decide (¬ V.IsRepresentative ω (V.pathEntry ω e.val)))
        (coins (fullPathLabel V ω window e)) := by
  let a := V.pathEntry ω e.val
  change (V.signsOfCoins ω coins).forward a =
    orientCoin (decide (¬ V.IsRepresentative ω a)) (coins (fullPathLabel V ω window e))
  by_cases h : V.IsRepresentative ω a
  · have he : fullPathLabel V ω window e = ⟨a, h⟩ := by
      unfold fullPathLabel
      exact dite_eq_left h
    rw [he]
    simp [Moments.CutVolume.signsOfCoins, orientCoin, h]
  · let r : V.PathRepresentative ω := ⟨V.reverseJump ω ∅ a, (V.representative_reverse_iff ω a).2 h⟩
    have he : fullPathLabel V ω window e = r := by
      unfold fullPathLabel
      exact dite_eq_right h
    rw [he]
    simp [Moments.CutVolume.signsOfCoins, orientCoin, h, r]

theorem PhysicalTrail.label_of_directed_scan (P : PhysicalTrail V ω window)
    (j : V.Jump ω window)
    (h : Relation.ReflTransGen (WindowSuccessor V ω window) (V.reverseJump ω window P.left) j) :
    fullPathLabel V ω window j = P.coinLabel V ω window := by
  have hj := pathEntry_of_windowTrail V ω window h
  have hr := pathEntry_of_windowTrail V ω window P.connects
  unfold PhysicalTrail.coinLabel PhysicalTrail.canonicalEnd fullPathLabel
  by_cases hc : V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω window P.left).val)
  · simp [hc, ← hj]
  · have hnc : ¬ V.IsRepresentative ω (V.pathEntry ω j.val) := hj ▸ hc
    rw [dite_eq_right hnc]
    apply Subtype.ext
    change V.reverseJump ω ∅ (V.pathEntry ω j.val) = V.pathEntry ω
      (V.reverseJump ω window (if V.IsRepresentative ω (V.pathEntry ω
        (V.reverseJump ω window P.left).val) then P.left else P.right)).val
    rw [ite_eq_right hc, V.pathEntry_reverseJump, ← hr, hj]

/-- One fair coin, with the same flip, controls every verified directed
scan along a physical trail. Reversing any of those scans complements
that same coin. -/
theorem PhysicalTrail.orient_directed_scans (P : PhysicalTrail V ω window)
    (j : V.Jump ω window) (coins : V.PathCoins ω)
    (h : Relation.ReflTransGen (WindowSuccessor V ω window) (V.reverseJump ω window P.left) j) :
    let O := V.orientationFromSigns ω window (V.signsOfCoins ω coins)
    let flip := decide (¬ V.IsRepresentative ω (V.pathEntry ω (V.reverseJump ω window P.left).val))
    O.forward j = orientCoin flip (coins (P.coinLabel V ω window)) ∧
      O.forward (V.reverseJump ω window j) = !orientCoin flip (coins (P.coinLabel V ω window)) := by
  dsimp
  have he := forward_eq_orientCoin V ω window j coins
  rw [P.label_of_directed_scan V ω window j h, ← pathEntry_of_windowTrail V ω window h] at he
  exact ⟨he, ((V.orientationFromSigns ω window (V.signsOfCoins ω coins)).reverse_forward j).trans
    (congrArg Bool.not he)⟩

theorem ErasedRoute.departure_mem_window {a b : V.PortAt}
    (h : ErasedRoute V ω window a b) : a.1.val ∈ window := by
  obtain ⟨e, ha, _⟩ := h
  have he : V.exposedTurn ω window e.val = e.val := e.property
  rw [ha] at he
  by_contra hn
  have hp : (a.1, ω a.1.val a.2) = a := by
    simpa [Moments.CutVolume.exposedTurn, hn, Moments.CutVolume.scatter] using he
  exact (ω a.1.val).property.2 a.2 (congrArg (@Prod.snd (↥V.sites) (Port d)) hp)

/-- A selected exterior witness fails to exist exactly when all forbidden
physical first-return links fail to exist. This includes inactive links,
so it is testable before any hidden matching or path coin is sampled. -/
theorem selectedExterior_none_iff_no_route (allowed : Site d → Site d → Prop) :
    selectedExterior V ω window allowed = none ↔
      ∀ a b : V.PortAt, allowed a.1.val b.1.val → ¬ ErasedRoute V ω window a b := by
  rw [selectedExterior_none_iff]
  constructor
  · intro hz a b hab he
    have hmem : (a,b) ∈ exteriorPairs V ω window allowed := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨he.departure_mem_window V ω window,
        (he.reverse V).departure_mem_window V ω window, hab, he⟩
    simp [hz] at hmem
  · intro hn
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ hb
    exact hn a b (Finset.mem_filter.mp hb).2.2.2.1 (Finset.mem_filter.mp hb).2.2.2.2

/-- Extra parallel routes between the same discovered sites must be
tested at their exact departure and arrival ports. Filtering by sites
alone cannot distinguish them from registered tree edges. -/
noncomputable def selectedExteriorPorts (forbidden : V.PortAt → V.PortAt → Prop) :
    Option (V.PortAt × V.PortAt) :=
  selectPair ((exteriorPairs V ω window (fun _ _ => True)).filter fun xy => forbidden xy.1 xy.2)

theorem selectedExteriorPorts_congr (η : Environment d)
    (hout : ∀ x ∈ V.sites, x ∉ window → ω x = η x)
    (forbidden : V.PortAt → V.PortAt → Prop) :
    selectedExteriorPorts V ω window forbidden = selectedExteriorPorts V η window forbidden := by
  unfold selectedExteriorPorts
  rw [exteriorPairs_congr V ω η window (fun _ _ => True) hout]

theorem selectedExteriorPorts_none_iff (forbidden : V.PortAt → V.PortAt → Prop) :
    selectedExteriorPorts V ω window forbidden = none ↔
      ∀ a b : V.PortAt, forbidden a b → ¬ ErasedRoute V ω window a b := by
  let F := (exteriorPairs V ω window (fun _ _ => True)).filter fun xy => forbidden xy.1 xy.2
  have hmem (a b : V.PortAt) : (a,b) ∈ F ↔ forbidden a b ∧ ErasedRoute V ω window a b := by
    constructor
    · intro h
      obtain ⟨hF, hf⟩ := Finset.mem_filter.mp h
      exact ⟨hf, (Finset.mem_filter.mp hF).2.2.2.2⟩
    · rintro ⟨hf, he⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hf⟩
      exact ⟨he.departure_mem_window V ω window, (he.reverse V).departure_mem_window V ω window, trivial, he⟩
  change selectPair F = none ↔ _
  by_cases hF : F.Nonempty
  · simp only [selectPair, dite_eq_left hF, Option.some_ne_none, false_iff]
    obtain ⟨⟨a,b⟩, hab⟩ := hF
    exact fun hn => (hn a b (hmem a b |>.mp hab).1) (hmem a b |>.mp hab).2
  · simp only [selectPair, dite_eq_right hF, true_iff, eq_self]
    exact fun a b hf he => hF ⟨(a,b), (hmem a b).mpr ⟨hf, he⟩⟩

theorem dangling_terminal_of_port_report {j : V.Jump ω window} {x : V.PortAt}
    (hj : j.val.val = .inl x) (forbidden : V.PortAt → V.PortAt → Prop)
    (hx : ∀ y, forbidden x y) (hreport : selectedExteriorPorts V ω window forbidden = none) :
    ∃ t : V.Terminal, (V.reverseJump ω window j).val.val = .inr t :=
  dangling_jump_has_terminal V ω window j x hj fun y =>
    (selectedExteriorPorts_none_iff V ω window forbidden).mp hreport x y (hx y)

/-- A connected registered traversal with two dangling ports is an
actual terminal-to-terminal trail on the port-level success report. -/
def physicalTrail_of_port_report (left right : V.Jump ω window) (a b : V.PortAt)
    (ha : left.val.val = .inl a) (hb : right.val.val = .inl b)
    (connects : Relation.ReflTransGen (WindowSuccessor V ω window) (V.reverseJump ω window left) right)
    (forbidden : V.PortAt → V.PortAt → Prop)
    (hleft : ∀ y, forbidden a y) (hright : ∀ y, forbidden b y)
    (hreport : selectedExteriorPorts V ω window forbidden = none) :
    PhysicalTrail V ω window where
  left := left
  right := right
  connects := connects
  leftTerminal := dangling_terminal_of_port_report V ω window ha forbidden hleft hreport
  rightTerminal := dangling_terminal_of_port_report V ω window hb forbidden hright hreport

/-- A successor starting on one side of a window partition cannot cross
into the other side without an actual erased first-return link. -/
theorem no_cross_windowSuccessor {j k : V.Jump ω window} {x y : V.PortAt}
    (hj : j.val.val = .inl x) (hk : k.val.val = .inl y)
    (side : Site d → Bool) (hxy : side x.1.val ≠ side y.1.val)
    (hno : ∀ a b : V.PortAt, side a.1.val ≠ side b.1.val → ¬ ErasedRoute V ω window a b) :
    ¬WindowSuccessor V ω window j k := by
  rintro ⟨z, hz, hm⟩
  have hsite : z.1.val = y.1.val := by
    rw [hk] at hm
    have hp : (z.1, ω z.1.val z.2) = y :=
      Sum.inl.inj (by simpa only [Moments.CutVolume.scatter] using hm)
    have hs := congrArg (@Prod.fst (↥V.sites) (Port d)) hp
    exact congrArg Subtype.val hs
  exact hno x z (hsite.symm ▸ hxy) (erasedRoute_of_activeJump V ω window j x z hj hz)

/-- The concrete cross-window witness test prevents all directed
successors from moving between the two windows. -/
theorem no_cross_windowSuccessor_of_report {j k : V.Jump ω window} {x y : V.PortAt}
    (hj : j.val.val = .inl x) (hk : k.val.val = .inl y)
    (side : Site d → Bool) (hxy : side x.1.val ≠ side y.1.val)
    (hreport : selectedExterior V ω window (fun a b => side a ≠ side b) = none) :
    ¬WindowSuccessor V ω window j k :=
  no_cross_windowSuccessor V ω window hj hk side hxy
    ((selectedExterior_none_iff_no_route V ω window _).mp hreport)

end LorentzMirror.Affine.Raw

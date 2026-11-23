import MW43Channels

set_option autoImplicit false
noncomputable section
namespace KWCPhys363

abbrev Height := {h : ℝ // h ∈ Set.Ioc (0 : ℝ) 1}
abbrev C24 := Fin 24 → ℂ
abbrev R24 := Fin 24 → ℝ
abbrev P := Height → C24
abbrev P0 := Height → R24
abbrev Cartesian := Fin 3 → ℝ

noncomputable def realInclusion (g : P0) : P := fun h k => (g h k : ℂ)
noncomputable def spherePoint (h : Height) (φ : ℝ) : Cartesian :=
  ![Real.sqrt (1 - (h : ℝ)^2) * Real.cos φ,
    Real.sqrt (1 - (h : ℝ)^2) * Real.sin φ, (h : ℝ)]
noncomputable def positiveHeight : Set Cartesian := {z | 0 < z 2}

/-- Smooth Cartesian extension on y>0, including the positive-height pole.
The extension formulation is equivalent to intrinsic hemisphere smoothness
by radial projection onto the unit hemisphere. -/
noncomputable def cartesianDomain
    (reconstruct : ℤ → P → Height → ℝ → C24) (n : ℤ) (g : P) : Prop :=
  (∃ F : Cartesian → C24, ContDiffOn ℝ (⊤ : ℕ∞) F positiveHeight ∧
    ∀ h : Height, ∀ φ : ℝ, F (spherePoint h φ) = reconstruct n g h φ) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ h : Height, (h : ℝ) < ε → g h = 0

noncomputable def realCartesianDomain
    (reconstruct : P0 → Height → ℝ → R24) (g : P0) : Prop :=
  (∃ F : Cartesian → R24, ContDiffOn ℝ (⊤ : ℕ∞) F positiveHeight ∧
    ∀ h : Height, ∀ φ : ℝ, F (spherePoint h φ) = reconstruct g h φ) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ h : Height, (h : ℝ) < ε → g h = 0

theorem realInclusion_apply (g : P0) (h : Height) (k : Fin 24) :
    realInclusion g h k = (g h k : ℂ) := rfl

theorem endpoint_in_height : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
theorem equator_not_in_height : (0 : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := by norm_num

end KWCPhys363

set_option pp.fullNames true
#print KWMW43Channels.ChannelCarrier
#check @Finset.sum_comm
#check @contDiffOn_const
#check @Complex.exp
#check KWA3StaticSlices.SliceCorrection

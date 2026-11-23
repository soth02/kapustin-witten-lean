import KWAdjointCurvature
import Input2OriginalAngularGap
import KWAdjointKnotMass
import Input2ActualAngularHardy

open MeasureTheory KWTargetApproximation KWMinimumTarget Input2ActualDomain Input2KnotRecovery
open scoped LinearPMap InnerProductSpace
noncomputable section
set_option autoImplicit false
namespace KWAdjointCurvature

/-- At each physical knot a single radius works for the entire adjoint domain,
including graph elements with an arbitrary physical L² image under the adjoint. -/
theorem knot_mass (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : (core d hs.1).adjoint.domain,
      KnotMass (KWTargetApproximation.center d k) ρ u := by
  obtain ⟨C,B,hC,hB⟩ := original_graph_exists
  obtain ⟨L,hL,hardy⟩ := Input2AngularGraph.original_core_hardy d hd hs C B hC hB
  exact KWAdjointCurvature.mass_from_angular C B hC hB (Input2BandTransfer.original_core_gap C B hC hB)
    L hL hardy d hd hs k

theorem diagonal (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (u : (core d hs.1).adjoint.domain) :
    ⟪(core d hs.1).adjoint u, (u:E)⟫_ℂ = ⟪(u:E), (core d hs.1).adjoint u⟫_ℂ := by
  obtain ⟨r,hr,plus⟩ := knot_mass d hd hs 0
  obtain ⟨t,ht,minus⟩ := knot_mass d hd hs 1
  let ρ := min r t
  have hp : KnotMass d.a ρ u := knotMass_mono (plus u) (min_le_left ..)
  have hm : KnotMass (-d.a) ρ u := knotMass_mono (minus u) (min_le_right ..)
  exact Input2LocalKnotMassDiagonal325.diagonal_of_local_knot_mass d hs u ρ (lt_min hr ht) hp
    (by simpa only [KnotMass,radius,sub_neg_eq_add] using hm)

theorem physical_acceleration (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    Acceleration (core d hs.1).adjoint := by
  let A := (core d hs.1).adjoint
  have diag := diagonal d hd hs
  apply of_symmetric
  intro x y
  have total := diag (x+y)
  have rot := diag (x+Complex.I • y)
  change ⟪A (x+y),((x+y : A.domain):E)⟫_ℂ=⟪((x+y:A.domain):E),A (x+y)⟫_ℂ at total
  change ⟪A (x+Complex.I • y),((x+Complex.I • y:A.domain):E)⟫_ℂ =
    ⟪((x+Complex.I • y:A.domain):E),A (x+Complex.I • y)⟫_ℂ at rot
  simp only [LinearPMap.map_add,LinearPMap.map_smul,Submodule.coe_add,Submodule.coe_smul,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_I] at total rot
  have dx : ⟪A x,(x:E)⟫_ℂ=⟪(x:E),A x⟫_ℂ := diag x
  have dy : ⟪A y,(y:E)⟫_ℂ=⟪(y:E),A y⟫_ℂ := diag y
  have plus : ⟪A x,(y:E)⟫_ℂ + ⟪A y,(x:E)⟫_ℂ = ⟪(x:E),A y⟫_ℂ + ⟪(y:E),A x⟫_ℂ := by
    linear_combination total-dx-dy
  have minus : Complex.I*(⟪A x,(y:E)⟫_ℂ - ⟪A y,(x:E)⟫_ℂ) =
      Complex.I*(⟪(x:E),A y⟫_ℂ - ⟪(y:E),A x⟫_ℂ) := by
    linear_combination rot-dx-(-Complex.I*Complex.I)*dy
  have diff := mul_left_cancel₀ Complex.I_ne_zero minus
  change ⟪A x,(y:E)⟫_ℂ = ⟪(x:E),A y⟫_ℂ
  linear_combination (plus+diff)/2

/-- Only the real curvature inequality on the twice-defined adjoint graph
is needed for the literal spacetime core-output annihilator. -/
theorem annihilator_of_acceleration (d : Data) (hs : ScalarSmooth d)
    (curve : Acceleration (core d hs).adjoint) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs := by
  intro f hf
  let g := KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f
  have hm := Lp.aestronglyMeasurable g
  have hsq : Integrable (fun t => ‖g t‖^2) := (memLp_two_iff_integrable_sq_norm hm).mp (Lp.memLp g)
  have hz := weak_zero (KWHx644.T_d_dense d hs) curve hm hsq
    (Input2StaticOrthComplexWeakIdentity048.weak_eq_of_staticOrth d hs f hf)
  have g0 : g = 0 := Lp.ext (Filter.EventuallyEq.trans hz (Lp.coeFn_zero E 2 (volume : Measure ℝ)).symm)
  exact KWSzaHtail258.tail_injective KWSeamm280.muX KWJPrime345.Jp f g0

theorem physical_annihilator (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  annihilator_of_acceleration d hs.1 (physical_acceleration d hd hs)

end KWAdjointCurvature

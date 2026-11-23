import Local608R277
set_option autoImplicit false
noncomputable section
namespace KWHx608
open MeasureTheory KWSzaHtail258 KWSeamm280 Filter Topology
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol

theorem coord_zero_local (f : KWStaticKWDerivatives.Point → ℝ)
    (p : KWStaticKWDerivatives.Point) (a : Fin 4)
    (h : f =ᶠ[𝓝 p] 0) : KWStaticKWDerivatives.coordDeriv f p a = 0 := by
  have hc : Continuous (fun s : ℝ => Function.update p a s) := by fun_prop
  have ht : Filter.Tendsto (fun s : ℝ => Function.update p a s) (𝓝 (p a)) (𝓝 p) := by
    simpa only [Function.update_eq_self] using hc.tendsto (p a)
  have he : (fun s : ℝ => f (Function.update p a s)) =ᶠ[𝓝 (p a)] (fun _ => (0 : ℝ)) := ht.eventually h
  change deriv (fun s => f (Function.update p a s)) (p a) = 0
  rw [he.deriv_eq]
  exact deriv_const _ _

theorem spatial_zero_local (u : KWTargetPerturbation.Field)
    (p : KWTargetPerturbation.Point) (h : u =ᶠ[𝓝 p] 0) :
    KWA3StaticTimeSplit.spatialDerivatives u p = 0 := by
  funext a i k
  dsimp [KWA3StaticTimeSplit.spatialDerivatives, KWStaticKWReconstruction.derivatives]
  split_ifs
  · rfl
  · apply coord_zero_local
    filter_upwards [h] with q hq
    simp [hq]

theorem transverse_zero_local (d : KWTargetApproximation.Data)
    (u : KWTargetPerturbation.Correction) (p : KWTargetPerturbation.Point)
    (h1 : u.1 =ᶠ[𝓝 p] 0) (h2 : u.2 =ᶠ[𝓝 p] 0) :
    KWA3StaticTimeSplit.transverseAt d u p = 0 := by
  rw [KWA3StaticTimeSplit.transverseAt, spatial_zero_local _ _ h1,
    spatial_zero_local _ _ h2, h1.eq_of_nhds, h2.eq_of_nhds]
  exact (congrArg KWA3StaticTimeSplit.normalize (rows_zero _ _)).trans normalize_zero

theorem action_zero_off_support (d : KWTargetApproximation.Data)
    (v : X3 → CValue) (x : X3) (hx : x ∉ tsupport v) : action603 d v x = 0 := by
  have h : v =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp hx
  let p := eT.symm (0,x)
  have hp : (fun j : Fin 3 => p j.succ) = x := by rfl
  have hc : Continuous (fun q : KWTargetPerturbation.Point => fun j : Fin 3 => q j.succ) :=
    continuous_pi fun j => continuous_apply j.succ
  have ht : Filter.Tendsto (fun q : KWTargetPerturbation.Point => fun j : Fin 3 => q j.succ)
      (𝓝 p) (𝓝 x) := by simpa only [hp] using hc.continuousAt (x := p)
  have he := ht.eventually h
  have hr : (liftReal603 v).1 =ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftReal603, hq]
  have hr2 : (liftReal603 v).2 =ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftReal603, hq]
  have hi : (liftImag603 v).1 =ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftImag603, hq]
  have hi2 : (liftImag603 v).2 =ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with q hq
    funext i k
    simp [liftImag603, hq]
  apply PiLp.ext
  intro rk
  change (_ : ℂ) + Complex.I * (_ : ℂ) = 0
  rw [transverse_zero_local d _ p hr hr2, transverse_zero_local d _ p hi hi2]
  simp

theorem action_compact (d : KWTargetApproximation.Data) (v : X3 → CValue)
    (hv : HasCompactSupport v) : HasCompactSupport (action603 d v) := by
  apply hv.mono'
  intro x hx
  by_contra hn
  exact hx (action_zero_off_support d v x hn)

noncomputable def ActionContinuous608 (d : KWTargetApproximation.Data)
    (v : X3 → CValue) : Prop := Continuous (action603 d v)

theorem d5_of_continuous (d : KWTargetApproximation.Data) (v : X3 → CValue)
    (hv : Test603 v) (hc : ActionContinuous608 d v) :
    MemLp (action603 d v) 2 muX := by
  letI : IsFiniteMeasureOnCompacts muX := by unfold muX; infer_instance
  exact hc.memLp_of_hasCompactSupport (action_compact d v hv.2.1)

theorem continuity_zero (d : KWTargetApproximation.Data) :
    ActionContinuous608 d 0 := by
  unfold ActionContinuous608
  rw [action_zero]
  exact continuous_const
end KWHx608

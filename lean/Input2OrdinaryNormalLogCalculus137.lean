import BGBGradBound256
set_option autoImplicit false
open Filter Set
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget KWHGradGT313
open scoped Topology
namespace Input2OrdinaryNormalLogCalculus137

theorem frozen_log_contDiffOn
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (p : KWTargetPerturbation.Point) (hp : 0 < p 3) (c : ℝ) :
    ContDiffOn ℝ 2 (fun r : KWTargetPerturbation.Point =>
      U d r - Real.log (r 3) - c)
      {r | sdist2 p r < (3 * (p 3 / 2) / 2) ^ 2} := by
  have h1 : (fun r : KWTargetPerturbation.Point => U d r - Real.log (r 3) - c) =
      (fun r : KWTargetPerturbation.Point => (U d r - c) - Real.log (r 3)) := by
    funext r; ring
  rw [h1]
  have hcoord3 : ContDiff ℝ 2 (fun r : KWTargetPerturbation.Point => r 3) :=
    contDiff_apply ℝ ℝ (3 : Fin 4)
  have hlog : ContDiffOn ℝ 2 (fun r : KWTargetPerturbation.Point => Real.log (r 3))
      {r | sdist2 p r < (3 * (p 3 / 2) / 2) ^ 2} :=
    hcoord3.contDiffOn.log (fun r hr => (KWHGradGIn337.ball34_pos p r hp hr).ne')
  exact (KWBGBGradBound256.shift_contDiffOn d hs p hp c).sub hlog

private theorem update_idem_same
    (r : KWTargetPerturbation.Point) (ax : Fin 4) (t s : ℝ) :
    Function.update (Function.update r ax t) ax s = Function.update r ax s := by
  ext i
  by_cases h : i = ax
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

private theorem gradient_frozen_log_sub_zero
    (d : KWTargetApproximation.Data) (r : KWTargetPerturbation.Point) :
    KWStaticKWReconstruction.gradient
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) 0 r =
    KWStaticKWReconstruction.gradient (U d) 0 r := by
  have hs0 : KWStaticKWDerivatives.slice
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 1 =
      fun s => KWStaticKWDerivatives.slice (U d) r 1 s - Real.log (r 3) := by
    funext s
    simp only [KWStaticKWDerivatives.slice, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
  change deriv (KWStaticKWDerivatives.slice
    (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 1) (r 1) =
    deriv (KWStaticKWDerivatives.slice (U d) r 1) (r 1)
  rw [hs0, deriv_sub_const]

private theorem gradient_frozen_log_sub_one
    (d : KWTargetApproximation.Data) (r : KWTargetPerturbation.Point) :
    KWStaticKWReconstruction.gradient
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) 1 r =
    KWStaticKWReconstruction.gradient (U d) 1 r := by
  have hs1 : KWStaticKWDerivatives.slice
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 2 =
      fun s => KWStaticKWDerivatives.slice (U d) r 2 s - Real.log (r 3) := by
    funext s
    simp only [KWStaticKWDerivatives.slice, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  change deriv (KWStaticKWDerivatives.slice
    (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 2) (r 2) =
    deriv (KWStaticKWDerivatives.slice (U d) r 2) (r 2)
  rw [hs1, deriv_sub_const]

private theorem gradient_frozen_log_sub_two
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (r : KWTargetPerturbation.Point) (hr : 0 < r 3) :
    KWStaticKWReconstruction.gradient
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) 2 r =
    KWStaticKWReconstruction.gradient (U d) 2 r - (r 3)⁻¹ := by
  have hU : DifferentiableAt ℝ (KWStaticKWDerivatives.slice (U d) r 3) (r 3) :=
    KWHGradGIn337.slice_diff (U d) r hr (KWHGradGIn337.U_contDiffOn d hs r hr) 3
  have hlog : DifferentiableAt ℝ Real.log (r 3) :=
    Real.differentiableAt_log hr.ne'
  have hs2 : KWStaticKWDerivatives.slice
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 3 =
      fun s => KWStaticKWDerivatives.slice (U d) r 3 s - Real.log s := by
    funext s
    simp only [KWStaticKWDerivatives.slice, Function.update_self]
  change deriv (KWStaticKWDerivatives.slice
    (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 3) (r 3) =
    deriv (KWStaticKWDerivatives.slice (U d) r 3) (r 3) - (r 3)⁻¹
  rw [hs2, deriv_sub hU hlog, Real.deriv_log]

private theorem gradient2_two_eq_deriv_deriv
    (F : KWTargetPerturbation.Point → ℝ) (r : KWTargetPerturbation.Point) :
    KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient F 2) 2 r =
      deriv (deriv (KWStaticKWDerivatives.slice F r 3)) (r 3) := by
  have hslice : KWStaticKWDerivatives.slice (KWStaticKWReconstruction.gradient F 2) r 3 =
      deriv (KWStaticKWDerivatives.slice F r 3) := by
    funext t
    change deriv (fun s => F (Function.update (Function.update r 3 t) 3 s))
      (Function.update r 3 t 3) = deriv (KWStaticKWDerivatives.slice F r 3) t
    simp only [update_idem_same, Function.update_self]
    rfl
  change deriv (KWStaticKWDerivatives.slice (KWStaticKWReconstruction.gradient F 2) r 3) (r 3) = _
  rw [hslice]

private theorem sliceRegular1_U_three
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (r : KWTargetPerturbation.Point) (hr : 0 < r 3) :
    KWCoordinateLaplacian.SliceRegular1 (KWStaticKWDerivatives.slice (U d) r 3) (r 3) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [lt_mem_nhds hr] with t ht
    have hq3 : 0 < Function.update r 3 t 3 := by
      simp only [Function.update_self]; exact ht
    have hd := KWHGradGIn337.slice_diff (U d) (Function.update r 3 t) hq3
      (KWHGradGIn337.U_contDiffOn d hs (Function.update r 3 t) hq3) 3
    have hupd : KWStaticKWDerivatives.slice (U d) (Function.update r 3 t) 3 =
        KWStaticKWDerivatives.slice (U d) r 3 := by
      funext s
      simp only [KWStaticKWDerivatives.slice, update_idem_same]
    rwa [hupd, Function.update_self] at hd
  · have hd2 := KWHGradGIn351.slice_coordDeriv_diff (U d) _
      (KWHGradGIn337.sball_open r) r (KWHGradGIn337.mem_sball r hr)
      (KWHGradGIn337.U_contDiffOn d hs r hr) 3 3
    have hslice : KWStaticKWDerivatives.slice
        (fun q => KWStaticKWDerivatives.coordDeriv (U d) q 3) r 3 =
        deriv (KWStaticKWDerivatives.slice (U d) r 3) := by
      funext t
      change deriv (fun s => U d (Function.update (Function.update r 3 t) 3 s))
        (Function.update r 3 t 3) = deriv (KWStaticKWDerivatives.slice (U d) r 3) t
      simp only [update_idem_same, Function.update_self]
      rfl
    rwa [hslice] at hd2

private theorem sliceRegular1_log
    (r : KWTargetPerturbation.Point) (hr : 0 < r 3) :
    KWCoordinateLaplacian.SliceRegular1 Real.log (r 3) :=
  KWCoordinateLaplacian.sliceRegular1_of_jets Real.log Inv.inv (r 3) (-((r 3) ^ 2)⁻¹)
    ((lt_mem_nhds hr).mono fun _t ht => Real.hasDerivAt_log ht.ne')
    (hasDerivAt_inv hr.ne')

private theorem second_frozen_log_sub_two
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (r : KWTargetPerturbation.Point) (hr : 0 < r 3) :
    KWStaticKWReconstruction.gradient
      (KWStaticKWReconstruction.gradient
        (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) 2) 2 r =
    KWStaticKWReconstruction.gradient
      (KWStaticKWReconstruction.gradient (U d) 2) 2 r + 1 / (r 3) ^ 2 := by
  rw [gradient2_two_eq_deriv_deriv, gradient2_two_eq_deriv_deriv]
  have hs2 : KWStaticKWDerivatives.slice
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r 3 =
      fun t => KWStaticKWDerivatives.slice (U d) r 3 t - Real.log t := by
    funext t
    simp only [KWStaticKWDerivatives.slice, Function.update_self]
  have hdlog : deriv (deriv Real.log) (r 3) = -((r 3) ^ 2)⁻¹ := by
    rw [Real.deriv_log']
    exact deriv_inv
  rw [hs2, KWCoordinateLaplacian.second_sub
    (sliceRegular1_U_three d hs r hr) (sliceRegular1_log r hr), hdlog]
  ring

private theorem lap_frozen_log_sub
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (r : KWTargetPerturbation.Point) (hr : 0 < r 3) :
    KWHGradGT313.lap
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) r =
    KWHGradGT313.lap (U d) r + 1 / (r 3) ^ 2 := by
  unfold KWHGradGT313.lap
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 : KWStaticKWReconstruction.gradient
      (KWStaticKWReconstruction.gradient
        (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) 0) 0 r =
      KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient (U d) 0) 0 r :=
    congrArg (fun g => KWStaticKWReconstruction.gradient g 0 r)
      (funext (gradient_frozen_log_sub_zero d))
  have h1 : KWStaticKWReconstruction.gradient
      (KWStaticKWReconstruction.gradient
        (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) 1) 1 r =
      KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient (U d) 1) 1 r :=
    congrArg (fun g => KWStaticKWReconstruction.gradient g 1 r)
      (funext (gradient_frozen_log_sub_one d))
  have h2 := second_frozen_log_sub_two d hs r hr
  rw [h0, h1, h2]
  ring

theorem frozen_log_derivatives
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (r : KWTargetPerturbation.Point) (hr : 0 < r 3) (c : ℝ) :
    (∀ j : Fin 3,
      KWStaticKWReconstruction.gradient
        (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3) - c) j r =
      KWStaticKWReconstruction.gradient (U d) j r -
        (if j = 2 then (r 3)⁻¹ else 0)) ∧
    KWHGradGT313.lap
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3) - c) r =
      KWHGradGT313.lap (U d) r + 1 / (r 3) ^ 2 := by
  refine ⟨fun j => ?_, ?_⟩
  · have hsub (k : Fin 3) :
        KWStaticKWReconstruction.gradient
          (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3) - c) k r =
        KWStaticKWReconstruction.gradient
          (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) k r :=
      congrFun (KWBGBGradBound256.gradient_sub_const
        (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) c k) r
    fin_cases j
    · change KWStaticKWReconstruction.gradient (fun z => U d z - Real.log (z 3) - c) 0 r =
        KWStaticKWReconstruction.gradient (U d) 0 r - (if (0 : Fin 3) = 2 then (r 3)⁻¹ else 0)
      rw [hsub 0, gradient_frozen_log_sub_zero d r, if_neg (by decide : (0 : Fin 3) ≠ 2), sub_zero]
    · change KWStaticKWReconstruction.gradient (fun z => U d z - Real.log (z 3) - c) 1 r =
        KWStaticKWReconstruction.gradient (U d) 1 r - (if (1 : Fin 3) = 2 then (r 3)⁻¹ else 0)
      rw [hsub 1, gradient_frozen_log_sub_one d r, if_neg (by decide : (1 : Fin 3) ≠ 2), sub_zero]
    · change KWStaticKWReconstruction.gradient (fun z => U d z - Real.log (z 3) - c) 2 r =
        KWStaticKWReconstruction.gradient (U d) 2 r - (if (2 : Fin 3) = 2 then (r 3)⁻¹ else 0)
      rw [hsub 2, gradient_frozen_log_sub_two d hs r hr, if_pos rfl]
  · rw [KWBGBGradBound256.lap_sub_const
      (fun z : KWTargetPerturbation.Point => U d z - Real.log (z 3)) c r]
    exact lap_frozen_log_sub d hs r hr

end Input2OrdinaryNormalLogCalculus137

import Definitions608R277
set_option autoImplicit false
noncomputable section
namespace KWHx608
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWSzaHtail258 KWSeamm280 MeasureTheory

theorem liftReal_zero : KWHx608.liftReal603 (0 : X3 → CValue) = 0 := by
  refine Prod.ext ?_ ?_ <;> funext p i k <;> simp [KWHx608.liftReal603]

theorem liftImag_zero : KWHx608.liftImag603 (0 : X3 → CValue) = 0 := by
  refine Prod.ext ?_ ?_ <;> funext p i k <;> simp [KWHx608.liftImag603]

theorem spatial_zero (p : KWTargetPerturbation.Point) :
    KWA3StaticTimeSplit.spatialDerivatives (0 : KWTargetPerturbation.Field) p = 0 := by
  funext axis i k
  simp [KWA3StaticTimeSplit.spatialDerivatives, KWStaticKWReconstruction.derivatives,
    KWStaticKWDerivatives.coordDeriv]
  intro _
  exact deriv_const _ _

theorem bracket_zero_right (v : Vec) : bracket v 0 = 0 := by
  ext k
  fin_cases k <;> simp [bracket]
theorem bracket_zero_left (v : Vec) : bracket 0 v = 0 := by
  ext k
  fin_cases k <;> simp [bracket]
theorem rows_zero (A P : Fields) : orderedRows A P 0 0 0 0 = 0 := by
  funext r k
  fin_cases r <;>
    simp [orderedRows, linearQ, linearC, linearB, linearG, gaugeS, cov, hodge,
      bracket_zero_right, bracket_zero_left, Matrix.vecHead, Matrix.vecTail]

theorem normalize_zero : KWA3StaticTimeSplit.normalize 0 = 0 := by
  funext r k
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize]

theorem transverse_zero (d : KWTargetApproximation.Data) (p : KWTargetPerturbation.Point) :
    KWA3StaticTimeSplit.transverseAt d 0 p = 0 := by
  simp only [KWA3StaticTimeSplit.transverseAt, Prod.fst_zero, Prod.snd_zero, spatial_zero,
    Pi.zero_apply, rows_zero, normalize_zero]

theorem action_zero_apply (d : KWTargetApproximation.Data) (x : X3) (rk : Fin 8 × Fin 3) :
    KWHx608.action603 d 0 x rk = 0 := by
  show (KWA3StaticTimeSplit.transverseAt d (KWHx608.liftReal603 0) (eT.symm (0,x)) rk.1 rk.2 : ℂ) +
    Complex.I * (KWA3StaticTimeSplit.transverseAt d (KWHx608.liftImag603 0) (eT.symm (0,x)) rk.1 rk.2 : ℂ) = 0
  rw [liftReal_zero, liftImag_zero, transverse_zero]
  simp

theorem action_zero (d : KWTargetApproximation.Data) : KWHx608.action603 d 0 = 0 := by
  funext x
  refine PiLp.ext fun rk => ?_
  rw [action_zero_apply]
  rfl

/-- The First603 goal at v = 0 (the only compiled Test603 member). -/
theorem d5_at_zero (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d) :
    MemLp (KWHx608.action603 d 0) 2 muX := by
  rw [action_zero]
  exact MemLp.zero

end KWHx608

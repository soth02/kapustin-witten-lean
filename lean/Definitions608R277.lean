import Hx554R277
set_option autoImplicit false
set_option pp.fullNames true
noncomputable section
namespace KWHx608
open MeasureTheory KWSzaHtail258 KWSeamm280
open scoped ContDiff
noncomputable def Test603 (v : X3 → CValue) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ {x | 0 < x 2}
noncomputable def liftReal603 (v : X3 → CValue) : KWTargetPerturbation.Correction :=
  (fun p i k => (v (fun j => p j.succ) (Fin.castAdd 4 i, k)).re,
   fun p i k => (v (fun j => p j.succ) (Fin.natAdd 4 i, k)).re)
noncomputable def liftImag603 (v : X3 → CValue) : KWTargetPerturbation.Correction :=
  (fun p i k => (v (fun j => p j.succ) (Fin.castAdd 4 i, k)).im,
   fun p i k => (v (fun j => p j.succ) (Fin.natAdd 4 i, k)).im)
noncomputable def action603 (d : KWTargetApproximation.Data) (v : X3 → CValue) (x : X3) : CValue :=
  fun rk =>
    (KWA3StaticTimeSplit.transverseAt d (liftReal603 v) (eT.symm (0,x)) rk.1 rk.2 : ℂ) +
    Complex.I * (KWA3StaticTimeSplit.transverseAt d (liftImag603 v) (eT.symm (0,x)) rk.1 rk.2 : ℂ)
end KWHx608

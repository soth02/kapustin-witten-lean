import CovariantSquareDefinitions882
import ActualJets882
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KerRealFirstOrderDictionary870
open KerRealNestedOperatorCompletion880
open scoped ContDiff ENNReal
namespace KerRealCovariantSquareCompletion882

theorem bracket_coordinate_rule (A v : SpatialPoint → Vec) (z : SpatialPoint) (j : Fin 3)
    (hA : ∀ k, DifferentiableAt ℝ (fun q => A q k) z)
    (hv : ∀ k, DifferentiableAt ℝ (fun q => v q k) z) (k : Fin 3) :
    HasDerivAt (fun s => bracket (A (Function.update z j s)) (v (Function.update z j s)) k)
      (bracket (fun c => spatialCoordDeriv (fun q => A q c) z j) (v z) k +
        bracket (A z) (fun c => spatialCoordDeriv (fun q => v q c) z j) k) (z j) := by
  have ha (c : Fin 3) := KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hA c)
  have hb (c : Fin 3) := KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hv c)
  fin_cases k
  · convert ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1)) using 1 <;>
      simp [bracket] <;> ring
  · convert ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2)) using 1 <;>
      simp [bracket] <;> ring
  · convert ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0)) using 1 <;>
      simp [bracket] <;> ring

theorem covD_second_component (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (j : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) (t : Fin 2) (i : Fin 4) (k : Fin 3) :
    covD d j (covD d j f) z (t,(i,k)) =
      spatialCoordDeriv (fun q => spatialCoordDeriv (fun s => f s (t,(i,k))) q j) z j +
      bracket (coeffD (connectionAt d) j z j.succ) (fun c => f z (t,(i,c))) k +
      2 * bracket (connectionAt d z j.succ)
        (fun c => spatialCoordDeriv (fun q => f q (t,(i,c))) z j) k +
      bracket (connectionAt d z j.succ)
        (bracket (connectionAt d z j.succ) (fun c => f z (t,(i,c)))) k := by
  have hc := (contDiffOn_piLp (2 : ENNReal)).mp hf
  have hA (c : Fin 3) : DifferentiableAt ℝ
      (fun q => connectionAt d q j.succ c) z :=
    ((KerRealA1SmoothPotential846.backgroundA_smooth d hs.1 j.succ c).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hv (c : Fin 3) : DifferentiableAt ℝ (fun q => f q (t,(i,c))) z :=
    ((hc _).contDiffAt (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ
      (fun q => spatialCoordDeriv (fun s => f s (t,(i,k))) q j) z :=
    ((coordinate_smooth _ (hc _) j).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have H := (KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z hd).add
    (bracket_coordinate_rule (fun q => connectionAt d q j.succ)
      (fun q c => f q (t,(i,c))) z j hA hv k)
  change deriv (fun s => spatialCoordDeriv (fun q => f q (t,(i,k)))
      (Function.update z j s) j +
      bracket (connectionAt d (Function.update z j s) j.succ)
        (fun c => f (Function.update z j s) (t,(i,c))) k) (z j) +
      bracket (connectionAt d z j.succ)
        (fun c => spatialCoordDeriv (fun q => f q (t,(i,c))) z j +
          bracket (connectionAt d z j.succ) (fun c => f z (t,(i,c))) c) k = _
  rw [H.deriv]
  fin_cases k <;> simp [bracket, coeffD] <;> ring

theorem covD_project (d : Data) (j : Fin 3) (f : Field) :
    covD d j (proj 0 f) = proj 0 (covD d j f) := by
  funext z
  apply PiLp.ext
  rintro ⟨t,i,k⟩
  change spatialCoordDeriv (fun q => projValue 0 (f q) (t,(i,k))) z j +
    bracket ((staticBackground d).1 (insertTime 0 z) j.succ)
      (fun c => projValue 0 (f z) (t,(i,c))) k =
    projValue 0 (covD d j f z) (t,(i,k))
  simp only [KerRealTypeIPreparation858.proj0_apply]
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [covD, bracket, spatialCoordDeriv]

theorem phiAct_project (d : Data) (j : Fin 3) (f : Field) :
    phiAct d j (proj 0 f) = proj 0 (phiAct d j f) := by
  funext z
  apply PiLp.ext
  rintro ⟨t,i,k⟩
  change bracket ((staticBackground d).2 (insertTime 0 z) j.castSucc)
    (fun c => projValue 0 (f z) (t,(i,c))) k =
    projValue 0 (phiAct d j f z) (t,(i,k))
  simp only [KerRealTypeIPreparation858.proj0_apply]
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [phiAct, bracket]

end KerRealCovariantSquareCompletion882

import ActualRemainderJets
noncomputable section
namespace KWA3ScalarRescaleDefs
open KWTargetApproximation KWTargetPerturbation
abbrev Spatial := Fin 3 → ℝ
def transversePoint (p : Point) (h : ℝ) (z : Spatial) : Point :=
  ![p 0,p 1+h*z 0,p 2+h*z 1,p 3+h*z 2]
def rescaledRemainder (d : Data) (p : Point) (z : Spatial) : ℝ :=
  KWActualRemainderJets.scalarRemainder d (transversePoint p (p 3) z)
def spatialDeriv (f : Spatial → ℝ) (z : Spatial) (i : Fin 3) : ℝ :=
  deriv (fun t => f (Function.update z i t)) (z i)
def hessian (f : Spatial → ℝ) (z : Spatial) (i j : Fin 3) : ℝ :=
  spatialDeriv (fun q => spatialDeriv f q i) z j
def laplacian (f : Spatial → ℝ) (z : Spatial) : ℝ :=
  hessian f z 0 0+hessian f z 1 1+hessian f z 2 2
end KWA3ScalarRescaleDefs

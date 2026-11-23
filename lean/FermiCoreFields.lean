import FermiCoreConnection
import FermiResidualAlgebra
noncomputable section
namespace KWTargetFermiCoreFields
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry
open Set Filter
open scoped Topology

def orthonormalCollar (d : Data) (s : Amplitude) (j : Fin 2) : Correction :=
  (fun p i => (if i=0 then (tangentFactor d s j (boundaryPoint p))⁻¹ else 1) • (collar d s).1 p i,
   fun p i => (if i=0 then (tangentFactor d s j (boundaryPoint p))⁻¹ else 1) • (collar d s).2 p i)

def coreCoefficient (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : ℝ :=
  curvature d s j (p 0)/(1-curvature d s j (p 0)*p 2)

def coreConnection (d : Data) (s : Amplitude) (j : Fin 2) : KWStaticKWReconstruction.Field :=
  fun p => KWTargetFermiResidual.fermiA (coreCoefficient d s j p)
    ((distanceProduct d p)⁻¹ • M1 d p) (fun k => KWStaticKWReconstruction.gradient (U d) k p)

set_option maxHeartbeats 0 in
theorem fields_on_core (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) :
    (orthonormalCollar d s j).1 p=coreConnection d s j p ∧
    (orthonormalCollar d s j).2 p=(staticBackground d).2 p := by
  have ht := KWTargetFermiCoreFrame.coframe_eq d hd s hg j (boundaryPoint p) hp
  have ho := KWTargetFermiCoreConnection.omega_on_core d hd s hg j (boundaryPoint p) hp
  have hH : tangentFactor d s j (boundaryPoint p)≠0 := by
    rw [←KWTargetFermiCoreFrame.core_determinant d hd s j (boundaryPoint p) hp]
    exact ne_of_gt (hg.2.2.2.2.2.2 (boundaryPoint p)).1
  have ha : alpha d s j (p 0)≠0 := by unfold alpha; positivity
  have hk : 1-curvature d s j (p 0)*p 2≠0 := by
    intro hh
    apply hH
    simp [tangentFactor,boundaryPoint,hh]
  have htheta (a i : Fin 3) : theta d s (boundaryPoint p) a i=
      (![![tangentFactor d s j (boundaryPoint p),0,0],![0,1,0],![0,0,1]] : Matrix (Fin 3) (Fin 3) ℝ) a i := congrFun (congrFun ht a) i
  simp only [boundaryPoint,Matrix.cons_val_zero] at ho
  constructor
  · ext i k; fin_cases i <;> fin_cases k <;>
      simp [orthonormalCollar,collar,extendCovector,ho,staticBackground,
        KWStaticKWReconstruction.connection,KWStaticKWDerivatives.reconstructedA,
        KWStaticKWAlgebra.staticA,coreConnection,KWTargetFermiResidual.fermiA,
        coreCoefficient,M1,M2,T,boundaryPoint,tangentFactor,Pi.smul_apply]
    all_goals by_cases hD : distanceProduct d p=0
    all_goals try simp [hD]
    all_goals field_simp [ha,hk,hD]
    all_goals ring
  · ext i k; fin_cases i <;> fin_cases k <;>
      simp [orthonormalCollar,collar,extendCovector,htheta,staticBackground,
        KWStaticKWReconstruction.higgs,KWStaticKWDerivatives.reconstructedPhi,
        KWStaticKWAlgebra.staticPhi,M1,M2,T,Pi.smul_apply,hH]
    field_simp


/-- Local equality permits subsequent differentiation, without prescribing jets. -/
theorem fields_eventually_eq (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point) (hp : boundaryPoint p∈core d j) :
    (fun z => ((orthonormalCollar d s j).1 z,(orthonormalCollar d s j).2 z)) =ᶠ[𝓝 p]
      (fun z => (coreConnection d s j z,(staticBackground d).2 z)) := by
  have hc : Continuous (boundaryPoint : Point → BoundaryPoint) := by
    unfold boundaryPoint
    apply continuous_pi; intro i; fin_cases i <;> exact continuous_apply _
  have hopen := (core_open d j).preimage hc
  apply (show ∀ᶠ z in 𝓝 p, boundaryPoint z∈core d j from hopen.mem_nhds hp).mono
  intro z hz
  obtain ⟨hA,hPhi⟩ := fields_on_core d hd s hg j z hz
  exact Prod.ext hA hPhi

end KWTargetFermiCoreFields

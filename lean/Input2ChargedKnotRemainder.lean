import Input2SmallPhysicalKnotRemainder
import Input2PhysicalKnotModel
import Input2ChargeOnePotentialClifford269
open KWA3StaticSlices KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open Input2PolarTensorCore946 (Euc3 Sphere3 polarMap)
open KWStaticKWAlgebra KWSeamm280 KWSzaHtail258 Input2ChargeOnePotentialClifford269
open Set
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def charge (n : Sphere3) (k : Fin 2) := 
  let w : Fin 3→ℝ := fun j=>(n:Euc3) j
  coefficientMap (staticA ![w 0,w 1,(w 2)⁻¹+w 2],
    staticPhi (w 2)⁻¹ (phaseSign k*w 0) (phaseSign k*w 1) ![w 0,w 1,(w 2)⁻¹+w 2])

theorem charge_eq (n : Sphere3) (k : Fin 2) (v : CValue) :
    charge n k v=complexPot (fun j=>(n:Euc3) j) (((n:Euc3) 2)⁻¹+(n:Euc3) 2)
      ((n:Euc3) 2)⁻¹ (phaseSign k*(n:Euc3) 0) (phaseSign k*(n:Euc3) 1) v := rfl

theorem raw_charge (d : Data) (ha : 0<d.a) (k : Fin 2) (R : ℝ) (hR : 0<R)
    (n : Sphere3) (hn : 0<(n:Euc3) 2) :
    R • modelOp d k (polarMap (center d k) (R,n))=charge n k := by
  have eq : knotPoint d k R (0,fun j=>(n:Euc3) j) = insertTime 0 (polarMap (center d k) (R,n)) := by
    funext j;fin_cases j <;> simp [knotPoint,insertTime,polarMap,Input2PolarTensorCore946.center]
    all_goals change _ = 0+_; simp only [zero_add]; rfl
  have h := scaled_model_fields d ha k R hR n hn
  dsimp only at h;rw [eq] at h
  exact (coefficientMap.map_smul R _).symm.trans (congrArg coefficientMap h)

theorem charged_remainder (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2)
    {ε : ℝ} (he : 0<ε) : ∃ ρ : ℝ, 0<ρ ∧ ∀ R ∈ Ioo 0 ρ, ∀ n : Sphere3, 0<(n:Euc3) 2 →
    (n:Euc3) 2 * ‖R • actualOp d (polarMap (center d k) (R,n))-charge n k‖<ε := by
  obtain ⟨ρ,hρ,H⟩ := original_remainder d hd hs k he
  refine ⟨ρ,hρ,fun R hR n hn => ?_⟩
  simpa only [smul_sub,raw_charge d hd.1 k R hR.1 n hn] using H R hR n hn

end Input2KnotRecovery

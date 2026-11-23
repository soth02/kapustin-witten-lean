import Input2PhysicalPotentialLinearity
import KnotJetAssembly
import ActualScalarSchauder
open KWStaticKWAlgebra KWA3StaticSlices KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWMinimumTarget Input2PolarTensorCore946 KWSzaHtail258 KWSeamm280
open Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

theorem straight_read (d : Data) (k : Fin 2) (f : Correction) (p : Point) :
    knotRead d 0 k f p=correctionValue f p := by
  have he : fermiExtension d 0 k p=p := by
    funext i;fin_cases i <;> simp [fermiExtension,fermiMap_zero,extendPoint,boundaryPoint]
  simp [knotRead,fermiFrame_zero,frameRead_id,he,correctionValue]

noncomputable def actualOp (d : Data) (x : X3) := coefficientMap ((staticSliceBackground d).1 x,(staticSliceBackground d).2 x)
noncomputable def modelOp (d : Data) (k : Fin 2) (x : X3) :=
  coefficientMap (correctionValue (knotModel d k) (insertTime 0 x))

theorem action_eq (d : Data) (x : X3) (v : CValue) : actualOp d x v=KWPairConsumer330.potential d x v := rfl

theorem original_remainder (d : Data) (hd : ValidData d) (hs : ScalarData d) (k : Fin 2)
    {ε : ℝ} (he : 0<ε) : ∃ ρ : ℝ, 0<ρ ∧ ∀ R ∈ Ioo 0 ρ, ∀ n : Sphere3, 0<(n:Euc3) 2 →
    (n:Euc3) 2 * ‖R • (actualOp d (polarMap (KWTargetApproximation.center d k) (R,n)) -
      modelOp d k (polarMap (KWTargetApproximation.center d k) (R,n)))‖ < ε := by
  have hk := KWTargetKnotRates.estimate_implies_K1 d hd.1
    (KWKnotJetAssembly.actual_knots_estimate d hd.1 hs KWActualScalarSchauder.actual_classical_scalar_schauder)
  let L := ‖coefficientMap‖
  have hL : 0≤L := norm_nonneg coefficientMap
  have ht := Metric.tendstoUniformlyOn_iff.mp (hk k 0 0 le_rfl) (ε/(L+1)) (div_pos he (by positivity))
  obtain ⟨ρ,hρ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨ρ,hρ,?_⟩
  intro R hR n hn
  let q : ℝ×(Fin 3→ℝ) := (0,fun j=>(n:Euc3) j)
  let x := polarMap (KWTargetApproximation.center d k) (R,n)
  have hsph : (∑ j : Fin 3, ‖(n:Euc3) j‖^2)=1 := by
    have e : ‖(n:Euc3)‖^2=1 := by simp
    rwa [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun j _=>sq_nonneg _)] at e
  have hq : q∈Icc (0:ℝ) 0 ×ˢ hemisphere := by
    refine ⟨⟨le_rfl,le_rfl⟩,?_,hn⟩
    simpa only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] using hsph
  have hh := h hR q hq
  rw [dist_zero_left,straight_read] at hh
  have ep : knotPoint d k R q=insertTime 0 x := by
    funext i;fin_cases i <;> simp [q,x,polarMap,Input2PolarTensorCore946.center,knotPoint,insertTime]
    all_goals change _ = 0+_; simp only [zero_add]; rfl
  rw [ep] at hh
  let b := correctionValue (staticBackground d) (insertTime 0 x) - correctionValue (knotModel d k) (insertTime 0 x)
  have hh' : ‖(R*(n:Euc3) 2) • b‖<ε/(L+1) := hh
  have hc : coefficientMap ((R*(n:Euc3) 2) • b) = (R*(n:Euc3) 2) • (actualOp d x-modelOp d k x) := by
    rw [map_smul];simp only [b,map_sub];rfl
  have hr := coefficientMap.le_opNorm ((R*(n:Euc3) 2) • b)
  rw [hc,norm_smul (R*(n:Euc3) 2) (actualOp d x-modelOp d k x),Real.norm_eq_abs,abs_of_pos (mul_pos hR.1 hn)] at hr
  have hm := (lt_div_iff₀ (show 0<L+1 by positivity)).mp hh'
  have hnn := norm_nonneg ((R*(n:Euc3) 2) • b)
  change (n:Euc3) 2 * ‖R • (actualOp d x-modelOp d k x)‖<ε
  rw [norm_smul R (actualOp d x-modelOp d k x),Real.norm_eq_abs,abs_of_pos hR.1]
  change R*(n:Euc3) 2 * ‖actualOp d x-modelOp d k x‖ ≤ L * _ at hr
  linarith only [hr,hm,hnn]

end Input2KnotRecovery

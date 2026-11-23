import ScalarHessianPairGeometry

/-! Exact original083 Schauder assembly from the explicit local pair
interface. No truth of that remaining interface is asserted here. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarSchauderAssembly
open KWA3ScalarRescaleDefs KWScalarHessianTransport KWScalarHessianConsumer KWScalarAffineJets
open KWA3ScalarForcingHolder (scalarBall)
open KWA3ScalarSchauder (innerScalarBall ClassicalScalarSchauder)
open Set Metric
open scoped ContDiff

theorem classical_scalar_schauder_of_local_pair (hPair : LocalScalarPairBound) :
    ClassicalScalarSchauder := by
  obtain ⟨P,hP,hPair⟩ := hPair
  obtain ⟨B,hB,hInner⟩ := actual_scalar_inner_hessian
  obtain ⟨_chi,psi,_hc,_hcc,_hcs,_hc1,hp,hpc,hps,hp1⟩ := exists_scalar_cutoffs
  obtain ⟨D,G,hD,hG,hDb,hExt⟩ := fixed_cutoff_extension psi hp hpc hps
  let C : ℝ := 64*P*(D+G)+4096*B+B
  have hC : 0≤C := by dsimp [C]; positivity
  have hSmall0 : 0≤64*P*(D+G) := by positivity
  have hBC : B≤C := by dsimp [C]; linarith
  have hSmallC : 64*P*(D+G)≤C := by dsimp [C]; linarith
  have hLargeC : 4096*B≤C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro f hf g hPDE A F hA hF hValue hSource hHolder
  have hAB : 0≤A+F := add_nonneg hA hF
  have hBval := hInner f hf g hPDE A F hA hF hValue hSource hHolder
  have hgs := scalar_source_smooth_on f g hf hPDE
  let fe : Spatial→ℝ := fun u=>psi u*f u
  let ge : Spatial→ℝ := fun u=>psi u*g u
  have hfe : ContDiff ℝ (∞ : WithTop ℕ∞) fe :=
    scalar_localized_smooth scalarBall isOpen_ball psi f hp hps hf
  have hge : ContDiff ℝ (∞ : WithTop ℕ∞) ge :=
    scalar_localized_smooth scalarBall isOpen_ball psi g hp hps hgs
  have hfev : ∀u,|fe u|≤D*A := cutoff_extension_value psi hps D hD hDb f A hA hValue
  have hgeh : ∀u v,|ge u-ge v|≤(G*F)*(dist u v)^(1/3:ℝ) :=
    (hExt g F hF hSource hHolder).2
  have hgeq (u : Spatial) (hu : u∈ball (0:Spatial) (3/16)) : ge u=g u := by
    change psi u*g u=g u
    rw [hp1 u hu,one_mul]
  have hfeH (u : Spatial) (hu : u∈ball (0:Spatial) (3/16)) : hessian fe u=hessian f u :=
    extension_hessian_recovery psi f hp1 u hu
  have hregion : ball (0:Spatial) (3/16)⊆scalarBall :=
    ball_subset_ball (by norm_num)
  have hinnerregion : innerScalarBall⊆ball (0:Spatial) (3/16) :=
    ball_subset_ball (by norm_num)
  constructor
  · intro z hz
    exact (hBval z hz).trans (mul_le_mul_of_nonneg_right hBC hAB)
  · intro z hz w hw
    have hpow : 0≤(dist z w)^(1/3:ℝ) := by positivity
    by_cases hsmall : dist z w≤1/2048
    · let ff : Spatial→ℝ := fun u=>fe (z+(1/4:ℝ) • u)
      let gg : Spatial→ℝ := fun u=>(1/16:ℝ)*ge (z+(1/4:ℝ) • u)
      have hff : ContDiff ℝ (∞ : WithTop ℕ∞) ff := hfe.comp (affine_smooth z (1/4))
      have hffs : tsupport ff⊆closedBall (0:Spatial) 2 :=
        quarter_normalized_support psi f hps z hz
      have hgg : Continuous gg :=
        continuous_const.mul (hge.continuous.comp (affine_smooth z (1/4)).continuous)
      have hffv : ∀u∈closedBall (0:Spatial) 2,|ff u|≤D*A := fun u _=>hfev _
      have hggh : ∀u v,|gg u-gg v|≤(G*F)*(dist u v)^(1/3:ℝ) :=
        quarter_source_holder ge (G*F) (mul_nonneg hG hF) hgeh z
      have hffeq : ∀u∈ball (0:Spatial) (1/4),laplacian ff u=gg u := by
        intro u hu
        have hpz := quarter_scale_maps z hz u hu
        rw [affine_laplacian univ isOpen_univ fe hfe.contDiffOn z (1/4) u (mem_univ _)]
        change (1/4:ℝ)^2*laplacian (fun v=>psi v*f v) (z+(1/4:ℝ) • u)=_
        rw [extension_laplacian_recovery psi f hp1 _ hpz,hPDE _ (hregion hpz)]
        dsimp [gg]
        rw [hgeq _ hpz]
        norm_num
      let v : Spatial := (4:ℝ) • (w-z)
      have hvdist : dist (0:Spatial) v=4*dist z w := quarter_pair_distance z w
      have hvball : v∈ball (0:Spatial) (1/16) := by
        rw [mem_ball,dist_comm,hvdist]
        linarith
      have hvsmall : dist (0:Spatial) v≤1/256 := by rw [hvdist]; linarith
      have h := hPair ff hff hffs gg hgg (D*A) (G*F) (mul_nonneg hD hA)
        (mul_nonneg hG hF) hffv hggh hffeq 0 (by simp) v hvball hvsmall
      have hnorm : ‖hessian ff 0-hessian ff v‖=(1/16:ℝ)*‖hessian f z-hessian f w‖ := by
        dsimp [ff,v]
        rw [affine_hessian_array univ isOpen_univ fe hfe.contDiffOn z (1/4) 0 (mem_univ _),
          affine_hessian_array univ isOpen_univ fe hfe.contDiffOn z (1/4) _ (mem_univ _)]
        simp only [smul_zero,add_zero,quarter_center_difference]
        rw [hfeH z (hinnerregion hz),hfeH w (hinnerregion hw),←smul_sub,norm_smul,
          Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1/4:ℝ))]
        norm_num
      have hp4 : (4*dist z w)^(1/3:ℝ)≤4*(dist z w)^(1/3:ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) dist_nonneg]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_self_of_one_le (by norm_num : (1:ℝ)≤4) (by norm_num : (1/3:ℝ)≤1)) hpow
      rw [hnorm,hvdist] at h
      have he : D*A+G*F≤(D+G)*(A+F) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hP)
        (Real.rpow_nonneg (by positivity : (0:ℝ)≤4*dist z w) (1/3:ℝ))
      have h2 := mul_le_mul_of_nonneg_left hp4 (by positivity : 0≤P*((D+G)*(A+F)))
      have hbase : ‖hessian f z-hessian f w‖≤(64*P*(D+G))*(A+F)*(dist z w)^(1/3:ℝ) := by
        nlinarith [h.trans (h1.trans h2)]
      exact hbase.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hSmallC hAB) hpow)
    · have hd : (1/2048:ℝ)≤dist z w := le_of_lt (lt_of_not_ge hsmall)
      have hp0 : (1/2048:ℝ)≤(1/2048:ℝ)^(1/3:ℝ) :=
        Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      have hp1 := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1/2048) hd
        (by norm_num : (0:ℝ)≤1/3)
      have hp2 : (1:ℝ)≤2048*(dist z w)^(1/3:ℝ) := by linarith
      have h := (norm_sub_le (hessian f z) (hessian f w)).trans
        (add_le_add (hBval z hz) (hBval w hw))
      have hm := mul_le_mul_of_nonneg_left hp2 (by positivity : 0≤2*B*(A+F))
      have hbase : ‖hessian f z-hessian f w‖≤(4096*B)*(A+F)*(dist z w)^(1/3:ℝ) := by
        nlinarith
      exact hbase.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLargeC hAB) hpow)

end KWScalarSchauderAssembly

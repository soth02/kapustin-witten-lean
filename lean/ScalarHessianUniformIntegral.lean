import ScalarHessianConsumerAnnularIntegrals
import NewtonCancellationCutoff

/-! The actual regularized Hessian identity is uniformly bounded using only
the scalar value bound and the source's value and Holder bounds. Cutoff
derivatives act on the kernel, never on an unbounded supplied gradient. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs MeasureTheory Set Metric Filter
open KWNewtonKernel (newton regularizedMass)
open scoped ContDiff Topology

def centerIntegralConstant (chi : Spatial→ℝ) (D B : ℝ) : ℝ :=
  23328*D*(3/16:ℝ)^(1/3:ℝ) +
  (annularN*B)*(volume (tsupport chi)).toReal +
  (6*B*annularT+3*B*annularH)*(volume (tsupport chi)).toReal

theorem center_integral_constant_nonneg (chi : Spatial→ℝ) (D B : ℝ)
    (hD : 0≤D) (hB : 0≤B) : 0≤centerIntegralConstant chi D B := by
  unfold centerIntegralConstant annularN annularT annularH
  positivity

theorem regularized_hessian_bound (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (D B : ℝ) (hD : 0≤D) (hB : 0≤B)
    (hvalueChi : ∀z,|chi z|≤D)
    (hG : ∀z i,|spatialDeriv chi z i|≤B)
    (hH : ∀z i j,|hessian chi z i j|≤B)
    (f : Spatial→ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (A F : ℝ) (hA : 0≤A) (hF : 0≤F)
    (hvalue : ∀z∈tsupport chi,|f z|≤A)
    (hsource : |laplacian f 0|≤F)
    (hholder : ∀z∈ball (0:Spatial) (3/16),
      |laplacian f z-laplacian f 0|≤F*‖z‖^(1/3:ℝ))
    (epsilon : ℝ) (he : 0<epsilon) (i j : Fin 3) :
    |∫z,regularizedMass epsilon z*hessian (fun w=>chi w*f w) z j i|≤
      centerIntegralConstant chi D B*(A+F) := by
  have hinc := (KWNewtonCancellation.cutoff_hessian_increment (3/16) D F
    (by norm_num) hD hF chi (laplacian f) hc.continuous.aestronglyMeasurable
    hs (fun z _=>hvalueChi z) (laplacian_smooth f hf).continuous.aestronglyMeasurable.restrict
    hholder i j).1 epsilon
  have hmean := cutoff_hessian_newton_integral chi hc hcc ho B hB hH epsilon he.ne' j i
  have herr := annular_source_integral chi hc hcc ho B hB hG hH epsilon he.ne' i j f hf
    A hA hvalue
  have hk := derivative_smooth _ (derivative_smooth _ (KWNewtonKernel.newton_smooth epsilon he.ne') i) j
  have hki : Integrable (fun z=>hessian (newton epsilon) z i j*chi z) :=
    compact_product_integrable _ _ hk.continuous hc.continuous hcc
  have hki' : Integrable (fun z=>chi z*hessian (newton epsilon) z i j) := by
    simpa only [mul_comm] using hki
  have hexpand : (∫z,chi z*hessian (newton epsilon) z i j*laplacian f z)=
      (∫z,hessian (newton epsilon) z i j*chi z*(laplacian f z-laplacian f 0))+
      laplacian f 0*(∫z,chi z*hessian (newton epsilon) z i j) := by
    have heq : (fun z=>chi z*hessian (newton epsilon) z i j*laplacian f z)=
        (fun z=>hessian (newton epsilon) z i j*chi z*(laplacian f z-laplacian f 0))+
        (fun z=>laplacian f 0*(chi z*hessian (newton epsilon) z i j)) := by
      funext z
      simp only [Pi.add_apply]
      ring
    rw [heq]
    simpa only [integral_const_mul] using
      integral_add hinc.1 (hki'.const_mul (laplacian f 0))
  have hmeanBound : |∫z,chi z*hessian (newton epsilon) z i j|≤
      (annularN*B)*(volume (tsupport chi)).toReal := by
    rw [mean_hessian_identity chi hc hcc epsilon he.ne' i j]
    exact hmean.2
  have hid := actual_newton_identity epsilon he.ne' chi f hc hf hcc i j
  have heq : (∫z,regularizedMass epsilon z*hessian (fun w=>chi w*f w) z j i)=
      (∫z,f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z)-
      ((∫z,hessian (newton epsilon) z i j*chi z*(laplacian f z-laplacian f 0))+
        laplacian f 0*(∫z,chi z*hessian (newton epsilon) z i j)) := by
    linarith
  have hp : |laplacian f 0*(∫z,chi z*hessian (newton epsilon) z i j)|≤
      F*((annularN*B)*(volume (tsupport chi)).toReal) := by
    rw [abs_mul]
    exact mul_le_mul hsource hmeanBound (abs_nonneg _) hF
  rw [heq]
  calc
    _ ≤ |∫z,f z*cutoffError chi (fun w=>hessian (newton epsilon) w i j) z|+
        (|(∫z,hessian (newton epsilon) z i j*chi z*(laplacian f z-laplacian f 0))|+
          |laplacian f 0*(∫z,chi z*hessian (newton epsilon) z i j)|) :=
      (abs_sub _ _).trans (add_le_add_left (abs_add _ _) _)
    _ ≤ (A*(6*B*annularT+3*B*annularH))*(volume (tsupport chi)).toReal+
        (23328*(D*F)*(3/16:ℝ)^(1/3:ℝ)+F*((annularN*B)*(volume (tsupport chi)).toReal)) :=
      add_le_add herr.2 (add_le_add hinc.2 hp)
    _ ≤ centerIntegralConstant chi D B*(A+F) := by
      have hn : 0≤annularN := by unfold annularN; positivity
      have ht : 0≤annularT := by unfold annularT; positivity
      have hh : 0≤annularH := by unfold annularH; positivity
      have hcf : 0≤23328*D*(3/16:ℝ)^(1/3:ℝ)+(annularN*B)*(volume (tsupport chi)).toReal := by positivity
      have hca : 0≤(6*B*annularT+3*B*annularH)*(volume (tsupport chi)).toReal := by positivity
      have ha := mul_le_mul_of_nonneg_left (show A≤A+F by linarith) hca
      have hb := mul_le_mul_of_nonneg_left (show F≤A+F by linarith) hcf
      unfold centerIntegralConstant
      nlinarith

end KWScalarHessianConsumer

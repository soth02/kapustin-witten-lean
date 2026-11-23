import KernelCompactLimit
import DiracApproximateIdentity
import DiracCompactTest

/-! Normalized singular-kernel representation for the actual fixed
eight-row principal symbol, retaining all three Lie components. -/
set_option autoImplicit false
noncomputable section
namespace KWKernelRepresentation
open KWTargetPerturbation KWPrincipalSymbol KWDiracKernel KWKernelCompactLimit
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory Filter
open scoped Topology ContDiff

theorem reflected_kernel_integral (epsilon : ℝ) (x : Point) (r c : Fin 8)
    (f : Point→ℝ) :
    (∫y:Point,kernel epsilon (x-y) r c*f y)=
      ∫z:Point,kernel epsilon z r c*f (x-z) := by
  have h := integral_sub_left_eq_self
    (fun z:Point=>kernel epsilon z r c*f (x-z)) volume x
  simpa only [sub_sub_cancel] using h

theorem reflected_kernel_limit (x : Point) (r c : Fin 8) (f : Point→ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun epsilon:ℝ=>∫y:Point,kernel epsilon (x-y) r c*f y)
      (𝓝[>] 0) (𝓝 (∫y:Point,kernel 0 (x-y) r c*f y)) := by
  simp_rw [reflected_kernel_integral]
  exact (compact_kernel_limit r c (fun z=>f (x-z))
    (hf.comp (continuous_const.sub continuous_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x))).mono_left nhdsWithin_le_nhds

theorem singular_test_pairing (x : Point) (r : Fin 8)
    (g : Fin 8→Fin 3→Point→ℝ)
    (hg : ∀c k,ContDiff ℝ (∞ : WithTop ℕ∞) (g c k))
    (hc : ∀c k,HasCompactSupport (g c k)) (k : Fin 3) :
    (∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,
      ∫y:Point,kernel 0 (x-y) r a*(symbol i a c*coordDeriv (g c k) y i))=
      kernelMass*g r k x := by
  have hterm (i : Fin 4) (a c : Fin 8) :
      Tendsto (fun epsilon:ℝ=>∫y:Point,
        kernel epsilon (x-y) r a*(symbol i a c*coordDeriv (g c k) y i))
        (𝓝[>] 0) (𝓝 (∫y:Point,
          kernel 0 (x-y) r a*(symbol i a c*coordDeriv (g c k) y i))) := by
    have hd := KWA3CoreIBP.D_smooth (g c k) (hg c k) i
    have hdc := KWA3CoreIBP.D_compact (g c k) (hg c k) (hc c k) i
    apply reflected_kernel_limit x r a
    · exact continuous_const.mul hd.continuous
    · exact hdc.mono (by
        intro y hy hz
        change coordDeriv (g c k) y i=0 at hz
        exact hy (by simp [hz]))
  have hleft := tendsto_finset_sum Finset.univ (fun i _=>
    tendsto_finset_sum Finset.univ (fun a _=>
      tendsto_finset_sum Finset.univ (fun c _=>hterm i a c)))
  have hright := regularized_approximate_identity x (g r k) (hg r k).continuous (hc r k)
  have heq : (fun epsilon:ℝ=>∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,
      ∫y:Point,kernel epsilon (x-y) r a*(symbol i a c*coordDeriv (g c k) y i))
      =ᶠ[𝓝[>] 0] (fun epsilon:ℝ=>∫y:Point,regularizedMass epsilon (x-y)*g r k y) := by
    filter_upwards [self_mem_nhdsWithin] with epsilon he
    exact compact_test_regularized_all_components epsilon (ne_of_gt he) x r g hg hc k
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

theorem normalized_singular_representation (x : Point) (r : Fin 8)
    (g : Fin 8→Fin 3→Point→ℝ)
    (hg : ∀c k,ContDiff ℝ (∞ : WithTop ℕ∞) (g c k))
    (hc : ∀c k,HasCompactSupport (g c k)) (k : Fin 3) :
    g r k x=(∑i:Fin 4,∑a:Fin 8,∑c:Fin 8,
      ∫y:Point,kernel 0 (x-y) r a*(symbol i a c*coordDeriv (g c k) y i))/kernelMass := by
  rw [singular_test_pairing x r g hg hc k]
  field_simp [kernel_mass_positive.ne']

end KWKernelRepresentation

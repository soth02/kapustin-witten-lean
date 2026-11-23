import KernelDerivativeHolderAssembly

/-! One reusable actual derivative gain at an arbitrary positive Hölder
exponent. The final consumer constructs the cutoff and identifies the
bounded Hölder derivative with the actual Frechet derivative of the
singular Dirac potential. -/
noncomputable section
set_option autoImplicit false
namespace KWKernelDerivativeHolder
open KWTargetPerturbation KWDiracKernel KWKernelL8Potential KWFirstDerivativeAssembly
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

theorem actual_potential_derivative_bounds (alpha R delta A M : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hR : 0 ≤ R) (hd : 0 < delta)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (eta g : Point → ℝ) (he : ContDiff ℝ ∞ eta) (hec : HasCompactSupport eta)
    (hgc : Continuous g) (hgs : HasCompactSupport g)
    (heta : ∀ z, |eta z| ≤ A) (hetac : ∀ z, |1-eta z| ≤ A)
    (hp : EqOn eta (fun _ => 1) (ball (0:Point) delta))
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (hs : Function.support eta ⊆ ball (0:Point) R) (r c : Fin 8) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ x, ‖fderiv ℝ (potential 0 r c g) x‖ ≤ B) ∧
      (∀ x y, ‖fderiv ℝ (potential 0 r c g) x - fderiv ℝ (potential 0 r c g) y‖ ≤
        C*‖x-y‖^(alpha/2)) := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := singularDerivative_bounds alpha R delta A M
    ha ha1 hR hd hA hM eta g he.continuous hgc hgs heta hetac hp hg hs r c
  have hf (x : Point) : fderiv ℝ (potential 0 r c g) x = singularDerivative eta g r c x :=
    (actual_singular_hasFDerivAt alpha R delta A M ha ha1 hR hd hA hM
      eta g he hec hgc hgs heta hetac hp hg hs r c x).fderiv
  refine ⟨B,C,hB,hC,?_,?_⟩
  · intro x; rw [hf]; exact hb x
  · intro x y; rw [hf,hf]; exact hc x y

/-- Global boundedness and Hölder control of the actual derivative, with no
cutoff, derivative, integral bound or convergence supplied as an input. -/
theorem compact_holder_potential_derivative_bounds (alpha M : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hM : 0 ≤ M)
    (g : Point → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha) (r c : Fin 8) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ x, ‖fderiv ℝ (potential 0 r c g) x‖ ≤ B) ∧
      (∀ x y, ‖fderiv ℝ (potential 0 r c g) x - fderiv ℝ (potential 0 r c g) y‖ ≤
        C*‖x-y‖^(alpha/2)) := by
  obtain ⟨eta,W,he,hec,hs,hWo,hW0,_,hp,hb⟩ :=
    KWLocalizedWeakSource.smooth_plateau_inside (0:Point) (ball (0:Point) 1)
      (ball_mem_nhds _ (by norm_num))
  obtain ⟨delta,hd,hdW⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hW0)
  apply actual_potential_derivative_bounds alpha 1 delta 1 M ha ha1 (by norm_num)
    hd (by norm_num) hM eta g he hec hgc hgs
  · intro z
    rw [abs_of_nonneg (hb z).1]
    exact (hb z).2
  · intro z
    rw [abs_of_nonneg (sub_nonneg.mpr (hb z).2)]
    linarith [(hb z).1]
  · intro z hz
    exact hp z (hdW hz)
  · exact hg
  · exact (subset_tsupport eta).trans hs

theorem compact_holder_potential_derivative_holder (alpha M : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hM : 0 ≤ M)
    (g : Point → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha) (r c : Fin 8) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y, ‖fderiv ℝ (potential 0 r c g) x-fderiv ℝ (potential 0 r c g) y‖ ≤
        C*‖x-y‖^(alpha/2) := by
  obtain ⟨_,C,_,hC,_,hc⟩ :=
    compact_holder_potential_derivative_bounds alpha M ha ha1 hM g hgc hgs hg r c
  exact ⟨C,hC,hc⟩

/-- The actual first derivative gain, packaged for an arbitrary-order
bootstrap. The Hölder exponent is positive at every finite iteration. -/
theorem compact_holder_potential_C1_bounds (alpha M : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hM : 0 ≤ M)
    (g : Point → ℝ) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha) (r c : Fin 8) :
    ContDiff ℝ 1 (potential 0 r c g) ∧
      ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
        (∀ x, ‖fderiv ℝ (potential 0 r c g) x‖ ≤ B) ∧
        (∀ x y, ‖fderiv ℝ (potential 0 r c g) x-fderiv ℝ (potential 0 r c g) y‖ ≤
          C*‖x-y‖^(alpha/2)) :=
  ⟨compact_holder_potential_C1 alpha M ha ha1 hM g hgc hgs hg r c,
    compact_holder_potential_derivative_bounds alpha M ha ha1 hM g hgc hgs hg r c⟩

end KWKernelDerivativeHolder

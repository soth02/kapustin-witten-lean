import KernelDerivativeHolderActual
import KernelSourceDerivative
import FiniteHolderJetsExponent
import FiniteOrderDerivativeAssembly
import KernelL8Holder

/-! The actual kernel gains one derivative at EVERY finite order by one
induction. Source jets, their compact support, and their Holder exponent
are explicit; no regularity-gain predicate is assumed. -/
noncomputable section
set_option autoImplicit false
namespace KWKernelFiniteJetGain
open KWTargetPerturbation KWTargetEnergy KWKernelL8Potential KWKernelL8Near
open KWKernelL8Holder KWKernelDerivativeHolder KWKernelSourceDerivative
open KWFiniteHolderJets KWFiniteOrderDerivativeAssembly MeasureTheory
open scoped ContDiff

theorem potential_bounded_half_holder (r c : Fin 8) (g : Point → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    BoundedHolder (1/2) (potential 0 r c g) := by
  have hg8 : MemLp g 8 volume := hg.memLp_of_hasCompactSupport hc
  have hg1 : Integrable g := hg.integrable_of_hasCompactSupport hc
  let A := nearConstant*(eLpNorm g 8 volume).toReal+4*∫ y,|g y|
  let M := holderConstant*(eLpNorm g 8 volume).toReal
  refine ⟨A,M,?_,mul_nonneg holder_constant_nonneg ENNReal.toReal_nonneg,?_,?_⟩
  · exact (abs_nonneg _).trans (potential_bound 0 r c g hg8 hg1 0)
  · intro x
    exact potential_bound 0 r c g hg8 hg1 x
  · intro x y
    exact potential_difference_bound 0 r c g hg8 hg1 x y

theorem compact_potential_one_jet (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha<1)
    (r c : Fin 8) (g : Point → ℝ) (hc : HasCompactSupport g)
    (hg : FiniteHolderJets alpha 0 g) :
    FiniteHolderJets (alpha/2) 1 (potential 0 r c g) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hg.2
  have hgC : Continuous g := hg.1.continuous
  obtain ⟨hp,B,C,hB,hC,hdb,hdh⟩ := compact_holder_potential_C1_bounds alpha M ha ha1 hM
    g hgC hc hh r c
  have hbase : BoundedHolder (alpha/2) (potential 0 r c g) :=
    bounded_holder_exponent_mono (by positivity) (by linarith : alpha/2≤1/2)
      (potential_bounded_half_holder r c g hgC hc)
  refine ⟨hp,hbase,?_⟩
  intro i
  let L : (Point →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)
  have hd : BoundedHolder (alpha/2) (fderiv ℝ (potential 0 r c g)) :=
    ⟨B,C,hB,hC,hdb,hdh⟩
  exact ⟨jet_derivative_contDiff hp i,
    bounded_holder_clm L (fderiv ℝ (potential 0 r c g)) hd⟩

/-- The induction theorem for the literal four-dimensional kernel.
It is uniform in the natural derivative order, without order-specific cases. -/
theorem compact_potential_finite_jet_gain (alpha : ℝ) (ha : 0<alpha) (ha1 : alpha<1)
    (r c : Fin 8) (n : ℕ) (g : Point → ℝ) (hc : HasCompactSupport g)
    (hg : FiniteHolderJets alpha n g) :
    FiniteHolderJets (alpha/2) (n+1) (potential 0 r c g) := by
  induction n generalizing g with
  | zero => exact compact_potential_one_jet alpha ha ha1 r c g hc hg
  | succ n ih =>
    have hgs : ContDiff ℝ 1 g := hg.1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hid (i : Fin 4) :
        jetDerivative (potential 0 r c g) i = potential 0 r c (jetDerivative g i) := by
      funext x
      exact potential_fderiv_coordinate_source 0 r c g hgs hc x i
    have hnext (i : Fin 4) :
        FiniteHolderJets (alpha/2) (n+1) (jetDerivative (potential 0 r c g) i) := by
      rw [hid]
      exact ih (jetDerivative g i) (jet_derivative_compact hc i) (jets_derivative hg i)
    have hp : ContDiff ℝ (n+1+1) (potential 0 r c g) := by
      apply contDiff_succ_of_coordinate_derivatives (n+1) _
      · exact fun x => (potential_hasFDerivAt_source 0 r c g hgs hc x).differentiableAt
      · intro i
        exact jets_contDiff (hnext i)
    exact ⟨hp,bounded_holder_exponent_mono (by positivity) (by linarith : alpha/2≤1/2)
      (potential_bounded_half_holder r c g hgs.continuous hc),hnext⟩

end KWKernelFiniteJetGain

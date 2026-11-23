import CoreEnergyFinite
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace KWA3CoreIBP
open KWTargetPerturbation KWTargetEnergy KWA2CoreSobolev KWRegularityImports
open KWStaticKWAlgebra MeasureTheory Set
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff

/-- Actual coordinate derivative, retained in the project's update convention. -/
def D (f : Point → ℝ) (i : Fin 4) (p : Point) : ℝ := coordDeriv f p i

private theorem compact_mul (f g : Point → ℝ) (hc : HasCompactSupport f) :
    HasCompactSupport (fun p => f p * g p) :=
  hc.mono (by intro p hp hz; exact hp (by simp [hz]))

theorem D_eq_fderiv (f : Point → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (i : Fin 4) : D f i = fun p => fderiv ℝ f p (coordinateVector i) := by
  funext p
  have hl : HasDerivAt (fun t : ℝ => Function.update p i t) (coordinateVector i) (p i) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j=i
    · subst j; simpa [coordinateVector] using hasDerivAt_id (p i)
    · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p i) (p j)
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (p i) hl (by simp)).deriv

theorem D_smooth (f : Point → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (i : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞) (D f i) := by
  rw [D_eq_fderiv f hf i]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem D_compact (f : Point → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hc : HasCompactSupport f) (i : Fin 4) : HasCompactSupport (D f i) := by
  rw [D_eq_fderiv f hf i]
  exact hc.fderiv_apply ℝ (coordinateVector i)

/-- All three integrability premises of integration by parts follow from
smoothness and actual compact support, rather than being supplied by a caller. -/
theorem integral_mul_D (f g : Point → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (i : Fin 4) :
    (∫ p, f p * D g i p) = -(∫ p, D f i p * g p) := by
  have hdf := D_smooth f hf i
  have hdg := D_smooth g hg i
  have h1 : Integrable (fun p => D f i p * g p) := (hdf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
    (compact_mul _ _ (D_compact f hf hfc i))
  have h2 : Integrable (fun p => f p * D g i p) := (hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport
    ((D_compact g hg hgc i).mono (by intro p hp hz; exact hp (by simp [hz])))
  have h3 : Integrable (fun p => f p * g p) := (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
    (compact_mul _ _ hfc)
  rw [D_eq_fderiv f hf i] at h1 ⊢
  rw [D_eq_fderiv g hg i] at h2 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (hf.differentiable (by simp)) (hg.differentiable (by simp))

/-- Second actual coordinate derivatives commute by smoothness, not by a
supplied equality of jet arrays. -/
theorem D_commute (f : Point → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (i j : Fin 4) : D (D f i) j = D (D f j) i := by
  rw [D_eq_fderiv _ (D_smooth f hf i) j,
    D_eq_fderiv _ (D_smooth f hf j) i, D_eq_fderiv f hf i, D_eq_fderiv f hf j]
  funext p
  have hdf := ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)) p
  rw [fderiv_clm_apply hdf (differentiableAt_const (coordinateVector i)),
    fderiv_clm_apply hdf (differentiableAt_const (coordinateVector j))]
  simp only [fderiv_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  have htwo : (2 : WithTop ℕ∞) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simpa using htwo)).eq _ _

/-- The scalar exchange identity needed to cancel the principal cross term. -/
theorem integral_derivative_exchange (f g : Point → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (i j : Fin 4) :
    (∫ p, D f i p * D g j p) = ∫ p, D f j p * D g i p := by
  have h1 := integral_mul_D f (D g j) hf (D_smooth g hg j) hfc (D_compact g hg hgc j) i
  have h2 := integral_mul_D f (D g i) hf (D_smooth g hg i) hfc (D_compact g hg hgc i) j
  rw [D_commute g hg j i] at h1
  linarith

/-- Extraction from the actual compact interior field core. -/
theorem coefficient_core (v : Correction) (hv : Core v) (i : Slot) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => coefficient v p i) ∧
    HasCompactSupport (fun p => coefficient v p i) ∧
    tsupport (fun p => coefficient v p i) ⊆ halfSpace := by
  have ht : tsupport (fun p => coefficient v p i) ⊆ tsupport (correctionValue v) := by
    apply closure_mono
    intro p hp hz
    have ha := congrArg (fun z : Fields × Fields => z.1 i.2.1 i.2.2) hz
    have hb := congrArg (fun z : Fields × Fields => z.2 i.2.1 i.2.2) hz
    exact hp (by simpa [coefficient,correctionValue,ha,hb] using
      (show (if i.1=0 then v.1 p i.2.1 i.2.2 else v.2 p i.2.1 i.2.2)=0 from by
        split <;> assumption))
  refine ⟨?_,hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hv.2.2⟩
  by_cases hi : i.1=0
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hv.1.fst) i.2.1)) i.2.2
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hv.1.snd) i.2.1)) i.2.2

theorem core_derivative_exchange (u v : Correction) (hu : Core u) (hv : Core v)
    (a b : Slot) (i j : Fin 4) :
    (∫ p, coordDeriv (fun q => coefficient u q a) p i *
      coordDeriv (fun q => coefficient v q b) p j) =
    ∫ p, coordDeriv (fun q => coefficient u q a) p j *
      coordDeriv (fun q => coefficient v q b) p i := by
  obtain ⟨hf,hfc,_⟩ := coefficient_core u hu a
  obtain ⟨hg,hgc,_⟩ := coefficient_core v hv b
  exact integral_derivative_exchange _ _ hf hg hfc hgc i j

/-- The two antisymmetric principal contributions cancel for actual core
coefficients. This is not yet the full operator/potential cross term. -/
theorem core_antisymmetric_pair (u : Correction) (hu : Core u) (a b : Slot) (j : Fin 4) :
    (∫ p, coordDeriv (fun q => coefficient u q a) p 0 *
      coordDeriv (fun q => coefficient u q b) p j) -
    (∫ p, coordDeriv (fun q => coefficient u q b) p 0 *
      coordDeriv (fun q => coefficient u q a) p j) = 0 := by
  rw [core_derivative_exchange u u hu hu a b 0 j]
  simp only [mul_comm]
  exact sub_self _

theorem core_derivative_zero_outside (u : Correction) (hu : Core u) (a : Slot)
    (i : Fin 4) (p : Point) (hp : p ∉ halfSpace) :
    coordDeriv (fun q => coefficient u q a) p i = 0 := by
  obtain ⟨hf,_,hH⟩ := coefficient_core u hu a
  have hz : p ∉ tsupport (fun q => coefficient u q a) := fun h => hp (hH h)
  change D (fun q => coefficient u q a) i p = 0
  rw [D_eq_fderiv _ hf i]
  change fderiv ℝ (fun q => coefficient u q a) p (coordinateVector i) = 0
  rw [fderiv_of_not_mem_tsupport (𝕜 := ℝ) hz]
  rfl

/-- Restriction to the actual half-space adds no boundary term for core
coefficient products. No integrability premise is needed for this equality. -/
theorem core_product_integral (u : Correction) (hu : Core u) (a : Slot)
    (i : Fin 4) (g : Point → ℝ) :
    (∫ p, coordDeriv (fun q => coefficient u q a) p i * g p ∂halfSpaceMeasure) =
    ∫ p, coordDeriv (fun q => coefficient u q a) p i * g p := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  rw [core_derivative_zero_outside u hu a i p hp,zero_mul]

theorem core_antisymmetric_pair_halfSpace (u : Correction) (hu : Core u)
    (a b : Slot) (j : Fin 4) :
    (∫ p, coordDeriv (fun q => coefficient u q a) p 0 *
      coordDeriv (fun q => coefficient u q b) p j ∂halfSpaceMeasure) -
    (∫ p, coordDeriv (fun q => coefficient u q b) p 0 *
      coordDeriv (fun q => coefficient u q a) p j ∂halfSpaceMeasure) = 0 := by
  rw [core_product_integral u hu a 0,core_product_integral u hu b 0]
  exact core_antisymmetric_pair u hu a b j

end KWA3CoreIBP

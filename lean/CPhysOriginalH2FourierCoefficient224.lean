import CPhysOriginalH2SphericalChart224
import CPhysPrincipalFrameCovariance222
import CPhysHiggsFrameCovariance222
import CPhysOriginalShiftedRadialFourier139
import CPhysOriginalHeightFourierApplication139
import CPhysOriginalAngularFourier139
import CPhysFrameTranspose132
import CPhysOutputFrameCommutators134
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix ContDiff
namespace CPhysOriginalH2FourierCoefficient224

noncomputable def angleIntegral (f : ℝ → C24) : C24 :=
  fun k => ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ k

theorem angleIntegral_zero : angleIntegral (fun _ => 0) = 0 := by
  ext k
  simp [angleIntegral]

theorem angleIntegral_const (w : C24) : angleIntegral (fun _ => w) =
    (2 * Real.pi : ℝ) • w := by
  ext k
  simp [angleIntegral, intervalIntegral.integral_const]

theorem mv_add (B : Mat24) (u w : C24) : mv B (u + w) = mv B u + mv B w := by
  ext k
  simp [mv, mul_add, Finset.sum_add_distrib]

theorem mv_smul (B : Mat24) (c : ℂ) (u : C24) : mv B (c • u) = c • mv B u := by
  ext k
  simp only [mv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mv_mul (B D : Mat24) (u : C24) : mv (B * D) u = mv B (mv D u) := by
  ext k
  simp only [mv, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mv_one (u : C24) : mv (1 : Mat24) u = u := by
  ext k
  simp [mv, Matrix.one_apply, apply_ite]

theorem mv_real (B : Mat24) (u : R24) :
    (fun k => (mvReal B u k : ℂ)) = mv B (fun k => (u k : ℂ)) := by
  ext k
  simp [mvReal, mv]

theorem continuous_mv (B : Mat24) (f : ℝ → C24)
    (hf : ∀ k, Continuous (fun φ => f φ k)) :
    ∀ k, Continuous (fun φ => mv B (f φ) k) := by
  intro k
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hf i))

theorem angleIntegral_add (f g : ℝ → C24)
    (hf : ∀ k, Continuous (fun φ => f φ k))
    (hg : ∀ k, Continuous (fun φ => g φ k)) :
    angleIntegral (fun φ => f φ + g φ) = angleIntegral f + angleIntegral g := by
  ext k
  exact intervalIntegral.integral_add ((hf k).intervalIntegrable _ _)
    ((hg k).intervalIntegrable _ _)

theorem angleIntegral_smul (c : ℂ) (f : ℝ → C24) :
    angleIntegral (fun φ => c • f φ) = c • angleIntegral f := by
  ext k
  exact intervalIntegral.integral_const_mul c _

theorem angleIntegral_mv (B : Mat24) (f : ℝ → C24)
    (hf : ∀ k, Continuous (fun φ => f φ k)) :
    angleIntegral (fun φ => mv B (f φ)) = mv B (angleIntegral f) := by
  ext k
  simp only [angleIntegral, mv]
  rw [intervalIntegral.integral_finset_sum
    (fun i _ => (continuous_const.mul (hf i)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul]

theorem source_contDiff (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (k : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => sourceValue v z k) := by
  unfold sourceValue
  split_ifs
  · exact (contDiff_apply_apply ℝ ℝ _ _).comp hv.1.fst
  · exact (contDiff_apply_apply ℝ ℝ _ _).comp hv.1.snd

theorem source_direction_continuous (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (z w : ℝ → Cartesian)
    (hz : Continuous z) (hw : Continuous w) (k : Fin 24) :
    Continuous (fun φ => fderiv ℝ (fun x => sourceValue v x k) (z φ) (w φ)) := by
  have hd : Continuous (fun φ => fderiv ℝ (fun x => sourceValue v x k) (z φ)) :=
    Continuous.fderiv ((source_contDiff v hv k).comp contDiff_snd) hz (by simp)
  exact hd.clm_apply hw

theorem inverse_entry_continuous (i j : Fin 24) :
    Continuous (fun φ : ℝ => Uinv φ i j) := by
  letI : SeminormedRing Mat24 := Matrix.linftyOpSemiNormedRing
  letI : NormedRing Mat24 := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ Mat24 := Matrix.linftyOpNormedAlgebra
  have he : Continuous (NormedSpace.exp ℝ : Mat24 → Mat24) :=
    continuous_iff_continuousAt.mpr fun B => (NormedSpace.exp_analytic B).continuousAt
  have hc := (continuous_apply_apply j i : Continuous (fun B : Mat24 => B j i)).comp
    (he.comp ((continuous_id : Continuous (fun φ : ℝ => φ)).smul
      (continuous_const : Continuous (fun _ : ℝ => G))))
  simpa only [CPhysFrameTranspose132.Uinv_eq_transpose, U, Matrix.transpose_apply] using hc

theorem rotated_continuous (n : ℤ) (e : ℝ) (f : ℝ → R24)
    (hf : ∀ i, Continuous (fun φ => f φ i)) :
    ∀ k, Continuous (fun φ => phase (-n) φ *
      mv (Uinv φ) (fun i => (e * f φ i : ℂ)) k) := by
  intro k
  have hphase : Continuous (phase (-n)) := by
    unfold phase
    fun_prop
  apply hphase.mul
  apply continuous_finset_sum
  intro i _
  simpa only [Function.comp_def, Complex.ofReal_mul] using
    (Complex.continuous_ofReal.comp (inverse_entry_continuous k i)).mul
      (Complex.continuous_ofReal.comp
        ((continuous_const : Continuous (fun _ : ℝ => e)).mul (hf i)))

theorem radial_source_deriv
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : Height) (φ : ℝ) (k : Fin 24) :
    deriv (fun u => sourceValue v (spatialPoint (Real.exp u) h φ) k) t =
      fderiv ℝ (fun z => sourceValue v z k)
        (spatialPoint (Real.exp t) h φ) (spatialPoint (Real.exp t) h φ) := by
  have hz : HasDerivAt (fun u => spatialPoint (Real.exp u) h φ)
      (spatialPoint (Real.exp t) h φ) t :=
    (Real.hasDerivAt_exp t).smul_const _
  have hs := (CPhysSourceValueSmooth114.sourceValue_differentiable v hv k
    (spatialPoint (Real.exp t) h φ)).hasFDerivAt
  exact (hs.comp_hasDerivAt t hz).deriv

theorem height_source_deriv
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : Height) (hh : (h : ℝ) < 1) (φ : ℝ) (k : Fin 24) :
    deriv (fun u => sourceValue v (Real.exp t •
      (![s u * Real.cos φ, s u * Real.sin φ, u] : Cartesian)) k) (h : ℝ) =
      fderiv ℝ (fun z => sourceValue v z k) (spatialPoint (Real.exp t) h φ)
        (Real.exp t • (![-(h : ℝ) / s (h : ℝ) * Real.cos φ,
          -(h : ℝ) / s (h : ℝ) * Real.sin φ, 1] : Cartesian)) := by
  have hd := CPhysHeightChartUnchanged567.unchanged_height_chart v hv t h hh φ k
  simp only at hd
  have hd' := hd.const_mul (Real.exp (t / 2))⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos (t / 2)).ne', one_mul] at hd'
  exact hd'.deriv

theorem azimuth_source_deriv
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : Height) (φ : ℝ) (k : Fin 24) :
    deriv (fun u => sourceValue v (spatialPoint (Real.exp t) h u) k) φ =
      fderiv ℝ (fun z => sourceValue v z k) (spatialPoint (Real.exp t) h φ)
        (Real.exp t • (![-s (h : ℝ) * Real.sin φ, s (h : ℝ) * Real.cos φ, 0] : Cartesian)) := by
  have hs := (CPhysSourceValueSmooth114.sourceValue_differentiable v hv k
    (spatialPoint (Real.exp t) h φ)).hasFDerivAt
  exact (hs.comp_hasDerivAt φ (CPhysOriginalAngularFourier139.spatialPoint_hasDerivAt
      (Real.exp t) h φ)).deriv

theorem M_orthogonal (h : Height) : (M (h : ℝ)).transpose * M (h : ℝ) = 1 := by
  have hp : 0 ≤ p (h : ℝ) := by
    dsimp [p]
    nlinarith [h.property.1, h.property.2]
  have hs : s (h : ℝ) * s (h : ℝ) = p (h : ℝ) := by
    simpa [s, pow_two] using Real.sq_sqrt hp
  have ht : (M (h : ℝ)).transpose = (h : ℝ) • (1 : Mat24) - s (h : ℝ) • X := by
    simp [M, Matrix.transpose_add, Matrix.transpose_smul,
      CPhysOutputFrameCommutators134.X_skew, sub_eq_add_neg]
  rw [ht, M]
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    CPhysOutputFrameCommutators134.X_square, smul_neg, smul_smul]
  have he : (h : ℝ) * (h : ℝ) + p (h : ℝ) = 1 := by simp [p]; ring
  calc
    _ = ((h : ℝ) * (h : ℝ) + s (h : ℝ) * s (h : ℝ)) • (1 : Mat24) := by module
    _ = 1 := by rw [hs, he, one_smul]

theorem original_h2_frame
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : Height) (hh : (h : ℝ) < 1) (φ : ℝ) :
    let z : Cartesian := spatialPoint (Real.exp t) h φ;
    let f : C24 := fun k => (sourceValue v z k : ℂ);
    let ft : C24 := fun k => ((deriv (fun u => sourceValue v
      (spatialPoint (Real.exp u) h φ) k) t : ℝ) : ℂ);
    let fh : C24 := fun k => ((deriv (fun u => sourceValue v (Real.exp t •
      (![s u * Real.cos φ, s u * Real.sin φ, u] : Cartesian)) k) (h : ℝ) : ℝ) : ℂ);
    let fa : C24 := fun k => ((deriv (fun u => sourceValue v
      (spatialPoint (Real.exp t) h u) k) φ : ℝ) : ℂ);
    let H : C24 := fun k => ((Jsign (slot k) * KWA3OutputL2.unpack
      (KWEnergyStepC3H2Model315.H2 v z) (Jrow (slot k)) (fibre k) : ℝ) : ℂ);
    (Real.exp t : ℂ) • mv (M (h : ℝ)).transpose (mv (Uinv φ) H) =
      mv (Uinv φ) ft + mv (M (h : ℝ)).transpose
        (mv (A (h : ℝ)) (mv (Uinv φ) fh) +
          mv (C (h : ℝ)) (mv (Uinv φ) fa +
            (a (h : ℝ) : ℂ) • mv L (mv (Uinv φ) f)) +
          mv (V0 (h : ℝ)) (mv (Uinv φ) f)) := by
  intro z f ft fh fa H
  have hp := CPhysPrincipalFrameCovariance222.literal_principal_frame_covariance
    (h : ℝ) φ h.property.1 hh
  have hb := CPhysHiggsFrameCovariance222.literal_higgs_frame_covariance
    (h : ℝ) φ h.property.1 hh
  simp only at hb
  have hc := CPhysOriginalH2SphericalChart224.original_h2_spherical_chart
    v hv t (h : ℝ) φ h.property.1 hh
  simp only at hc
  have he : (Real.exp t : ℂ) • H =
      mv (U φ * M (h : ℝ) * Uinv φ) ft +
      mv (U φ * A (h : ℝ) * Uinv φ) fh +
      mv (U φ * C (h : ℝ) * Uinv φ) (fa + (a (h : ℝ) : ℂ) • mv L f) +
      mv (U φ * V0 (h : ℝ) * Uinv φ) f := by
    have hc' := congrArg (fun w : R24 => fun k => (w k : ℂ)) hc
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Pi.add_apply, Complex.ofReal_add] at hc'
    rw [← hp.1, ← hp.2.1, ← hp.2.2.1, ← hb] at hc'
    simpa only [z, f, ft, fh, fa, H, spatialPoint, spherePoint, mvReal, mv,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_add] using hc'
  have hi : Uinv φ * U φ = (1 : Mat24) := by
    rw [CPhysFrameTranspose132.Uinv_eq_transpose]
    exact (CPhysFrameTranspose132.U_orthogonal φ).1
  have hconj (B : Mat24) (w : C24) :
      mv (Uinv φ) (mv (U φ * B * Uinv φ) w) = mv B (mv (Uinv φ) w) := by
    simp only [← mv_mul, ← mul_assoc, hi, one_mul]
  rw [← mv_smul, ← mv_smul, he]
  simp only [mv_add, hconj, mv_smul]
  have hl : mv (Uinv φ) (mv L f) = mv L (mv (Uinv φ) f) := by
    rw [← mv_mul, hp.2.2.2, mv_mul]
  rw [hl]
  have hr (w : C24) : mv (M (h : ℝ)).transpose (mv (M (h : ℝ)) w) = w := by
    rw [← mv_mul, M_orthogonal, mv_one]
  rw [hr]
  abel

theorem original_h2_fourier_coefficient
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (t : ℝ) (h : Height) (hh : (h : ℝ) < 1) :
    let H : ℝ → C24 := fun φ k =>
      ((Jsign (slot k) * KWA3OutputL2.unpack
        (KWEnergyStepC3H2Model315.H2 v (spatialPoint (Real.exp t) h φ))
        (Jrow (slot k)) (fibre k) : ℝ) : ℂ);
    (fun k : Fin 24 => ((Real.exp (3 * t / 2) * fourierNormalization : ℝ) : ℂ) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), phase (-n) φ *
        mv (M (h : ℝ)).transpose (mv (Uinv φ) (H φ)) k)) =
      radialDeriv v n t (h : ℝ) + Tn n (prof v n t) (h : ℝ) -
        (1 / 2 : ℂ) • extend (prof v n t) (h : ℝ) := by
  intro H
  let z : ℝ → Cartesian := spatialPoint (Real.exp t) h
  let f : ℝ → R24 := fun φ => sourceValue v (z φ)
  let ft : ℝ → R24 := fun φ k => deriv
    (fun u => sourceValue v (spatialPoint (Real.exp u) h φ) k) t
  let fh : ℝ → R24 := fun φ k => deriv
    (fun u => sourceValue v (Real.exp t •
      (![s u * Real.cos φ, s u * Real.sin φ, u] : Cartesian)) k) (h : ℝ)
  let fa : ℝ → R24 := fun φ k => deriv
    (fun u => sourceValue v (spatialPoint (Real.exp t) h u) k) φ
  let e : ℝ := Real.exp (t / 2)
  let F : (ℝ → R24) → ℝ → C24 := fun w φ =>
    phase (-n) φ • mv (Uinv φ) (fun k => (e * w φ k : ℂ))
  have hz : Continuous z := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [z, spatialPoint, spherePoint] <;> fun_prop
  have hf : ∀ k, Continuous (fun φ => f φ k) :=
    fun k => (source_contDiff v hv k).continuous.comp hz
  have ht : ∀ k, Continuous (fun φ => ft φ k) := by
    intro k
    simp only [ft, radial_source_deriv v hv t h]
    exact source_direction_continuous v hv z z hz hz k
  have hhf : ∀ k, Continuous (fun φ => fh φ k) := by
    intro k
    simp only [fh, height_source_deriv v hv t h hh]
    apply source_direction_continuous v hv z _ hz _ k
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have ha : ∀ k, Continuous (fun φ => fa φ k) := by
    intro k
    simp only [fa, azimuth_source_deriv v hv t h]
    apply source_direction_continuous v hv z _ hz _ k
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hF (w : ℝ → R24) (hw : ∀ k, Continuous (fun φ => w φ k)) :
      ∀ k, Continuous (fun φ => F w φ k) := rotated_continuous n e w hw
  have he : Real.exp (3 * t / 2) = e * Real.exp t := by
    dsimp only [e]
    rw [← Real.exp_add]
    congr 1
    ring
  have hp (φ : ℝ) :
      (Real.exp (3 * t / 2) : ℂ) • (phase (-n) φ •
        mv (M (h : ℝ)).transpose (mv (Uinv φ) (H φ))) =
      F ft φ + mv (M (h : ℝ)).transpose
        (mv (A (h : ℝ)) (F fh φ) +
          mv (C (h : ℝ)) (F fa φ + (a (h : ℝ) : ℂ) • mv L (F f φ)) +
          mv (V0 (h : ℝ)) (F f φ)) := by
    have hp0 := original_h2_frame v hv t h hh φ
    simp only at hp0
    have hp1 := congrArg (fun w : C24 => ((e : ℂ) * phase (-n) φ) • w) hp0
    have hFw (w : ℝ → R24) : F w φ = ((e : ℂ) * phase (-n) φ) •
        mv (Uinv φ) (fun k => (w φ k : ℂ)) := by
      ext k
      simp only [F, Pi.smul_apply, smul_eq_mul,
        CPhysOriginalShiftedRadialFourier139.mv_ofReal_mul']
      ring
    rw [he]
    simpa only [H, f, ft, fh, fa, z, hFw, Complex.ofReal_mul,
      mv_add, mv_smul, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm,
      Pi.smul_apply, smul_eq_mul] using hp1
  let B : ℝ → C24 := fun φ =>
    mv (A (h : ℝ)) (F fh φ) +
      mv (C (h : ℝ)) (F fa φ + (a (h : ℝ) : ℂ) • mv L (F f φ)) +
      mv (V0 (h : ℝ)) (F f φ)
  have hB : ∀ k, Continuous (fun φ => B φ k) := by
    intro k
    exact ((continuous_mv _ _ (hF fh hhf) k).add
      (continuous_mv _ _ (fun i => (hF fa ha i).add
        (continuous_const.mul (continuous_mv L _ (hF f hf) i))) k)).add
      (continuous_mv _ _ (hF f hf) k)
  have hInt : angleIntegral (fun φ =>
      (Real.exp (3 * t / 2) : ℂ) • (phase (-n) φ •
        mv (M (h : ℝ)).transpose (mv (Uinv φ) (H φ)))) =
      angleIntegral (F ft) + mv (M (h : ℝ)).transpose (angleIntegral B) := by
    rw [show (fun φ => (Real.exp (3 * t / 2) : ℂ) • (phase (-n) φ •
      mv (M (h : ℝ)).transpose (mv (Uinv φ) (H φ)))) =
        (fun φ => F ft φ + mv (M (h : ℝ)).transpose (B φ)) from funext hp]
    rw [angleIntegral_add _ _ (hF ft ht) (continuous_mv _ _ hB),
      angleIntegral_mv _ _ hB]
  have hBI : angleIntegral B =
      mv (A (h : ℝ)) (angleIntegral (F fh)) +
      mv (C (h : ℝ)) (angleIntegral (F fa) +
        (a (h : ℝ) : ℂ) • mv L (angleIntegral (F f))) +
      mv (V0 (h : ℝ)) (angleIntegral (F f)) := by
    dsimp only [B]
    rw [angleIntegral_add, angleIntegral_add, angleIntegral_mv,
      angleIntegral_mv, angleIntegral_add, angleIntegral_smul,
      angleIntegral_mv, angleIntegral_mv]
    all_goals first
      | exact hF f hf
      | exact hF fa ha
      | exact hF fh hhf
      | exact continuous_mv _ _ (hF f hf)
      | exact continuous_mv _ _ (hF fh hhf)
      | exact continuous_mv _ _ (fun i => (hF fa ha i).add
          (continuous_const.mul (continuous_mv L _ (hF f hf) i)))
      | exact fun i => continuous_const.mul (continuous_mv L _ (hF f hf) i)
      | exact fun i => (hF fa ha i).add
          (continuous_const.mul (continuous_mv L _ (hF f hf) i))
      | exact fun i => (continuous_mv _ _ (hF fh hhf) i).add
          (continuous_mv _ _ (fun j => (hF fa ha j).add
            (continuous_const.mul (continuous_mv L _ (hF f hf) j))) i)
  have hr : (fourierNormalization : ℂ) • angleIntegral (F ft) =
      radialDeriv v n t (h : ℝ) - (1 / 2 : ℂ) • extend (prof v n t) (h : ℝ) := by
    rw [CPhysOriginalShiftedRadialFourier139.original_shifted_radial_fourier v hv n t h]
    ext k
    simp only [angleIntegral, F, ft, radial_source_deriv v hv t h, e,
      Pi.smul_apply, smul_eq_mul]
  have hv0 : (fourierNormalization : ℂ) • angleIntegral (F f) =
      extend (prof v n t) (h : ℝ) := by
    simp only [KWCPhys363.extend, dif_pos h.property, Subtype.coe_eta]
    ext k
    simp only [angleIntegral, F, f, z, prof, Pi.smul_apply, smul_eq_mul,
      CPhysOriginalShiftedRadialFourier139.mv_ofReal_mul, intervalIntegral.integral_const_mul,
      Complex.ofReal_mul, e]
    simp only [CPhysOriginalShiftedRadialFourier139.mv_ofReal_mul', ← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro φ _; ring
  have hheight : (fourierNormalization : ℂ) • angleIntegral (F fh) =
      heightDeriv (prof v n t) (h : ℝ) := by
    have hx := CPhysOriginalHeightFourierApplication139.original_height_fourier_application
      v hv n t h hh
    simp only at hx
    rw [hx]
    ext k
    simp only [angleIntegral, F, fh, Pi.smul_apply, smul_eq_mul, e]
    apply congrArg (fun x : ℂ => (fourierNormalization : ℂ) * x)
    apply intervalIntegral.integral_congr
    intro φ _
    apply congrArg (fun w : C24 => phase (-n) φ * mv (Uinv φ) w k)
    ext i
    have hd := CPhysHeightChartUnchanged567.unchanged_height_chart v hv t h hh φ i
    simp only at hd
    rw [hd.ofReal_comp.deriv, height_source_deriv v hv t h hh]
    simp only [Complex.ofReal_mul]
    rfl
  have hang : (fourierNormalization : ℂ) • angleIntegral (F fa) =
      angular n (prof v n t) (h : ℝ) := by
    have hx := CPhysOriginalAngularFourier139.original_angular_fourier v hv n t h
    simp only at hx
    rw [hx]
    ext k
    simp only [angleIntegral, F, fa, Pi.smul_apply, smul_eq_mul, e]
    apply congrArg (fun x : ℂ => (fourierNormalization : ℂ) * x)
    apply intervalIntegral.integral_congr
    intro φ _
    apply congrArg (fun w : C24 => phase (-n) φ * mv (Uinv φ) w k)
    ext i
    have hd := ((CPhysOriginalAngularFourier139.source_azimuth_differentiable
      v hv t h i φ).hasDerivAt.const_mul (Real.exp (t / 2))).deriv
    rw [hd]
    simp only [Complex.ofReal_mul]
  have hn := congrArg (fun w : C24 => (fourierNormalization : ℂ) • w) hInt
  rw [hBI] at hn
  conv at hn => rhs; simp only [smul_add, ← mv_smul]
  have haL (w : C24) : (fourierNormalization : ℂ) • ((a (h : ℝ) : ℂ) • w) =
      (a (h : ℝ) : ℂ) • ((fourierNormalization : ℂ) • w) := by
    simp [smul_smul, mul_comm]
  conv at hn => rhs; simp only [haL, ← mv_smul, hr, hv0, hheight, hang]
  calc
    _ = (fourierNormalization : ℂ) • angleIntegral (fun φ =>
      (Real.exp (3 * t / 2) : ℂ) • (phase (-n) φ •
        mv (M (h : ℝ)).transpose (mv (Uinv φ) (H φ)))) := by
      ext k
      simp only [angleIntegral, Pi.smul_apply, smul_eq_mul,
        intervalIntegral.integral_const_mul, Complex.ofReal_mul]
      ring
    _ = _ := hn.trans (by simp only [Tn, mv_smul]; abel)

end CPhysOriginalH2FourierCoefficient224

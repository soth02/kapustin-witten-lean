import CPhysUnitLambda145
import CPhysDomainPoleJetBound122
import CPhysDomainAngularPoleBound123
import CPhysRealification140
import CPhysDomainAngularPoleBound123Application

set_option autoImplicit false
open scoped BigOperators Matrix Topology
open Filter
namespace CPhysUnitCorrectionPoleLimit159
open KWCPhys363

noncomputable def realify (u : C24) : Fin (24 + 24) → ℝ :=
  Fin.addCases (fun i => (u i).re) (fun i => (u i).im)

theorem realify_square (u : C24) :
    square u = ∑ i : Fin (24 + 24), (realify u i)^2 :=
  CPhysRealification140.square_realification u

theorem modeM_realify (u : C24) :
    CPhysUnitLambda145.ModeM.mulVec (realify u) =
      Fin.addCases (fun i => (Complex.I * u i + mv G u i).im)
        (fun i => -(Complex.I * u i + mv G u i).re) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro r
    simp only [Fin.addCases_left]
    change (CPhysUnitLambda145.ModeM.mulVec (realify u)) (Fin.castAdd 24 r) =
      (Complex.I * u r + mv G u r).im
    unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_add (a := 24) (b := 24)]
    simp only [CPhysUnitLambda145.ModeM, realify, Fin.addCases_left,
      Fin.addCases_right]
    simp [mv, Complex.mul_im, ite_mul]
  · intro r
    simp only [Fin.addCases_right]
    change (CPhysUnitLambda145.ModeM.mulVec (realify u)) (Fin.natAdd 24 r) =
      -(Complex.I * u r + mv G u r).re
    unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_add (a := 24) (b := 24)]
    simp only [CPhysUnitLambda145.ModeM, realify, Fin.addCases_left,
      Fin.addCases_right]
    simp [mv, Complex.mul_re, ite_mul, Finset.sum_neg_distrib]

theorem lambda_kernel (v : Fin (24 + 24) → ℝ)
    (hv : CPhysUnitLambda145.ModeM.mulVec v = 0) :
    (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM).mulVec v = 0 := by
  simp [CPhysUnitLambda145.Lambda, CPhysUnitLambda145.Pi,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_add, Matrix.mulVec_neg, hv]

theorem reconstruction_zero (n : ℤ) (g : P) (h : Height) :
    reconstruction n g h 0 = g h := by
  funext i
  simp [reconstruction, CPhysReconstructionAzimuthDerivative098.U_zero,
    CPhysReconstructionAzimuthDerivative098.phase_zero, mv, Matrix.one_apply,
    apply_ite, ite_mul]

theorem extend_tendsto_pole (g : P) (hg : Dn 1 g) :
    Tendsto (extend g) (𝓝[<] (1 : ℝ)) (𝓝 (extend g 1)) := by
  obtain ⟨F, hF, hFg⟩ := hg.1
  let γ := CPhysDomainAngularPoleBound123.meridian
  have hmem : γ 1 ∈ positiveHeight := by
    change 0 < (1 : ℝ)
    norm_num
  have hcont : ContinuousAt F (γ 1) :=
    hF.continuousOn.continuousAt
      (CPhysDomainAngularCartesian123.positiveHeight_isOpen.mem_nhds hmem)
  have heq (h : ℝ) (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
      F (γ h) = extend g h := by
    rw [show γ h = spherePoint ⟨h, hh⟩ 0 from
      (CPhysDomainAngularPoleBound123.spherePoint_zero_eq ⟨h, hh⟩).symm]
    rw [hFg, reconstruction_zero]
    simp [extend, hh]
  have hev : ∀ᶠ h in 𝓝[<] (1 : ℝ), h ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
        nhdsWithin_le_nhds] with h hh hpos
    exact ⟨hpos, le_of_lt hh⟩
  have ht : Tendsto (fun h => F (γ h)) (𝓝[<] (1 : ℝ)) (𝓝 (F (γ 1))) :=
    (hcont.tendsto.comp
      (CPhysDomainAngularPoleBound123.meridian_continuous.tendsto 1)).mono_left
        nhdsWithin_le_nhds
  rw [heq 1 endpoint_in_height] at ht
  exact ht.congr' (hev.mono fun h hh => heq h hh)

theorem realify_tendsto_pole (g : P) (hg : Dn 1 g) :
    Tendsto (fun h => realify (extend g h)) (𝓝[<] (1 : ℝ))
      (𝓝 (realify (extend g 1))) := by
  have hc : Continuous realify := by
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro r
      simp only [realify, Fin.addCases_left]
      change Continuous (fun u : C24 => (u r).re)
      exact Complex.continuous_re.comp (continuous_apply r)
    · intro r
      simp only [realify, Fin.addCases_right]
      change Continuous (fun u : C24 => (u r).im)
      exact Complex.continuous_im.comp (continuous_apply r)
  exact hc.continuousAt.tendsto.comp (extend_tendsto_pole g hg)

theorem pole_lambda_zero (g : P) (hg : Dn 1 g) :
    (CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM).mulVec
      (realify (extend g 1)) = 0 := by
  apply lambda_kernel
  rw [modeM_realify]
  have ha := CPhysDomainAngularPoleBound123Application.pole_angular_zero_of_bound 1 g hg
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro r
    simp only [Fin.addCases_left, Pi.zero_apply]
    change (Complex.I * extend g 1 r + mv G (extend g 1) r).im = 0
    have hr := congrFun ha r
    simpa [angular] using congrArg Complex.im hr
  · intro r
    simp only [Fin.addCases_right, Pi.zero_apply]
    change -(Complex.I * extend g 1 r + mv G (extend g 1) r).re = 0
    have hr := congrFun ha r
    simpa [angular] using congrArg (fun z : ℂ => -z.re) hr

theorem lambda_mode_square (v : Fin (24 + 24) → ℝ) :
    ∑ i : Fin (24 + 24), ((CPhysUnitLambda145.Lambda
      CPhysUnitLambda145.ModeM).mulVec v i)^2 =
    ∑ i : Fin (24 + 24), (CPhysUnitLambda145.ModeM.mulVec v i)^2 := by
  have gram (A : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
      (hA : A.transpose = A) :
      dotProduct (A.mulVec v) (A.mulVec v) = dotProduct v ((A * A).mulVec v) := by
    calc
      dotProduct (A.mulVec v) (A.mulVec v) =
          dotProduct (Matrix.vecMul v A.transpose) (A.mulVec v) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct v (A.transpose.mulVec (A.mulVec v)) :=
        (Matrix.dotProduct_mulVec v A.transpose (A.mulVec v)).symm
      _ = dotProduct v ((A * A).mulVec v) := by rw [hA, Matrix.mulVec_mulVec]
  simp only [pow_two]
  change dotProduct ((CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM).mulVec v)
      ((CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM).mulVec v) =
    dotProduct (CPhysUnitLambda145.ModeM.mulVec v) (CPhysUnitLambda145.ModeM.mulVec v)
  rw [gram _ CPhysUnitLambda145.Lambda_symmetric,
    gram _ CPhysUnitLambda145.ModeM_symmetric, CPhysUnitLambda145.Lambda_square]

theorem modeM_realify_square (u : C24) :
    (∑ i : Fin (24 + 24), (CPhysUnitLambda145.ModeM.mulVec (realify u) i)^2) =
    square (fun i => Complex.I * u i + mv G u i) := by
  rw [modeM_realify, Fin.sum_univ_add (a := 24) (b := 24)]
  simp only [Fin.addCases_left, Fin.addCases_right, neg_sq]
  rw [realify_square, Fin.sum_univ_add (a := 24) (b := 24)]
  simp only [realify, Fin.addCases_left, Fin.addCases_right]
  exact add_comm _ _

theorem mode_one_polynomial_correction_current_pole_limit
    (g : P) (hg : Dn 1 g)
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) :
    let α : ℝ := 556 / 557
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      fun h => ∑ j : Fin 8, ((2 * h - 1) ^ j.val) • Cj j
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      fun h => α • ((h • Λ) - (p h / (2 * h)) • 1) + (h * p h) • Corr h
    let x : ℝ → Fin (24 + 24) → ℝ := fun h =>
      Fin.addCases (fun i => (extend g h i).re) (fun i => (extend g h i).im)
    let JS : ℝ → ℝ := fun h =>
      ∑ i : Fin (24 + 24), x h i * ((S h).mulVec (x h)) i
    Filter.Tendsto JS (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds (0 : ℝ)) := by
  let α : ℝ := 556 / 557
  let Λ := CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
  let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    fun h => ∑ j : Fin 8, ((2 * h - 1) ^ j.val) • Cj j
  let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    fun h => α • ((h • Λ) - (p h / (2 * h)) • 1) + (h * p h) • Corr h
  let x : ℝ → Fin (24 + 24) → ℝ := fun h => realify (extend g h)
  let JS : ℝ → ℝ := fun h => ∑ i : Fin (24 + 24), x h i * ((S h).mulVec (x h)) i
  change Tendsto JS (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ))
  have hx (i : Fin (24 + 24)) : Tendsto (fun h => x h i)
      (𝓝[<] (1 : ℝ)) (𝓝 (x 1 i)) :=
    (tendsto_pi_nhds.1 (realify_tendsto_pole g hg)) i
  have hc (i j : Fin (24 + 24)) : Continuous (fun h => Corr h i j) := by
    dsimp only [Corr]
    fun_prop
  have hs (i j : Fin (24 + 24)) : ContinuousAt (fun h => S h i j) 1 := by
    dsimp only [S]
    have hp : Continuous (p : ℝ → ℝ) := by unfold p; fun_prop
    exact continuousAt_const.mul
      ((continuousAt_id.mul continuousAt_const).sub
        ((hp.continuousAt.div (continuousAt_const.mul continuousAt_id) (by norm_num)).mul
          continuousAt_const)) |>.add
      ((continuousAt_id.mul hp.continuousAt).mul (hc i j).continuousAt)
  have ht : Tendsto JS (𝓝[<] (1 : ℝ)) (𝓝 (JS 1)) := by
    apply tendsto_finset_sum
    intro i hi
    apply (hx i).mul
    change Tendsto (fun h => ∑ j : Fin (24 + 24), S h i j * x h j)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ j : Fin (24 + 24), S 1 i j * x 1 j))
    apply tendsto_finset_sum
    intro j hj
    exact ((hs i j).tendsto.mono_left nhdsWithin_le_nhds).mul (hx j)
  have hS : S 1 = α • Λ := by simp [S, p]
  have hz : JS 1 = 0 := by
    dsimp only [JS]
    rw [hS, Matrix.smul_mulVec_assoc]
    have hl : Λ.mulVec (x 1) = 0 := pole_lambda_zero g hg
    rw [hl]
    simp
  rwa [hz] at ht

end CPhysUnitCorrectionPoleLimit159

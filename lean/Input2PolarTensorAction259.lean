import Input2PolarTensorConsumer946
import Input2PolarTensorDerivative957
import ActionDecomposition336
import PrincipalIBP345
import LeibSmul359
set_option autoImplicit false
open Set KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open scoped ContDiff BigOperators InnerProductSpace
namespace Input2PolarTensorAction259

theorem pack_add (u v : Cflat) : pack (u + v) = pack u + pack v := by
  ext rk
  rfl

theorem pack_smul (α : ℂ) (w : Cflat) : pack (α • w) = α • pack w := by
  ext rk
  rfl

theorem potential_smul (d : KWTargetApproximation.Data) (x : X3) (α : ℂ) (z : CValue) :
    KWPairConsumer330.potential d x (α • z) = α • KWPairConsumer330.potential d x z := by
  apply ext_inner_right ℂ
  intro w
  rw [KWPairConsumer330.potential_clause, inner_smul_left,
    ← KWPairConsumer330.potential_clause, ← inner_smul_left]

theorem polarMap_radius_direction {c : ℝ} {x : X3} (hx : x ≠ center c) :
    polarMap c (radius c x, ⟨direction c x, direction_mem_sphere hx⟩) = x := by
  funext j
  have hrad : radius c x ≠ 0 := radius_ne_zero_of_ne_center hx
  change center c j + radius c x * ((x j - center c j) / radius c x) = x j
  rw [mul_div_cancel₀ _ hrad, add_sub_cancel]

theorem fderiv_packedTensor_apply
    (c rho : ℝ)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hR : tsupport phi ⊆ Ioo 0 rho)
    (x v : X3) :
    fderiv ℝ (packedTensor c a phi) x v =
      pack (fderiv ℝ (tensor c a phi) x v) := by
  apply PiLp.ext
  intro rk
  let idx : Fin 24 := ⟨3 * rk.1.val + rk.2.val, by omega⟩
  have hp : HasFDerivAt (packedTensor c a phi) (fderiv ℝ (packedTensor c a phi) x) x :=
    ((contDiff_packedTensor c rho a ha phi hphi hR).differentiable (by simp) x).hasFDerivAt
  have ht : HasFDerivAt (tensor c a phi) (fderiv ℝ (tensor c a phi) x) x :=
    ((contDiff_tensor c rho a ha phi hphi hR).differentiable (by simp) x).hasFDerivAt
  have h1 : fderiv ℝ (fun y => packedTensor c a phi y rk) x =
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).comp
        (fderiv ℝ (packedTensor c a phi) x) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).hasFDerivAt.comp x hp).fderiv
  have h2 : fderiv ℝ (fun y => tensor c a phi y idx) x =
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 24 => ℂ) idx).comp
        (fderiv ℝ (tensor c a phi) x) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 24 => ℂ) idx).hasFDerivAt.comp x ht).fderiv
  have h12 :
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).comp
        (fderiv ℝ (packedTensor c a phi) x) =
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 24 => ℂ) idx).comp
        (fderiv ℝ (tensor c a phi) x) :=
    h1.symm.trans h2
  exact congrArg (fun L : X3 →L[ℝ] ℂ => L v) h12

theorem tensor_coordinate_derivative_of_ne_center
    (c : ℝ) (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    {x : X3} (hx : x ≠ center c) (j : Fin 3) :
    let R : ℝ := radius c x
    let n : Euc3 := direction c x
    fderiv ℝ (tensor c a phi) x (Pi.single j 1) =
      (((deriv phi R / (R : ℂ) - phi R / (R : ℂ)^2) *
          (n j : ℂ)) • a n) +
      (phi R / (R : ℂ)^2) •
        (fderiv ℝ a n
          (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
            (n j) • n)) := by
  dsimp only
  let omega : Sphere3 := ⟨direction c x, direction_mem_sphere hx⟩
  have hR_pos : 0 < radius c x := radius_pos_of_ne_center hx
  have hpol : polarMap c (radius c x, omega) = x := polarMap_radius_direction hx
  have hderiv :=
    Input2PolarTensorDerivative957.tensor_coordinate_derivative c a ha phi hphi
      (radius c x) hR_pos omega j
  rw [hpol] at hderiv
  exact hderiv

theorem delta_packedTensor_of_ne_center
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hA : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    {x : X3} (hx : x ≠ center c) (j : Fin 3) :
    let R : ℝ := radius c x
    let n : Euc3 := direction c x
    let h : CValue := pack (a n)
    KWPair336.delta j (packedTensor c a phi) x =
      (((deriv phi R / (R : ℂ) - phi R / (R : ℂ)^2) * (n j : ℂ)) • h) +
      (phi R / (R : ℂ)^2) •
        pack (fderiv ℝ a n
          (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
            (n j) • n)) := by
  dsimp only
  let u : KWHx612.testSpace := polarTensorTestSpace c rho hrho a ha phi hphi hc hR hA
  have hdelta : KWPair336.delta j (packedTensor c a phi) x =
      KWPrincipalIBP345.delta j u.val x := rfl
  rw [hdelta, KWPrincipalIBP345.delta_eq_fderiv j u x]
  change fderiv ℝ (packedTensor c a phi) x (Pi.single j 1) = _
  rw [fderiv_packedTensor_apply c rho a ha phi hphi hR x (Pi.single j 1),
    tensor_coordinate_derivative_of_ne_center c a ha phi hphi hx j,
    pack_add, pack_smul, pack_smul]

theorem principal_delta_packedTensor_of_ne_center
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hA : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    {x : X3} (hx : x ≠ center c) (j : Fin 3) :
    let R : ℝ := radius c x
    let n : Euc3 := direction c x
    let h : CValue := pack (a n)
    KWPairPrincipal314.principal j (KWPair336.delta j (packedTensor c a phi) x) =
      (deriv phi R / (R : ℂ) - phi R / (R : ℂ)^2) •
        ((n j : ℂ) • KWPairPrincipal314.principal j h) +
      (phi R / (R : ℂ)^2) •
        KWPairPrincipal314.principal j
          (pack (fderiv ℝ a n
            (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
              (n j) • n))) := by
  dsimp only
  rw [delta_packedTensor_of_ne_center c rho hrho a ha phi hphi hc hR hA hx j,
    KWLeibSmul359.principal_add, KWLeibSmul359.principal_smul,
    KWLeibSmul359.principal_smul, mul_smul]

theorem sum_principal_delta_packedTensor_of_ne_center
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hA : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    {x : X3} (hx : x ≠ center c) :
    let R : ℝ := radius c x
    let n : Euc3 := direction c x
    let h : CValue := pack (a n)
    let G : CValue := ∑ j : Fin 3,
      (n j : ℂ) • KWPairPrincipal314.principal j h
    let T : CValue := ∑ j : Fin 3,
      KWPairPrincipal314.principal j
        (pack (fderiv ℝ a n
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Pi.single j (1 : ℝ)) -
            (n j) • n)))
    ∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j (packedTensor c a phi) x) =
      (deriv phi R / (R : ℂ) - phi R / (R : ℂ)^2) • G +
      (phi R / (R : ℂ)^2) • T := by
  dsimp only
  simp_rw [principal_delta_packedTensor_of_ne_center c rho hrho a ha phi hphi hc hR hA hx]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

theorem packedTensor_of_ne_center (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    {x : X3} (hx : x ≠ center c) :
    packedTensor c a phi x = (phi (radius c x) / (radius c x : ℂ)) • pack (a (direction c x)) := by
  unfold packedTensor tensor
  rw [if_neg hx, pack_smul]

theorem potential_packedTensor_of_ne_center (d : KWTargetApproximation.Data)
    (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    {x : X3} (hx : x ≠ center c) :
    KWPairConsumer330.potential d x (packedTensor c a phi x) =
      (phi (radius c x) / (radius c x : ℂ)) •
        KWPairConsumer330.potential d x (pack (a (direction c x))) := by
  rw [packedTensor_of_ne_center c a phi hx, potential_smul]

theorem rescaled_action_algebra {r : ℂ} (hr : r ≠ 0) (dphi p : ℂ) (G T P : CValue) :
    r • ((p / r) • P + ((dphi / r - p / r ^ 2) • G + (p / r ^ 2) • T)) =
      dphi • G + (p / r) • (T - G) + p • P := by
  ext rk
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  field_simp [hr]
  ring

theorem polar_tensor_action
    (d : KWTargetApproximation.Data)
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hA : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    (x : X3) (hx : x ≠ center c) :
    let R : ℝ := radius c x
    let n : Euc3 := direction c x
    let h : CValue := pack (a n)
    let G : CValue := ∑ j : Fin 3,
      (n j : ℂ) • KWPairPrincipal314.principal j h
    let T : CValue := ∑ j : Fin 3,
      KWPairPrincipal314.principal j
        (pack (fderiv ℝ a n
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Pi.single j (1 : ℝ)) -
            (n j) • n)))
    (R : ℂ) • KWHx608.action603 d (packedTensor c a phi) x =
      (deriv phi R) • G +
        (phi R / (R : ℂ)) • (T - G) +
        (phi R) • KWPairConsumer330.potential d x h := by
  dsimp only
  have hRC : (radius c x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radius_ne_zero_of_ne_center hx)
  rw [KWPair336.action_decomposition d (packedTensor c a phi) x,
    potential_packedTensor_of_ne_center d c a phi hx,
    sum_principal_delta_packedTensor_of_ne_center c rho hrho a ha phi hphi hc hR hA hx]
  exact rescaled_action_algebra hRC (deriv phi (radius c x)) (phi (radius c x))
    (∑ j : Fin 3, (direction c x j : ℂ) • KWPairPrincipal314.principal j (pack (a (direction c x))))
    (∑ j : Fin 3, KWPairPrincipal314.principal j
      (pack (fderiv ℝ a (direction c x)
        ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j (1 : ℝ)) -
          (direction c x j) • (direction c x)))))
    (KWPairConsumer330.potential d x (pack (a (direction c x))))

end Input2PolarTensorAction259

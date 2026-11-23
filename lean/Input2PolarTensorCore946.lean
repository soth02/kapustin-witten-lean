import Definitions608R277
import Adapter644R277
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
set_option autoImplicit false
open Set KWSzaHtail258 KWSeamm280
open scoped ContDiff ENNReal
noncomputable section
namespace Input2PolarTensorCore946
noncomputable abbrev WithLp.toLp (p : ℝ≥0∞) {V : Type*} (v : V) : _root_.WithLp p V :=
  (_root_.WithLp.equiv p V).symm v
abbrev Euc3 := EuclideanSpace ℝ (Fin 3)
abbrev Cflat := EuclideanSpace ℂ (Fin 24)
abbrev Sphere3 := Metric.sphere (0 : Euc3) 1
noncomputable def center (c : ℝ) : X3 := fun j => if j = 0 then c else 0
noncomputable def radius (c : ℝ) (x : X3) : ℝ :=
  Real.sqrt ((x 0-c)^2 + (x 1)^2 + (x 2)^2)
noncomputable def direction (c : ℝ) (x : X3) : Euc3 :=
  WithLp.toLp 2 (fun j => (x j-center c j)/radius c x)
noncomputable def pack (w : Cflat) : CValue :=
  WithLp.toLp 2 (fun rk : Fin 8 × Fin 3 =>
    w ⟨3*rk.1.val+rk.2.val, by omega⟩)
noncomputable def tensor (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) (x : X3) : Cflat :=
  if x = center c then 0 else
    (phi (radius c x)/(radius c x : ℂ)) • a (direction c x)
noncomputable def packedTensor (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) : X3 → CValue :=
  fun x => pack (tensor c a phi x)

theorem direction_eq_equiv_symm (c : ℝ) (x : X3) :
    direction c x = (_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun j => (x j - center c j) / radius c x) := rfl

theorem pack_eq_equiv_symm (w : Cflat) :
    pack w = (_root_.WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm
      (fun rk : Fin 8 × Fin 3 => w ⟨3 * rk.1.val + rk.2.val, by omega⟩) := rfl

noncomputable def sqRadius (c : ℝ) (x : X3) : ℝ :=
  (x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

theorem sqRadius_nonneg (c : ℝ) (x : X3) : 0 ≤ sqRadius c x := by
  unfold sqRadius
  positivity

theorem radius_nonneg (c : ℝ) (x : X3) : 0 ≤ radius c x :=
  Real.sqrt_nonneg _

theorem sqRadius_eq_zero_iff (c : ℝ) (x : X3) :
    sqRadius c x = 0 ↔ x = center c := by
  constructor
  · intro h
    unfold sqRadius at h
    have h0 : x 0 - c = 0 := by nlinarith [sq_nonneg (x 0 - c), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - c), sq_nonneg (x 1), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0 - c), sq_nonneg (x 1), sq_nonneg (x 2)]
    funext j
    fin_cases j
    · simp [center]; linarith
    · simp [center, h1]
    · simp [center, h2]
  · rintro rfl
    simp [sqRadius, center]

theorem sqRadius_pos_of_ne_center {c : ℝ} {x : X3} (hx : x ≠ center c) :
    0 < sqRadius c x :=
  lt_of_le_of_ne (sqRadius_nonneg c x) (Ne.symm ((sqRadius_eq_zero_iff c x).not.mpr hx))

theorem radius_pos_of_ne_center {c : ℝ} {x : X3} (hx : x ≠ center c) :
    0 < radius c x :=
  Real.sqrt_pos.mpr (sqRadius_pos_of_ne_center hx)

theorem radius_ne_zero_of_ne_center {c : ℝ} {x : X3} (hx : x ≠ center c) :
    radius c x ≠ 0 :=
  ne_of_gt (radius_pos_of_ne_center hx)

theorem sq_radius (c : ℝ) (x : X3) : (radius c x) ^ 2 = sqRadius c x :=
  Real.sq_sqrt (sqRadius_nonneg c x)

theorem radius_center (c : ℝ) : radius c (center c) = 0 := by
  simp [radius, center]

theorem direction_mem_sphere {c : ℝ} {x : X3} (hx : x ≠ center c) :
    direction c x ∈ Sphere3 := by
  rw [Sphere3, EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  change ∑ i : Fin 3, (direction c x i) ^ 2 = 1 ^ 2
  rw [Fin.sum_univ_three]
  have hrad : radius c x ≠ 0 := radius_ne_zero_of_ne_center hx
  have hsq : (radius c x) ^ 2 = (x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := sq_radius c x
  have hd0 : direction c x 0 = (x 0 - c) / radius c x := by
    change (x 0 - center c 0) / radius c x = (x 0 - c) / radius c x
    simp [center]
  have hd1 : direction c x 1 = x 1 / radius c x := by
    change (x 1 - center c 1) / radius c x = x 1 / radius c x
    simp [center]
  have hd2 : direction c x 2 = x 2 / radius c x := by
    change (x 2 - center c 2) / radius c x = x 2 / radius c x
    simp [center]
  rw [hd0, hd1, hd2, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hsq,
    div_self (pow_ne_zero 2 hrad)]
  ring

theorem pack_zero : pack 0 = 0 := by
  ext rk
  rfl

theorem pack_eq_zero_iff (w : Cflat) : pack w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    let r : Fin 8 := ⟨i.val / 3, by omega⟩
    let k : Fin 3 := ⟨i.val % 3, by omega⟩
    have hrk : pack w (r, k) = (0 : CValue) (r, k) := congrArg (fun z : CValue => z (r, k)) h
    have hrk' : w ⟨3 * r.val + k.val, by omega⟩ = 0 := hrk
    have hi : (⟨3 * r.val + k.val, by omega⟩ : Fin 24) = i := by
      ext
      dsimp [r, k]
      omega
    rwa [hi] at hrk'
  · rintro rfl
    exact pack_zero

theorem support_packedTensor (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) :
    Function.support (packedTensor c a phi) = Function.support (tensor c a phi) := by
  ext x
  simp only [Function.mem_support, packedTensor, ne_eq, pack_eq_zero_iff]

theorem tsupport_packedTensor (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) :
    tsupport (packedTensor c a phi) = tsupport (tensor c a phi) := by
  simp only [tsupport, support_packedTensor]

theorem packedTensor_eq_zero_of_tsupport_phi_empty (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    (h : tsupport phi = ∅) : packedTensor c a phi = 0 := by
  funext x
  rw [Pi.zero_apply, packedTensor, pack_eq_zero_iff, tensor]
  split_ifs with hx
  · rfl
  · have hphi0 : phi (radius c x) = 0 := by
      by_contra hne
      have hmem : radius c x ∈ tsupport phi := subset_tsupport phi hne
      rw [h] at hmem
      exact hmem
    rw [hphi0, zero_div, zero_smul]

theorem packedTensor_eq_zero_of_tsupport_sphere_empty (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    (h : tsupport (fun omega : Sphere3 => a (omega : Euc3)) = ∅) : packedTensor c a phi = 0 := by
  funext x
  rw [Pi.zero_apply, packedTensor, pack_eq_zero_iff, tensor]
  split_ifs with hx
  · rfl
  · have ha0 : a (direction c x) = 0 := by
      by_contra hne
      let omega : Sphere3 := ⟨direction c x, direction_mem_sphere hx⟩
      have hmem : omega ∈ tsupport (fun w : Sphere3 => a (w : Euc3)) :=
        subset_tsupport (fun w : Sphere3 => a (w : Euc3)) hne
      rw [h] at hmem
      exact hmem
    rw [ha0, smul_zero]

noncomputable def polarMap (c : ℝ) (p : ℝ × Sphere3) : X3 :=
  fun j => center c j + p.1 * (p.2 : Euc3) j

theorem continuous_polarMap (c : ℝ) : Continuous (polarMap c) := by
  apply continuous_pi
  intro j
  refine continuous_const.add (continuous_fst.mul ?_)
  exact (EuclideanSpace.proj j).continuous.comp
    (continuous_subtype_val.comp continuous_snd)

theorem support_tensor_subset_polarMap_image (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) :
    Function.support (tensor c a phi) ⊆
      polarMap c '' (tsupport phi ×ˢ tsupport (fun omega : Sphere3 => a (omega : Euc3))) := by
  intro x hx
  rw [Function.mem_support] at hx
  have hx_ne : x ≠ center c := by
    rintro rfl
    exact hx (by simp [tensor])
  rw [tensor, if_neg hx_ne] at hx
  have hphi_ne : phi (radius c x) ≠ 0 := by
    intro h0
    apply hx
    rw [h0, zero_div, zero_smul]
  have ha_ne : a (direction c x) ≠ 0 := by
    intro h0
    apply hx
    rw [h0, smul_zero]
  let omega : Sphere3 := ⟨direction c x, direction_mem_sphere hx_ne⟩
  refine ⟨(radius c x, omega), ⟨subset_tsupport phi hphi_ne,
    subset_tsupport (fun w : Sphere3 => a (w : Euc3)) ha_ne⟩, ?_⟩
  funext j
  have hrad : radius c x ≠ 0 := radius_ne_zero_of_ne_center hx_ne
  change center c j + radius c x * ((x j - center c j) / radius c x) = x j
  rw [mul_div_cancel₀ _ hrad, add_sub_cancel]

theorem tsupport_packedTensor_subset_polarMap_image (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    (hc : HasCompactSupport phi) :
    IsCompact (polarMap c '' (tsupport phi ×ˢ tsupport (fun omega : Sphere3 => a (omega : Euc3)))) ∧
    tsupport (packedTensor c a phi) ⊆
      polarMap c '' (tsupport phi ×ˢ tsupport (fun omega : Sphere3 => a (omega : Euc3))) := by
  haveI : CompactSpace Sphere3 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have hK_sphere : IsCompact (tsupport (fun omega : Sphere3 => a (omega : Euc3))) :=
    (isClosed_tsupport _).isCompact
  have hK_prod : IsCompact (tsupport phi ×ˢ tsupport (fun omega : Sphere3 => a (omega : Euc3))) :=
    (hasCompactSupport_def.mp hc).prod hK_sphere
  have hK : IsCompact
      (polarMap c '' (tsupport phi ×ˢ tsupport (fun omega : Sphere3 => a (omega : Euc3)))) :=
    hK_prod.image (continuous_polarMap c)
  refine ⟨hK, ?_⟩
  rw [tsupport_packedTensor]
  exact closure_minimal (support_tensor_subset_polarMap_image c a phi) hK.isClosed

theorem hasCompactSupport_packedTensor (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    (hc : HasCompactSupport phi) :
    HasCompactSupport (packedTensor c a phi) := by
  rw [hasCompactSupport_def]
  obtain ⟨hK, hsub⟩ := tsupport_packedTensor_subset_polarMap_image c a phi hc
  exact hK.of_isClosed_subset (isClosed_tsupport _) hsub

theorem tsupport_packedTensor_subset_pos_height (c rho : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hA : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    tsupport (packedTensor c a phi) ⊆ {x : X3 | 0 < x 2} := by
  obtain ⟨_, hsub⟩ := tsupport_packedTensor_subset_polarMap_image c a phi hc
  intro x hx
  rcases hsub hx with ⟨⟨R, omega⟩, ⟨hR_mem, hA_mem⟩, rfl⟩
  have hR_pos : 0 < R := (hR hR_mem).1
  have hA_pos : 0 < (omega : Euc3) (2 : Fin 3) := hA hA_mem
  change 0 < center c 2 + R * (omega : Euc3) 2
  have hc2 : center c 2 = 0 := by simp [center]
  rw [hc2, zero_add]
  exact mul_pos hR_pos hA_pos

theorem contDiff_sqRadius (c : ℝ) : ContDiff ℝ ∞ (sqRadius c) := by
  unfold sqRadius
  exact ((((contDiff_apply ℝ ℝ (0 : Fin 3)).sub contDiff_const).pow 2).add
    ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add
    ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)

theorem continuous_radius (c : ℝ) : Continuous (radius c) :=
  Real.continuous_sqrt.comp (contDiff_sqRadius c).continuous

theorem contDiffAt_radius_of_ne_center {c : ℝ} {x₀ : X3} (hx₀ : x₀ ≠ center c) :
    ContDiffAt ℝ ∞ (radius c) x₀ :=
  (contDiff_sqRadius c).contDiffAt.sqrt (ne_of_gt (sqRadius_pos_of_ne_center hx₀))

theorem contDiffAt_direction_of_ne_center {c : ℝ} {x₀ : X3} (hx₀ : x₀ ≠ center c) :
    ContDiffAt ℝ ∞ (direction c) x₀ := by
  rw [contDiffAt_piLp 2]
  intro j
  change ContDiffAt ℝ ∞ (fun x : X3 => (x j - center c j) / radius c x) x₀
  exact (((contDiff_apply ℝ ℝ j).sub contDiff_const).contDiffAt).div
    (contDiffAt_radius_of_ne_center hx₀) (radius_ne_zero_of_ne_center hx₀)

noncomputable def rawTensor (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) (x : X3) : Cflat :=
  (phi (radius c x) / (radius c x : ℂ)) • a (direction c x)

theorem contDiffAt_rawTensor_of_ne_center (c : ℝ)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    {x₀ : X3} (hx₀ : x₀ ≠ center c) :
    ContDiffAt ℝ ∞ (rawTensor c a phi) x₀ := by
  have hrad : ContDiffAt ℝ ∞ (radius c) x₀ := contDiffAt_radius_of_ne_center hx₀
  have hdir : ContDiffAt ℝ ∞ (direction c) x₀ := contDiffAt_direction_of_ne_center hx₀
  have had : ContDiffAt ℝ ∞ (fun x => a (direction c x)) x₀ := ha.contDiffAt.comp x₀ hdir
  have hphir : ContDiffAt ℝ ∞ (fun x => phi (radius c x)) x₀ := hphi.contDiffAt.comp x₀ hrad
  have hradC : ContDiffAt ℝ ∞ (fun x => (radius c x : ℂ)) x₀ :=
    (Complex.ofRealCLM.contDiff.contDiffAt).comp x₀ hrad
  have hradC_ne : (radius c x₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radius_ne_zero_of_ne_center hx₀)
  have hscalar : ContDiffAt ℝ ∞ (fun x => phi (radius c x) / (radius c x : ℂ)) x₀ := by
    simpa only [div_eq_mul_inv] using hphir.mul (hradC.inv hradC_ne)
  rw [contDiffAt_piLp 2]
  intro i
  change ContDiffAt ℝ ∞ (fun x => (phi (radius c x) / (radius c x : ℂ)) * a (direction c x) i) x₀
  exact hscalar.mul (((contDiffAt_piLp 2).mp had) i)

theorem tensor_eventuallyEq_zero_at_center (c rho : ℝ)
    (a : Euc3 → Cflat) (phi : ℝ → ℂ) (hR : tsupport phi ⊆ Ioo 0 rho) :
    tensor c a phi =ᶠ[nhds (center c)] (fun _ => (0 : Cflat)) := by
  have h0_not_mem : (0 : ℝ) ∉ tsupport phi := by
    intro h0
    exact lt_irrefl (0 : ℝ) (hR h0).1
  have hphi_zero : phi =ᶠ[nhds (0 : ℝ)] 0 := not_mem_tsupport_iff_eventuallyEq.mp h0_not_mem
  have htend : Filter.Tendsto (radius c) (nhds (center c)) (nhds (0 : ℝ)) := by
    simpa only [radius_center c] using (continuous_radius c).tendsto (center c)
  have hphi_rad : (fun x => phi (radius c x)) =ᶠ[nhds (center c)] (fun _ => (0 : ℂ)) :=
    htend.eventually hphi_zero
  filter_upwards [hphi_rad] with x hx
  change phi (radius c x) = 0 at hx
  unfold tensor
  split_ifs with h
  · rfl
  · rw [hx, zero_div, zero_smul]

theorem contDiff_tensor (c rho : ℝ)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hR : tsupport phi ⊆ Ioo 0 rho) :
    ContDiff ℝ ∞ (tensor c a phi) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : x₀ = center c
  · subst hx₀
    exact contDiffAt_const.congr_of_eventuallyEq (tensor_eventuallyEq_zero_at_center c rho a phi hR)
  · have hev : tensor c a phi =ᶠ[nhds x₀] rawTensor c a phi := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx₀] with x hx
      exact if_neg hx
    exact (contDiffAt_rawTensor_of_ne_center c a ha phi hphi hx₀).congr_of_eventuallyEq hev

theorem contDiff_packedTensor (c rho : ℝ)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hR : tsupport phi ⊆ Ioo 0 rho) :
    ContDiff ℝ ∞ (packedTensor c a phi) := by
  have ht := (contDiff_piLp 2).mp (contDiff_tensor c rho a ha phi hphi hR)
  rw [contDiff_piLp 2]
  intro rk
  exact ht ⟨3 * rk.1.val + rk.2.val, by omega⟩

theorem polar_tensor_test603
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hA : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    KWHx608.Test603 (packedTensor c a phi) := by
  let _ := hrho
  exact ⟨contDiff_packedTensor c rho a ha phi hphi hR,
   hasCompactSupport_packedTensor c a phi hc,
   tsupport_packedTensor_subset_pos_height c rho a phi hc hR hA⟩

end Input2PolarTensorCore946

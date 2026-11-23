import KerRealLocalKernelSampling1088

set_option autoImplicit false

noncomputable section

open KWA3StaticSlices MeasureTheory Set
open KerRealDerivativeSourceValues1080
open KerRealLocalKernelSampling1088
open scoped ContDiff

namespace KerRealLocalKernelSampling1088Consumer

/-- Full-telescope arbitrary-argument consumer of
`KerRealLocalKernelSampling1088.interior_kernel_word_sampling`. -/
theorem interior_kernel_word_sampling_consumer
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (x0 : SpatialPoint) (hx0 : x0 ∈ Omega) (r : SpatialPoint → ℝ)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega) :
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall x0 (4 * a0) ⊆ Omega ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall x0 (4 * a0) ∧
      IsOpen N ∧ Metric.closedBall x0 (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F := Omega.indicator (fun z => chi z * r z)
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
       ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ a0 →
       ∀ (K : SpatialPoint → ℝ), Integrable K volume →
         (∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K z = 0) →
       ∀ (w : List (Fin 3)) (x : SpatialPoint), x ∈ Metric.ball x0 a0 →
         (∀ z, K z * wordSource w F (x-z) = K z * wordSource w r (x-z)) ∧
         Integrable (fun z => K z * wordSource w r (x-z)) volume ∧
         (∫ z, K z * wordSource w r (x-z)) = ∫ z, K z * wordSource w F (x-z)) :=
  interior_kernel_word_sampling Omega hOmega x0 hx0 r hr

/-! ### Discharging actual finite and limiting kernel support and integrability from 1073/1075 -/

/-- Exterior support discharge for the actual finite difference potential kernel `K_delta`
from `KerRealScalarPotentialEnvelope1073.radialP_diff_eq_zero_of_sq_le` at `s = radialQ z`,
including the outer boundary sphere `radialQ z = epsilon ^ 2`. -/
theorem actual_finite_kernel_support
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let K_delta : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    ∀ z : SpatialPoint,
      epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K_delta z = 0 := by
  dsimp only
  intro z hQ
  exact KerRealScalarPotentialEnvelope1073.radialP_diff_eq_zero_of_sq_le
    b hb hn hb0 hsupp c epsilon delta (KerRealRadialLaplacian1025.radialQ z)
    hc he hd hde hQ

/-- Exterior support discharge for the actual limiting kernel `K_0 = G` from its literal `if`
branch whenever `epsilon ^ 2 ≤ radialQ z`. -/
theorem actual_limiting_kernel_support
    (b : ℝ → ℝ) (c epsilon : ℝ) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    ∀ z : SpatialPoint,
      epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → G z = 0 := by
  dsimp only
  intro z hQ
  have hnot : ¬ (0 < KerRealRadialLaplacian1025.radialQ z ∧
      KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2) :=
    fun h => not_lt_of_ge hQ h.2
  exact if_neg hnot

/-- Combined `Integrable` and `radialQ` support package for both actual kernels `K_delta` and
`K_0 = G`, proved from `KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage`
and `KerRealScalarPotentialEnvelope1073.radialP_diff_eq_zero_of_sq_le`. -/
theorem actual_kernels_integrable_and_support
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let K_delta : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    Integrable K_delta volume ∧
    (∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K_delta z = 0) ∧
    Integrable G volume ∧
    (∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → G z = 0) := by
  dsimp only
  have h1075 :=
    KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage
      b hb hn hb0 hsupp c epsilon delta hc he hd hde
  dsimp only at h1075
  exact ⟨h1075.2.2.2.2.1,
    actual_finite_kernel_support b hb hn hb0 hsupp c epsilon delta hc he hd hde,
    h1075.2.2.2.2.2.1,
    actual_limiting_kernel_support b c epsilon⟩

/-- Quadratic radius at `0 : SpatialPoint` is `0`. -/
theorem radialQ_zero :
    KerRealRadialLaplacian1025.radialQ (0 : SpatialPoint) = 0 :=
  (KerRealEuclideanInverseRadius1056.radialQ_eq_zero_iff 0).mpr rfl

/-- Assigned origin value of the limiting kernel `K_0 = G` at `0 : SpatialPoint`: `G 0 = 0`. -/
theorem actual_limiting_kernel_at_origin
    (b : ℝ → ℝ) (c epsilon : ℝ) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    (if 0 < KerRealRadialLaplacian1025.radialQ (0 : SpatialPoint) ∧
        KerRealRadialLaplacian1025.radialQ (0 : SpatialPoint) < epsilon ^ 2 then
      ∫ t in (KerRealRadialLaplacian1025.radialQ (0 : SpatialPoint))..(epsilon ^ 2),
        J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
    else 0) = 0 := by
  dsimp only
  rw [radialQ_zero]
  have hnot : ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < epsilon ^ 2) := fun h => lt_irrefl 0 h.1
  exact if_neg hnot

/-- Assigned origin value of the finite kernel `K_delta` at `0 : SpatialPoint`:
`K_delta 0 = radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) 0`. -/
theorem actual_finite_kernel_at_origin
    (b : ℝ → ℝ) (c epsilon delta : ℝ) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
      (KerRealRadialLaplacian1025.radialQ (0 : SpatialPoint)) =
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) 0 := by
  dsimp only
  rw [radialQ_zero]

/-- Arbitrary-profile actual finite and limiting kernel consumer (`STATEMENT.md` line 7):
chooses the ONE cutoff `(a0, chi, N)` before the profile/scale binders, defines `h, J, K_delta, G`
exactly as in `1075:302` onward, discharges their support and integrability from 1073/1075, and
exports both weighted equality/integrability/integral packages together for every `w` and
every `x ∈ Metric.ball x0 a0`. -/
theorem interior_actual_kernels_word_sampling
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (x0 : SpatialPoint) (hx0 : x0 ∈ Omega) (r : SpatialPoint → ℝ)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega) :
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall x0 (4 * a0) ⊆ Omega ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall x0 (4 * a0) ∧
      IsOpen N ∧ Metric.closedBall x0 (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F := Omega.indicator (fun z => chi z * r z)
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
       ∀ (b : ℝ → ℝ), ContDiff ℝ (∞ : WithTop ℕ∞) b →
         (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) → 0 < b 0 → (∀ t : ℝ, 1 ≤ t → b t = 0) →
       ∀ (c epsilon delta : ℝ), 0 < c → 0 < epsilon → epsilon ≤ a0 →
         0 < delta → delta ≤ epsilon →
       let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
       let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
       let K_delta : SpatialPoint → ℝ := fun z =>
         KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
           (KerRealRadialLaplacian1025.radialQ z)
       let G : SpatialPoint → ℝ := fun z =>
         if 0 < KerRealRadialLaplacian1025.radialQ z ∧
             KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
           ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
             J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
         else 0
       ∀ (w : List (Fin 3)) (x : SpatialPoint), x ∈ Metric.ball x0 a0 →
         ((∀ z, K_delta z * wordSource w F (x - z) = K_delta z * wordSource w r (x - z)) ∧
          Integrable (fun z => K_delta z * wordSource w r (x - z)) volume ∧
          (∫ z, K_delta z * wordSource w r (x - z)) =
            ∫ z, K_delta z * wordSource w F (x - z)) ∧
         ((∀ z, G z * wordSource w F (x - z) = G z * wordSource w r (x - z)) ∧
          Integrable (fun z => G z * wordSource w r (x - z)) volume ∧
          (∫ z, G z * wordSource w r (x - z)) =
            ∫ z, G z * wordSource w F (x - z))) := by
  obtain ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_pack⟩ :=
    interior_kernel_word_sampling Omega hOmega x0 hx0 r hr
  dsimp only at hF_pack ⊢
  rcases hF_pack with ⟨hF_smooth, hF_comp, hF_supp, hsample⟩
  refine ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_smooth, hF_comp, hF_supp, ?_⟩
  intro b hb hn hb0 hsupp c epsilon delta hc he hea hd hde
  obtain ⟨hK_int, hK_supp, hG_int, hG_supp⟩ :=
    actual_kernels_integrable_and_support b hb hn hb0 hsupp c epsilon delta hc he hd hde
  intro w x hx
  exact ⟨hsample epsilon he hea _ hK_int hK_supp w x hx,
    hsample epsilon he hea _ hG_int hG_supp w x hx⟩

/-- Concrete boundary-scale and word specializations on the SAME cutoff `(a0, chi, N)`:
includes `epsilon = a0`, `delta = epsilon` (equal scales `delta = a0`), empty word `w = []`,
repeated word `w = [0, 0]`, mixed word `w = [0, 1]`, and both assigned origin values (`z = 0`). -/
theorem interior_actual_kernels_specializations
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (x0 : SpatialPoint) (hx0 : x0 ∈ Omega) (r : SpatialPoint → ℝ)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega) :
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall x0 (4 * a0) ⊆ Omega ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall x0 (4 * a0) ∧
      IsOpen N ∧ Metric.closedBall x0 (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F := Omega.indicator (fun z => chi z * r z)
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
       ∀ (b : ℝ → ℝ), ContDiff ℝ (∞ : WithTop ℕ∞) b →
         (∀ t : ℝ, 0 ≤ t → 0 ≤ b t) → 0 < b 0 → (∀ t : ℝ, 1 ≤ t → b t = 0) →
       ∀ (c : ℝ), 0 < c →
       let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
       let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
       let K_same : SpatialPoint → ℝ := fun z =>
         KerRealRadialSolve1027.radialP (fun t => h a0 t - h a0 t) (a0 ^ 2)
           (KerRealRadialLaplacian1025.radialQ z)
       let G_a0 : SpatialPoint → ℝ := fun z =>
         if 0 < KerRealRadialLaplacian1025.radialQ z ∧
             KerRealRadialLaplacian1025.radialQ z < a0 ^ 2 then
           ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(a0 ^ 2),
             J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h a0) t
         else 0
       K_same (0 : SpatialPoint) =
         KerRealRadialSolve1027.radialP (fun t => h a0 t - h a0 t) (a0 ^ 2) 0 ∧
       G_a0 (0 : SpatialPoint) = 0 ∧
       ∀ (x : SpatialPoint), x ∈ Metric.ball x0 a0 →
         ((∀ z, K_same z * wordSource [] F (x - z) = K_same z * wordSource [] r (x - z)) ∧
          (∫ z, K_same z * wordSource [] r (x - z)) =
            ∫ z, K_same z * wordSource [] F (x - z)) ∧
         ((∀ z, G_a0 z * wordSource [] F (x - z) = G_a0 z * wordSource [] r (x - z)) ∧
          (∫ z, G_a0 z * wordSource [] r (x - z)) =
            ∫ z, G_a0 z * wordSource [] F (x - z)) ∧
         ((∀ z, G_a0 z * wordSource [(0 : Fin 3), (0 : Fin 3)] F (x - z) =
             G_a0 z * wordSource [(0 : Fin 3), (0 : Fin 3)] r (x - z)) ∧
          (∫ z, G_a0 z * wordSource [(0 : Fin 3), (0 : Fin 3)] r (x - z)) =
            ∫ z, G_a0 z * wordSource [(0 : Fin 3), (0 : Fin 3)] F (x - z)) ∧
         ((∀ z, G_a0 z * wordSource [(0 : Fin 3), (1 : Fin 3)] F (x - z) =
             G_a0 z * wordSource [(0 : Fin 3), (1 : Fin 3)] r (x - z)) ∧
          (∫ z, G_a0 z * wordSource [(0 : Fin 3), (1 : Fin 3)] r (x - z)) =
            ∫ z, G_a0 z * wordSource [(0 : Fin 3), (1 : Fin 3)] F (x - z))) := by
  obtain ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_pack⟩ :=
    interior_actual_kernels_word_sampling Omega hOmega x0 hx0 r hr
  dsimp only at hF_pack ⊢
  rcases hF_pack with ⟨hF_smooth, hF_comp, hF_supp, hact⟩
  refine ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_smooth, hF_comp, hF_supp, ?_⟩
  intro b hb hn hb0 hsupp c hc
  have hspec := hact b hb hn hb0 hsupp c a0 a0 hc ha0 le_rfl ha0 le_rfl
  refine ⟨actual_finite_kernel_at_origin b c a0 a0,
    actual_limiting_kernel_at_origin b c a0, ?_⟩
  intro x hx
  have h_nil := hspec [] x hx
  have h_rep := hspec [(0 : Fin 3), (0 : Fin 3)] x hx
  have h_mix := hspec [(0 : Fin 3), (1 : Fin 3)] x hx
  exact ⟨⟨h_nil.1.1, h_nil.1.2.2⟩,
    ⟨h_nil.2.1, h_nil.2.2.2⟩,
    ⟨h_rep.2.1, h_rep.2.2.2⟩,
    ⟨h_mix.2.1, h_mix.2.2.2⟩⟩

/-! ### Pointwise semantic controls using `singletonKernel` (`PLAN.md` line 33)
Note: `singletonKernel` is `volume`-a.e. zero, so its Lebesgue integrals vanish (`0`);
these controls test the EXPORTED POINTWISE weighted substitution and receive no integral-sign
or physical-kernel necessity credit. -/

/-- Actual-carrier singleton kernel `K(z) = if z = 0 then 1 else 0` (`PLAN.md` line 33). -/
noncomputable def singletonKernel (z : SpatialPoint) : ℝ :=
  if z = 0 then 1 else 0

theorem singletonKernel_zero : singletonKernel (0 : SpatialPoint) = 1 :=
  if_pos rfl

theorem singletonKernel_of_ne {z : SpatialPoint} (hz : z ≠ 0) :
    singletonKernel z = 0 :=
  if_neg hz

/-- `singletonKernel` is `volume`-a.e. equal to `0` on `SpatialPoint = Fin 3 → ℝ`. -/
theorem singletonKernel_ae_eq_zero :
    singletonKernel =ᵐ[volume] (fun _ : SpatialPoint => (0 : ℝ)) := by
  filter_upwards [KerRealSpatialPotentialL1Passage1075.ae_radialQ_pos] with z hz
  exact singletonKernel_of_ne
    ((KerRealSpatialPotentialL1Passage1075.radialQ_pos_iff_ne_zero z).mp hz)

/-- `singletonKernel` is genuinely `Integrable` with respect to `volume`. -/
theorem singletonKernel_integrable :
    Integrable singletonKernel volume :=
  (integrable_zero SpatialPoint ℝ volume).congr singletonKernel_ae_eq_zero.symm

/-- For every `0 < epsilon`, `singletonKernel` vanishes whenever `epsilon ^ 2 ≤ radialQ z`. -/
theorem singletonKernel_support {epsilon : ℝ} (he : 0 < epsilon)
    (z : SpatialPoint) (hQ : epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z) :
    singletonKernel z = 0 := by
  have hpos : 0 < KerRealRadialLaplacian1025.radialQ z :=
    lt_of_lt_of_le (sq_pos_of_pos he) hQ
  exact singletonKernel_of_ne
    ((KerRealSpatialPotentialL1Passage1075.radialQ_pos_iff_ne_zero z).mp hpos)

/-- Constant-one source `r(z) = 1` on `SpatialPoint`. -/
noncomputable def constOneSource : SpatialPoint → ℝ := fun _ => 1

theorem constOneSource_contDiffOn (Omega : Set SpatialPoint) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) constOneSource Omega :=
  contDiff_const.contDiffOn

/-- For any cutoff `(a0, chi, N)` on `Omega = Set.univ` with `0 < a0`,
`closedBall 0 (3 * a0) ⊆ N`, and `Set.EqOn chi 1 N`, the indicator extension
`F = Set.univ.indicator (fun z => chi z * constOneSource z)` satisfies `F 0 = 1`. -/
theorem univ_indicator_constOne_at_zero
    {a0 : ℝ} (ha0 : 0 < a0) {chi : SpatialPoint → ℝ} {N : Set SpatialPoint}
    (h3a0_N : Metric.closedBall (0 : SpatialPoint) (3 * a0) ⊆ N)
    (hchi_N : Set.EqOn chi (fun _ => 1) N) :
    (Set.univ : Set SpatialPoint).indicator (fun z => chi z * constOneSource z)
      (0 : SpatialPoint) = 1 := by
  have h0_ball : (0 : SpatialPoint) ∈ Metric.closedBall (0 : SpatialPoint) (3 * a0) :=
    Metric.mem_closedBall_self (by linarith)
  have hchi0 : chi (0 : SpatialPoint) = 1 := hchi_N (h3a0_N h0_ball)
  simp [constOneSource, hchi0]

/-- Positive plateau witness at `Omega = Set.univ`, `x0 = 0`, `r = constOneSource = 1`,
`K = singletonKernel`, `w = []`, `x = 0`, `z = 0`: both weighted source-word values equal `1`
and agree (`1 = 1`). -/
theorem consume_univ_origin_constOne_singletonKernel :
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall (0 : SpatialPoint) (4 * a0) ⊆ Set.univ ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall (0 : SpatialPoint) (4 * a0) ∧
      IsOpen N ∧ Metric.closedBall (0 : SpatialPoint) (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F := (Set.univ : Set SpatialPoint).indicator (fun z => chi z * constOneSource z)
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
       singletonKernel (0 : SpatialPoint) *
         wordSource [] F ((0 : SpatialPoint) - (0 : SpatialPoint)) = 1 ∧
       singletonKernel (0 : SpatialPoint) *
         wordSource [] constOneSource ((0 : SpatialPoint) - (0 : SpatialPoint)) = 1 ∧
       singletonKernel (0 : SpatialPoint) *
         wordSource [] F ((0 : SpatialPoint) - (0 : SpatialPoint)) =
       singletonKernel (0 : SpatialPoint) *
         wordSource [] constOneSource ((0 : SpatialPoint) - (0 : SpatialPoint))) := by
  obtain ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_pack⟩ :=
    interior_kernel_word_sampling Set.univ isOpen_univ (0 : SpatialPoint)
      (Set.mem_univ 0) constOneSource (constOneSource_contDiffOn Set.univ)
  dsimp only at hF_pack ⊢
  rcases hF_pack with ⟨hF_smooth, hF_comp, hF_supp, hsample⟩
  have h0_mem : (0 : SpatialPoint) ∈ Metric.ball (0 : SpatialPoint) a0 :=
    Metric.mem_ball_self ha0
  have hpt := (hsample a0 ha0 le_rfl singletonKernel singletonKernel_integrable
    (singletonKernel_support ha0) [] (0 : SpatialPoint) h0_mem).1 (0 : SpatialPoint)
  have hF0 : (Set.univ : Set SpatialPoint).indicator (fun z => chi z * constOneSource z)
      (0 : SpatialPoint) = 1 :=
    univ_indicator_constOne_at_zero ha0 h3a0_N hchi_N
  have hvalF : singletonKernel (0 : SpatialPoint) *
      wordSource [] ((Set.univ : Set SpatialPoint).indicator (fun z => chi z * constOneSource z))
        ((0 : SpatialPoint) - (0 : SpatialPoint)) = 1 := by
    rw [sub_self, singletonKernel_zero, wordSource_nil, hF0, mul_one]
  have hvalR : singletonKernel (0 : SpatialPoint) *
      wordSource [] constOneSource ((0 : SpatialPoint) - (0 : SpatialPoint)) = 1 := by
    rw [sub_self, singletonKernel_zero, wordSource_nil]
    simp [constOneSource]
  exact ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_smooth, hF_comp, hF_supp, hvalF, hvalR, hpt⟩

/-- Semantic control 1 (pointwise sign-reversed weighted equality refutation):
with `Omega = Set.univ`, `x0 = 0`, `r = constOneSource = 1`, `x = x0 = 0`, `z = 0`, `w = []`,
and `K = singletonKernel`, plateau agreement at `z = 0` forces `1 = -1` and refutes the
sign-reversed pointwise weighted equality `K z * wordSource w F (x - z) = -(K z * wordSource w r (x - z))`
under all retained guards (`PLAN.md` line 33). -/
theorem not_interior_kernel_word_sampling_neg_weight :
    ¬ (∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
        0 < a0 ∧ Metric.closedBall (0 : SpatialPoint) (4 * a0) ⊆ Set.univ ∧
        ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
        HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall (0 : SpatialPoint) (4 * a0) ∧
        IsOpen N ∧ Metric.closedBall (0 : SpatialPoint) (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
        (let F := (Set.univ : Set SpatialPoint).indicator (fun z => chi z * constOneSource z)
         ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
         ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ a0 →
         ∀ (K : SpatialPoint → ℝ), Integrable K volume →
           (∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K z = 0) →
         ∀ (w : List (Fin 3)) (x : SpatialPoint), x ∈ Metric.ball (0 : SpatialPoint) a0 →
           (∀ z, K z * wordSource w F (x - z) = -(K z * wordSource w constOneSource (x - z))) ∧
           Integrable (fun z => K z * wordSource w constOneSource (x - z)) volume ∧
           (∫ z, K z * wordSource w constOneSource (x - z)) =
             ∫ z, K z * wordSource w F (x - z))) := by
  rintro ⟨a0, chi, N, ha0, _, _, _, _, _, _, h3a0_N, hchi_N, _, _, _, hsample_neg⟩
  have h0_mem : (0 : SpatialPoint) ∈ Metric.ball (0 : SpatialPoint) a0 :=
    Metric.mem_ball_self ha0
  have hneg := (hsample_neg a0 ha0 le_rfl singletonKernel singletonKernel_integrable
    (singletonKernel_support ha0) [] (0 : SpatialPoint) h0_mem).1 (0 : SpatialPoint)
  have hF0 : (Set.univ : Set SpatialPoint).indicator (fun z => chi z * constOneSource z)
      (0 : SpatialPoint) = 1 :=
    univ_indicator_constOne_at_zero ha0 h3a0_N hchi_N
  rw [sub_self, singletonKernel_zero, wordSource_nil, wordSource_nil, hF0] at hneg
  simp [constOneSource] at hneg
  linarith

/-- Exterior point `farPoint = (2, 2, 2)` outside `Omega = Metric.ball 0 1`. -/
noncomputable def farPoint : SpatialPoint := fun _ => (2 : ℝ)

theorem farPoint_not_mem_unitBall :
    farPoint ∉ Metric.ball (0 : SpatialPoint) 1 := by
  intro hmem
  have hdist : ‖farPoint - (0 : SpatialPoint)‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hmem).le
  have h0 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hdist (0 : Fin 3)
  simp [farPoint, Real.norm_eq_abs] at h0

/-- Semantic control 2 (pointwise refutation when the `x ∈ Metric.ball x0 a0` guard is dropped):
on `Omega = Metric.ball 0 1`, `x0 = 0`, `r = constOneSource = 1`, for EVERY permitted cutoff
`(a0, chi, N)`, evaluating at `x = farPoint = (2, 2, 2)`, `z = 0`, `w = []`, `K = singletonKernel`,
`epsilon = a0` yields `F (farPoint - 0) = 0` while `r (farPoint - 0) = 1`, so `0 = 1` fails
(`PLAN.md` line 33). -/
theorem not_interior_kernel_word_sampling_without_x_mem_ball :
    ¬ (∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
        0 < a0 ∧ Metric.closedBall (0 : SpatialPoint) (4 * a0) ⊆ Metric.ball (0 : SpatialPoint) 1 ∧
        ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
        HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall (0 : SpatialPoint) (4 * a0) ∧
        IsOpen N ∧ Metric.closedBall (0 : SpatialPoint) (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
        (let F := (Metric.ball (0 : SpatialPoint) 1).indicator (fun z => chi z * constOneSource z)
         ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
         ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ a0 →
         ∀ (K : SpatialPoint → ℝ), Integrable K volume →
           (∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K z = 0) →
         ∀ (w : List (Fin 3)) (x : SpatialPoint),
           (∀ z, K z * wordSource w F (x - z) = K z * wordSource w constOneSource (x - z)) ∧
           Integrable (fun z => K z * wordSource w constOneSource (x - z)) volume ∧
           (∫ z, K z * wordSource w constOneSource (x - z)) =
             ∫ z, K z * wordSource w F (x - z))) := by
  rintro ⟨a0, chi, N, ha0, _, _, _, _, _, _, _, _, _, _, _, hsample_all_x⟩
  have hbad := (hsample_all_x a0 ha0 le_rfl singletonKernel singletonKernel_integrable
    (singletonKernel_support ha0) [] farPoint).1 (0 : SpatialPoint)
  have hF_far : (Metric.ball (0 : SpatialPoint) 1).indicator (fun z => chi z * constOneSource z)
      farPoint = 0 :=
    Set.indicator_of_not_mem farPoint_not_mem_unitBall _
  rw [sub_zero, singletonKernel_zero, wordSource_nil, wordSource_nil, hF_far] at hbad
  simp [constOneSource] at hbad

end KerRealLocalKernelSampling1088Consumer

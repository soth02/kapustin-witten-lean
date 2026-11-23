import KWL0EstRay303
import KWL0EstSIBP303
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open MeasureTheory Matrix

namespace KWL0EstRep

abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- Coordinate partial derivatives of a vector field, componentwise. -/
noncomputable def pd {m : ℕ} (φ : Sp → (Fin m → ℝ)) (k : Fin 3) (y : Sp) : Fin m → ℝ :=
  fun c => fderiv ℝ (fun y' => φ y' c) y (EuclideanSpace.single k 1)

/-- The Clifford-elliptic first-order operator `D = Σ_k K_k ∂_k`. -/
noncomputable def Dop {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ) (φ : Sp → (Fin m → ℝ))
    (y : Sp) : Fin m → ℝ :=
  ∑ k, (K k).mulVec (pd φ k y)

/-- The principal symbol `σ(w) = Σ_k w_k K_k`. -/
noncomputable def sig {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ) (w : Sp) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ k, (w k) • K k

/-- The scalar moment integrands `(x - y)_k ∂_l φ_e(y) / (4π|x-y|³)`. -/
noncomputable def Tm {m : ℕ} (φ : Sp → (Fin m → ℝ)) (x : Sp) (e : Fin m) (k l : Fin 3)
    (y : Sp) : ℝ :=
  (x - y) k * pd φ l y e / (4 * Real.pi * ‖x - y‖ ^ 3)

/-- (0) Termwise integrability of the first moments of a `C¹` compactly supported derivative:
`|(x-y)_k| ≤ ‖x-y‖` and the accepted POLR majorant `KWL0EstPolar.P4`. -/
theorem moment_integrable (ψ : Sp → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (x : Sp)
    (k l : Fin 3) :
    Integrable (fun y => (x - y) k * fderiv ℝ ψ y (EuclideanSpace.single l 1) /
      (4 * Real.pi * ‖x - y‖ ^ 3)) := by
  set g : Sp → ℝ := fun y => fderiv ℝ ψ y (EuclideanSpace.single l 1) with hgdef
  have hg : Continuous g := (hψ.continuous_fderiv le_rfl).clm_apply continuous_const
  have hgc : HasCompactSupport g := hc.fderiv_apply ℝ (EuclideanSpace.single l 1)
  obtain ⟨M, hM⟩ := hgc.exists_bound_of_continuous hg
  obtain ⟨R, hR⟩ := hgc.isBounded.subset_ball x
  have hP4 := (KWL0EstPolar.P4 x R M (fun y => |g y|) hg.abs.aestronglyMeasurable
    (fun y => by simpa only [abs_abs, Real.norm_eq_abs] using hM y)
    (fun y hy => by
      by_contra hn
      have hgy : g y ≠ 0 := fun h0 => hn (by simp only [h0, abs_zero])
      have hm := hR (subset_tsupport g (Function.mem_support.mpr hgy))
      exact (not_lt_of_ge hy) (by simpa only [Metric.mem_ball, dist_eq_norm] using hm))).2
  have hm : Measurable (fun y : Sp => (x - y) k) :=
    ((EuclideanSpace.proj k).continuous.comp (continuous_const.sub continuous_id)).measurable
  refine (hP4.const_mul (4 * Real.pi)⁻¹).mono'
    ((hm.mul hg.measurable).div (measurable_const.mul
      ((measurable_const.sub measurable_id).norm.pow_const 3))).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  have hk : |(x - y) k| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k
  rcases eq_or_ne (x - y) 0 with h0 | h0
  · simp [h0]
  · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr h0
    have hn' : ‖x - y‖ ≠ 0 := hn.ne'
    show ‖(x - y) k * g y / (4 * Real.pi * ‖x - y‖ ^ 3)‖ ≤
      (4 * Real.pi)⁻¹ * (|g y| * (‖x - y‖ ^ 2)⁻¹)
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * Real.pi * ‖x - y‖ ^ 3), div_le_iff₀ (by positivity)]
    calc |(x - y) k| * |g y| ≤ ‖x - y‖ * |g y| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ = (4 * Real.pi)⁻¹ * (|g y| * (‖x - y‖ ^ 2)⁻¹) * (4 * Real.pi * ‖x - y‖ ^ 3) := by
        field_simp
        ring

/-- Coordinate second derivatives of a `C²` scalar commute. -/
theorem pd2_symm (f : Sp → ℝ) (hf : ContDiff ℝ 2 f) (y : Sp) (k l : Fin 3) :
    fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single l 1)) y (EuclideanSpace.single k 1) =
    fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single k 1)) y
      (EuclideanSpace.single l 1) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) one_add_one_eq_two.le
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y := (hd.differentiable le_rfl) y
  have key : ∀ v w : Sp,
      fderiv ℝ (fun z => fderiv ℝ f z v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
    intro v w
    rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
    simp
  rw [key, key]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- (b)+(c) SIBP and symmetry of second derivatives: the moment matrix is symmetric. -/
theorem moment_symm (f : Sp → ℝ) (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : Sp)
    (k l : Fin 3) :
    (∫ y, (x - y) k * fderiv ℝ f y (EuclideanSpace.single l 1) / (4 * Real.pi * ‖x - y‖ ^ 3)) =
    ∫ y, (x - y) l * fderiv ℝ f y (EuclideanSpace.single k 1) / (4 * Real.pi * ‖x - y‖ ^ 3) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) one_add_one_eq_two.le
  have hψ : ∀ j : Fin 3, ContDiff ℝ 1 (fun z => fderiv ℝ f z (EuclideanSpace.single j 1)) :=
    fun j => hd.clm_apply contDiff_const
  have hψc : ∀ j : Fin 3,
      HasCompactSupport (fun z => fderiv ℝ f z (EuclideanSpace.single j 1)) :=
    fun j => hc.fderiv_apply ℝ (EuclideanSpace.single j 1)
  have h1 := (KWL0EstSIBP.sibp _ (hψ l) (hψc l) x k).2.2
  have h2 := (KWL0EstSIBP.sibp _ (hψ k) (hψc k) x l).2.2
  have e : (∫ y, fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single l 1)) y
      (EuclideanSpace.single k 1) / (4 * Real.pi * ‖x - y‖)) =
      ∫ y, fderiv ℝ (fun z => fderiv ℝ f z (EuclideanSpace.single k 1)) y
      (EuclideanSpace.single l 1) / (4 * Real.pi * ‖x - y‖) := by
    congr 1; funext y; rw [pd2_symm f hf y k l]
  exact neg_inj.mp (h1.symm.trans (e.trans h2))

/-- (d) Clifford reduction: `Σ_{k,l} (K_kᵀ K_l) N_{kl} = Σ_k N_{kk}` for symmetric `N`. -/
theorem clifford_sum {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ)
    (hK : ∀ i j, (K i)ᵀ * K j + (K j)ᵀ * K i =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) else 0)
    (N : Fin 3 → Fin 3 → Fin m → ℝ) (hN : ∀ k l, N k l = N l k) :
    ∑ k, ∑ l, ((K k)ᵀ * K l).mulVec (N k l) = ∑ k, N k k := by
  have hd : ∀ k, (K k)ᵀ * K k = 1 := by
    intro k
    have h := hK k k
    rw [if_pos rfl, ← two_smul ℝ ((K k)ᵀ * K k)] at h
    exact smul_right_injective _ two_ne_zero h
  have ho : ∀ k l : Fin 3, k ≠ l → (K l)ᵀ * K k = -((K k)ᵀ * K l) := by
    intro k l hkl
    have h := hK l k
    rw [if_neg (Ne.symm hkl)] at h
    exact eq_neg_of_add_eq_zero_left h
  simp only [Fin.sum_univ_three]
  rw [hd 0, hd 1, hd 2, ho 0 1 (by decide), ho 0 2 (by decide), ho 1 2 (by decide),
    hN 1 0, hN 2 0, hN 2 1]
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec]
  abel

/-- Pointwise expansion of the Clifford kernel integrand into scalar moments. -/
theorem integrand_expand {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ)
    (φ : Sp → (Fin m → ℝ)) (x y : Sp) :
    (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • (sig K (x - y))ᵀ.mulVec (Dop K φ y) =
      ∑ k, ∑ l, ∑ e, Tm φ x e k l y • (fun c => ((K k)ᵀ * K l) c e) := by
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sig, Dop, Tm, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, d, 2, l]; rw [Finset.sum_comm]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, k, 2, l]; rw [Finset.sum_comm]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- REP: the Clifford fundamental solution represents `C²` compactly supported fields. -/
theorem clifford_rep {m : ℕ} (K : Fin 3 → Matrix (Fin m) (Fin m) ℝ)
    (hK : ∀ i j, (K i)ᵀ * K j + (K j)ᵀ * K i =
      if i = j then (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) else 0)
    (φ : Sp → (Fin m → ℝ)) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (x : Sp) :
    Integrable (fun y => (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • (sig K (x - y))ᵀ.mulVec (Dop K φ y)) ∧
    φ x = ∫ y, (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • (sig K (x - y))ᵀ.mulVec (Dop K φ y) := by
  have hφc : ∀ c, ContDiff ℝ 2 (fun y => φ y c) := fun c => (contDiff_apply ℝ ℝ c).comp hφ
  have hcc : ∀ c, HasCompactSupport (fun y => φ y c) := fun c =>
    hc.comp_left (g := fun v : Fin m → ℝ => v c) rfl
  have hφ1 : ∀ c, ContDiff ℝ 1 (fun y => φ y c) := fun c => (hφc c).of_le one_le_two
  have hTi : ∀ e k l, Integrable (Tm φ x e k l) := fun e k l =>
    moment_integrable _ (hφ1 e) (hcc e) x k l
  have hsym : ∀ k l, (fun e => ∫ y, Tm φ x e k l y) = fun e => ∫ y, Tm φ x e l k y := by
    intro k l; funext e
    exact moment_symm (fun y => φ y e) (hφc e) (hcc e) x k l
  have hray : ∀ c, φ x c = ∑ k, ∫ y, Tm φ x c k k y := by
    intro c
    rw [← integral_finset_sum _ fun k _ => hTi c k k]
    refine (KWL0EstRay.ray_rep (fun y => φ y c) (hφ1 c) (hcc c) x).2.trans ?_
    congr 1; funext y
    simp only [Finset.sum_div, Tm, pd]
  have h3 : ∀ k l, (∫ y, ∑ e, Tm φ x e k l y • (fun c => ((K k)ᵀ * K l) c e)) =
      ((K k)ᵀ * K l).mulVec (fun e => ∫ y, Tm φ x e k l y) := by
    intro k l
    rw [integral_finset_sum _ fun e _ => (hTi e k l).smul_const _]
    simp_rw [integral_smul_const]
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have h2 : ∀ k, (∫ y, ∑ l, ∑ e, Tm φ x e k l y • (fun c => ((K k)ᵀ * K l) c e)) =
      ∑ l, ((K k)ᵀ * K l).mulVec (fun e => ∫ y, Tm φ x e k l y) := by
    intro k
    rw [integral_finset_sum _ fun l _ =>
      integrable_finset_sum _ fun e _ => (hTi e k l).smul_const _]
    exact Finset.sum_congr rfl fun l _ => h3 k l
  have hfun : (fun y => (4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • (sig K (x - y))ᵀ.mulVec (Dop K φ y)) =
      fun y => ∑ k, ∑ l, ∑ e, Tm φ x e k l y • (fun c => ((K k)ᵀ * K l) c e) :=
    funext (integrand_expand K φ x)
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ =>
    integrable_finset_sum _ fun e _ => (hTi e k l).smul_const _, ?_⟩
  rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ =>
    integrable_finset_sum _ fun e _ => (hTi e k l).smul_const _]
  rw [Finset.sum_congr rfl fun k _ => h2 k,
    clifford_sum K hK (fun k l e => ∫ y, Tm φ x e k l y) hsym]
  funext c
  rw [Finset.sum_apply]
  exact hray c

end KWL0EstRep

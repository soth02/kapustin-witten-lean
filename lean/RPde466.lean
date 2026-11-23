import Data455
import LogResidual
import PhysicalComparison
import D4Bridge442

/-!
# Job 466: `RPdeChi d` from `ScalarData d`, hence `AOTyped d` from `ScalarData d` and `GT231`

`h0F d = U - log (y |P|)` is rewritten globally as the lift of the spatial field
`g d p = d.scalar p - log (y² K(x,w)) / 2`, `K = (x² - a² - w²)² + (2xw)² = |P|²`.
Step (2) (`log K` harmonic off the roots) and the combined `log (y² K)` Laplacian are computed from
explicit slice jets (`KWLogResidual.deriv_deriv_log`); step (3) uses S1 with `potential (roots d) = K`
and `laplacian_sub`; step (4) is `KWD4Bridge442.d4_bridge_lift`.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace KWRPde466

open KWCoordinateLaplacian

/-- `|P|²` of the two-root polynomial `(z - a)(z + a)` at `z = x + i w`. -/
noncomputable def Pq (a x w : ℝ) : ℝ := (x ^ 2 - a ^ 2 - w ^ 2) ^ 2 + (2 * x * w) ^ 2

/-- `y² |P|²`. -/
noncomputable def A (a : ℝ) (p : Point) : ℝ := p.2.2 ^ 2 * Pq a p.1 p.2.1

/-- The spatial field whose lift is `h0F d`. -/
noncomputable def g (d : KWTargetApproximation.Data) (p : Point) : ℝ := d.scalar p - Real.log (A d.a p) / 2

theorem pq_nonneg (a x w : ℝ) : 0 ≤ Pq a x w := by unfold Pq; positivity

theorem log_mul_sqrt (y K : ℝ) (hK : 0 ≤ K) : Real.log (y * Real.sqrt K) = Real.log (y ^ 2 * K) / 2 := by
  rw [← Real.log_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg K), ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg y) K, Real.log_sqrt (mul_nonneg (sq_nonneg y) hK)]

/-- Global identification of `h0F d` with the lift of `g d` (no positivity needed). -/
theorem h0F_eq (d : KWTargetApproximation.Data) :
    KWHEntAtoms348.h0F d = fun q => g d (q 1, q 2, q 3) := by
  funext q
  simp only [KWHEntAtoms348.h0F, KWTargetApproximation.U, KWScalarCoordinateBridge.liftSpatial,
    KWScalarCoordinateBridge.spatialPoint, g, KWData455.pabs_eq, A]
  rw [show (q 1 ^ 2 - d.a ^ 2 - q 2 ^ 2) ^ 2 + (2 * q 1 * q 2) ^ 2 = Pq d.a (q 1) (q 2) from rfl,
    log_mul_sqrt (q 3) _ (pq_nonneg d.a (q 1) (q 2))]

/-- `potential (roots d) = K` (the S1 potential is `|P|²`). -/
theorem potential_eq (d : KWTargetApproximation.Data) (p : Point) :
    KWPolynomialKWReconstruction.potential (KWTargetApproximation.roots d) p = Pq d.a p.1 p.2.1 := by
  simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential,
    KWTargetApproximation.roots, Fin.prod_univ_two, Pq]
  ring

/-! ## Slice regularity helpers -/

theorem sr1_div2 {f : ℝ → ℝ} {a : ℝ} (h : SliceRegular1 f a) : SliceRegular1 (fun t => f t / 2) a := by
  have he : deriv (fun t => f t / 2) = fun t => deriv f t / 2 := funext (fun t => deriv_div_const 2)
  refine ⟨h.1.mono (fun t ht => ht.div_const 2), ?_⟩
  rw [he]
  exact h.2.div_const 2

theorem dd_div2 (f : ℝ → ℝ) (a : ℝ) : deriv (deriv (fun t => f t / 2)) a = deriv (deriv f) a / 2 := by
  have he : deriv (fun t => f t / 2) = fun t => deriv f t / 2 := funext (fun t => deriv_div_const 2)
  rw [he]
  exact deriv_div_const 2

theorem sr1_of_cd2 {f : ℝ → ℝ} {a : ℝ} (h : ContDiffAt ℝ 2 f a) : SliceRegular1 f a := by
  have hev : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ 2 f t :=
    h.eventually (by first | simp | decide | exact WithTop.coe_ne_top)
  have hu : IsOpen (interior {t | ContDiffAt ℝ 2 f t}) := isOpen_interior
  have ha : a ∈ interior {t | ContDiffAt ℝ 2 f t} := mem_interior_iff_mem_nhds.2 hev
  have hcd : ContDiffOn ℝ 2 f (interior {t | ContDiffAt ℝ 2 f t}) :=
    fun t ht => by
      have h' : ContDiffAt ℝ 2 f t := interior_subset ht
      exact h'.contDiffWithinAt
  have hd : ContDiffOn ℝ 1 (deriv f) (interior {t | ContDiffAt ℝ 2 f t}) :=
    hcd.deriv_of_isOpen hu (by first | norm_num | rfl | simp | decide)
  refine ⟨Filter.mem_of_superset (hu.mem_nhds ha) (fun t ht => by
    have h' : ContDiffAt ℝ 2 f t := interior_subset ht
    exact h'.differentiableAt (by first | norm_num | simp | decide)), ?_⟩
  exact (hd.differentiableOn le_rfl).differentiableAt (hu.mem_nhds ha)

theorem sr_of_cd2 {f : Point → ℝ} {p : Point} (h : ContDiffAt ℝ 2 f p) : SliceRegular f p := by
  refine ⟨sr1_of_cd2 ?_, sr1_of_cd2 ?_, sr1_of_cd2 ?_⟩
  · exact h.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  · exact h.comp p.2.1 (contDiffAt_const.prod (contDiffAt_id.prodMk contDiffAt_const))
  · exact h.comp p.2.2 (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

/-! ## Slice jets of `K` and of `y² K` -/

theorem hx (a w y t : ℝ) :
    HasDerivAt (fun s => y ^ 2 * Pq a s w) (y ^ 2 * (4 * t * (t ^ 2 - a ^ 2 + w ^ 2))) t := by
  unfold Pq
  convert (((((hasDerivAt_id t).pow 2).sub_const (a ^ 2)).sub_const (w ^ 2)).pow 2 |>.add
    ((((hasDerivAt_id t).const_mul 2).mul_const w).pow 2)).const_mul (y ^ 2) using 1
  simp only [id]
  ring

theorem hx2 (a w y t : ℝ) :
    HasDerivAt (fun s => y ^ 2 * (4 * s * (s ^ 2 - a ^ 2 + w ^ 2))) (y ^ 2 * (4 * (3 * t ^ 2 - a ^ 2 + w ^ 2))) t := by
  convert ((((hasDerivAt_id t).const_mul 4).mul ((((hasDerivAt_id t).pow 2).sub_const (a ^ 2)).add_const
    (w ^ 2))).const_mul (y ^ 2)) using 1
  simp only [id]
  ring

theorem hw (a x y t : ℝ) :
    HasDerivAt (fun s => y ^ 2 * Pq a x s) (y ^ 2 * (4 * t * (x ^ 2 + a ^ 2 + t ^ 2))) t := by
  unfold Pq
  convert (((((hasDerivAt_id t).pow 2).const_sub (x ^ 2 - a ^ 2)).pow 2 |>.add
    ((((hasDerivAt_id t).const_mul (2 * x))).pow 2)).const_mul (y ^ 2)) using 1
  simp only [id]
  ring

theorem hw2 (a x y t : ℝ) :
    HasDerivAt (fun s => y ^ 2 * (4 * s * (x ^ 2 + a ^ 2 + s ^ 2))) (y ^ 2 * (4 * (x ^ 2 + a ^ 2 + 3 * t ^ 2))) t := by
  convert ((((hasDerivAt_id t).const_mul 4).mul (((hasDerivAt_id t).pow 2).const_add (x ^ 2 + a ^ 2))).const_mul
    (y ^ 2)) using 1
  simp only [id]
  ring

theorem hy (K t : ℝ) : HasDerivAt (fun s => s ^ 2 * K) (2 * t * K) t := by
  convert ((hasDerivAt_id t).pow 2).mul_const K using 1
  simp only [id]
  ring

theorem hy2 (K t : ℝ) : HasDerivAt (fun s => 2 * s * K) (2 * K) t := by
  convert ((hasDerivAt_id t).const_mul 2).mul_const K using 1
  ring

theorem loc {f g : ℝ → ℝ} {x : ℝ} (hd : ∀ t, HasDerivAt f (g t) t) (hne : f x ≠ 0) :
    ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t ∧ f t ≠ 0 :=
  ((hd x).continuousAt.eventually_ne hne).mono (fun t ht => ⟨hd t, ht⟩)

/-- Steps (1)+(2) combined on the field actually used: `Δ (log (y² K) / 2) = -(y²)⁻¹` off the roots. -/
theorem logA_laplacian (a : ℝ) (p : Point) (hy0 : 0 < p.2.2) (hK : Pq a p.1 p.2.1 ≠ 0) :
    SliceRegular (fun q => Real.log (A a q) / 2) p ∧
      laplacian (fun q => Real.log (A a q) / 2) p = -(p.2.2 ^ 2)⁻¹ := by
  obtain ⟨x, w, y⟩ := p
  simp only at hy0 hK ⊢
  have hy' : y ≠ 0 := ne_of_gt hy0
  have hv : y ^ 2 * Pq a x w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hy') hK
  have h1 := loc (x := x) (hx a w y) hv
  have h2 := loc (x := w) (hw a x y) hv
  have h3 := loc (x := y) (hy (Pq a x w)) hv
  refine ⟨⟨sr1_div2 (KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ h1 (hx2 a w y x)),
    sr1_div2 (KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ h2 (hw2 a x y w)),
    sr1_div2 (KWPhysicalComparison.sliceRegular1_log_of_jets _ _ _ _ h3 (hy2 (Pq a x w) y))⟩, ?_⟩
  change deriv (deriv (fun t => Real.log (y ^ 2 * Pq a t w) / 2)) x +
      deriv (deriv (fun t => Real.log (y ^ 2 * Pq a x t) / 2)) w +
      deriv (deriv (fun t => Real.log (t ^ 2 * Pq a x w) / 2)) y = _
  rw [dd_div2 (fun t => Real.log (y ^ 2 * Pq a t w)), dd_div2 (fun t => Real.log (y ^ 2 * Pq a x t)),
    dd_div2 (fun t => Real.log (t ^ 2 * Pq a x w)),
    KWLogResidual.deriv_deriv_log _ _ x _ h1 (hx2 a w y x),
    KWLogResidual.deriv_deriv_log _ _ w _ h2 (hw2 a x y w),
    KWLogResidual.deriv_deriv_log _ _ y _ h3 (hy2 (Pq a x w) y)]
  have hK' := hK
  unfold Pq at hK' ⊢
  field_simp
  ring

/-- Step (2): `log K` is harmonic off the roots (the log-modulus of the root polynomial). -/
theorem logK_harmonic (a : ℝ) (p : Point) (hK : Pq a p.1 p.2.1 ≠ 0) :
    laplacian (fun q => Real.log (1 ^ 2 * Pq a q.1 q.2.1)) p = 0 := by
  obtain ⟨x, w, y⟩ := p
  simp only at hK ⊢
  have hv : (1 : ℝ) ^ 2 * Pq a x w ≠ 0 := by simpa using hK
  have h1 := loc (x := x) (hx a w 1) hv
  have h2 := loc (x := w) (hw a x 1) hv
  change deriv (deriv (fun t => Real.log (1 ^ 2 * Pq a t w))) x +
      deriv (deriv (fun t => Real.log (1 ^ 2 * Pq a x t))) w +
      deriv (deriv (fun _ : ℝ => Real.log (1 ^ 2 * Pq a x w))) y = _
  rw [KWLogResidual.deriv_deriv_log _ _ x _ h1 (hx2 a w 1 x),
    KWLogResidual.deriv_deriv_log _ _ w _ h2 (hw2 a x 1 w), deriv_const', deriv_const']
  unfold Pq at hK ⊢
  field_simp
  ring

/-! ## Step (3): the spatial PDE for `g d` from S1 -/

theorem spatial_pde (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d) (p : Point)
    (hy0 : 0 < p.2.2) (hK : Pq d.a p.1 p.2.1 ≠ 0) :
    laplacian (g d) p = (p.2.2 ^ 2)⁻¹ * (1 - Real.exp (-2 * g d p)) := by
  have hopen : IsOpen KWMinimumTarget.scalarHalfSpace :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hmem : p ∈ KWMinimumTarget.scalarHalfSpace := hy0
  have hcd : ContDiffAt ℝ 2 d.scalar p :=
    (hsd.1.contDiffAt (hopen.mem_nhds hmem)).of_le
      (by first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.2 le_top | simp [le_top])
  have hL := logA_laplacian d.a p hy0 hK
  have hS1 := hsd.2.1 p hmem
  unfold KWCoordinateLaplacian.scalarResidual at hS1
  rw [potential_eq] at hS1
  have hsub : laplacian (g d) p = laplacian d.scalar p - laplacian (fun q => Real.log (A d.a q) / 2) p :=
    laplacian_sub (sr_of_cd2 hcd) hL.1
  have hpos : 0 < A d.a p :=
    mul_pos (pow_pos hy0 2) (lt_of_le_of_ne (pq_nonneg _ _ _) (Ne.symm hK))
  have hexp : Real.exp (-2 * g d p) = Real.exp (-2 * d.scalar p) * A d.a p := by
    rw [show -2 * g d p = -2 * d.scalar p + Real.log (A d.a p) by unfold g; ring, Real.exp_add,
      Real.exp_log hpos]
  rw [hsub, hL.2, hexp]
  have hy' : p.2.2 ≠ 0 := ne_of_gt hy0
  have hS1' : laplacian d.scalar p = -(Pq d.a p.1 p.2.1 * Real.exp (-2 * d.scalar p)) := by linarith
  rw [hS1']
  unfold A
  field_simp
  ring

/-! ## Step (4): transfer by `d4_bridge_lift` and the export -/

theorem rPde_at (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (q : KWStaticKWDerivatives.Point) (hq3 : 0 < q 3) (hP : 0 < KWHEntAtoms348.Pabs d q) :
    KWHGradGT313.lap (KWHEntAtoms348.h0F d) q = (q 3 ^ 2)⁻¹ * (1 - Real.exp (-2 * KWHEntAtoms348.h0F d q)) := by
  have hK : Pq d.a (q 1) (q 2) ≠ 0 := by
    rw [KWData455.pabs_eq] at hP
    exact ne_of_gt (Real.sqrt_pos.1 hP)
  rw [h0F_eq d, KWD4Bridge442.d4_bridge_lift]
  exact spatial_pde d hsd (q 1, q 2, q 3) hq3 hK

/-- Card (i) row: `RPdeChi d` from `ScalarData d` alone. -/
theorem rPdeChi (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d) : KWData455.RPdeChi d := by
  intro c ρ hρ hrf
  unfold KWIntGrad377.RPde
  intro q hq3 hqD
  exact rPde_at d hsd q hq3 (KWYStar455.bm_pos_closure d c ρ hρ hrf (q 1, q 2) (subset_closure hqD))

/-- Export: `AOTyped d` from `ScalarData d` and `GT231` only. -/
theorem aoTyped_of_gt231 (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hGT : KWHGradGT313.GT231) : KWEnergyStepC3S11Lean245.AOTyped d :=
  KWData455.aoTyped_of_gt231_rPde d hsd hGT (rPdeChi d hsd)

end KWRPde466

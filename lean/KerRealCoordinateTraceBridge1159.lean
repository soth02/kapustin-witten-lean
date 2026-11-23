import LeafStatements1157

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KerRealCoordinateTraceBridge1159
open BallMeanBinding1157

/-- Local C2 calculus along a single affine line. No sign or integral premise. -/
theorem second_line (g : E → ℝ) (x v : E) (a : ℝ)
    (hg : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) g x) :
    deriv (deriv (fun s : ℝ => g (x + (s-a) • v))) a =
      fderiv ℝ (fun q => fderiv ℝ g q v) x v := by
  let L : ℝ → E := fun s => x + (s-a) • v
  have hL (s : ℝ) : HasDerivAt L v s := by
    simpa [L] using (((hasDerivAt_id s).sub_const a).smul_const v).const_add x
  have hLa : L a = x := by simp [L]
  have he : ∀ᶠ s in 𝓝 a, ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) g (L s) := by
    have ht : Tendsto L (𝓝 a) (𝓝 x) := hLa ▸ (hL a).continuousAt
    exact ht.eventually (hg.eventually (by norm_num))
  have hd : deriv (fun s => g (L s)) =ᶠ[𝓝 a]
      (fun s => fderiv ℝ g (L s) v) := by
    filter_upwards [he] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hL s)).deriv
  have hD : DifferentiableAt ℝ (fun q => fderiv ℝ g q v) x :=
    ((hg.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hDx : DifferentiableAt ℝ (fun q => fderiv ℝ g q v) (L a) := hLa.symm ▸ hD
  have hchain : HasDerivAt (fun s => fderiv ℝ g (L s) v)
      (fderiv ℝ (fun q => fderiv ℝ g q v) x v) a := by
    simpa only [hLa] using hDx.hasFDerivAt.comp_hasDerivAt a (hL a)
  exact hd.deriv_eq.trans hchain.deriv

/-- The coordinate map preserves the literal inserted axis and its order. -/
theorem line_coordinates (z : P) (i : Fin 3) (s : ℝ) :
    e (e.symm z + (s-z i) • axis i) = Function.update z i s := by
  ext j
  change (e.symm z + (s-z i) • axis i) j = _
  simp only [PiLp.add_apply, PiLp.smul_apply]
  change z j + (s-z i) * (axis i) j = _
  simp only [axis, EuclideanSpace.single_apply]
  by_cases hji : j = i
  · subst j
    simp
  · simp [hji, Ne.symm hji]

/-- Exact frozen coordinate bridge, with its original half-space guard. -/
theorem coordinate_trace_bridge1159 :
  ∀ (h : P → ℝ),
  ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h H →
  ∀ z ∈ H, trace (fun x => h (e x)) (e.symm z) = lap h z := by
  intro h hh z hz
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_apply 2)
  have hc : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) h z :=
    hh.contDiffAt (hH.mem_nhds hz)
  have he : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (fun x : E => e x) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff
  have hg : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (fun x : E => h (e x)) (e.symm z) := by
    have hc' : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) h (e (e.symm z)) := by
      simpa only [e.apply_symm_apply] using hc
    exact hc'.comp (e.symm z) he.contDiffAt
  have hs (i : Fin 3) :
      fderiv ℝ (fun q => fderiv ℝ (fun x => h (e x)) q (axis i)) (e.symm z) (axis i) =
      deriv (deriv (fun s => h (Function.update z i s))) (z i) := by
    have hl := second_line (fun x => h (e x)) (e.symm z) (axis i) (z i) hg
    simpa only [line_coordinates] using hl.symm
  unfold trace
  simp_rw [hs]
  rw [Fin.sum_univ_three]
  unfold lap KWCoordinateLaplacian.laplacian KWCoordinateLaplacian.xSlice
    KWCoordinateLaplacian.wSlice KWCoordinateLaplacian.ySlice
  have hx : (fun s => h (Function.update z 0 s)) = (fun s => h ![s, z 1, z 2]) := by
    funext s
    congr 1
    ext j
    fin_cases j <;> simp
  have hw : (fun s => h (Function.update z 1 s)) = (fun s => h ![z 0, s, z 2]) := by
    funext s
    congr 1
    ext j
    fin_cases j <;> simp
  have hy : (fun s => h (Function.update z 2 s)) = (fun s => h ![z 0, z 1, s]) := by
    funext s
    congr 1
    ext j
    fin_cases j <;> simp
  rw [hx, hw, hy]

end KerRealCoordinateTraceBridge1159

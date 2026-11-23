import Input1DiskSquareTransfer1579
set_option autoImplicit false
open KWKerRealSourceBindCore717
namespace Input1ConeTIndependence062

/-- The affine t-line through `x` in the direction `sigma 2` (source t-direction). -/
theorem line_coord_two (x : Space) (s : ℝ) : (x + s • sigma 2) 2 = x 2 + s := by
  simp [sigma]

/-- Step (1): two points with equal first two coordinates differ by a multiple of `sigma 2`. -/
theorem eq_add_smul_sigma_two (x y : Space) (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    y = x + (y 2 - x 2) • sigma 2 := by
  ext i
  fin_cases i <;> simp [sigma, EuclideanSpace.single_apply, h0, h1]

/-- Step (2): the affine line has derivative `sigma 2`. -/
theorem hasDerivAt_line (x : Space) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • sigma 2) (sigma 2) s := by
  simpa using ((hasDerivAt_id s).smul_const (sigma 2)).const_add x

theorem t_independent {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : Space → W)
    (hdiff : ∀ x : Space, 0 < x 2 → DifferentiableAt ℝ h x)
    (ht : ∀ x : Space, 0 < x 2 → fderiv ℝ h x (sigma 2) = 0) :
    ∀ x y : Space, 0 < x 2 → 0 < y 2 → x 0 = y 0 → x 1 = y 1 → h x = h y := by
  intro x y hx hy h0 h1
  set L : ℝ → Space := fun r => x + r • sigma 2 with hL
  have hpos : ∀ s ∈ Set.Ioi (-(x 2)), 0 < L s 2 := by
    intro s hs
    have hcoord : L s 2 = x 2 + s := line_coord_two x s
    rw [hcoord]
    have : -(x 2) < s := hs
    linarith
  have hg : ∀ s ∈ Set.Ioi (-(x 2)), HasDerivAt (h ∘ L) 0 s := by
    intro s hs
    have hcomp := (hdiff (L s) (hpos s hs)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x s)
    rwa [ht (L s) (hpos s hs)] at hcomp
  have hmem0 : (0 : ℝ) ∈ Set.Ioi (-(x 2)) := by
    show -(x 2) < 0
    linarith
  have hmemc : (y 2 - x 2) ∈ Set.Ioi (-(x 2)) := by
    show -(x 2) < y 2 - x 2
    linarith
  have hconst : (h ∘ L) 0 = (h ∘ L) (y 2 - x 2) :=
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hg s hs).deriv) hmem0 hmemc
  have hx0 : L 0 = x := by simp [hL]
  have hyc : L (y 2 - x 2) = y := by
    rw [hL]
    exact (eq_add_smul_sigma_two x y h0 h1).symm
  simpa [Function.comp, hx0, hyc] using hconst

end Input1ConeTIndependence062

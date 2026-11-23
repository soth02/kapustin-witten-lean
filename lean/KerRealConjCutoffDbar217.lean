import KerRealPompeiuDisk789
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.Deriv.Star

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealConjCutoffDbar217
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation

theorem update_zero_triple (x w y s : ℝ) :
    Function.update (![x, w, y] : SpatialPoint) 0 s = ![s, w, y] := by
  funext i; fin_cases i <;> simp [Function.update_apply]

theorem update_one_triple (x w y s : ℝ) :
    Function.update (![x, w, y] : SpatialPoint) 1 s = ![x, s, y] := by
  funext i; fin_cases i <;> simp [Function.update_apply]

theorem mem_spatialH_triple (x w y : ℝ) (hy : 0 < y) :
    (![x, w, y] : SpatialPoint) ∈ spatialH := by
  show (0 : ℝ) < ![x, w, y] 2
  simpa using hy

theorem isOpen_spatialH' : IsOpen spatialH :=
  isOpen_lt continuous_const (continuous_apply 2)

theorem b_diffAt (b : SpatialPoint → PairValue) (hb : PairSmooth b) (p : SpatialPoint)
    (hp : p ∈ spatialH) : DifferentiableAt ℝ b p :=
  (hb.differentiableOn (by simp)).differentiableAt (isOpen_spatialH'.mem_nhds hp)

/-- Coordinate `k` of `b` along the first horizontal line has derivative `∂_0 b_k`. -/
theorem hasDerivAt_line0 (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (x w y : ℝ) (hy : 0 < y) (k : Fin 2) :
    HasDerivAt (fun s : ℝ => b ![s, w, y] k) (pairDerivative b 0 ![x, w, y] k) x := by
  have hpath : DifferentiableAt ℝ (fun s : ℝ => (![s, w, y] : SpatialPoint)) x := by
    rw [differentiableAt_pi]
    intro i; fin_cases i <;> simp
  have hd : DifferentiableAt ℝ (fun s : ℝ => b ![s, w, y]) x :=
    (b_diffAt b hb _ (mem_spatialH_triple x w y hy)).comp x hpath
  have hdk : DifferentiableAt ℝ (fun s : ℝ => b ![s, w, y] k) x :=
    differentiableAt_euclidean.1 hd k
  have hval : pairDerivative b 0 ![x, w, y] k = deriv (fun s : ℝ => b ![s, w, y] k) x := by
    show deriv (fun s => b (Function.update ![x, w, y] 0 s) k) (![x, w, y] 0) = _
    simp only [update_zero_triple]
    rfl
  rw [hval]; exact hdk.hasDerivAt

/-- Coordinate `k` of `b` along the second horizontal line has derivative `∂_1 b_k`. -/
theorem hasDerivAt_line1 (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (x w y : ℝ) (hy : 0 < y) (k : Fin 2) :
    HasDerivAt (fun s : ℝ => b ![x, s, y] k) (pairDerivative b 1 ![x, w, y] k) w := by
  have hpath : DifferentiableAt ℝ (fun s : ℝ => (![x, s, y] : SpatialPoint)) w := by
    rw [differentiableAt_pi]
    intro i; fin_cases i <;> simp
  have hd : DifferentiableAt ℝ (fun s : ℝ => b ![x, s, y]) w :=
    (b_diffAt b hb _ (mem_spatialH_triple x w y hy)).comp w hpath
  have hdk : DifferentiableAt ℝ (fun s : ℝ => b ![x, s, y] k) w :=
    differentiableAt_euclidean.1 hd k
  have hval : pairDerivative b 1 ![x, w, y] k = deriv (fun s : ℝ => b ![x, s, y] k) w := by
    show deriv (fun s => b (Function.update ![x, w, y] 1 s) k) (![x, w, y] 1) = _
    simp only [update_one_triple]
    rfl
  rw [hval]; exact hdk.hasDerivAt

/-- The complexified pair field over the horizontal plane at height `y` is real-differentiable. -/
theorem diffAt_B (b : SpatialPoint → PairValue) (hb : PairSmooth b) (y : ℝ) (hy : 0 < y)
    (z : ℂ) :
    DifferentiableAt ℝ (fun ζ : ℂ =>
      (b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ)) z := by
  have hpath : DifferentiableAt ℝ (fun ζ : ℂ => (![ζ.re, ζ.im, y] : SpatialPoint)) z := by
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · simp; exact Complex.reCLM.differentiableAt
    · simp; exact Complex.imCLM.differentiableAt
    · simp
  have hd : DifferentiableAt ℝ (fun ζ : ℂ => b ![ζ.re, ζ.im, y]) z :=
    (b_diffAt b hb _ (mem_spatialH_triple z.re z.im y hy)).comp z hpath
  have h0 : DifferentiableAt ℝ (fun ζ : ℂ => b ![ζ.re, ζ.im, y] 0) z :=
    differentiableAt_euclidean.1 hd 0
  have h1 : DifferentiableAt ℝ (fun ζ : ℂ => b ![ζ.re, ζ.im, y] 1) z :=
    differentiableAt_euclidean.1 hd 1
  have c0 : DifferentiableAt ℝ (fun ζ : ℂ => (b ![ζ.re, ζ.im, y] 0 : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z h0
  have c1 : DifferentiableAt ℝ (fun ζ : ℂ => (b ![ζ.re, ζ.im, y] 1 : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z h1
  exact c0.add (c1.const_mul Complex.I)

/-- Directional derivatives of a real-differentiable `G : ℂ → ℂ` along `1` and `I`. -/
theorem fderiv_one_eq_line (G : ℂ → ℂ) (x w : ℝ)
    (hG : DifferentiableAt ℝ G ((x : ℂ) + Complex.I * (w : ℂ))) :
    fderiv ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) 1 =
      deriv (fun s : ℝ => G ((s : ℂ) + Complex.I * (w : ℂ))) x := by
  have hf : HasDerivAt (fun s : ℝ => (s : ℂ) + Complex.I * (w : ℂ)) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).add_const (Complex.I * (w : ℂ))
  exact ((hG.hasFDerivAt.comp_hasDerivAt x hf).deriv).symm

theorem fderiv_I_eq_line (G : ℂ → ℂ) (x w : ℝ)
    (hG : DifferentiableAt ℝ G ((x : ℂ) + Complex.I * (w : ℂ))) :
    fderiv ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) Complex.I =
      deriv (fun s : ℝ => G ((x : ℂ) + Complex.I * (s : ℂ))) w := by
  have hf : HasDerivAt (fun s : ℝ => (x : ℂ) + Complex.I * (s : ℂ)) Complex.I w := by
    simpa using (((hasDerivAt_id w).ofReal_comp).const_mul Complex.I).const_add (x : ℂ)
  exact ((hG.hasFDerivAt.comp_hasDerivAt w hf).deriv).symm

theorem conj_cutoff_dbar217 (χ : ℂ → ℝ) (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (a y x w : ℝ) (hy : 0 < y)
    (hχ : DifferentiableAt ℝ χ ((x : ℂ) + Complex.I * (w : ℂ))) :
    ((x : ℂ) + Complex.I * (w : ℂ) - (a : ℂ))⁻¹ *
      ((fderiv ℝ (fun ζ : ℂ => (starRingEnd ℂ) ((χ ζ : ℂ) *
            ((b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ))))
            ((x : ℂ) + Complex.I * (w : ℂ)) 1 +
        Complex.I * fderiv ℝ (fun ζ : ℂ => (starRingEnd ℂ) ((χ ζ : ℂ) *
            ((b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ))))
            ((x : ℂ) + Complex.I * (w : ℂ)) Complex.I) / 2) =
    (starRingEnd ℂ)
      ((χ ((x : ℂ) + Complex.I * (w : ℂ)) : ℂ) *
          ((((pairDerivative b 0 ![x, w, y] 0 + pairDerivative b 1 ![x, w, y] 1 : ℂ) +
              Complex.I * (pairDerivative b 0 ![x, w, y] 1 - pairDerivative b 1 ![x, w, y] 0 : ℝ)) / 2) /
            ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ))) +
        ((((deriv (fun s : ℝ => χ ((s : ℂ) + Complex.I * (w : ℂ))) x : ℝ) : ℂ) -
            Complex.I * ((deriv (fun s : ℝ => χ ((x : ℂ) + Complex.I * (s : ℂ))) w : ℝ) : ℂ)) / 2) /
            ((x : ℂ) - Complex.I * (w : ℂ) - (a : ℂ)) *
          ((b ![x, w, y] 0 : ℂ) + Complex.I * (b ![x, w, y] 1 : ℂ))) := by
  set G : ℂ → ℂ := fun ζ : ℂ => (χ ζ : ℂ) *
      ((b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ)) with hGdef
  have hGd : DifferentiableAt ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) :=
    (Complex.ofRealCLM.differentiableAt.comp _ hχ).mul (diffAt_B b hb y hy _)
  -- conjugation commutes with the real Fréchet derivative
  have hstar : ∀ v : ℂ, fderiv ℝ (fun ζ : ℂ => (starRingEnd ℂ) ((χ ζ : ℂ) *
            ((b ![ζ.re, ζ.im, y] 0 : ℂ) + Complex.I * (b ![ζ.re, ζ.im, y] 1 : ℂ))))
            ((x : ℂ) + Complex.I * (w : ℂ)) v =
      (starRingEnd ℂ) (fderiv ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) v) := by
    intro v
    simp only [starRingEnd_apply]
    rw [fderiv_star]
    rfl
  -- line derivatives of the cutoff
  have hfx : DifferentiableAt ℝ (fun s : ℝ => (s : ℂ) + Complex.I * (w : ℂ)) x :=
    (Complex.ofRealCLM.differentiableAt.add_const _)
  have hfw : DifferentiableAt ℝ (fun s : ℝ => (x : ℂ) + Complex.I * (s : ℂ)) w :=
    ((Complex.ofRealCLM.differentiableAt.const_mul Complex.I).const_add _)
  have hχx : HasDerivAt (fun s : ℝ => χ ((s : ℂ) + Complex.I * (w : ℂ)))
      (deriv (fun s : ℝ => χ ((s : ℂ) + Complex.I * (w : ℂ))) x) x :=
    (hχ.comp x hfx).hasDerivAt
  have hχw : HasDerivAt (fun s : ℝ => χ ((x : ℂ) + Complex.I * (s : ℂ)))
      (deriv (fun s : ℝ => χ ((x : ℂ) + Complex.I * (s : ℂ))) w) w :=
    (hχ.comp w hfw).hasDerivAt
  -- G along the two lines
  have hGx : (fun s : ℝ => G ((s : ℂ) + Complex.I * (w : ℂ))) = fun s : ℝ =>
      (χ ((s : ℂ) + Complex.I * (w : ℂ)) : ℂ) *
        ((b ![s, w, y] 0 : ℂ) + Complex.I * (b ![s, w, y] 1 : ℂ)) := by
    funext s; simp [hGdef]
  have hGw : (fun s : ℝ => G ((x : ℂ) + Complex.I * (s : ℂ))) = fun s : ℝ =>
      (χ ((x : ℂ) + Complex.I * (s : ℂ)) : ℂ) *
        ((b ![x, s, y] 0 : ℂ) + Complex.I * (b ![x, s, y] 1 : ℂ)) := by
    funext s; simp [hGdef]
  have hDx := (hχx.ofReal_comp).mul (((hasDerivAt_line0 b hb x w y hy 0).ofReal_comp).add
    (((hasDerivAt_line0 b hb x w y hy 1).ofReal_comp).const_mul Complex.I))
  have hDw := (hχw.ofReal_comp).mul (((hasDerivAt_line1 b hb x w y hy 0).ofReal_comp).add
    (((hasDerivAt_line1 b hb x w y hy 1).ofReal_comp).const_mul Complex.I))
  have h1 : fderiv ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) 1 =
      ((deriv (fun s : ℝ => χ ((s : ℂ) + Complex.I * (w : ℂ))) x : ℝ) : ℂ) *
          ((b ![x, w, y] 0 : ℂ) + Complex.I * (b ![x, w, y] 1 : ℂ)) +
        (χ ((x : ℂ) + Complex.I * (w : ℂ)) : ℂ) *
          ((pairDerivative b 0 ![x, w, y] 0 : ℂ) +
            Complex.I * (pairDerivative b 0 ![x, w, y] 1 : ℂ)) := by
    rw [fderiv_one_eq_line G x w hGd, hGx]; exact hDx.deriv
  have hI : fderiv ℝ G ((x : ℂ) + Complex.I * (w : ℂ)) Complex.I =
      ((deriv (fun s : ℝ => χ ((x : ℂ) + Complex.I * (s : ℂ))) w : ℝ) : ℂ) *
          ((b ![x, w, y] 0 : ℂ) + Complex.I * (b ![x, w, y] 1 : ℂ)) +
        (χ ((x : ℂ) + Complex.I * (w : ℂ)) : ℂ) *
          ((pairDerivative b 1 ![x, w, y] 0 : ℂ) +
            Complex.I * (pairDerivative b 1 ![x, w, y] 1 : ℂ)) := by
    rw [fderiv_I_eq_line G x w hGd, hGw]; exact hDw.deriv
  rw [hstar 1, hstar Complex.I, h1, hI]
  simp only [map_mul, map_div₀, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat, Complex.ofReal_sub]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

end KerRealConjCutoffDbar217

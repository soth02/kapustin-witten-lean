import A4BoundaryPhase

noncomputable section
namespace KWA4BoundaryPhaseDerivative
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWA4BoundaryPhase
open KWStaticKWDerivatives Set

/-- Differentiation of the normalized real and imaginary parts uses a positive
square root, not a locally selected argument or half-angle. -/
theorem normalized_pair_within (f g : ℝ → ℝ) (df dg t : ℝ) (S : Set ℝ)
    (hf : HasDerivWithinAt f df S t) (hg : HasDerivWithinAt g dg S t)
    (hn : 0 < f t^2+g t^2) :
    let R := Real.sqrt (f t^2+g t^2)
    let rate := (f t*dg-g t*df)/(f t^2+g t^2)
    HasDerivWithinAt (fun x => f x/Real.sqrt (f x^2+g x^2))
      (-rate*(g t/R)) S t ∧
    HasDerivWithinAt (fun x => g x/Real.sqrt (f x^2+g x^2))
      (rate*(f t/R)) S t := by
  dsimp only
  let R := Real.sqrt (f t^2+g t^2)
  have hR : R ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  have hs : R^2=f t^2+g t^2 := Real.sq_sqrt hn.le
  have hd := ((hf.pow 2).add (hg.pow 2)).sqrt hn.ne'
  constructor
  · convert hf.div hd hR using 1
    dsimp only
    change -((f t*dg-g t*df)/(f t^2+g t^2))*(g t/R) =
      (df*R-f t*((2*f t^(2-1)*df+2*g t^(2-1)*dg)/(2*R)))/R^2
    rw [←hs]
    field_simp [hR]
    linear_combination (-2*df*R^3)*hs
  · convert hg.div hd hR using 1
    dsimp only
    change ((f t*dg-g t*df)/(f t^2+g t^2))*(f t/R) =
      (dg*R-g t*((2*f t^(2-1)*df+2*g t^(2-1)*dg)/(2*R)))/R^2
    rw [←hs]
    field_simp [hR]
    linear_combination (-2*dg*R^3)*hs

end KWA4BoundaryPhaseDerivative


import PhysicalJetGeometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The actual complex product associated to a finite center list.
All planar derivatives are actual real-parameter derivatives. -/
noncomputable section
namespace KWComplexRootPotential

def factor (c : ℝ × ℝ) (x w : ℝ) : ℂ :=
  ((x-c.1 : ℝ) : ℂ) + Complex.I * ((w-c.2 : ℝ) : ℂ)

def polynomial (centers : List (ℝ × ℝ)) (x w : ℝ) : ℂ :=
  (centers.map (fun c => factor c x w)).prod

def slope : List (ℝ × ℝ) → ℝ → ℝ → ℂ
  | [], _, _ => 0
  | c::cs, x, w => polynomial cs x w + factor c x w * slope cs x w

theorem normSq_factor (c : ℝ × ℝ) (x w : ℝ) :
    Complex.normSq (factor c x w) = (x-c.1)^2+(w-c.2)^2 := by
  simp [factor, Complex.normSq_apply, pow_two]

theorem normSq_polynomial (centers : List (ℝ × ℝ)) (x w : ℝ) :
    Complex.normSq (polynomial centers x w) =
      KWPhysicalJetGeometry.planarPotential centers x w := by
  have h : Complex.normSq (polynomial centers x w) =
      (centers.map (fun c => (x-c.1)^2+(w-c.2)^2)).prod := by
    induction centers with
    | nil => simp [polynomial]
    | cons c cs ih =>
      simp only [polynomial, List.map_cons, List.prod_cons, Complex.normSq_mul] at *
      rw [normSq_factor, ih]
  rw [h, ← Fin.prod_univ_fun_getElem]
  simp [KWPhysicalJetGeometry.planarPotential]

theorem hasDerivAt_factorX (c : ℝ × ℝ) (x w : ℝ) :
    HasDerivAt (fun t => factor c t w) 1 x := by
  simpa [factor] using (((hasDerivAt_id x).sub_const c.1).ofReal_comp.add_const
    (Complex.I * ((w-c.2 : ℝ) : ℂ)))

theorem hasDerivAt_factorW (c : ℝ × ℝ) (x w : ℝ) :
    HasDerivAt (fun t => factor c x t) Complex.I w := by
  simpa [factor] using ((((hasDerivAt_id w).sub_const c.2).ofReal_comp.const_mul
    Complex.I).const_add ((x-c.1 : ℝ) : ℂ))

theorem hasDerivAt_polynomialX (centers : List (ℝ × ℝ)) (x w : ℝ) :
    HasDerivAt (fun t => polynomial centers t w) (slope centers x w) x := by
  induction centers with
  | nil => simpa [polynomial, slope] using hasDerivAt_const x (1 : ℂ)
  | cons c cs ih =>
    simpa [polynomial, slope] using (hasDerivAt_factorX c x w).mul ih

theorem hasDerivAt_polynomialW (centers : List (ℝ × ℝ)) (x w : ℝ) :
    HasDerivAt (fun t => polynomial centers x t) (Complex.I * slope centers x w) w := by
  induction centers with
  | nil => simpa [polynomial, slope] using hasDerivAt_const w (1 : ℂ)
  | cons c cs ih =>
    convert (hasDerivAt_factorW c x w).mul ih using 1
    simp only [polynomial, List.map_cons, List.prod_cons, slope]
    ring

theorem deriv_polynomialX (centers : List (ℝ × ℝ)) (x w : ℝ) :
    deriv (fun t => polynomial centers t w) x = slope centers x w :=
  (hasDerivAt_polynomialX centers x w).deriv

theorem deriv_polynomialW (centers : List (ℝ × ℝ)) (x w : ℝ) :
    deriv (fun t => polynomial centers x t) w = Complex.I * slope centers x w :=
  (hasDerivAt_polynomialW centers x w).deriv

/-- Complex form of the two real Cauchy--Riemann equations. -/
theorem cauchy_riemann (centers : List (ℝ × ℝ)) (x w : ℝ) :
    deriv (fun t => polynomial centers x t) w =
      Complex.I * deriv (fun t => polynomial centers t w) x := by
  rw [deriv_polynomialW, deriv_polynomialX]

theorem real_component_jets (centers : List (ℝ × ℝ)) (x w : ℝ) :
    HasDerivAt (fun t => (polynomial centers t w).re) (slope centers x w).re x ∧
    HasDerivAt (fun t => (polynomial centers t w).im) (slope centers x w).im x ∧
    HasDerivAt (fun t => (polynomial centers x t).re) (-(slope centers x w).im) w ∧
    HasDerivAt (fun t => (polynomial centers x t).im) (slope centers x w).re w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_polynomialX centers x w)
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_polynomialX centers x w)
  · simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_polynomialW centers x w)
  · simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_polynomialW centers x w)

theorem real_cauchy_riemann (centers : List (ℝ × ℝ)) (x w : ℝ) :
    deriv (fun t => (polynomial centers t w).re) x =
      deriv (fun t => (polynomial centers x t).im) w ∧
    deriv (fun t => (polynomial centers x t).re) w =
      -deriv (fun t => (polynomial centers t w).im) x := by
  obtain ⟨hxR, hxI, hwR, hwI⟩ := real_component_jets centers x w
  rw [hxR.deriv, hxI.deriv, hwR.deriv, hwI.deriv]
  exact ⟨rfl, rfl⟩

#print axioms normSq_polynomial
#print axioms hasDerivAt_polynomialX
#print axioms hasDerivAt_polynomialW
#print axioms cauchy_riemann
#print axioms real_component_jets
#print axioms real_cauchy_riemann
end KWComplexRootPotential

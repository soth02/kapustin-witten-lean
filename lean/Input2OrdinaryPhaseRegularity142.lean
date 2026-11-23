import Input2OrdinaryBackgroundLimit139
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
open Set
namespace Input2OrdinaryPhaseRegularity142

open Filter
open scoped Topology

/-- Literal real part of the two-root polynomial at the spacetime point
`![0, x 0, x 1, 0]` (spatial `x 0, x 1` are the planar coordinates). -/
theorem Pr_spatial (d : KWTargetApproximation.Data) (x : Fin 3 → ℝ) :
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] = x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2 := by
  simp [KWTargetApproximation.Pr, KWTargetApproximation.roots,
    KWScalarCoordinateBridge.polyRe, KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor]
  ring

/-- Literal imaginary part of the two-root polynomial at `![0, x 0, x 1, 0]`. -/
theorem Pi_spatial (d : KWTargetApproximation.Data) (x : Fin 3 → ℝ) :
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] = 2 * x 0 * x 1 := by
  simp [KWTargetApproximation.Pi, KWTargetApproximation.roots,
    KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
    KWComplexRootPotential.factor]
  ring

/-- The boundary modulus at `![0, x 0, x 1]` is the square root of the literal
polynomial radicand. -/
theorem B_spatial (d : KWTargetApproximation.Data) (x : Fin 3 → ℝ) :
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1] =
      Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) := by
  have h1 : KWTargetApproximation.extendPoint ![0, x 0, x 1] 0 = ![0, x 0, x 1, 0] := by
    ext i
    fin_cases i <;> rfl
  rw [KWTargetApproximation.boundaryModulus, h1, Pr_spatial, Pi_spatial]

/-- Calculus core, stated for any functions equal to the literal formulas. -/
theorem phase_core (a : ℝ) (B c s : (Fin 3 → ℝ) → ℝ)
    (hB : B = fun x => Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2))
    (hc : c = fun x => (x 0 ^ 2 - x 1 ^ 2 - a ^ 2) / B x)
    (hs : s = fun x => (2 * x 0 * x 1) / B x) :
    (∀ x : Fin 3 → ℝ, 0 < B x →
      ContDiffAt ℝ 2 c x ∧ ContDiffAt ℝ 2 s x ∧
      c x ^ 2 + s x ^ 2 = 1 ∧
      (∀ v : Fin 3 → ℝ,
        c x * (fderiv ℝ c x v) + s x * (fderiv ℝ s x v) = 0) ∧
      fderiv ℝ c x (Pi.single (2 : Fin 3) 1) = 0 ∧
      fderiv ℝ s x (Pi.single (2 : Fin 3) 1) = 0) ∧
    (∀ K : Set (Fin 3 → ℝ), IsCompact K →
      (∀ x ∈ K, 0 < B x) →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K,
        ‖fderiv ℝ c x‖ ≤ L ∧ ‖fderiv ℝ s x‖ ≤ L) := by
  -- polynomial pieces
  have hpr : ContDiff ℝ 2 (fun x : Fin 3 → ℝ => x 0 ^ 2 - x 1 ^ 2 - a ^ 2) :=
    (((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).sub
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).sub contDiff_const
  have hpi : ContDiff ℝ 2 (fun x : Fin 3 → ℝ => 2 * x 0 * x 1) :=
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 3))).mul
      (contDiff_apply ℝ ℝ (1 : Fin 3))
  have hQ : ContDiff ℝ 2 (fun x : Fin 3 → ℝ =>
      (x 0 ^ 2 - x 1 ^ 2 - a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) :=
    (hpr.pow 2).add (hpi.pow 2)
  have hBx : ∀ x, B x = Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) :=
    fun x => by rw [hB]
  have hcx : ∀ x, c x = (x 0 ^ 2 - x 1 ^ 2 - a ^ 2) / B x := fun x => by rw [hc]
  have hsx : ∀ x, s x = (2 * x 0 * x 1) / B x := fun x => by rw [hs]
  have hQpos : ∀ x, 0 < B x → 0 < (x 0 ^ 2 - x 1 ^ 2 - a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2 :=
    fun x hx => Real.sqrt_pos.mp (by rw [← hBx]; exact hx)
  have hBcd : ∀ x, 0 < B x → ContDiffAt ℝ 2 B x := by
    intro x hx
    rw [hB]
    exact hQ.contDiffAt.sqrt (hQpos x hx).ne'
  have hcd : ∀ x, 0 < B x → ContDiffAt ℝ 2 c x := by
    intro x hx
    rw [hc]
    exact hpr.contDiffAt.div (hBcd x hx) hx.ne'
  have hsd : ∀ x, 0 < B x → ContDiffAt ℝ 2 s x := by
    intro x hx
    rw [hs]
    exact hpi.contDiffAt.div (hBcd x hx) hx.ne'
  have hcirc : ∀ x, 0 < B x → c x ^ 2 + s x ^ 2 = 1 := by
    intro x hx
    have hB2 : B x ^ 2 = (x 0 ^ 2 - x 1 ^ 2 - a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2 := by
      rw [hBx]
      exact Real.sq_sqrt (hQpos x hx).le
    have hne : B x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
    rw [hcx, hsx, div_pow, div_pow, ← add_div, ← hB2, div_self hne]
  have hBcont : Continuous B := by
    rw [hB]
    exact hQ.continuous.sqrt
  have hUopen : IsOpen {x : Fin 3 → ℝ | 0 < B x} := isOpen_lt continuous_const hBcont
  -- `c` and `s` read only the planar coordinates
  have hdep : ∀ y z : Fin 3 → ℝ, y 0 = z 0 → y 1 = z 1 → c y = c z ∧ s y = s z := by
    intro y z h0 h1
    refine ⟨?_, ?_⟩
    · rw [hcx, hcx, hBx, hBx, h0, h1]
    · rw [hsx, hsx, hBx, hBx, h0, h1]
  -- the height line through `x`
  have hline : ∀ x : Fin 3 → ℝ,
      HasDerivAt (fun t : ℝ => x + t • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ))
        (Pi.single (2 : Fin 3) (1 : ℝ)) 0 := by
    intro x
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)).const_add x
  have hlineval : ∀ (x : Fin 3 → ℝ) (t : ℝ),
      (x + t • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) 0 = x 0 ∧
      (x + t • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) 1 = x 1 := by
    intro x t
    simp [Pi.single_apply]
  have hnormal : ∀ (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ), DifferentiableAt ℝ f x →
      (∀ t : ℝ, f (x + t • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) = f x) →
      fderiv ℝ f x (Pi.single (2 : Fin 3) 1) = 0 := by
    intro f x hf hconst
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline x) (by simp)
    have hfun : (f ∘ fun t : ℝ => x + t • (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ)) =
        fun _ => f x := by
      funext t
      exact hconst t
    rw [hfun] at hcomp
    exact hcomp.unique (hasDerivAt_const 0 (f x))
  refine ⟨?_, ?_⟩
  · intro x hx
    have hcdiff : DifferentiableAt ℝ c x := (hcd x hx).differentiableAt (by norm_num)
    have hsdiff : DifferentiableAt ℝ s x := (hsd x hx).differentiableAt (by norm_num)
    refine ⟨hcd x hx, hsd x hx, hcirc x hx, ?_, ?_, ?_⟩
    · intro v
      have hev : (fun _ : Fin 3 → ℝ => (1 : ℝ)) =ᶠ[𝓝 x]
          (fun y => c y * c y + s y * s y) := by
        filter_upwards [hUopen.mem_nhds hx] with y hy
        have := hcirc y hy
        rw [← this]
        ring
      have hd := ((hcdiff.hasFDerivAt.mul hcdiff.hasFDerivAt).add
        (hsdiff.hasFDerivAt.mul hsdiff.hasFDerivAt)).congr_of_eventuallyEq hev
      have huniq := (hasFDerivAt_const (1 : ℝ) x).unique hd
      have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v) huniq
      simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] at hv
      linarith
    · exact hnormal c x hcdiff fun t =>
        (hdep _ _ (hlineval x t).1 (hlineval x t).2).1
    · exact hnormal s x hsdiff fun t =>
        (hdep _ _ (hlineval x t).1 (hlineval x t).2).2
  · intro K hK hKB
    have hKU : K ⊆ {x : Fin 3 → ℝ | 0 < B x} := fun x hx => hKB x hx
    have hcOn : ContDiffOn ℝ 2 c {x : Fin 3 → ℝ | 0 < B x} :=
      fun x hx => (hcd x hx).contDiffWithinAt
    have hsOn : ContDiffOn ℝ 2 s {x : Fin 3 → ℝ | 0 < B x} :=
      fun x hx => (hsd x hx).contDiffWithinAt
    have hcf := (hcOn.continuousOn_fderiv_of_isOpen hUopen (by norm_num)).mono hKU
    have hsf := (hsOn.continuousOn_fderiv_of_isOpen hUopen (by norm_num)).mono hKU
    obtain ⟨Cc, hCc⟩ := hK.exists_bound_of_continuousOn hcf
    obtain ⟨Cs, hCs⟩ := hK.exists_bound_of_continuousOn hsf
    refine ⟨max (max Cc Cs) 0, le_max_right _ _, fun x hx => ⟨?_, ?_⟩⟩
    · exact (hCc x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hCs x hx).trans ((le_max_right _ _).trans (le_max_left _ _))

theorem ordinary_phase_regularity (d : KWTargetApproximation.Data) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  (∀ x : Fin 3 → ℝ, 0 < B x →
    ContDiffAt ℝ 2 c x ∧ ContDiffAt ℝ 2 s x ∧
    c x ^ 2 + s x ^ 2 = 1 ∧
    (∀ v : Fin 3 → ℝ,
      c x * (fderiv ℝ c x v) + s x * (fderiv ℝ s x v) = 0) ∧
    fderiv ℝ c x (Pi.single (2 : Fin 3) 1) = 0 ∧
    fderiv ℝ s x (Pi.single (2 : Fin 3) 1) = 0) ∧
  (∀ K : Set (Fin 3 → ℝ), IsCompact K →
    (∀ x ∈ K, 0 < B x) →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K,
      ‖fderiv ℝ c x‖ ≤ L ∧ ‖fderiv ℝ s x‖ ≤ L) := by
  intro B c s
  refine phase_core d.a B c s ?_ ?_ ?_
  · funext x
    exact B_spatial d x
  · funext x
    show KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x = _
    rw [Pr_spatial]
  · funext x
    show KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x = _
    rw [Pi_spatial]

end Input2OrdinaryPhaseRegularity142

import GIn337

/-! Job kernel-root-hgrad-gin-lean-337: shrink of `CALC337` (GIn337.lean:49). The regularity and
gradient-splitting conjuncts are proved from `ScalarData d` (ScalarSmooth only; MinimumTarget.lean:15-16)
and smoothness of `u₂ = log(y(x²+w²) + 4y³/3)` on `y > 0`. What remains is the named Prop `LAP337 d`:
the `y²`-weighted Laplacian ball bound (299 Steps 1-3, 7). -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGIn337
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313

theorem ball34_pos (p q : Point) (hy : 0 < p 3) (hq : sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2) :
    0 < q 3 := by
  unfold sdist2 at hq
  have h3 : (q 3 - p 3) ^ 2 < (3 * (p 3 / 2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2)]
  have h3' : |q 3 - p 3| < 3 * (p 3 / 2) / 2 := by
    have := sq_lt_sq.1 h3; rwa [abs_of_pos (by positivity : (0:ℝ) < 3 * (p 3 / 2) / 2)] at this
  linarith [neg_abs_le (q 3 - p 3)]

/-- Regularity conjunct of `CALC337` (299 Steps 1-2, smoothness part). -/
theorem hdiff_contDiffOn (d : Data) (hSD : ScalarData d) (p : Point) (hy : 0 < p 3) :
    ContDiffOn ℝ 2 (hdiff d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} := by
  have c : ∀ i : Fin 4, ContDiff ℝ 2 (fun q : Point => q i) := fun i => contDiff_pi.1 contDiff_id i
  have hmap : ContDiff ℝ 2 (fun q : Point => ((q 1, q 2, q 3) : ℝ × ℝ × ℝ)) :=
    (c 1).prodMk ((c 2).prodMk (c 3))
  have hS : ContDiffOn ℝ 2 d.scalar KWMinimumTarget.scalarHalfSpace :=
    hSD.1.of_le (WithTop.coe_le_coe.2 le_top)
  have hU : ContDiffOn ℝ 2 (U d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} :=
    hS.comp hmap.contDiffOn (fun q hq => (ball34_pos p q hy hq : 0 < q 3))
  have hpoly : ContDiff ℝ 2 (fun q : Point => q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) :=
    ((c 3).mul (((c 1).pow 2).add ((c 2).pow 2))).add ((contDiff_const.mul ((c 3).pow 3)).div_const 3)
  have hu : ContDiffOn ℝ 2 u2pt {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} :=
    hpoly.contDiffOn.log (fun q hq => by
      have := ball34_pos p q hy hq; positivity)
  exact hU.sub hu

theorem sball_open (p : Point) : IsOpen {q : Point | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} := by
  have c : ∀ i : Fin 4, ContDiff ℝ 2 (fun q : Point => q i) := fun i => contDiff_pi.1 contDiff_id i
  have hs : ContDiff ℝ 2 (fun q : Point => sdist2 p q) :=
    ((((c 1).sub contDiff_const).pow 2).add (((c 2).sub contDiff_const).pow 2)).add
      (((c 3).sub contDiff_const).pow 2)
  exact isOpen_lt hs.continuous continuous_const

theorem mem_sball (p : Point) (hy : 0 < p 3) : p ∈ {q : Point | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} := by
  show sdist2 p p < _
  have h : 0 < (3 * (p 3 / 2) / 2) ^ 2 := by positivity
  unfold sdist2; simp only [sub_self]; linarith

theorem update_contDiff (p : Point) (ax : Fin 4) : ContDiff ℝ 2 (fun s : ℝ => Function.update p ax s) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases h : i = ax
  · subst h; simp only [Function.update_self]; exact contDiff_id
  · simp only [Function.update_of_ne h]; exact contDiff_const

theorem slice_diff (f : Point → ℝ) (p : Point) (hy : 0 < p 3)
    (hf : ContDiffOn ℝ 2 f {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2}) (ax : Fin 4) :
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice f p ax) (p ax) := by
  have hfa : DifferentiableAt ℝ f (Function.update p ax (p ax)) := by
    rw [Function.update_eq_self]
    exact (hf.contDiffAt ((sball_open p).mem_nhds (mem_sball p hy))).differentiableAt (by norm_num)
  exact hfa.comp (p ax) ((update_contDiff p ax).differentiable (by norm_num) (p ax))

theorem U_contDiffOn (d : Data) (hSD : ScalarData d) (p : Point) (hy : 0 < p 3) :
    ContDiffOn ℝ 2 (U d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} := by
  have c : ∀ i : Fin 4, ContDiff ℝ 2 (fun q : Point => q i) := fun i => contDiff_pi.1 contDiff_id i
  have hmap : ContDiff ℝ 2 (fun q : Point => ((q 1, q 2, q 3) : ℝ × ℝ × ℝ)) :=
    (c 1).prodMk ((c 2).prodMk (c 3))
  have hS : ContDiffOn ℝ 2 d.scalar KWMinimumTarget.scalarHalfSpace :=
    hSD.1.of_le (WithTop.coe_le_coe.2 le_top)
  exact hS.comp hmap.contDiffOn (fun q hq => (ball34_pos p q hy hq : 0 < q 3))

theorem u2pt_contDiffOn (p : Point) (hy : 0 < p 3) :
    ContDiffOn ℝ 2 u2pt {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} := by
  have c : ∀ i : Fin 4, ContDiff ℝ 2 (fun q : Point => q i) := fun i => contDiff_pi.1 contDiff_id i
  have hpoly : ContDiff ℝ 2 (fun q : Point => q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) :=
    ((c 3).mul (((c 1).pow 2).add ((c 2).pow 2))).add ((contDiff_const.mul ((c 3).pow 3)).div_const 3)
  exact hpoly.contDiffOn.log (fun q hq => by have := ball34_pos p q hy hq; positivity)

/-- Gradient-splitting conjunct of `CALC337` (299 Step 0-1 reading of `dG`). -/
theorem hdiff_split (d : Data) (hSD : ScalarData d) (p : Point) (hy : 0 < p 3) (j : Fin 3) :
    dG d p j = KWStaticKWReconstruction.gradient (hdiff d) j p := by
  have h1 := slice_diff (U d) p hy (U_contDiffOn d hSD p hy) j.succ
  have h2 := slice_diff u2pt p hy (u2pt_contDiffOn p hy) j.succ
  show _ = deriv (fun s => KWStaticKWDerivatives.slice (U d) p j.succ s
      - KWStaticKWDerivatives.slice u2pt p j.succ s) (p j.succ)
  rw [deriv_sub h1 h2]
  rfl

/-- The one further named calculus Prop after the shrink: 299 Steps 1-3, 7 (weighted Laplacian bound). -/
def LAP337 (d : Data) : Prop :=
  ScalarData d → ∀ R₀ A : ℝ, 4 * d.a ≤ R₀ → 0 ≤ A →
    (∀ q : Point, 0 < q 3 → R₀ ≤ radp q → |hdiff d q| ≤ A * R₀ / radp q) →
    ∃ C2 : ℝ, ∀ p : Point, 0 < p 3 → 2 * R₀ ≤ radp p →
      ∀ q, sdist2 p q ≤ (p 3 / 2) ^ 2 → p 3 ^ 2 * |lap (hdiff d) q| ≤ C2 * rate d (2 * R₀) p

theorem calc_of_lap (d : Data) (hL : LAP337 d) : CALC337 d := by
  intro hSD R₀ A h4 hA hpt
  obtain ⟨C2, hC2⟩ := hL hSD R₀ A h4 hA hpt
  exact ⟨C2, fun p hy hr => ⟨hdiff_contDiffOn d hSD p hy, fun j => hdiff_split d hSD p hy j,
    hC2 p hy hr⟩⟩

/-- Card (b), modulo the one named calculus Prop `LAP337 d`. -/
theorem gin_of_lap (d : Data) (hL : LAP337 d) : GIn d := gin_of_calc d (calc_of_lap d hL)

/-- Card (b)+(c): `HGRAD d` from the guards, `GT231`, `LAP337 d` and the `AMP d` binder. -/
theorem hgrad_of_lap (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d)
    (hGT : GT231) (hL : LAP337 d) (hAMP : AMP d) : HGRAD d :=
  hgrad_of_gin d hV hSD hSE hGT (gin_of_lap d hL) hAMP

/-- Consumer: `tailDecay_of_hgrad_core` (HGrad289.lean:183). -/
theorem tailDecay_of_lap (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d)
    (hGT : GT231) (hL : LAP337 d) (hAMP : AMP d) : TailDecay d :=
  tailDecay_of_hgrad_core d (hgrad_of_lap d hV hSD hSE hGT hL hAMP)

end KWHGradGIn337

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-! Job 422, part (b): the abstract one-dimensional single-seam limit lemma.
A function is glued at one seam point `s` from a left piece (used on `x ≤ s`) and a right piece
(used on `s < x`). If every glued `f_n` has matching values and matching one-sided derivatives at the
seam, and the pieces and their derivatives converge (the derivatives uniformly on each closed side),
the glued limit is differentiable on the whole interval, seam included.
The analytic step is Mathlib `hasDerivAt_of_tendstoUniformlyOn` on the open interval `Ioo a b`. -/
noncomputable section
open Set Filter Topology

namespace KWSeam422

/-- Glue a left piece (on `x ≤ s`) and a right piece (on `s < x`) at the seam point `s`. -/
def glue (s : ℝ) (uL uR : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ s then uL x else uR x

/-- Seam step: matching values and matching one-sided derivatives give a two-sided derivative. -/
theorem glue_hasDerivAt_seam {s d : ℝ} {uL uR : ℝ → ℝ} (hval : uL s = uR s)
    (hL : HasDerivWithinAt uL d (Iic s) s) (hR : HasDerivWithinAt uR d (Ici s) s) :
    HasDerivAt (glue s uL uR) d s := by
  have h1 : HasDerivWithinAt (glue s uL uR) d (Iic s) s :=
    hL.congr (fun x hx => by simp [glue, show x ≤ s from hx]) (by simp [glue])
  have h2 : HasDerivWithinAt (glue s uL uR) d (Ici s) s := by
    refine hR.congr (fun x hx => ?_) (by simp [glue, hval])
    simp only [glue]
    split_ifs with h
    · have hxs : x = s := le_antisymm h hx
      rw [hxs]; exact hval
    · rfl
  have h3 := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

theorem glue_hasDerivAt_left {s x d : ℝ} {uL uR : ℝ → ℝ} (hx : x < s) (h : HasDerivAt uL d x) :
    HasDerivAt (glue s uL uR) d x :=
  h.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => by simp [glue, le_of_lt (show y < s from hy)])

theorem glue_hasDerivAt_right {s x d : ℝ} {uL uR : ℝ → ℝ} (hx : s < x) (h : HasDerivAt uR d x) :
    HasDerivAt (glue s uL uR) d x :=
  h.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by simp [glue, not_le.mpr (show s < y from hy)])

/-- **(b) One-dimensional single-seam limit lemma.** -/
theorem seam_limit_1d {a b s : ℝ} (uL uR uL' uR' : ℕ → ℝ → ℝ) (gL gR gL' gR' : ℝ → ℝ)
    (hL : ∀ n, ∀ x ∈ Ioo a s, HasDerivAt (uL n) (uL' n x) x)
    (hR : ∀ n, ∀ x ∈ Ioo s b, HasDerivAt (uR n) (uR' n x) x)
    (hLs : ∀ n, HasDerivWithinAt (uL n) (uL' n s) (Iic s) s)
    (hRs : ∀ n, HasDerivWithinAt (uR n) (uR' n s) (Ici s) s)
    (hval : ∀ n, uL n s = uR n s)
    (hder : ∀ n, uL' n s = uR' n s)
    (hcL : ∀ x ∈ Ioc a s, Tendsto (fun n => uL n x) atTop (𝓝 (gL x)))
    (hcR : ∀ x ∈ Ico s b, Tendsto (fun n => uR n x) atTop (𝓝 (gR x)))
    (huL : TendstoUniformlyOn uL' gL' atTop (Ioc a s))
    (huR : TendstoUniformlyOn uR' gR' atTop (Ico s b)) :
    ∀ x ∈ Ioo a b, HasDerivAt (glue s gL gR) (glue s gL' gR' x) x := by
  intro x hx
  have hderiv : ∀ n, ∀ y ∈ Ioo a b,
      HasDerivAt (glue s (uL n) (uR n)) (glue s (uL' n) (uR' n) y) y := by
    intro n y hy
    rcases lt_trichotomy y s with h | h | h
    · have e : glue s (uL' n) (uR' n) y = uL' n y := by simp [glue, le_of_lt h]
      rw [e]; exact glue_hasDerivAt_left h (hL n y ⟨hy.1, h⟩)
    · subst h
      have e : glue y (uL' n) (uR' n) y = uL' n y := by simp [glue]
      rw [e]; exact glue_hasDerivAt_seam (hval n) (hLs n) (by rw [hder n]; exact hRs n)
    · have e : glue s (uL' n) (uR' n) y = uR' n y := by simp [glue, not_le.mpr h]
      rw [e]; exact glue_hasDerivAt_right h (hR n y ⟨h, hy.2⟩)
  have hU : TendstoUniformlyOn (fun n => glue s (uL' n) (uR' n)) (glue s gL' gR') atTop (Ioo a b) := by
    rw [Metric.tendstoUniformlyOn_iff] at huL huR ⊢
    intro ε hε
    filter_upwards [huL ε hε, huR ε hε] with n h1 h2 y hy
    by_cases hys : y ≤ s
    · simpa [glue, hys] using h1 y ⟨hy.1, hys⟩
    · simpa [glue, hys] using h2 y ⟨le_of_lt (not_le.mp hys), hy.2⟩
  have hP : ∀ y ∈ Ioo a b, Tendsto (fun n => glue s (uL n) (uR n) y) atTop (𝓝 (glue s gL gR y)) := by
    intro y hy
    by_cases hys : y ≤ s
    · simpa [glue, hys] using hcL y ⟨hy.1, hys⟩
    · simpa [glue, hys] using hcR y ⟨le_of_lt (not_le.mp hys), hy.2⟩
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hU (Eventually.of_forall hderiv) hP hx

/-- Seam corollary: the glued limit is differentiable at the seam point itself. -/
theorem seam_limit_1d_at_seam {a b s : ℝ} (hs : s ∈ Ioo a b) (uL uR uL' uR' : ℕ → ℝ → ℝ)
    (gL gR gL' gR' : ℝ → ℝ)
    (hL : ∀ n, ∀ x ∈ Ioo a s, HasDerivAt (uL n) (uL' n x) x)
    (hR : ∀ n, ∀ x ∈ Ioo s b, HasDerivAt (uR n) (uR' n x) x)
    (hLs : ∀ n, HasDerivWithinAt (uL n) (uL' n s) (Iic s) s)
    (hRs : ∀ n, HasDerivWithinAt (uR n) (uR' n s) (Ici s) s)
    (hval : ∀ n, uL n s = uR n s) (hder : ∀ n, uL' n s = uR' n s)
    (hcL : ∀ x ∈ Ioc a s, Tendsto (fun n => uL n x) atTop (𝓝 (gL x)))
    (hcR : ∀ x ∈ Ico s b, Tendsto (fun n => uR n x) atTop (𝓝 (gR x)))
    (huL : TendstoUniformlyOn uL' gL' atTop (Ioc a s))
    (huR : TendstoUniformlyOn uR' gR' atTop (Ico s b)) :
    DifferentiableAt ℝ (glue s gL gR) s :=
  (seam_limit_1d uL uR uL' uR' gL gR gL' gR' hL hR hLs hRs hval hder hcL hcR huL huR s hs).differentiableAt

end KWSeam422

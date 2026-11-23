import Input3FibreMass

open MeasureTheory Filter Set Input3PhysicalMass
open scoped Topology Interval
set_option autoImplicit false
noncomputable section
namespace Input3ZeroProfile

private theorem lower_deriv {a : ℕ} (ha : a=1 ∨ a=2) {s y : ℝ} (hs : 0<s) (hy : 0<y)
    {u : ℝ → ℂ} {g : ℂ} (hd : HasDerivAt u ((s:ℂ)⁻¹ * (g-(a:ℂ)*u s)) s) :
    HasDerivAt (fun t : ℝ => ((t/y:ℝ):ℂ)^a * u t) ((low y s a : ℂ)*g) s := by
  have hw := (((hasDerivAt_id s).div_const y).pow a).ofReal_comp
  simp only [Complex.ofReal_pow] at hw
  have h := hw.mul hd
  convert h using 1
  rcases ha with h|h <;> subst a <;> simp [low] <;>
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne',Complex.ofReal_ne_zero.mpr hy.ne'] <;> ring

private theorem upper_deriv {a : ℕ} (ha : a=1 ∨ a=2) {s y : ℝ} (hs : 0<s)
    {u : ℝ → ℂ} {g : ℂ} (hd : HasDerivAt u ((s:ℂ)⁻¹ * (g+(a:ℂ)*u s)) s) :
    HasDerivAt (fun t : ℝ => ((y/t:ℝ):ℂ)^a * u t) ((high y s a : ℂ)*g) s := by
  have hw := (((hasDerivAt_const s y).div (hasDerivAt_id s) hs.ne').pow a).ofReal_comp
  simp only [Complex.ofReal_pow] at hw
  have h := hw.mul hd
  convert h using 1
  rcases ha with h|h <;> subst a <;> simp [high] <;>
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne'] <;> ring

/-- The zero-frequency lower branch recovers each negative eigencoordinate.
The original endpoint condition here is boundedness, with no prescribed
boundary value for the profile at zero. -/
theorem negative {a : ℕ} (ha : a=1 ∨ a=2) {y : ℝ} (hy : 0<y) (hy4 : y<4)
    (u g : ℝ → ℂ)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, HasDerivAt u ((s:ℂ)⁻¹ * (g s-(a:ℂ)*u s)) s)
    (hu : ∃ C : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖u s‖ ≤ C)
    (hi : IntervalIntegrable (fun s => (low y s a : ℂ) * g s) volume 0 y) :
    (∫ s in (0:ℝ)..y, (low y s a : ℂ) * g s) = u y := by
  obtain ⟨C,hC⟩ := hu
  let w (s : ℝ) : ℂ := ((s/y:ℝ):ℂ)^a
  have hw : Continuous w := ((Complex.continuous_ofReal.comp (continuous_id.div_const y)).pow a)
  have hzero : w 0 = 0 := by rcases ha with h|h <;> simp [w,h]
  have hl : Tendsto (fun s => w s * u s) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
      (by simpa [hzero] using ((hw.norm.tendsto 0).mono_left nhdsWithin_le_nhds).mul_const C)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<4)] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC s hs) (norm_nonneg _)
  have hc := ((hw.continuousAt (x := y)).mul (hd y ⟨hy,hy4⟩).continuousAt).continuousWithinAt
    (s := Iio y)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy
    (fun s hs => lower_deriv ha hs.1 hy (hd s ⟨hs.1,hs.2.trans hy4⟩)) hi hl hc
  simpa [w,hy.ne'] using he

/-- The upper branch has a minus sign fixed by the projected upper trace. -/
theorem positive {a : ℕ} (ha : a=1 ∨ a=2) {y : ℝ} (hy : 0<y) (hy4 : y<4)
    (u g : ℝ → ℂ)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, HasDerivAt u ((s:ℂ)⁻¹ * (g s+(a:ℂ)*u s)) s)
    (h4 : Tendsto u (𝓝[<] 4) (𝓝 0))
    (hi : IntervalIntegrable (fun s => (high y s a : ℂ) * g s) volume y 4) :
    -(∫ s in y..4, (high y s a : ℂ) * g s) = u y := by
  let w (s : ℝ) : ℂ := ((y/s:ℝ):ℂ)^a
  have hw {s : ℝ} (hs:s≠0) : ContinuousAt w s :=
    ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div continuousAt_id hs)).pow a)
  have hl := ((hw hy.ne').mul (hd y ⟨hy,hy4⟩).continuousAt).continuousWithinAt (s := Ioi y)
  have hr : Tendsto (fun s => w s * u s) (𝓝[<] 4) (𝓝 0) := by
    simpa using ((hw (s:=4) (by norm_num)).continuousWithinAt.tendsto.mul h4)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy4
    (fun s hs => upper_deriv ha (hy.trans hs.1) (hd s ⟨hy.trans hs.1,hs.2⟩)) hi hl hr
  simpa [w,hy.ne'] using congrArg Neg.neg he

end Input3ZeroProfile

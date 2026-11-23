import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-! Job 435, parts (b)-(c): the multi-dimensional seam step, generic.
A derivative bound OFF a seam set `S` propagates to points ON `S`, provided every point sees a dense set of
directions along which it leaves `S` immediately ("good directions"). Proof: a ray version of 422's
`deriv_bound_at_seam` (vector-valued, via the mean value inequality with the bound needed only on `Ico`),
then density of good directions plus closedness of `{v | ‖L v‖ ≤ C‖v‖}`. Faces, edges and corners of a
coordinate seam grid are covered at once by `grid_good` (every direction with all coordinates nonzero is good).
No convexity of the domain is used. -/
noncomputable section
open Set Filter Topology

namespace KWSeam435

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directions along which `x` leaves `S` at once. -/
def GoodDir (S : Set E) (x : E) : Set E := {v | ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • v ∉ S}

/-- Ray bound: a directional-derivative bound on an open ray segment propagates to its base point. -/
theorem ray_bound {h : E → F} {x v : E} {δ C : ℝ} (hδ : 0 < δ)
    (hd : ∀ t ∈ Ico (0:ℝ) δ, DifferentiableAt ℝ h (x + t • v))
    (hb : ∀ t ∈ Ioo (0:ℝ) δ, ‖fderiv ℝ h (x + t • v) v‖ ≤ C) : ‖fderiv ℝ h x v‖ ≤ C := by
  -- the ray map and its derivative
  have hray : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  -- reversed ray on `[-t, 0]`: the bound is needed only on `Ico (-t) 0`, i.e. strictly off the base point
  have hsl : ∀ t ∈ Ioo (0:ℝ) δ, ‖h (x + t • v) - h x‖ ≤ C * t := by
    intro t ht
    let g : ℝ → F := fun s => h (x + (-s) • v)
    have hg : ∀ s ∈ Icc (-t) 0, HasDerivAt g (fderiv ℝ h (x + (-s) • v) (-v)) s := by
      intro s hs
      have hs' : -s ∈ Ico (0:ℝ) δ := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
      have h1 : HasDerivAt (fun r : ℝ => x + (-r) • v) (-v) s := by
        simpa using ((hasDerivAt_neg s).smul_const v).const_add x
      exact (hd (-s) hs').hasFDerivAt.comp_hasDerivAt s h1
    have hbd : ∀ s ∈ Ico (-t) 0, ‖fderiv ℝ h (x + (-s) • v) (-v)‖ ≤ C := by
      intro s hs
      rw [map_neg, norm_neg]
      exact hb (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hg s hs).hasDerivWithinAt) hbd 0
      ⟨by linarith [ht.1], le_refl 0⟩
    simpa [g, norm_sub_rev] using this
  have hw : HasDerivWithinAt (fun s : ℝ => h (x + s • v)) (fderiv ℝ h x v) (Ioi 0) 0 := by
    have h0 : DifferentiableAt ℝ h (x + (0:ℝ) • v) := hd 0 ⟨le_refl 0, hδ⟩
    have := h0.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hray 0)
    simp only [zero_smul, add_zero] at this
    exact this.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)] at hw
  refine le_of_tendsto hw.norm ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  rw [slope_def_module, norm_smul, sub_zero, zero_smul, add_zero, Real.norm_eq_abs,
    abs_inv, abs_of_pos ht.1]
  calc t⁻¹ * ‖h (x + t • v) - h x‖ ≤ t⁻¹ * (C * t) :=
        mul_le_mul_of_nonneg_left (hsl t ht) (inv_nonneg.2 ht.1.le)
    _ = C := by field_simp [ht.1.ne']

/-- **Seam derivative bound** (generic multi-D form of 422 `deriv_bound_at_seam`). -/
theorem fderiv_bound_seam {V S : Set E} (hV : IsOpen V) {h : E → F} (hd : DifferentiableOn ℝ h V)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y ∈ V \ S, ‖fderiv ℝ h y‖ ≤ C)
    {x : E} (hx : x ∈ V) (hgood : Dense (GoodDir S x)) : ‖fderiv ℝ h x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  have hcl : IsClosed {w : E | ‖fderiv ℝ h x w‖ ≤ C * ‖w‖} :=
    isClosed_le (continuous_norm.comp (fderiv ℝ h x).continuous) (continuous_const.mul continuous_norm)
  refine hcl.closure_subset_iff.2 (fun w hw => ?_) (hgood.closure_eq ▸ mem_univ v)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • w ∈ V := by
    have hc : Continuous fun t : ℝ => x + t • w := continuous_const.add (continuous_id.smul continuous_const)
    have : ∀ᶠ t in 𝓝 (0:ℝ), x + t • w ∈ Metric.ball x r :=
      hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds x hr)
    exact nhdsWithin_le_nhds (this.mono fun t ht => hrV ht)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hnear.and hw)
  have hδ' : (0:ℝ) < δ := hδ
  refine ray_bound hδ' (fun t ht => ?_) (fun t ht => ?_)
  · rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · rw [← h0, zero_smul, add_zero]; exact hd.differentiableAt (hV.mem_nhds hx)
    · exact hd.differentiableAt (hV.mem_nhds (hsub ⟨hpos, ht.2⟩).1)
  · obtain ⟨hVt, hSt⟩ := hsub ht
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb _ ⟨hVt, hSt⟩) (norm_nonneg w))

/-- Uniform Cauchy of the derivatives off the seam extends to the seam (multi-D). -/
theorem uniformCauchy_fderiv_extend {V S : Set E} (hV : IsOpen V) (hgood : ∀ x ∈ V, Dense (GoodDir S x))
    (f : ℕ → E → F) (hf : ∀ n, DifferentiableOn ℝ (f n) V)
    (hc : UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop (V \ S)) :
    UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop V := by
  rw [Metric.uniformCauchySeqOn_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (by linarith)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have hdiff : DifferentiableOn ℝ (fun z => f m z - f n z) V := (hf m).sub (hf n)
  have heq : ∀ y ∈ V, fderiv ℝ (fun z => f m z - f n z) y = fderiv ℝ (f m) y - fderiv ℝ (f n) y :=
    fun y hy => fderiv_sub ((hf m).differentiableAt (hV.mem_nhds hy)) ((hf n).differentiableAt (hV.mem_nhds hy))
  have key : ∀ y ∈ V \ S, ‖fderiv ℝ (fun z => f m z - f n z) y‖ ≤ ε / 2 := fun y hy => by
    rw [heq y hy.1, ← dist_eq_norm]; exact le_of_lt (hN m hm n hn y hy)
  have := fderiv_bound_seam hV hdiff (by linarith) key hx (hgood x hx)
  rw [heq x hx, ← dist_eq_norm] at this
  linarith

/-- **Multi-D seam limit lemma** (the off-seam form (b+) in any dimension). -/
theorem seam_limit_md [CompleteSpace F] {V S : Set E} (hV : IsOpen V)
    (hgood : ∀ x ∈ V, Dense (GoodDir S x)) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ n, DifferentiableOn ℝ (f n) V)
    (hc : UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop (V \ S))
    (hfg : ∀ x ∈ V, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fun x => limUnder atTop (fun n => fderiv ℝ (f n) x)) atTop V ∧
      ∀ x ∈ V, HasFDerivAt g (limUnder atTop (fun n => fderiv ℝ (f n) x)) x := by
  have hC := uniformCauchy_fderiv_extend hV hgood f hf hc
  have hpt : ∀ x ∈ V, Tendsto (fun n => fderiv ℝ (f n) x) atTop
      (𝓝 (limUnder atTop (fun n => fderiv ℝ (f n) x))) := fun x hx => (hC.cauchySeq hx).tendsto_limUnder
  have hU := hC.tendstoUniformlyOn_of_tendsto hpt
  refine ⟨hU, fun x hx => hasFDerivAt_of_tendstoUniformlyOn hV hU (fun n y hy => ?_) hfg hx⟩
  exact ((hf n).differentiableAt (hV.mem_nhds hy)).hasFDerivAt

/-- Local form: off-seam uniform Cauchy on a neighbourhood of every point gives locally uniform convergence of
the derivatives on all of `V` (seam included) and differentiability of the limit on `V`. -/
theorem seam_limit_md_local [CompleteSpace F] {V S : Set E}
    (hgood : ∀ x ∈ V, Dense (GoodDir S x)) (f : ℕ → E → F) (g : E → F)
    (hf : ∀ n, DifferentiableOn ℝ (f n) V)
    (hc : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop (W \ S))
    (hfg : ∀ x ∈ V, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoLocallyUniformlyOn (fun n => fderiv ℝ (f n))
        (fun x => limUnder atTop (fun n => fderiv ℝ (f n) x)) atTop V ∧
      DifferentiableOn ℝ g V := by
  have hW : ∀ x ∈ V, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fun x => limUnder atTop (fun n => fderiv ℝ (f n) x)) atTop W ∧
      ∀ y ∈ W, HasFDerivAt g (limUnder atTop (fun n => fderiv ℝ (f n) y)) y := by
    intro x hx
    obtain ⟨W, hWo, hxW, hWV, hcW⟩ := hc x hx
    exact ⟨W, hWo, hxW, hWV, seam_limit_md hWo (fun y hy => hgood y (hWV hy)) f g
      (fun n => (hf n).mono hWV) hcW (fun y hy => hfg y (hWV hy))⟩
  refine ⟨fun u hu x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨W, hWo, hxW, -, hU, -⟩ := hW x hx
    exact ⟨W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hxW), hU u hu⟩
  · obtain ⟨W, -, hxW, -, -, hg⟩ := hW x hx
    exact (hg x hxW).differentiableAt.differentiableWithinAt

/-! ### Coordinate seam grids: faces, edges and corners at once (the generic finite-cover-free lemma). -/

/-- Directions with every coordinate nonzero are dense. -/
theorem dense_allne (n : ℕ) : Dense {v : Fin n → ℝ | ∀ i, v i ≠ 0} := by
  rw [Metric.dense_iff]
  intro w r hr
  refine ⟨fun i => if w i = 0 then r / 2 else w i, ?_, fun i => ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    by_cases h : w i = 0
    · simp only [h, if_true, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
    · simp only [h, if_false, dist_self]; exact hr
  · by_cases h : w i = 0
    · simp only [h, if_true]; linarith
    · simp only [h, if_false]; exact h

/-- Seam grid on `Fin n → ℝ`: coordinate `i` meets seam values `Z i`, each isolated near every real. -/
def Grid {n : ℕ} (Z : Fin n → Set ℝ) : Set (Fin n → ℝ) := {p | ∃ i, p i ∈ Z i}

/-- Isolation: near every real `c` the set `Z` has no point other than possibly `c`. -/
def Isolated (Z : Set ℝ) : Prop := ∀ c : ℝ, ∃ r > 0, ∀ z ∈ Z, |z - c| < r → z = c

/-- **Grid good directions**: at every point (face, edge or corner of the grid), every direction with all
coordinates nonzero leaves the grid at once. -/
theorem grid_good {n : ℕ} (Z : Fin n → Set ℝ) (hZ : ∀ i, Isolated (Z i)) (x : Fin n → ℝ) :
    Dense (GoodDir (Grid Z) x) := by
  refine (dense_allne n).mono fun v hv => ?_
  have hi : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), x i + t * v i ∉ Z i := by
    intro i
    obtain ⟨r, hr, hiso⟩ := hZ i (x i)
    have hvi : 0 < |v i| := abs_pos.2 (hv i)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hvi)] with t ht hmem
    have hlt : |x i + t * v i - x i| < r := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
      calc t * |v i| < r / |v i| * |v i| := mul_lt_mul_of_pos_right ht.2 hvi
        _ = r := div_mul_cancel₀ r hvi.ne'
    have := hiso _ hmem hlt
    have h0 : t * v i = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact (ne_of_gt ht.1) h
    · exact hv i h
  have hall := (eventually_all.2 hi)
  filter_upwards [hall] with t ht ⟨i, hmem⟩
  exact ht i (by simpa using hmem)

/-- Separated seam values are isolated. -/
theorem isolated_of_sep {Z : Set ℝ} {d : ℝ} (hd : 0 < d) (hs : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → d ≤ |z - z'|) :
    Isolated Z := by
  intro c
  by_cases h : ∃ z0 ∈ Z, z0 ≠ c ∧ |z0 - c| < d / 2
  · obtain ⟨z0, hz0, hne, hlt⟩ := h
    refine ⟨|z0 - c|, abs_pos.2 (sub_ne_zero.2 hne), fun z hz hzc => ?_⟩
    have hzz : z = z0 := by
      by_contra hne'
      have := hs z hz z0 hz0 hne'
      have : |z - z0| ≤ |z - c| + |z0 - c| := by
        calc |z - z0| = |(z - c) - (z0 - c)| := by ring_nf
          _ ≤ |z - c| + |z0 - c| := abs_sub _ _
      linarith
    subst hzz; exact absurd hzc (lt_irrefl _)
  · push_neg at h
    exact ⟨d / 2, by linarith, fun z hz hzc => by_contra fun hne => absurd hzc (not_lt.2 (h z hz hne))⟩

/-- **(b) single seam line in 2-D**, as the special case of the grid (seam `x0 = s`, no seam in `x1`). -/
theorem seam_limit_2d_face [CompleteSpace F] {V : Set (Fin 2 → ℝ)} (hV : IsOpen V) (s : ℝ)
    (f : ℕ → (Fin 2 → ℝ) → F) (g : (Fin 2 → ℝ) → F) (hf : ∀ n, DifferentiableOn ℝ (f n) V)
    (hc : UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop (V \ {p | p 0 = s}))
    (hfg : ∀ x ∈ V, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    DifferentiableOn ℝ g V ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fun x => limUnder atTop (fun n => fderiv ℝ (f n) x)) atTop V := by
  let Z : Fin 2 → Set ℝ := fun i => if i = 0 then {s} else ∅
  have hZ : ∀ i, Isolated (Z i) := fun i => isolated_of_sep one_pos fun z hz z' hz' hne => by
    by_cases h : i = 0
    · simp only [Z, h, if_true, mem_singleton_iff] at hz hz'; exact absurd (hz.trans hz'.symm) hne
    · simp [Z, h] at hz
  have hS : Grid Z = {p : Fin 2 → ℝ | p 0 = s} := by
    ext p; constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = 0
      · subst h; simpa [Z] using hi
      · simp [Z, h] at hi
    · intro hp; exact ⟨0, by simpa [Z] using hp⟩
  rw [← hS] at hc
  obtain ⟨hU, hg⟩ := seam_limit_md hV (fun x _ => grid_good Z hZ x) f g hf hc hfg
  exact ⟨fun x hx => (hg x hx).differentiableAt.differentiableWithinAt, hU⟩

end KWSeam435

import Main715J

set_option autoImplicit false
open scoped Topology
namespace KWF405Model150
open KWCoordinateLaplacian KWTargetApproximation KWEnergyStepC3AK083N361

noncomputable def m (d : Data) (j : Fin 2) (q : Point) : ℝ :=
  Real.log ‖zc q + (center d j : ℂ)‖ + Real.log (q.2.2 * Rp (center d j) q)

theorem radius_sq (p : ℝ) (q : Point) :
    (Rp p q)^2 = (q.1-p)^2 + q.2.1^2 + q.2.2^2 := by
  unfold Rp zeta
  rw [Real.sq_sqrt]
  · simp [Complex.normSq_apply, pow_two]
  · exact add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

theorem radius_pos (p : ℝ) (q : Point) (hy : 0 < q.2.2) : 0 < Rp p q := by
  unfold Rp
  apply Real.sqrt_pos.2
  have := Complex.normSq_nonneg (zeta p q)
  nlinarith [sq_pos_of_pos hy]

theorem center_sq (d : Data) (j : Fin 2) : (center d j)^2 = d.a^2 := by
  unfold center
  split <;> ring

theorem other_factor_ne (d : Data) (j : Fin 2) (q : Point)
    (ha : 0 < d.a) (hr : Rp (center d j) q < d.a) :
    zc q + (center d j : ℂ) ≠ 0 := by
  intro h
  have hx := congrArg Complex.re h
  have hw := congrArg Complex.im h
  simp only [zc, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.zero_im, add_zero] at hx hw
  have hp := center_sq d j
  have hsq := radius_sq (center d j) q
  have hR : 0 ≤ Rp (center d j) q := Real.sqrt_nonneg _
  have hsmall : (Rp (center d j) q)^2 < d.a^2 := by nlinarith
  have hx' : q.1 = -center d j := by linarith
  rw [hx', hw] at hsq
  nlinarith [sq_nonneg q.2.2]

theorem model_denominators (d : Data) (hd : ValidData d) (j : Fin 2) (q : Point)
    (hy : 0 < q.2.2) (hr : Rp (center d j) q < d.a) :
    q.2.2 ≠ 0 ∧ 0 < Rp (center d j) q ∧ 0 < ‖zc q + (center d j : ℂ)‖ :=
  ⟨ne_of_gt hy, radius_pos _ _ hy, norm_pos_iff.mpr (other_factor_ne d j q hd.1 hr)⟩

theorem factorization (d : Data) (j : Fin 2) (q : Point)
    (hz : zeta (center d j) q ≠ 0) :
    (zc q ^ 2 - (d.a : ℂ)^2) / zeta (center d j) q =
      zc q + (center d j : ℂ) := by
  have hp : (center d j : ℂ)^2 = (d.a : ℂ)^2 := by
    exact_mod_cast center_sq d j
  have he : zeta (center d j) q = zc q - (center d j : ℂ) := by
    apply Complex.ext <;> simp [zeta, zc]
  apply (div_eq_iff hz).2
  rw [he, ← hp]
  ring

theorem planar_log_factorization (d : Data) (j : Fin 2) (q : Point)
    (hz : zeta (center d j) q ≠ 0) :
    Real.log ‖(zc q ^ 2 - (d.a : ℂ)^2) / zeta (center d j) q‖ =
      Real.log ‖zc q + (center d j : ℂ)‖ := by
  rw [factorization d j q hz]

/-- A reusable calculus lemma; its local jets are proved at each application. -/
theorem weighted_log_jets (f g : ℝ → ℝ) (t k v : ℝ)
    (hl : ∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s ∧ f s ≠ 0)
    (hg : HasDerivAt g v t) :
    SliceRegular1 (fun s => k * Real.log (f s)) t ∧
    deriv (deriv (fun s => k * Real.log (f s))) t =
      k * ((v * f t - (g t)^2) / (f t)^2) := by
  have he : deriv (fun s => k * Real.log (f s)) =ᶠ[𝓝 t]
      (fun s => k * deriv (fun u => Real.log (f u)) s) := by
    filter_upwards [hl] with s hs
    exact deriv_const_mul k (hs.1.log hs.2).differentiableAt
  have hd := ((KWLogResidual.hasDerivAt_deriv_log f g t v hl hg).const_mul k).congr_of_eventuallyEq he
  exact ⟨⟨hl.mono (fun s hs => ((hs.1.log hs.2).const_mul k).differentiableAt),
    hd.differentiableAt⟩, hd.deriv⟩

theorem quadratic_log (a b c k t : ℝ) (h : a*t^2+b*t+c ≠ 0) :
    SliceRegular1 (fun s : ℝ => k * Real.log (a*s^2+b*s+c)) t ∧
    deriv (deriv (fun s : ℝ => k * Real.log (a*s^2+b*s+c))) t =
      k * ((2*a*(a*t^2+b*t+c) - (2*a*t+b)^2) / (a*t^2+b*t+c)^2) := by
  have hf (s : ℝ) : HasDerivAt (fun u : ℝ => a*u^2+b*u+c) (2*a*s+b) s := by
    convert ((((hasDerivAt_id s).pow 2).const_mul a).add ((hasDerivAt_id s).const_mul b)).add_const c using 1 <;> dsimp <;> ring
  have hg : HasDerivAt (fun s : ℝ => 2*a*s+b) (2*a) t := by
    simpa using ((hasDerivAt_id t).const_mul (2*a)).add_const b
  have hn : ∀ᶠ s in 𝓝 t, a*s^2+b*s+c ≠ 0 :=
    (show Continuous (fun s : ℝ => a*s^2+b*s+c) by fun_prop).continuousAt.eventually_ne h
  exact weighted_log_jets _ _ t k (2*a) (hn.mono (fun s hs => ⟨hf s, hs⟩)) hg

theorem log_quadratic_field (f : Point → ℝ) (ax bx aw bw ay byc c k : ℝ)
    (hf : ∀ q, f q = ax*q.1^2+bx*q.1+aw*q.2.1^2+bw*q.2.1+ay*q.2.2^2+byc*q.2.2+c)
    (q : Point) (hne : f q ≠ 0) :
    SliceRegular (fun z => k * Real.log (f z)) q ∧
    laplacian (fun z => k * Real.log (f z)) q =
      k * ((2*(ax+aw+ay)*f q - ((2*ax*q.1+bx)^2 +
        (2*aw*q.2.1+bw)^2 + (2*ay*q.2.2+byc)^2)) / (f q)^2) := by
  have fx : (fun t => f (t,q.2.1,q.2.2)) =
      (fun t => ax*t^2+bx*t+(aw*q.2.1^2+bw*q.2.1+ay*q.2.2^2+byc*q.2.2+c)) := by
    funext t; rw [hf]; ring
  have fw : (fun t => f (q.1,t,q.2.2)) =
      (fun t => aw*t^2+bw*t+(ax*q.1^2+bx*q.1+ay*q.2.2^2+byc*q.2.2+c)) := by
    funext t; rw [hf]; ring
  have fy : (fun t => f (q.1,q.2.1,t)) =
      (fun t => ay*t^2+byc*t+(ax*q.1^2+bx*q.1+aw*q.2.1^2+bw*q.2.1+c)) := by
    funext t; rw [hf]; ring
  have ex : ax*q.1^2+bx*q.1+(aw*q.2.1^2+bw*q.2.1+ay*q.2.2^2+byc*q.2.2+c) = f q := by rw [hf]; ring
  have ew : aw*q.2.1^2+bw*q.2.1+(ax*q.1^2+bx*q.1+ay*q.2.2^2+byc*q.2.2+c) = f q := by rw [hf]; ring
  have ey : ay*q.2.2^2+byc*q.2.2+(ax*q.1^2+bx*q.1+aw*q.2.1^2+bw*q.2.1+c) = f q := by rw [hf]; ring
  have hx := quadratic_log ax bx (aw*q.2.1^2+bw*q.2.1+ay*q.2.2^2+byc*q.2.2+c) k q.1 (ex ▸ hne)
  have hw := quadratic_log aw bw (ax*q.1^2+bx*q.1+ay*q.2.2^2+byc*q.2.2+c) k q.2.1 (ew ▸ hne)
  have hy := quadratic_log ay byc (ax*q.1^2+bx*q.1+aw*q.2.1^2+bw*q.2.1+c) k q.2.2 (ey ▸ hne)
  rw [ex] at hx; rw [ew] at hw; rw [ey] at hy
  have sx : xSlice (fun z => k * Real.log (f z)) q =
      (fun t => k * Real.log (ax*t^2+bx*t+(aw*q.2.1^2+bw*q.2.1+ay*q.2.2^2+byc*q.2.2+c))) := by
    funext t; exact congrArg (fun u => k*Real.log u) (congrFun fx t)
  have sw : wSlice (fun z => k * Real.log (f z)) q =
      (fun t => k * Real.log (aw*t^2+bw*t+(ax*q.1^2+bx*q.1+ay*q.2.2^2+byc*q.2.2+c))) := by
    funext t; exact congrArg (fun u => k*Real.log u) (congrFun fw t)
  have sy : ySlice (fun z => k * Real.log (f z)) q =
      (fun t => k * Real.log (ay*t^2+byc*t+(ax*q.1^2+bx*q.1+aw*q.2.1^2+bw*q.2.1+c))) := by
    funext t; exact congrArg (fun u => k*Real.log u) (congrFun fy t)
  constructor
  · exact ⟨sx ▸ hx.1, sw ▸ hw.1, sy ▸ hy.1⟩
  · unfold laplacian
    rw [sx, sw, sy, hx.2, hw.2, hy.2]
    ring

noncomputable def planar2 (p : ℝ) (q : Point) : ℝ := (q.1+p)^2+q.2.1^2
noncomputable def radial2 (p : ℝ) (q : Point) : ℝ := (q.1-p)^2+q.2.1^2+q.2.2^2
noncomputable def expanded (p : ℝ) (q : Point) : ℝ :=
  (1/2)*Real.log (planar2 p q) + Real.log q.2.2 + (1/2)*Real.log (radial2 p q)

theorem planar2_norm (p : ℝ) (q : Point) : planar2 p q = ‖zc q+(p:ℂ)‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [planar2, zc, pow_two]

theorem model_eq_expanded (d : Data) (j : Fin 2) (q : Point) (hy : 0 < q.2.2) :
    m d j q = expanded (center d j) q := by
  have hR := radius_pos (center d j) q hy
  have hB : 0 ≤ radial2 (center d j) q := by unfold radial2; positivity
  have hn : Real.log ‖zc q+(center d j:ℂ)‖ = (1/2)*Real.log (planar2 (center d j) q) := by
    rw [planar2_norm, Real.log_pow]; ring
  have hr : Rp (center d j) q = Real.sqrt (radial2 (center d j) q) := by
    unfold Rp radial2 zeta
    congr 1
    simp [Complex.normSq_apply, pow_two]
  unfold m expanded
  rw [hn, Real.log_mul (ne_of_gt hy) (ne_of_gt hR), hr, Real.log_sqrt hB]
  ring

theorem expanded_calculus (p : ℝ) (q : Point) (hy : 0 < q.2.2) (hA : planar2 p q ≠ 0) :
    SliceRegular (expanded p) q ∧
    laplacian (expanded p) q = -(1/q.2.2^2) + 1/radial2 p q := by
  have hB : radial2 p q ≠ 0 := by unfold radial2; positivity
  have ha := log_quadratic_field (planar2 p) 1 (2*p) 1 0 0 0 (p^2) (1/2)
    (by intro z; unfold planar2; ring) q hA
  have hb := log_quadratic_field (radial2 p) 1 (-2*p) 1 0 1 0 (p^2) (1/2)
    (by intro z; unfold radial2; ring) q hB
  have hc := log_quadratic_field (fun z : Point => z.2.2) 0 0 0 0 0 1 0 1
    (by intro z; ring) q (ne_of_gt hy)
  simp only [one_mul] at hc
  constructor
  · exact sliceRegular_add (sliceRegular_add ha.1 hc.1) hb.1
  · change laplacian (fun z => ((1/2)*Real.log (planar2 p z) + Real.log z.2.2) +
      (1/2)*Real.log (radial2 p z)) q = _
    rw [laplacian_add (sliceRegular_add ha.1 hc.1) hb.1, laplacian_add ha.1 hc.1, ha.2, hc.2, hb.2]
    have eA : (2*q.1+2*p)^2+(2*q.2.1)^2 = 4*planar2 p q := by unfold planar2; ring
    have eB : (2*q.1-2*p)^2+(2*q.2.1)^2+(2*q.2.2)^2 = 4*radial2 p q := by unfold radial2; ring
    simp only [mul_zero, zero_mul, zero_add, add_zero, one_mul, zero_pow (by decide : 2≠0), one_pow] at *
    field_simp [hA, hB, ne_of_gt hy]
    unfold planar2 radial2
    ring

theorem regular1_congr {f g : ℝ → ℝ} {t : ℝ} (he : f =ᶠ[𝓝 t] g)
    (hg : SliceRegular1 g t) : SliceRegular1 f t := by
  constructor
  · filter_upwards [he.eventuallyEq_nhds, hg.1] with s hs hr
    exact hs.differentiableAt_iff.mpr hr
  · exact he.deriv.differentiableAt_iff.mpr hg.2

theorem model_calculus (d : Data) (j : Fin 2) (q : Point) (hy : 0 < q.2.2)
    (hA : planar2 (center d j) q ≠ 0) :
    SliceRegular (m d j) q ∧
    laplacian (m d j) q = -(1/q.2.2^2) + 1/radial2 (center d j) q := by
  have hr := expanded_calculus (center d j) q hy hA
  have hx : xSlice (m d j) q = xSlice (expanded (center d j)) q := by
    funext t; exact model_eq_expanded d j (t,q.2.1,q.2.2) hy
  have hw : wSlice (m d j) q = wSlice (expanded (center d j)) q := by
    funext t; exact model_eq_expanded d j (q.1,t,q.2.2) hy
  have he : ySlice (m d j) q =ᶠ[𝓝 q.2.2] ySlice (expanded (center d j)) q :=
    (lt_mem_nhds hy).mono (fun t ht => model_eq_expanded d j (q.1,q.2.1,t) ht)
  constructor
  · exact ⟨hx ▸ hr.1.1, hw ▸ hr.1.2.1, regular1_congr he hr.1.2.2⟩
  · rw [← hr.2]
    unfold laplacian
    rw [hx, hw, he.deriv.deriv_eq]

theorem potential_factorization (d : Data) (j : Fin 2) (q : Point) :
    KWPolynomialKWReconstruction.potential (roots d) q =
      (radial2 (center d j) q - q.2.2^2) * planar2 (center d j) q := by
  unfold KWPolynomialKWReconstruction.potential KWPhysicalJetGeometry.planarPotential roots
  change (∏ i : Fin 2, ((q.1 - ([(d.a,0),(-d.a,0)] : List (ℝ × ℝ))[i.val].1)^2 +
    (q.2.1 - ([(d.a,0),(-d.a,0)] : List (ℝ × ℝ))[i.val].2)^2)) = _
  rw [Fin.prod_univ_two]
  norm_num
  unfold radial2 planar2 center
  split <;> ring

theorem model_exp (d : Data) (j : Fin 2) (q : Point) (hy : 0 < q.2.2)
    (hA : 0 < planar2 (center d j) q) :
    Real.exp (-2*m d j q) =
      1 / (planar2 (center d j) q * q.2.2^2 * radial2 (center d j) q) := by
  have hB : 0 < radial2 (center d j) q := by unfold radial2; positivity
  rw [model_eq_expanded d j q hy]
  have he : -2*expanded (center d j) q =
      -(Real.log (planar2 (center d j) q) + Real.log (q.2.2^2) + Real.log (radial2 (center d j) q)) := by
    unfold expanded
    rw [Real.log_pow]
    ring
  rw [he, Real.exp_neg, Real.exp_add, Real.exp_add,
    Real.exp_log hA, Real.exp_log (sq_pos_of_pos hy), Real.exp_log hB]
  simp only [one_div]

/-- Exact frozen target. Only ValidData and the stated open-half-ball guards are bound. -/
theorem model_equation_of_pos (d : Data) (ha0 : 0 < d.a) (j : Fin 2) (q : Point)
    (hy : 0 < q.2.2) (hr : Rp (center d j) q < d.a) :
    SliceRegular (m d j) q ∧
    scalarResidual (KWPolynomialKWReconstruction.potential (roots d)) (m d j) q = 0 := by
  have ha : 0 < planar2 (center d j) q := by
    rw [planar2_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (other_factor_ne d j q ha0 hr))
  have hb : radial2 (center d j) q ≠ 0 := by unfold radial2; positivity
  have hc := model_calculus d j q hy (ne_of_gt ha)
  refine ⟨hc.1, ?_⟩
  unfold scalarResidual
  rw [hc.2, potential_factorization d j q, model_exp d j q hy ha]
  field_simp [ne_of_gt ha, hb, ne_of_gt hy]
  ring

theorem model_equation (d : Data) (hd : ValidData d) (j : Fin 2) (q : Point)
    (hy : 0 < q.2.2) (hr : Rp (center d j) q < d.a) :
    SliceRegular (m d j) q ∧
    scalarResidual (KWPolynomialKWReconstruction.potential (roots d)) (m d j) q = 0 :=
  model_equation_of_pos d hd.1 j q hy hr

end KWF405Model150

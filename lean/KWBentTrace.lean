import KWBoundaryComparison

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWReconstruction Input2KnotRecovery
open Set Filter
open scoped ContDiff Topology

namespace KWBentTrace

private def normalGradient (n : Fin 3 → ℝ) : Vec := ![n 2*n 0,n 2*n 1,1+n 2^2]

/-- Height-scaled charge-one data in the physical orthonormal Fermi frame,
including the sign of the chosen root. The formula is polynomial in the direction. -/
def front (j : Fin 2) (n : Fin 3 → ℝ) : Fields × Fields :=
  (staticA (normalGradient n),staticPhi 1 (phaseSign j*n 0) (phaseSign j*n 1) (normalGradient n))

theorem front_smooth (j : Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (front j) := by
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i <;> apply contDiff_pi.mpr <;> intro k
  all_goals
    fin_cases i <;> fin_cases k <;> simp [staticA,staticPhi,normalGradient] <;>
      first | exact contDiff_const | exact (contDiff_apply ℝ ℝ _).mul (contDiff_apply ℝ ℝ _) |
        exact ((contDiff_apply ℝ ℝ _).mul (contDiff_apply ℝ ℝ _)).neg |
        exact contDiff_const.add ((contDiff_apply ℝ ℝ _).pow 2) |
        exact contDiff_const.mul (contDiff_apply ℝ ℝ _) |
        exact (contDiff_const.mul (contDiff_apply ℝ ℝ _)).neg

theorem model_agrees (d : Data) (ha : 0 < d.a) (j : Fin 2) (t R : ℝ)
    (n : Fin 3 → ℝ) (hR : 0 < R) (hn : n ∈ hemisphere) :
    (R*n 2) • correctionValue (knotModel d j) (knotPoint d j R (t,n)) = front j n := by
  let p := knotPoint d j R (t,n)
  have hr : distance d j p = R := KWKnotJetAssembly.knot_point_radius d j R (t,n) hR hn
  have hy : p ∈ halfSpace := mul_pos hR hn.2
  have hc : 0 < |2*center d j| := abs_pos.mpr (mul_ne_zero (by norm_num)
    (KWKnotJetOtherFactor.center_nonzero d j ha))
  have hx : p 1 = center d j+R*n 0 := rfl
  have hw : p 2 = R*n 1 := rfl
  have hb : p 3 = R*n 2 := rfl
  have gr (i : Fin 3) : R*n 2*gradient (knotScalar d j) i p = normalGradient n i := by
    rw [physical_model_gradient d ha j p hy i,hr,hx,hw,hb]
    fin_cases i <;> simp [normalGradient] <;> field_simp [hR.ne',hn.2.ne'] <;> ring
  have hex : Real.exp (-knotScalar d j p) = (|2*center d j| * (R*n 2)*R)⁻¹ := by
    rw [knotScalar,hr,hb,Real.exp_neg,Real.exp_log (mul_pos (mul_pos hc (mul_pos hR hn.2)) hR)]
  have part (c : ℝ) : R*n 2*(Real.exp (-knotScalar d j p)*(2*center d j*(R*c))) = phaseSign j*c := by
    rw [hex]
    nth_rw 2 [phase_center d ha j]
    field_simp [hR.ne',hn.2.ne',hc.ne']
    ring
  have hre : R*n 2*(Real.exp (-knotScalar d j p)*knotReal d j p) = phaseSign j*n 0 := by
    simpa only [knotReal,hx,add_sub_cancel_left] using part (n 0)
  have him : R*n 2*(Real.exp (-knotScalar d j p)*knotImag d j p) = phaseSign j*n 1 := by
    simpa only [knotImag,hw] using part (n 1)
  change (R*n 2) • correctionValue (knotModel d j) p = _
  apply Prod.ext <;> funext i k <;> fin_cases i <;> fin_cases k <;>
    simp [front,correctionValue,knotModel,connection,higgs,KWStaticKWDerivatives.reconstructedA,
      KWStaticKWDerivatives.reconstructedPhi,staticA,staticPhi,Pi.smul_apply,mul_neg,neg_mul,gr,hre,him]

/-- The whole height-scaled field approaches the explicit polynomial uniformly
on a compact strand interval and all positive directions. -/
theorem uniform_trace (d : Data) (ha : 0 < d.a) (s : Amplitude) (F : Correction)
    (hK : K1 d s F) (j : Fin 2) (l u : ℝ) (hlu : l ≤ u) :
    TendstoUniformlyOn (fun R q => (R*q.2 2) • knotRead d s j F (knotPoint d j R q))
      (fun q => front j q.2) (𝓝[>] 0) (Icc l u ×ˢ hemisphere) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hK j l u hlu) ε hε,
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with R small hR
  intro q hq
  have h := small q hq
  rw [← model_agrees d ha j q.1 R q.2 hR hq.2]
  simpa only [dist_eq_norm,zero_sub,norm_neg,smul_sub,norm_sub_rev] using h

/-- The normalized bent fields converge along moving directions, including
grazing sequences, on the same representative as the minimum. -/
def HasTrace (d : Data) (s : Amplitude) (v : Correction) : Prop :=
  ∀ (j : Fin 2) (l u : ℝ) (t R : ℕ → ℝ) (n : ℕ → Fin 3 → ℝ) (n₀ : Fin 3 → ℝ),
    (∀ k, t k ∈ Icc l u) → (∀ k, n k ∈ hemisphere) → (∀ k, 0 < R k) →
    Tendsto R atTop (𝓝 0) → Tendsto n atTop (𝓝 n₀) →
    Tendsto (fun k => (R k*n k 2) • knotRead d s j (addCorrection (approximation d s) v)
      (knotPoint d j (R k) (t k,n k))) atTop (𝓝 (front j n₀))

theorem trace_of_good (d : Data) (ha : 0 < d.a) (s : Amplitude) (ν C : ℝ) (v : Correction)
    (good : Good d ν C s v) : HasTrace d s v := by
  intro j l u t R n n₀ ht hn hpos hr hang
  let F := addCorrection (approximation d s) v
  let f := fun k : ℕ => (R k*n k 2) • knotRead d s j F (knotPoint d j (R k) (t k,n k))
  have hu := uniform_trace d ha s F good.2.2.2.2.2.2.2.2.1 j l u ((ht 0).1.trans (ht 0).2)
  have hr' : Tendsto R atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall hpos⟩
  have he : Tendsto (fun k => f k-front j (n k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hr'.eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)] with k hk
    have h := hk (t k,n k) ⟨ht k,hn k⟩
    simpa only [dist_zero_right,← dist_eq_norm,dist_comm] using h
  have hfront := (front_smooth j).continuous.continuousAt.tendsto.comp hang
  simpa only [Function.comp_apply,Pi.add_apply,sub_add_cancel,zero_add] using he.add hfront

theorem fixed_profiles (b : Fin 2 → ℝ → ℝ)
    (hb : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (b j) ∧ HasCompactSupport (b j)) :
    let d := KWFixedProfiles.datum b
    ∃ ν : ℝ, 0 < ν ∧ ν < 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ r : ℝ,
      0 < r ∧ C*ρ ≤ r ∧ ∀ s : Amplitude, amplitudeSize s < ρ →
        ValidGeometry d s ∧ Unique d r s ∧ ∃ v : Correction,
          Good d ν C s v ∧ KWBoundaryComparison.KnotRemainder d s v ν ∧ HasTrace d s v := by
  obtain ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,ball,solve⟩ := KWBoundaryComparison.fixed_profiles b hb
  refine ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,ball,?_⟩
  intro s hs
  obtain ⟨geo,uniq,v,good,_,bound⟩ := solve s hs
  exact ⟨geo,uniq,v,good,bound,trace_of_good _ (by change (0:ℝ) < 4; norm_num) s ν C v good⟩

end KWBentTrace

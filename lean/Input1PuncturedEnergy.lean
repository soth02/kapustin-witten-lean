import Input1CapExtension
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Input1StepACutoff Input1CapExtension
open scoped ContDiff Topology
namespace Input1PuncturedEnergy

def CartesianEquation (G : Space → V) : Prop := ∀ x ∈ domain,
    (∑ j : Fin 3, nablaCartesian (fun y => nablaCartesian G y j) x j) =
      -(∑ k : Fin 3, diagonalAd (modelHiggs x k) (diagonalAd (modelHiggs x k) (G x)))

/-- Energy on the actual sphere for a field allowed to be singular along the axis.
Both the test and its derivative are supported inside the larger double cutoff. -/
theorem estimate (l : ℝ) (G : Space → V) (hG : ContDiffOn ℝ ∞ G domain)
    (hom : ∀ c : ℝ, 0 < c → ∀ x ∈ domain, G (c • x) = c ^ (-l) • G x)
    (hPDE : CartesianEquation G) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (e s : ℝ) (he : 0 < e) (hs : 0 < s) (h0 : ∀ t ≤ e, θ t = 0)
    (hmask : ∀ p : Sphere, ¬(e ≤ tau p ∧ s ≤ rho p.val) → θ (tau p) = 0 ∧ deriv θ (tau p) = 0) :
    (2-l*(l-1)) * (∫ p : Sphere, ‖θ (tau p) • G p.val‖^2 ∂area) ≤
      ∫ p : Sphere, error θ (fun x : Sphere => G x.val) p ∂area := by
  have he4 : 0 < e/4 := by linarith
  have hs4 : 0 < s/4 := by linarith
  let F := ext (s/4) G
  have hF := ext_smooth (s/4) hs4 G hG
  obtain ⟨u,hu,_⟩ := Input1CutCore072.cut_core F hF (chi (e/4)) (chi_smooth _) (e/4) he4
    (fun _ h => chi_zero he4 h)
  have ugerm (p : Sphere) (hp : e ≤ tau p) : u.val =ᶠ[𝓝 p] fun a : Sphere => F a.val := by
    have hevent : ∀ᶠ a in 𝓝 p, 2*(e/4) < tau a := continuous_tau.continuousAt (Ioi_mem_nhds (by linarith))
    filter_upwards [hevent] with a ha
    rw [hu]
    change chi (e/4) (tau a) • F a.val = F a.val
    rw [chi_one he4 ha.le,one_smul]
  have fgerm (p : Sphere) (hh : e ≤ tau p ∧ s ≤ rho p.val) : F =ᶠ[𝓝 p.val] G :=
    ext_germ (s/4) hs4 G p.val (he.trans_le hh.1) (by linarith [hh.2])
  have same (p : Sphere) (hh : e ≤ tau p ∧ s ≤ rho p.val) : u.val p = G p.val :=
    (ugerm p hh.1).self_of_nhds.trans (fgerm p hh).self_of_nhds
  have hpde (D : Fin 3 → Core) (hD : ∀ j p, (D j).val p = nablaS u p j) :
      Input1StepAEnergy.localEquation u D θ l := by
    intro p hp hχ
    have hh : e ≤ tau p ∧ s ≤ rho p.val := by
      exact Classical.byContradiction (fun hn => hχ (hmask p hn).1)
    have hnear := fgerm p hh
    have hsph := Input1SphereEq075.sphere_operator l F hF
      (fun c hc x hx => ext_hom (-l) (s/4) G hom hs4 c hc x hx) u D hD p hp (ugerm p hh.1)
    simp_rw [cartesian_germ F G p.val hnear] at hsph
    rw [hPDE p.val ⟨hp,hs.trans_le hh.2⟩,hnear.self_of_nhds] at hsph
    rw [same p hh]
    exact hsph
  obtain ⟨eta, hval, _, _, henergy⟩ := Input1StepAEnergy.cutEnergy u θ hθ e he h0 l hpde
  have hm : mass2 eta = ∫ p : Sphere, ‖θ (tau p) • G p.val‖^2 ∂area := by
    unfold mass2
    apply integral_congr_ae
    apply ae_of_all area
    intro p
    change ‖eta.val p‖^2 = _
    rw [hval]
    by_cases hh : e ≤ tau p ∧ s ≤ rho p.val
    · rw [same p hh]
    · simp [(hmask p hh).1]
  have herr : (∫ p, Input1StepAEnergy.collarError θ u p ∂area) =
      ∫ p, error θ (fun a : Sphere => G a.val) p ∂area := by
    apply integral_congr_ae
    apply ae_of_all area
    intro p
    by_cases hh : e ≤ tau p ∧ s ≤ rho p.val
    · simp only [Input1StepAEnergy.collarError,error,coefficient,same p hh]
    · simp [Input1StepAEnergy.collarError,error,coefficient,(hmask p hh).2]
  rwa [hm,herr] at henergy

end Input1PuncturedEnergy
#print axioms Input1PuncturedEnergy.estimate

import Input3PositiveMass

open Set Metric Filter MeasureTheory
open Input3OriginalProjectors (cell)
open Input3FiniteChart (Space)
open CubeOrthogonality1160 (integrableOn_Q_of_continuous)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

theorem norm_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (G : Space → E) (hG : Continuous G) (δ ε D : ℝ) (hε : 0≤ε)
    (hnear : ∀ r∈ball (0:Space) δ, ‖G r‖≤ε) (hglobal : ∀ r∈cell, ‖G r‖≤D) :
    ‖∫ r in cell, kernel n r • G r‖≤ε+D*(∫ r in cell \ ball (0:Space) δ,kernel n r) := by
  let K := kernel n
  let B := ball (0:Space) δ
  let A := cell ∩ B
  let S := cell \ B
  have hK := kernel_laws n
  have hki : IntegrableOn K cell := integrableOn_Q_of_continuous 3 hK.1
  have hi : IntegrableOn (fun r => K r*‖G r‖) cell := integrableOn_Q_of_continuous 3 (hK.1.mul hG.norm)
  have hA : A⊆cell := inter_subset_left
  have hS : S⊆cell := diff_subset
  have h1 := setIntegral_mono_on (hi.mono_set hA) ((hki.mono_set hA).const_mul ε)
    (cell_open.measurableSet.inter isOpen_ball.measurableSet) (fun r (hr:r∈A) => by
      rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (hnear r hr.2) (hK.2.1 r))
  have h2 := setIntegral_mono_on (hi.mono_set hS) ((hki.mono_set hS).const_mul D)
    (cell_open.measurableSet.diff isOpen_ball.measurableSet) (fun r (hr:r∈S) => by
      rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hglobal r hr.1) (hK.2.1 r))
  have h3 := setIntegral_mono_set hki (Eventually.of_forall hK.2.1) (Eventually.of_forall hA)
  change (∫ r in A,K r)≤∫ r in cell,kernel n r at h3
  rw [hK.2.2.1] at h3
  rw [integral_const_mul] at h1 h2
  have hb := (add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hε)) h2)
  rw [mul_one] at hb
  have eqnorm : ∀ r, ‖kernel n r • G r‖=K r*‖G r‖ := fun r => by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hK.2.1 _)]
  exact (norm_integral_le_integral_norm _).trans ((by
    simp_rw [eqnorm]
    rw [←integral_inter_add_diff isOpen_ball.measurableSet hi (t:=B)]
    exact hb) : _)

theorem mean_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : Space → E) (hG : Continuous G) (D : ℝ) (hD : ∀ r∈cell, ‖G r-G 0‖≤D) :
    Tendsto (fun n : ℕ => ∫ r in cell, kernel n r • G r) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := (Metric.continuousAt_iff.mp (hG.continuousAt (x:=0))) (ε/2) (half_pos hε)
  have ht : Tendsto (fun n => D*(∫ r in cell \ ball (0:Space) δ,kernel n r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (kernel_tail hδ).const_mul D
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn
  have hb := norm_split n (fun r => G r-G 0) (hG.sub continuous_const) δ (ε/2) D (half_pos hε).le
    (fun r hr => by simpa only [←dist_eq_norm] using (hnear (show dist r 0<δ from hr)).le) hD
  have hK := kernel_laws n
  have hi := integrableOn_Q_of_continuous 3 (hK.1.smul hG)
  have hc := integrableOn_Q_of_continuous 3 (hK.1.smul (continuous_const (y:=G 0)))
  simp_rw [smul_sub] at hb
  rw [integral_sub hi hc,integral_smul_const,hK.2.2.1,one_smul] at hb
  rw [dist_eq_norm]
  linarith only [hb,hn]

end Input3PositiveApprox

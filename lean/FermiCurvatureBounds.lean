import FermiCurvatureDerivatives
import MinimumTarget
import Mathlib.Analysis.Calculus.Deriv.Support
noncomputable section
namespace KWTargetFermiCurvatureBounds
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry KWTargetFermiCurvature KWMinimumTarget
open Set
open scoped ContDiff

private theorem profile_bounds (d : Data) (hd : ValidData d) :
    ∃ M:ℝ, 0<M ∧ ∀j t, |deriv (d.profile j) t|≤M ∧ |deriv (deriv (d.profile j)) t|≤M := by
  have hb (j : Fin 2) : ∃ B:ℝ, ∀t, |deriv (d.profile j) t|≤B ∧ |deriv (deriv (d.profile j)) t|≤B := by
    have hf := (hd.2.2.2.2.2.1 j).1
    have hc := (hd.2.2.2.2.2.1 j).2
    have hf1 := (contDiff_infty_iff_deriv.mp hf).2
    have hf2 := (contDiff_infty_iff_deriv.mp hf1).2
    obtain ⟨B1,h1⟩ := hc.deriv.exists_bound_of_continuous hf1.continuous
    obtain ⟨B2,h2⟩ := hc.deriv.deriv.exists_bound_of_continuous hf2.continuous
    refine ⟨max B1 B2,fun t=>⟨?_,?_⟩⟩
    · exact (h1 t).trans (le_max_left _ _)
    · exact (h2 t).trans (le_max_right _ _)
  obtain ⟨B0,h0⟩ := hb 0
  obtain ⟨B1,h1⟩ := hb 1
  refine ⟨1+|B0|+|B1|,by positivity,?_⟩
  intro j t; fin_cases j
  · exact ⟨(h0 t).1.trans (by linarith [le_abs_self B0,abs_nonneg B1]), (h0 t).2.trans (by linarith [le_abs_self B0,abs_nonneg B1])⟩
  · exact ⟨(h1 t).1.trans (by linarith [le_abs_self B1,abs_nonneg B0]), (h1 t).2.trans (by linarith [le_abs_self B1,abs_nonneg B0])⟩

private theorem amplitude_component (s : Amplitude) (j : Fin 2) : |s j|≤amplitudeSize s := by
  fin_cases j
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- Both curvature and metric-factor bounds are derived from compact smooth profiles.
All constants are selected before amplitudes, root labels and core points. -/
theorem uniform_core_bounds (d : Data) (hd : ValidData d) :
    ∃ C:ℝ, 0<C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      ∀j:Fin 2, ∀p:Point, boundaryPoint p∈core d j →
        1/2≤1-curvature d s j (p 0)*p 2 ∧
        |coefficient d s j p|≤C*amplitudeSize s ∧
        1/2≤factor d s j p ∧ factor d s j p≤3 := by
  obtain ⟨M,hM,hbound⟩ := profile_bounds d hd
  have hr : 0<d.r1 := hd.2.1
  refine ⟨2*M,by positivity,min (1/M) (1/(2*M*d.r1)),lt_min (by positivity) (by positivity),?_⟩
  intro s hs j p hp
  have hS : 0≤amplitudeSize s := by unfold amplitudeSize; positivity
  have hsmall1 : M*amplitudeSize s<1 := by
    have hh := (lt_div_iff₀ hM).mp (lt_of_lt_of_le hs (min_le_left _ _))
    nlinarith
  have hsmall2 : 2*M*d.r1*amplitudeSize s<1 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*M*d.r1)).mp (lt_of_lt_of_le hs (min_le_right _ _))
    nlinarith
  have hu : |slope d s j (p 0)|≤M*amplitudeSize s := by
    unfold KWTargetFermiCoreGeometry.slope
    rw [abs_mul]
    nlinarith [mul_le_mul (amplitude_component s j) (hbound j (p 0)).1 (abs_nonneg _) hS]
  have hu' : |slopeDerivative d s j (p 0)|≤M*amplitudeSize s := by
    unfold slopeDerivative
    rw [abs_mul]
    nlinarith [mul_le_mul (amplitude_component s j) (hbound j (p 0)).2 (abs_nonneg _) hS]
  have ha0 : 0≤alpha d s j (p 0) := Real.sqrt_nonneg _
  have hasq : (alpha d s j (p 0))^2=1+(slope d s j (p 0))^2 := Real.sq_sqrt (by positivity)
  have ha1 : 1≤alpha d s j (p 0) := by nlinarith [sq_nonneg (slope d s j (p 0))]
  have ha2 : alpha d s j (p 0)≤2 := by
    have hux := abs_le.mp (hu.trans (le_of_lt hsmall1))
    nlinarith [sq_nonneg (slope d s j (p 0))]
  have hac : 1≤(alpha d s j (p 0))^3 := by nlinarith
  have hkap : |curvature d s j (p 0)|≤M*amplitudeSize s := by
    unfold curvature
    rw [abs_div,abs_of_nonneg (show 0≤(alpha d s j (p 0))^3 from le_trans (by norm_num) hac)]
    apply (div_le_iff₀ (by positivity)).mpr
    exact hu'.trans (by nlinarith [mul_le_mul_of_nonneg_left hac (show 0≤M*amplitudeSize s by positivity)])
  have hw : |p 2|≤d.r1 := by
    change (p 1-KWTargetApproximation.center d j)^2+(p 2)^2<d.r1^2 at hp
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p 1-KWTargetApproximation.center d j)]
  have hkw : |curvature d s j (p 0)*p 2|≤1/2 := by
    rw [abs_mul]
    have hh := mul_le_mul hkap hw (abs_nonneg _) (by positivity : 0≤M*amplitudeSize s)
    nlinarith
  have hdlo : 1/2≤1-curvature d s j (p 0)*p 2 := by linarith [(abs_le.mp hkw).2]
  have hdhi : 1-curvature d s j (p 0)*p 2≤3/2 := by linarith [(abs_le.mp hkw).1]
  refine ⟨hdlo,?_,?_,?_⟩
  · unfold coefficient
    rw [abs_div,abs_of_pos (by linarith : 0<1-curvature d s j (p 0)*p 2)]
    apply (div_le_iff₀ (by linarith)).mpr
    exact hkap.trans (by nlinarith [mul_le_mul_of_nonneg_left hdlo (show 0≤2*M*amplitudeSize s by positivity)])
  · change 1/2≤alpha d s j (p 0)*(1-curvature d s j (p 0)*p 2)
    nlinarith
  · change alpha d s j (p 0)*(1-curvature d s j (p 0)*p 2)≤3
    nlinarith


/-- Compact interface for the actual source-norm consumer. -/
theorem curvature_bound (d : Data) (hd : ValidData d) :
    ∃ C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      ∀j:Fin 2, ∀p:Point, boundaryPoint p∈core d j →
        |coefficient d s j p|≤C*amplitudeSize s := by
  obtain ⟨C,hC,rho,hrho,h⟩ := uniform_core_bounds d hd
  exact ⟨C,le_of_lt hC,rho,hrho,fun s hs j p hp=>(h s hs j p hp).2.1⟩

/-- Curvature vanishes outside one compact time interval, for every amplitude.
The compact interval is derived from the two compactly supported profiles. -/
theorem compact_time_support (d : Data) (hd : ValidData d) :
    ∃ T:ℝ, 0<T ∧ ∀s:Amplitude, ∀j:Fin 2, ∀p:Point, p 0∉Icc (-T) T →
      coefficient d s j p=0 := by
  have hc0 := (hd.2.2.2.2.2.1 0).2.deriv.deriv
  have hc1 := (hd.2.2.2.2.2.1 1).2.deriv.deriv
  obtain ⟨T,hT,hbound⟩ := (hc0.union hc1).isBounded.exists_pos_norm_le
  refine ⟨T,hT,?_⟩
  intro s j p hp
  have hz : deriv (deriv (d.profile j)) (p 0)=0 := by
    by_contra hn
    have ht : p 0∈tsupport (deriv (deriv (d.profile j))) :=
      subset_tsupport _ (show p 0∈Function.support (deriv (deriv (d.profile j))) from hn)
    have hmem : p 0∈tsupport (deriv (deriv (d.profile 0))) ∪ tsupport (deriv (deriv (d.profile 1))) := by
      fin_cases j
      · exact Or.inl ht
      · exact Or.inr ht
    have hh := hbound (p 0) hmem
    apply hp
    exact abs_le.mp hh
  simp [coefficient,curvature,slopeDerivative,hz]

end KWTargetFermiCurvatureBounds

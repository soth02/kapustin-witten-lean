import CPhysDomainInteriorSmooth106

set_option autoImplicit false
namespace CPhysDomainPoleJet122

/-- The meridian speed is only asserted strictly between the two faces. -/
theorem meridian_hasDerivAt (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ => (![Real.sqrt (1 - x ^ 2), 0, x] : KWCPhys363.Cartesian))
      ![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] h := by
  have hp : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hs : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (-(h / Real.sqrt (1 - h ^ 2))) h := by
    convert ((hasDerivAt_id h).pow 2).const_sub (1 : ℝ) |>.sqrt (ne_of_gt hp) using 1 <;>
      field_simp <;> ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa using hs
  · simpa using (hasDerivAt_const h (0 : ℝ))
  · simpa using (hasDerivAt_id h)

theorem domain_extend_cartesian_curve
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ F : KWCPhys363.Cartesian → KWCPhys363.C24,
      ContDiffOn ℝ (⊤ : ℕ∞) F KWCPhys363.positiveHeight ∧
      ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
        KWCPhys363.extend g h = F ![Real.sqrt (1 - h ^ 2), 0, h] ∧
        KWCPhys363.heightDeriv g h =
          fderiv ℝ F ![Real.sqrt (1 - h ^ 2), 0, h]
            ![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] := by
  obtain ⟨F, hF, hFg⟩ := hg.1
  have hrec (h : KWCPhys363.Height) :
      KWCPhys363.reconstruction n g h 0 = g h := by
    funext i
    simp [KWCPhys363.reconstruction, KWCPhys363.mv, KWCPhys363.U,
      KWCPhys363.phase, Matrix.one_apply, apply_ite]
  have hvalue (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
      KWCPhys363.extend g h = F ![Real.sqrt (1 - h ^ 2), 0, h] := by
    have hh' : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh.1, le_of_lt hh.2⟩
    have heq := hFg ⟨h, hh'⟩ 0
    rw [hrec] at heq
    simpa [KWCPhys363.extend, hh', KWCPhys363.spherePoint] using heq.symm
  refine ⟨F, hF, ?_⟩
  intro h hh
  refine ⟨hvalue h hh, ?_⟩
  have hopen : IsOpen KWCPhys363.positiveHeight :=
    isOpen_lt continuous_const (continuous_apply 2)
  have hmem : (![Real.sqrt (1 - h ^ 2), 0, h] : KWCPhys363.Cartesian) ∈
      KWCPhys363.positiveHeight := by
    simpa [KWCPhys363.positiveHeight] using hh.1
  have hd : DifferentiableAt ℝ F ![Real.sqrt (1 - h ^ 2), 0, h] :=
    (hF.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  have hc := hd.hasFDerivAt.comp_hasDerivAt h (meridian_hasDerivAt h hh)
  have he : KWCPhys363.extend g =ᶠ[nhds h]
      (fun x : ℝ => F ![Real.sqrt (1 - x ^ 2), 0, x]) := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
    exact hvalue x hx
  have hgder := hc.congr_of_eventuallyEq he
  funext k
  exact (hasDerivAt_pi.mp hgder k).deriv

end CPhysDomainPoleJet122

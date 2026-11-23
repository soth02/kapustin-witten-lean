import CPhysData
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
namespace CPhysRealZeroDomainInclusion107
theorem real_zero_domain_to_complex
    (g : KWCPhys363.P0) (hg : KWCPhys363.D0r g) :
    KWCPhys363.Dn 0 (KWCPhys363.realInclusion g) := by
  rcases hg with ⟨⟨F, hF, hvalue⟩, ε, hε, hcollar⟩
  let L : KWCPhys363.R24 →L[ℝ] KWCPhys363.C24 :=
    ContinuousLinearMap.pi (fun k =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj k))
  refine ⟨⟨fun z k => (F z k : ℂ), ?_, ?_⟩, ε, hε, ?_⟩
  · change ContDiffOn ℝ (⊤ : ℕ∞) (L ∘ F) KWCPhys363.positiveHeight
    exact L.contDiff.comp_contDiffOn hF
  · intro h φ
    funext i
    have hi := congrFun (hvalue h φ) i
    change (F (KWCPhys363.spherePoint h φ) i : ℂ) = _
    rw [hi]
    simp [KWCPhys363.reconstruction, KWCPhys363.realReconstruction,
      KWCPhys363.mv, KWCPhys363.mvReal, KWCPhys363.phase,
      KWCPhys363.realInclusion, Complex.ofReal_sum, Complex.ofReal_mul]
  · intro h hh
    funext k
    simp [KWCPhys363.realInclusion, hcollar h hh]
end CPhysRealZeroDomainInclusion107

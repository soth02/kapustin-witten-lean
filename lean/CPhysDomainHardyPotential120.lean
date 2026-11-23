import CPhysDomainInteriorSmooth106
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
open scoped BigOperators
namespace CPhysDomainHardyPotential120
theorem domain_hardy_potential_hasDerivAt
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    HasDerivAt
      (fun x : ℝ =>
        KWCPhys363.p x / (2 * x) * KWCPhys363.square (KWCPhys363.extend g x))
      (-(1 / (2 * h ^ 2) + 1 / 2) * KWCPhys363.square (KWCPhys363.extend g h) +
        KWCPhys363.p h / h *
          (∑ k : Fin 24,
            starRingEnd ℂ (KWCPhys363.extend g h k) * KWCPhys363.heightDeriv g h k).re)
      h := by
  -- Step 1: coordinate derivatives from the accepted DPC smoothness (open interval).
  have hmem : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hh0, hh1⟩
  have hsm := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  have hdiff : DifferentiableAt ℝ (KWCPhys363.extend g) h :=
    (hsm.differentiableOn (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).differentiableAt
      (isOpen_Ioo.mem_nhds hmem)
  have hk : ∀ k : Fin 24,
      HasDerivAt (fun x => KWCPhys363.extend g x k) (KWCPhys363.heightDeriv g h k) h := by
    intro k
    have hdk : DifferentiableAt ℝ (fun x => KWCPhys363.extend g x k) h :=
      (differentiableAt_pi.1 hdiff) k
    simpa [KWCPhys363.heightDeriv] using hdk.hasDerivAt
  -- Step 2: coordinatewise |.|^2 in ℂ as a real inner product space (NOT the C24 sup norm).
  have hsq : HasDerivAt (fun x => KWCPhys363.square (KWCPhys363.extend g x))
      (∑ k : Fin 24, 2 * (KWCPhys363.heightDeriv g h k *
        starRingEnd ℂ (KWCPhys363.extend g h k)).re) h := by
    have hs := HasDerivAt.sum (u := Finset.univ) (fun k _ => (hk k).norm_sq)
    convert hs using 1
  -- Step 3: the potential p x / (2x).
  have hpot : HasDerivAt (fun x => KWCPhys363.p x / (2 * x))
      (((0 - 2 * h) * (2 * h) - KWCPhys363.p h * 2) / (2 * h) ^ 2) h := by
    have hp : HasDerivAt KWCPhys363.p (0 - 2 * h) h := by
      have := ((hasDerivAt_id h).pow 2).const_sub 1
      convert this using 1
      all_goals (try simp [id])
    have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 h := by
      simpa using (hasDerivAt_id h).const_mul 2
    exact hp.div hd (by positivity)
  convert hpot.mul hsq using 1
  have hne : h ≠ 0 := hh0.ne'
  have hre : ∀ k : Fin 24,
      (KWCPhys363.heightDeriv g h k * starRingEnd ℂ (KWCPhys363.extend g h k)).re =
        (starRingEnd ℂ (KWCPhys363.extend g h k) * KWCPhys363.heightDeriv g h k).re := by
    intro k; rw [mul_comm]
  simp only [hre, ← Finset.mul_sum, Complex.re_sum]
  simp only [KWCPhys363.p]
  field_simp
  ring
end CPhysDomainHardyPotential120

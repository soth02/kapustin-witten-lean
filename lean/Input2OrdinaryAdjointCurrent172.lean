import Input2OrdinaryPlateauStrip167
import Input2OrdinaryStripCurrent172
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff BigOperators ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryAdjointCurrent172
theorem ordinary_adjoint_current_weak
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
  (K0 : Set X3) (hK0 : IsCompact K0)
  (hu : ∀ᵐ x ∂muX, x ∉ K0 →
    ((u : Carrier muX) : X3 → CValue) x = 0)
  (lo hi : ℝ) (hlo : 0 < lo) (hlh : lo < hi)
  (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhob : ∃ C : ℝ, ∀ x : X3, |rho x| ≤ C ∧
    ∀ j : Fin 3, |fderiv ℝ rho x (Pi.single j 1)| ≤ C)
  (hrhopos : tsupport rho ⊆ {x : X3 | 0 < x 2})
  (hplateau : ∀ x : X3, lo ≤ x 2 → x 2 ≤ hi →
    rho x = 1 ∧
      ∀ j : Fin 3, fderiv ℝ rho x (Pi.single j 1) = 0)
  (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
  (hc : HasCompactSupport chi)
  (hpos : tsupport chi ⊆ {x : X3 | 0 < x 2})
  (hone : ∀ x ∈ K0 ∩ tsupport rho, chi x = 1) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let Ri : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  let WN : (Fin 3 → ℝ) → CValue → CValue := fun x z =>
    (∑ j : Fin 3, G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  let HN : (X3 → CValue) → X3 → CValue := fun w x =>
    (∑ j : Fin 3, G j (fderiv ℝ w x (Pi.single j 1))) +
      (x 2)⁻¹ • M (w x)
  let S : Set X3 := tsupport chi
  let Q : Set X3 := {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi}
  let w : X3 → CValue := fun x =>
    Ri x (((u : Carrier muX) : X3 → CValue) x)
  let F : X3 → CValue := fun x =>
    Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u :
      Carrier muX) : X3 → CValue) x) - WN x (w x)
  (∀ x ∈ S, 0 < B x) →
  ∀ phi : X3 → ℝ, ContDiff ℝ 1 phi → HasCompactSupport phi →
    tsupport phi ⊆ Q →
    let alpha : CValue → CValue := Input2OrdinaryModelPolynomial141.alphaC
    let beta : CValue → CValue := Input2OrdinaryModelCurrent141.betaC
    let Ctan : Fin 3 → CValue → CValue := Input2OrdinaryModelCurrent141.CtanC
    let L : X3 → ℝ := fun x =>
      (⟪beta (w x), w x⟫_ℂ).re *
          fderiv ℝ phi x (Pi.single (2 : Fin 3) 1) +
        ∑ j : Fin 2,
          (⟪beta (Ctan j.castSucc (w x)), w x⟫_ℂ).re *
            fderiv ℝ phi x (Pi.single j.castSucc 1)
    let J : X3 → ℝ := fun x =>
      ((2 / x 2) * (‖w x‖ ^ 2 + ((1 : ℝ) / 9) *
        ‖alpha (alpha (w x)) - w x‖ ^ 2) +
        2 * (⟪beta (-(G 2 (F x))), w x⟫_ℂ).re) * phi x
    Integrable L muX ∧ Integrable J muX ∧
      (∫ x : X3, L x ∂muX) = -(∫ x : X3, J x ∂muX) := by
  intro B c s R Ri G M X WN HN S Q w F hB phi hphi hphic hsub alpha beta Ctan L J
  obtain ⟨hw, hF, _, v, hv, hv_lim, hH_lim⟩ :=
    Input2OrdinaryPlateauStrip167.plateau_strip_approximation
      d hs u K0 hK0 hu lo hi hlo hlh rho hrho hrhob hrhopos hplateau
      chi hchi hc hpos hone hB
  let vn : ℕ → X3 → CValue := fun n x => Ri x ((v n).val x)
  have hvn : ∀ n, ContDiff ℝ 1 (vn n) := fun n => (hv n).2.1
  have hseq : ∀ n, MemLp (vn n) 2 (muX.restrict Q) ∧
      MemLp (HN (vn n)) 2 (muX.restrict Q) :=
    fun n => ⟨((hv n).2.2.2.1).restrict Q, ((hv n).2.2.2.2).restrict Q⟩
  have hstrip : Integrable L muX ∧ Integrable J muX ∧
      (∫ x : X3, L x ∂muX) = -(∫ x : X3, J x ∂muX) :=
    Input2OrdinaryStripCurrent172.weak_current_of_strip_graph_limit
      lo hi hlo hlh w F vn hvn hw hF hseq hv_lim hH_lim phi hphi hphic hsub
  exact hstrip
end Input2OrdinaryAdjointCurrent172

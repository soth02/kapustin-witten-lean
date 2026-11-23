import A3PhysicalJetRows
import A3PhysicalRoundtrip
import A3UniformGeometryMeasure
import A3LocalizedNormalizedEnergy

set_option autoImplicit false
noncomputable section
namespace KWA3PhysicalEnergyJets
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWA1PullbackJets KWAlignedAugmentedSource
open KWA3NormIntegrals KWA3CoreIBP Set
open KWStaticKWDerivatives (coordDeriv)
open scoped ContDiff
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- The physical120-slot jet from inverse-coordinate matrices. D is height
times the actual derivative of K, so its term acts on the Hardy slot. -/
def pullJet (K : Mat) (D : Fin 4 → Mat) (z : JetValue) : JetValue :=
  (WithLp.equiv 2 _).symm fun a =>
    if h : a.1.val=0 then
      ∑ j : Fin 4, K j a.2.2.1 * z (0,a.2.1,j,a.2.2.2)
    else
      ∑ j : Fin 4,
        (D ⟨a.1.val-1,by omega⟩ j a.2.2.1 * z (0,a.2.1,j,a.2.2.2) +
          K j a.2.2.1 * ∑ m : Fin 4, K m ⟨a.1.val-1,by omega⟩ *
            z (m.succ,a.2.1,j,a.2.2.2))

theorem pullJet_hardy (K : Mat) (D : Fin 4 → Mat) (z : JetValue) (a : Slot) :
    pullJet K D z (0,a)=∑j : Fin 4,K j a.2.1*z (0,a.1,j,a.2.2) := rfl

theorem pullJet_derivative (K : Mat) (D : Fin 4 → Mat) (z : JetValue)
    (i : Fin 4) (a : Slot) :
    pullJet K D z (i.succ,a)=∑j : Fin 4,
      (D i j a.2.1*z (0,a.1,j,a.2.2)+
        K j a.2.1*∑m : Fin 4,K m i*z (m.succ,a.1,j,a.2.2)) := by
  simp [pullJet]

theorem pullback_coefficient (H : Point → Point) (u : Correction) (p : Point) (a : Slot) :
    coefficient (correctionPullback H u) p a =
      ∑j : Fin 4,jacobian H p j a.2.1*coefficient u (H p) (a.1,j,a.2.2) := by
  by_cases ha : a.1=0 <;>
    simp [coefficient,ha,correctionPullback,oneFormPullback,jacobian]

theorem pullback_derivative (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (u : Correction) (p : Point)
    (hu : DifferentiableAt ℝ (correctionValue u) (H p)) (i : Fin 4) (a : Slot) :
    coordDeriv (fun q=>coefficient (correctionPullback H u) q a) p i =
      ∑j : Fin 4,
        (jacobianJet H p i j a.2.1*coefficient u (H p) (a.1,j,a.2.2)+
          jacobian H p j a.2.1*∑m : Fin 4,jacobian H p m i*
            coordDeriv (fun q=>coefficient u q (a.1,j,a.2.2)) (H p) m) := by
  have hA := pullback_jets H hH u.1 p hu.fst
  have hB := pullback_jets H hH u.2 p hu.snd
  by_cases ha : a.1=0
  · simpa only [coefficient,ha,if_pos,KWStaticKWReconstruction.derivatives,
      correctionPullback,jetPull] using congrArg (fun z=>z i a.2.1 a.2.2) hA
  · simpa only [coefficient,ha,if_false,KWStaticKWReconstruction.derivatives,
      correctionPullback,jetPull] using congrArg (fun z=>z i a.2.1 a.2.2) hB

theorem energyJet_pullback (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (u : Correction) (p : Point)
    (hp : p∈halfSpace) (hy : (H p) 3=p 3)
    (hu : DifferentiableAt ℝ (correctionValue u) (H p)) :
    energyJet 0 (correctionPullback H u) p =
      pullJet (jacobian H p) (p 3 • jacobianJet H p) (energyJet 0 u (H p)) := by
  ext a
  rcases a with ⟨i,a⟩
  refine Fin.cases ?_ (fun axis=>?_) i
  · rw [energyJet_hardy,weightedCorrection_zero,pullJet_hardy,pullback_coefficient]
    simp only [energyJet_hardy,weightedCorrection_zero,hy]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [energyJet_derivative,weightedCorrection_zero,pullJet_derivative,
      pullback_derivative H hH u p hu]
    simp only [energyJet_hardy,energyJet_derivative,weightedCorrection_zero,hy,
      Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hne : p 3≠0 := ne_of_gt hp
    field_simp
    ring

theorem entry_bound (K : Mat) (i j : Fin 4) :
    |K i j|≤‖K‖ :=
  (norm_le_pi_norm (K i) j).trans (norm_le_pi_norm K i)

theorem pullJet_component_bound (K : Mat) (D : Fin 4 → Mat)
    (hK : ‖K‖≤2) (hD : ‖D‖≤1) (z : JetValue) (a : Fin 5 × Slot) :
    |pullJet K D z a|≤68*‖z‖ := by
  have hk (i j : Fin 4) : |K i j|≤2 := (entry_bound K i j).trans hK
  have hd (i j k : Fin 4) : |D i j k|≤1 :=
    ((entry_bound (D i) j k).trans (norm_le_pi_norm D i)).trans hD
  have hz (i : Fin 5 × Slot) : |z i|≤‖z‖ := PiLp.norm_apply_le z i
  have hin (i : Fin 4) (a : Slot) :
      |∑m : Fin 4,K m i*z (m.succ,a)|≤8*‖z‖ := by
    calc
      _ ≤ ∑m : Fin 4,|K m i*z (m.succ,a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_m : Fin 4,2*‖z‖ := by
        apply Finset.sum_le_sum
        intro m _
        rw [abs_mul]
        exact mul_le_mul (hk m i) (hz _) (abs_nonneg _) (by norm_num)
      _ = _ := by simp; ring
  rcases a with ⟨i,a⟩
  refine Fin.cases ?_ (fun axis=>?_) i
  · rw [pullJet_hardy]
    calc
      _ ≤ ∑j : Fin 4,|K j a.2.1*z (0,a.1,j,a.2.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_j : Fin 4,2*‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hk _ _) (hz _) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by simp; nlinarith [norm_nonneg z]
  · rw [pullJet_derivative]
    calc
      _ ≤ ∑j : Fin 4,|D axis j a.2.1*z (0,a.1,j,a.2.2)+
          K j a.2.1*∑m : Fin 4,K m axis*z (m.succ,a.1,j,a.2.2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑_j : Fin 4,17*‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ ≤ |D axis j a.2.1*z (0,a.1,j,a.2.2)|+
              |K j a.2.1*∑m : Fin 4,K m axis*z (m.succ,a.1,j,a.2.2)| := abs_add_le _ _
          _ ≤ 1*‖z‖+2*(8*‖z‖) := by
            simp only [abs_mul]
            exact add_le_add
              (mul_le_mul (hd _ _ _) (hz _) (abs_nonneg _) (by norm_num))
              (mul_le_mul (hk _ _) (hin axis (a.1,j,a.2.2)) (abs_nonneg _) (by norm_num))
          _ = _ := by ring
      _ = _ := by simp; ring

theorem pullJet_norm_sq_bound (K : Mat) (D : Fin 4 → Mat)
    (hK : ‖K‖≤2) (hD : ‖D‖≤1) (z : JetValue) :
    ‖pullJet K D z‖^2≤554880*‖z‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  calc
    _ ≤ ∑_a : Fin 5 × Slot,(68*‖z‖)^2 := by
      apply Finset.sum_le_sum
      intro a _
      exact pow_le_pow_left₀ (norm_nonneg _) (pullJet_component_bound K D hK hD z a) 2
    _ = _ := by simp [Slot]; ring

end KWA3PhysicalEnergyJets

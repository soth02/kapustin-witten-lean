import A4LoopMatrix

noncomputable section
namespace KWA4LoopGauge
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWA4LoopMatrix Set
local instance : NormedAddCommGroup Mat2 := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat2 := Matrix.normedSpace

/-- A single-valued matrix function on the ordinary boundary, with an explicit
within-interval gauge law. No parallel path or monodromy is an input. -/
structure BoundaryGauge (d : Data) (s : Amplitude) (k : BoundaryPoint → Mat2) : Prop where
  regular : ContDiffOn ℝ 1 k (ordinaryBoundary d)
  unitary : ∀ q ∈ ordinaryBoundary d, (k q).conjTranspose*k q=1
  determinant : ∀ q ∈ ordinaryBoundary d, Matrix.det (k q)=1
  connection : ∀ gamma : OrdinaryLoop d, ∀ j < gamma.count, ∀ t ∈ Icc (0:ℝ) 1,
    loopConnection d s gamma j t =
      k (gamma.segment j t)*loopConnection d 0 gamma j t*(k (gamma.segment j t)).conjTranspose -
        derivWithin (fun u => k (gamma.segment j u)) (Icc (0:ℝ) 1) t *
          (k (gamma.segment j t)).conjTranspose

def transportedLift (d : Data) (gamma : OrdinaryLoop d) (k : BoundaryPoint → Mat2)
    (g : ℕ → ℝ → Mat2) (j : ℕ) (t : ℝ) : Mat2 :=
  k (gamma.segment j t)*g j t*(k (gamma.segment 0 0)).conjTranspose

theorem path_regular (d : Data) (s : Amplitude) (k : BoundaryPoint → Mat2)
    (hk : BoundaryGauge d s k) (gamma : OrdinaryLoop d) (j : ℕ) (hj : j < gamma.count) :
    ContDiffOn ℝ 1 (fun t => k (gamma.segment j t)) (Icc 0 1) :=
  hk.regular.comp (gamma.regular j hj) (gamma.avoids j hj)

theorem transported_parallel (d : Data) (s : Amplitude) (k : BoundaryPoint → Mat2)
    (hk : BoundaryGauge d s k) (gamma : OrdinaryLoop d) (g : ℕ → ℝ → Mat2)
    (hg : ParallelLift d 0 gamma g) :
    ParallelLift d s gamma (transportedLift d gamma k g) := by
  have hstart := gamma.avoids 0 gamma.count_pos 0 (by norm_num)
  have hu0 := hk.unitary _ hstart
  have hd0 := hk.determinant _ hstart
  have hright : k (gamma.segment 0 0)*(k (gamma.segment 0 0)).conjTranspose=1 :=
    Matrix.mul_eq_one_comm.mp hu0
  have hstar : ((k (gamma.segment 0 0)).conjTranspose).conjTranspose*
      (k (gamma.segment 0 0)).conjTranspose=1 := by simpa using hright
  refine ⟨?_,?_,?_⟩
  · simp [transportedLift,hg.1,hright]
  · intro j hj
    simp only [transportedLift,gamma.joins j hj,hg.2.1 j hj]
  · intro j hj
    have hkr := path_regular d s k hk gamma j hj
    refine ⟨matrix_mul_regular _ _ _ (matrix_mul_regular _ _ _ hkr (hg.2.2 j hj).1)
      contDiffOn_const,?_⟩
    intro t ht
    have hku := hk.unitary _ (gamma.avoids j hj t ht)
    have hkd := hk.determinant _ (gamma.avoids j hj t ht)
    obtain ⟨hgu,hgd,hder⟩ := (hg.2.2 j hj).2 t ht
    refine ⟨unitary_mul _ _ (unitary_mul _ _ hku hgu) hstar,?_,?_⟩
    · simp [transportedLift,Matrix.det_mul,Matrix.det_conjTranspose,hkd,hgd,hd0]
    · have hdk := (hkr.differentiableOn (by norm_num) t ht).hasDerivWithinAt
      have hprod := matrix_mul_within _ _ _ _ _ t hdk hder
      have hfinal := matrix_mul_within _ _ _ _ _ t hprod
        (hasDerivWithinAt_const t (Icc (0:ℝ) 1) (k (gamma.segment 0 0)).conjTranspose)
      simp only [mul_zero,add_zero] at hfinal
      convert hfinal using 1
      rw [hk.connection gamma j hj t ht]
      exact (gauge_derivative_algebra _ _ _ _ _ hku).symm

theorem prescribed_monodromy_of_boundary_gauge (d : Data) (s : Amplitude)
    (k : BoundaryPoint → Mat2) (hk : BoundaryGauge d s k) (gamma : OrdinaryLoop d) :
    PrescribedMonodromy d s gamma := by
  obtain ⟨g,hg,n,hn,hend⟩ := KWTargetStaticMonodromy.prescribed_monodromy_zero d gamma
  refine ⟨transportedLift d gamma k g,transported_parallel d s k hk gamma g hg,n,hn,?_⟩
  have hu := hk.unitary _ (gamma.avoids 0 gamma.count_pos 0 (by norm_num))
  have hr := Matrix.mul_eq_one_comm.mp hu
  simp only [transportedLift,gamma.closed,hend]
  rw [mul_smul_comm,mul_one,smul_mul_assoc,hr]

end KWA4LoopGauge

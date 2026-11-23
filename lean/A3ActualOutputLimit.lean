import A3LocalOutput

noncomputable section
namespace KWA3ActualOutputLimit
open KWTargetPerturbation KWTargetEnergy KWA3OutputL2 MeasureTheory Filter
open KWAlignedAugmentedSource
open scoped Topology

/-- A completed output limit agrees with the actual pointwise limit of its
representatives. No L2 assumption on that actual limit is needed. -/
theorem represents_of_pointwise_limit (X : ℕ → OutputL2) (x : OutputL2)
    (F : ℕ → Output) (f : Output)
    (hx : Tendsto X atTop (𝓝 x))
    (hrep : ∀ n, RepresentsOutput (F n) (X n))
    (hf : ∀ᵐ p ∂halfSpaceMeasure,
      Tendsto (fun n => pack (F n p)) atTop (𝓝 (pack (f p)))) :
    RepresentsOutput f x := by
  obtain ⟨a,ha,hxa⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂halfSpaceMeasure, ∀ n, X n p = pack (F n p) :=
    ae_all_iff.mpr hrep
  filter_upwards [hxa,hall,hf] with p hp hr hl
  have he : (fun n => X (a n) p) = (fun n => pack (F (a n) p)) :=
    funext (fun n => hr (a n))
  rw [he] at hp
  exact tendsto_nhds_unique hp (hl.comp ha.tendsto_atTop)

theorem represented_memLp (f : Output) (x : OutputL2)
    (hx : RepresentsOutput f x) :
    MemLp (fun p => pack (f p)) 2 halfSpaceMeasure :=
  (memLp_congr_ae hx).mp (Lp.memLp x)

end KWA3ActualOutputLimit

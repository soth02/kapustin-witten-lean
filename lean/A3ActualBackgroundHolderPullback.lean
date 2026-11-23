import A3ActualBackgroundHolderGeometry
noncomputable section
namespace KWA3ActualBackgroundHolderPullback
open Set Metric KWTargetPerturbation KWTargetApproximation KWA3HolderSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Height preservation carries the weight exactly. The original Holder
radius is used only for close image pairs; all other pairs use the value bound. -/
theorem weightedHolder_comp_height (Ω Λ : Set Point) (T : Point→Point)
    (hΩ : HeightPatch Ω) (hmap : MapsTo T Ω Λ)
    (height : ∀p∈Ω,T p 3=p 3) (L : ℝ) (hL : 1≤L)
    (hLip : ∀p∈Ω,∀q∈Ω,dist (T p) (T q)≤L*dist p q)
    (a gamma : ℝ) (hg : 0<gamma) (f : Point→F)
    (hf : WeightedHolderOn Λ a gamma f) :
    WeightedHolderOn Ω a gamma (fun p=>f (T p)) := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  let D := C+2*C*(2*L)^gamma
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hpw : 0≤(2*L)^gamma := Real.rpow_nonneg (by positivity) _
  have hD : 0≤D := by dsimp [D]; positivity
  have hCD : C≤D := by dsimp [D]; nlinarith
  have hnorm (p : Point) (hp : p∈Ω) :
      normalizedField a (fun p=>f (T p)) p=normalizedField a f (T p) := by
    simp only [normalizedField,height p hp]
  refine ⟨D,hD,?_,?_⟩
  · intro p hp
    rw [hnorm p hp]
    exact (hval _ (hmap hp)).trans hCD
  · intro p hp q hq _hpq
    rw [hnorm p hp,hnorm q hq]
    have hy := (hΩ p hp).1
    have hr : 0≤dist p q/p 3 := div_nonneg dist_nonneg hy.le
    have hrpow : 0≤(dist p q/p 3)^gamma := Real.rpow_nonneg hr _
    have himage : dist (T p) (T q)/(T p) 3 ≤ L*(dist p q/p 3) := by
      rw [height p hp]
      exact (div_le_div_of_nonneg_right (hLip p hp q hq) hy.le).trans_eq (by ring)
    by_cases hclose : dist (T p) (T q)≤(T p) 3/2
    · have hb := hdiff _ (hmap hp) _ (hmap hq) hclose
      have hpow := Real.rpow_le_rpow
        (div_nonneg dist_nonneg (by rw [height p hp]; exact hy.le)) himage hg.le
      have hLL : L^gamma≤(2*L)^gamma := Real.rpow_le_rpow hL0.le (by linarith) hg.le
      have hconst : C*L^gamma≤D := by dsimp [D]; nlinarith
      calc
        _ ≤ C*(dist (T p) (T q)/(T p) 3)^gamma := hb
        _ ≤ C*(L*(dist p q/p 3))^gamma := mul_le_mul_of_nonneg_left hpow hC
        _ = (C*L^gamma)*(dist p q/p 3)^gamma := by
          rw [Real.mul_rpow hL0.le hr]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconst hrpow
    · have hsep : (1:ℝ)≤(2*L)*(dist p q/p 3) := by
        have hh := lt_of_not_ge hclose
        rw [height p hp] at hh
        have hl := hLip p hp q hq
        have hd : p 3≤2*L*dist p q := by nlinarith
        exact (le_div_iff₀ hy).mpr (by simpa only [one_mul] using hd) |>.trans_eq (by ring)
      have hpow : 1≤(2*L)^gamma*(dist p q/p 3)^gamma := by
        rw [←Real.mul_rpow (by positivity) hr]
        exact Real.one_le_rpow hsep hg.le
      have hv : ‖normalizedField a f (T p)-normalizedField a f (T q)‖≤2*C := by
        exact (norm_sub_le _ _).trans (by linarith [hval _ (hmap hp),hval _ (hmap hq)])
      calc
        _ ≤ 2*C := hv
        _ ≤ 2*C*((2*L)^gamma*(dist p q/p 3)^gamma) :=
          le_mul_of_one_le_right (by positivity) hpow
        _ ≤ D*(dist p q/p 3)^gamma := by dsimp [D]; nlinarith

end KWA3ActualBackgroundHolderPullback

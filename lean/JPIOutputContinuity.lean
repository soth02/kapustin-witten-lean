import JPIContinuity
set_option autoImplicit false
open scoped BigOperators
open KWCPhys363
namespace JPIOutputContinuity

theorem mv_continuousOn (S : Set (ℝ × ℝ)) (B : ℝ × ℝ → Mat24)
    (w : ℝ × ℝ → C24) (hB : ContinuousOn B S) (hw : ContinuousOn w S) :
    ContinuousOn (fun th => mv (B th) (w th)) S := by
  apply continuousOn_pi.2
  intro i
  unfold mv
  apply continuousOn_finset_sum
  intro k hk
  have hb : ContinuousOn (fun th => B th i k) S :=
    (continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn hB)
  have hwk : ContinuousOn (fun th => w th k) S :=
    (continuous_apply k).comp_continuousOn hw
  exact (Complex.continuous_ofReal.comp_continuousOn hb).mul hwk

theorem output_continuousOn (n : ℤ) (g : ℝ → P)
    (hw : ContinuousOn (fun th : ℝ × ℝ => extend (g th.1) th.2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1))
    (hd : ContinuousOn (fun th : ℝ × ℝ => heightDeriv (g th.1) th.2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1))
    (ha : ContinuousOn (fun th : ℝ × ℝ => angular n (g th.1) th.2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) :
    ContinuousOn (fun th : ℝ × ℝ => Tn n (g th.1) th.2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  have ht : ContinuousOn (fun th : ℝ × ℝ => th.2) S := continuous_snd.continuousOn
  have hp : ContinuousOn (fun th : ℝ × ℝ => p th.2) S := by unfold p; fun_prop
  have hs : ContinuousOn (fun th : ℝ × ℝ => s th.2) S := by unfold s p; fun_prop
  have hq : ContinuousOn (fun th : ℝ × ℝ => q th.2) S := by unfold q; fun_prop
  have hs0 (th : ℝ × ℝ) (hth : th ∈ S) : s th.2 ≠ 0 := by
    have hh : th.2 ∈ Set.Ioo (0 : ℝ) 1 := hth.2
    have hp0 : 0 < p th.2 := by unfold p; nlinarith [hh.1, hh.2]
    exact ne_of_gt (Real.sqrt_pos.2 hp0)
  have hq0 (th : ℝ × ℝ) (_hth : th ∈ S) : q th.2 ≠ 0 := by
    unfold q
    nlinarith [sq_nonneg th.2]
  have htq0 (th : ℝ × ℝ) (hth : th ∈ S) : th.2 * q th.2 ≠ 0 :=
    mul_ne_zero (ne_of_gt hth.2.1) (hq0 th hth)
  have hi := hs.inv₀ hs0
  have hc1 := hp.div (ht.mul hq) htq0
  have hc2 : ContinuousOn (fun th : ℝ × ℝ => (1 + 3 * th.2^2) / (th.2 * q th.2)) S :=
    (continuousOn_const.add (continuousOn_const.mul (ht.pow 2))).div (ht.mul hq) htq0
  have hac : ContinuousOn (fun th : ℝ × ℝ => a th.2) S := by
    unfold a
    exact (continuousOn_const.mul hp).div hq hq0
  have hM : ContinuousOn (fun th : ℝ × ℝ => (M th.2).transpose) S := by
    apply continuousOn_pi.2; intro i
    apply continuousOn_pi.2; intro k
    simp only [M, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hA : ContinuousOn (fun th : ℝ × ℝ => KWCPhys363.A th.2) S := by
    unfold KWCPhys363.A
    exact (hp.smul continuousOn_const).sub ((ht.mul hs).smul continuousOn_const)
  have hC : ContinuousOn (fun th : ℝ × ℝ => C th.2) S := by
    unfold C
    exact hi.smul continuousOn_const
  have hV : ContinuousOn (fun th : ℝ × ℝ => V0 th.2) S := by
    unfold V0
    exact (hc1.smul continuousOn_const).add (hc2.smul continuousOn_const)
  have hL := mv_continuousOn S (fun _ => L) _ continuousOn_const hw
  have hmid := (mv_continuousOn S _ _ hA hd).add
    (mv_continuousOn S _ _ hC (ha.add
      ((Complex.continuous_ofReal.comp_continuousOn hac).smul hL)))
  exact mv_continuousOn S _ _ hM (hmid.add (mv_continuousOn S _ _ hV hw))

theorem pairing_continuousOn (S : Set (ℝ × ℝ)) (w z : ℝ × ℝ → C24)
    (hw : ContinuousOn w S) (hz : ContinuousOn z S) :
    ContinuousOn (fun th => (∑ i : Fin 24, star (w th i) * z th i).re) S := by
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finset_sum
  intro i hi
  exact ((continuous_apply i).comp_continuousOn hw).star.mul
    ((continuous_apply i).comp_continuousOn hz)

end JPIOutputContinuity

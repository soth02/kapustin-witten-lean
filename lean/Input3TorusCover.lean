import CubeOrthogonality1160
import Input3MathlibAddCircleMulti
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Algebra.Ring.Periodic

open Function Set Topology
open scoped BigOperators
noncomputable section
namespace Input3CubeTorus
abbrev Tangent := Fin 3 → ℝ
abbrev Torus := UnitAddTorus (Fin 3)

noncomputable def unitCover (x : Tangent) : Torus := fun j => (x j : UnitAddCircle)

theorem unitCover_quotient : IsQuotientMap unitCover := by
  have hsur : Surjective ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.mk_surjective
  have hopen : IsOpenMap unitCover :=
    IsOpenMap.piMap (f := fun _ : Fin 3 => ((↑) : ℝ → UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenMap_coe) (Filter.Eventually.of_forall fun _ => hsur)
  apply hopen.isQuotientMap
  · exact continuous_pi fun j => (QuotientAddGroup.continuous_mk).comp (continuous_apply j)
  · intro t
    choose x hx using fun j => hsur (t j)
    exact ⟨x, funext hx⟩

theorem same_lift {f : Tangent → ℂ} (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x)
    {x y : Tangent} (he : unitCover x = unitCover y) : f ((6 : ℝ) • x) = f ((6 : ℝ) • y) := by
  have hcoord (j : Fin 3) : ∃ m : ℤ, (m : ℝ) = x j - y j := by
    have hz : ((x j - y j : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun he j)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  choose m hm using hcoord
  have per (j : Fin 3) : Function.Periodic f (m j • Pi.single j (6 : ℝ)) :=
    (show Function.Periodic f (Pi.single j (6 : ℝ)) from fun x => hp x j).zsmul _
  have P : Function.Periodic f (∑ j : Fin 3, m j • Pi.single j (6 : ℝ)) := by
    rw [Fin.sum_univ_three]
    exact ((per 0).add_period (per 1)).add_period (per 2)
  have hh : (6 : ℝ) • x = (6 : ℝ) • y + ∑ j : Fin 3, m j • Pi.single j (6 : ℝ) := by
    funext i
    change 6 * x i = 6 * y i + (∑ j : Fin 3, m j • (Pi.single j (6 : ℝ) : Tangent)) i
    rw [Finset.sum_apply]
    fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply, hm, zsmul_eq_mul] <;> ring
  rw [hh, P]

noncomputable def descended (f : Tangent → ℂ) (hc : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x) : C(Torus,ℂ) where
  toFun z := f ((6 : ℝ) • surjInv unitCover_quotient.surjective z)
  continuous_toFun := by
    apply unitCover_quotient.continuous_iff.mpr
    have he : (fun z => f ((6 : ℝ) • surjInv unitCover_quotient.surjective z)) ∘ unitCover =
        (fun x => f ((6 : ℝ) • x)) := funext fun x => same_lift hp (surjInv_eq _ _)
    rw [he]
    exact hc.comp (continuous_const.smul continuous_id)

theorem descended_apply (f : Tangent → ℂ) (hc : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x) (x : Tangent) :
    descended f hc hp (unitCover x) = f ((6 : ℝ) • x) :=
  same_lift hp (surjInv_eq _ _)

theorem character_scale (n : Fin 3 → ℤ) (x : Tangent) :
    UnitAddTorus.mFourier n (unitCover x) = CubeOrthogonality1160.phase 3 n ((6 : ℝ) • x) := by
  change (∏ j : Fin 3, fourier (n j) ((x j : ℝ) : UnitAddCircle)) = _
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  unfold CubeOrthogonality1160.phase
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply, Complex.ofReal_div, Complex.ofReal_mul]
  ring

end Input3CubeTorus

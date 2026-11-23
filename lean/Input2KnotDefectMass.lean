import Input2FloorLocalization
import Input2LocalKnotMassDiagonal325

open KWTargetApproximation KWMinimumTarget KWHx644 KWSzaHtail258 KWSeamm280
open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option autoImplicit false
namespace Input2ActualDomain

def radius (c : ℝ) (x : X3) := Real.sqrt ((x 0-c)^2+(x 1)^2+(x 2)^2)

def KnotMass (c ρ : ℝ) (u : E) : Prop :=
  IntegrableOn (fun x : X3 => ‖(u:X3→CValue) x‖^2/radius c x)
    {x : X3 | 0<radius c x ∧ radius c x<ρ/2} muX

theorem knotMass_mono {c ρ σ : ℝ} {u : E} (h : KnotMass c ρ u) (hσ : σ≤ρ) : KnotMass c σ u :=
  h.mono_set (fun _ hx => ⟨hx.1,hx.2.trans_le (by linarith)⟩)

theorem zero_of_knot_masses (d : Data) (hs : ScalarData d) (u : (core d hs.1).adjoint.domain)
    (he : (core d hs.1).adjoint u=Complex.I • (u:E)) {ρ : ℝ} (hρ : 0<ρ)
    (hp : KnotMass d.a ρ u) (hm : KnotMass (-d.a) ρ u) : (u:E)=0 := by
  have hh := Input2LocalKnotMassDiagonal325.diagonal_of_local_knot_mass d hs u ρ hρ hp
    (by simpa only [KnotMass,radius,sub_neg_eq_add] using hm)
  rw [he,inner_smul_left,inner_smul_right,Complex.conj_I] at hh
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  apply (mul_eq_zero.mp (show Complex.I*⟪(u:E),(u:E)⟫_ℂ=0 by linear_combination (-1/2:ℂ)*hh)).resolve_left Complex.I_ne_zero

theorem bad_knot_of_defect (d : Data) (hs : ScalarData d) (u : (core d hs.1).adjoint.domain)
    (he : (core d hs.1).adjoint u=Complex.I • (u:E)) (hu : (u:E)≠0) :
    (∀ ρ : ℝ, 0<ρ → ¬KnotMass d.a ρ u) ∨ (∀ ρ : ℝ, 0<ρ → ¬KnotMass (-d.a) ρ u) := by
  classical
  by_cases h : ∃ ρ : ℝ, 0<ρ ∧ KnotMass d.a ρ u
  · obtain ⟨ρ,hr,hp⟩ := h
    right;intro σ hσ hm
    exact hu (zero_of_knot_masses d hs u he (lt_min hr hσ) (knotMass_mono hp (min_le_left ..)) (knotMass_mono hm (min_le_right ..)))
  · exact Or.inl (fun ρ hr hm => h ⟨ρ,hr,hm⟩)

def DefectKnotMass (d : Data) : Prop := ∀ _hd : ValidData d, ∀ hs : ScalarData d,
  ∀ u : (core d hs.1).adjoint.domain, (core d hs.1).adjoint u=Complex.I • (u:E) →
    ∃ ρ : ℝ, 0<ρ ∧ KnotMass d.a ρ u ∧ KnotMass (-d.a) ρ u

theorem domain_iff_defect_knot_mass (d : Data) : DomainPackage d ↔ DefectKnotMass d := by
  rw [domain_iff_one_defect]
  constructor
  · intro h hd hs u he
    have h0 := h hd hs u he
    have hz (c : ℝ) : KnotMass c 1 u := by
      unfold KnotMass
      have eq : (fun x : X3 => ‖((u:E):X3→CValue) x‖^2/radius c x)=ᵐ[muX] 0 := by
        filter_upwards [Lp.coeFn_zero CValue 2 muX] with x hx
        simp only [h0,hx,Pi.zero_apply,norm_zero,zero_pow (by decide : 2≠0),zero_div]
      exact (integrableOn_zero : IntegrableOn (0:X3→ℝ) _ muX).congr (ae_restrict_of_ae eq.symm)
    exact ⟨1,by norm_num,hz _,hz _⟩
  · intro h hd hs u he
    obtain ⟨ρ,hr,hp,hm⟩ := h hd hs u he
    exact zero_of_knot_masses d hs u he hr hp hm

theorem annihilator_of_defect_knot_mass (d : Data) (h : DefectKnotMass d) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  Input2DomainZeroAnnihilator055.hannihilator_of_dom d ((domain_iff_defect_knot_mass d).mpr h)

end Input2ActualDomain

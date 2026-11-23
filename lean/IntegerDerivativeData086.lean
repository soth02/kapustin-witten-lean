/-
Packet 086 frozen DATA module.

ONLY the literal abbreviations frozen in the packet-086 plan
(`work/auto-kw-angular-review-085/NEXT-PLAN.md`, "Exact interfaces and required
outputs").  They organise quantities that already exist in the accepted chain:

* `uMer086 p r h` / `vMer086 p r h` are *definitionally* the accepted
  `KWIntPhys085.uMer085 / vMer085` (the real / imaginary meridian coefficients
  of the ACTUAL pair at radius `r`, height `h`);
* `du086 / dv086` are the literal height derivatives `deriv (fun t => u(t) j) h`;
* `Um086 / Vm086` are the winding-`m` real rotation coefficients
    `U_m(φ,u,v) j = cos(mφ) * U065 φ u j - sin(mφ) * U065 φ v j`
    `V_m(φ,u,v) j = sin(mφ) * U065 φ u j + cos(mφ) * U065 φ v j`.
  The angle inside `U065` is `φ`, NEVER `m*φ`; the winding index enters only the
  scalar phase, exactly as in the frozen `Xi084` convention.

No regularity, derivative, covariance, integrability or energy statement appears
here and nothing is concluded.  The three `m = 1` reduction lemmas at the end are
`rfl`-level definitional bridges to the accepted `uPhi076 / vPhi076`, recorded so
that dependent modules can check the convention rather than restate it.
-/
import IntegerPhysical085

set_option autoImplicit false

noncomputable section

namespace KWData086

open KWValueCarrier KWAngularOperator
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWModeRot076 KWInteger084 KWPole065
open KWIntPhys085

/-- The 24 real meridian coefficients of the FIRST field (accepted `uMer085`). -/
noncomputable def uMer086 (p : Pair084) (r h : ℝ) : Fin 24 → ℝ := uMer085 p r h

/-- The 24 real meridian coefficients of the SECOND field (accepted `vMer085`). -/
noncomputable def vMer086 (p : Pair084) (r h : ℝ) : Fin 24 → ℝ := vMer085 p r h

/-- The literal height derivative of the first meridian coefficient vector. -/
noncomputable def du086 (p : Pair084) (r h : ℝ) : Fin 24 → ℝ :=
  fun j => deriv (fun t : ℝ => uMer085 p r t j) h

/-- The literal height derivative of the second meridian coefficient vector. -/
noncomputable def dv086 (p : Pair084) (r h : ℝ) : Fin 24 → ℝ :=
  fun j => deriv (fun t : ℝ => vMer085 p r t j) h

/-- `U_m(φ, u, v)`: the winding-`m` real part coefficient vector. -/
noncomputable def Um086 (m : ℤ) (φ : ℝ) (u v : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun j => Real.cos ((m : ℝ) * φ) * U065 φ u j - Real.sin ((m : ℝ) * φ) * U065 φ v j

/-- `V_m(φ, u, v)`: the winding-`m` imaginary part coefficient vector. -/
noncomputable def Vm086 (m : ℤ) (φ : ℝ) (u v : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun j => Real.sin ((m : ℝ) * φ) * U065 φ u j + Real.cos ((m : ℝ) * φ) * U065 φ v j

/-! ### Definitional bridges (convention checks only, no mathematical content) -/

theorem uMer086_eq (p : Pair084) (r h : ℝ) : uMer086 p r h = uMer085 p r h := rfl

theorem vMer086_eq (p : Pair084) (r h : ℝ) : vMer086 p r h = vMer085 p r h := rfl

theorem Um086_one (φ : ℝ) (u v : Fin 24 → ℝ) : Um086 1 φ u v = uPhi076 φ u v := by
  funext j; simp [Um086, uPhi076]

theorem Vm086_one (φ : ℝ) (u v : Fin 24 → ℝ) : Vm086 1 φ u v = vPhi076 φ u v := by
  funext j; simp [Vm086, vPhi076]

end KWData086

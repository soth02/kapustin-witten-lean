/-
Packet 098 -- the physical coefficient bridge.

`physical_matrix_eq098` identifies the ACTUAL derivative-defined physical matrix
`KWPhysK2096.Kphys2_096` with the frozen 097 structural table `KWJoin097.KtabAsm097`
at every interior height and every coordinate pair.

The parent owns only the join.  The three universal suppliers are:

  lane A : `B096 = Btab097` and `H096 = Htab097` on `0 < h < 1`;
  lane B : `HasDerivAt (fun t => Btab097 t i j) (dBtab097 h i j) h` and
           `Htab097 - dBtab097 = Rtab097`;
  lane C : `S096 = Stab097` on `0 < h < 1`.

Here they are taken as EXPLICIT hypotheses so the join compiles and is auditable
before the lanes return (hypothesis-first assembly, packets 077/086/090).  The
unconditional `physical_matrix_eq098` is stated in the consuming module once the
lane modules exist.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import PhysicalK2Final097
import Mathlib.Analysis.Calculus.Deriv.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPhysicalBridge098

open KWPhysK2096 KWSparse097

/-- The actual `B` derivative is transported to the frozen table derivative by the
lane-A product identity on the open interval and the lane-B table derivative. -/
theorem deriv_B096_eq098 {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hB : ∀ t : ℝ, 0 < t → t < 1 → ∀ i j : Fin 24, B096 t i j = Btab097 t i j)
    (hdB : ∀ i j : Fin 24, HasDerivAt (fun t : ℝ => Btab097 t i j) (dBtab097 h i j) h)
    (i j : Fin 24) :
    deriv (fun t : ℝ => B096 t i j) h = dBtab097 h i j := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds h := Ioo_mem_nhds h0 h1
  have hev : (fun t : ℝ => B096 t i j) =ᶠ[nhds h] (fun t : ℝ => Btab097 t i j) := by
    filter_upwards [hmem] with t ht
    exact hB t ht.1 ht.2 i j
  exact ((hdB i j).congr_of_eventuallyEq hev).deriv

/-- **Universal R.**  `R = H - B'` with the ACTUAL derivative equals the frozen
`Rtab097` at every interior height and every coordinate pair. -/
theorem R096_eq_Rtab098 {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hB : ∀ t : ℝ, 0 < t → t < 1 → ∀ i j : Fin 24, B096 t i j = Btab097 t i j)
    (hH : ∀ i j : Fin 24, H096 h i j = Htab097 h i j)
    (hdB : ∀ i j : Fin 24, HasDerivAt (fun t : ℝ => Btab097 t i j) (dBtab097 h i j) h)
    (hRt : ∀ i j : Fin 24, Htab097 h i j - dBtab097 h i j = Rtab097 h i j)
    (i j : Fin 24) :
    R096 h i j = Rtab097 h i j := by
  rw [R096, deriv_B096_eq098 h0 h1 hB hdB i j, hH i j, hRt i j]

/-- **P098, conditional on the three lane suppliers.**  No sign, block, cross-zero,
partition or Gram premise appears. -/
theorem physical_matrix_eq098_of_lanes {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hB : ∀ t : ℝ, 0 < t → t < 1 → ∀ i j : Fin 24, B096 t i j = Btab097 t i j)
    (hH : ∀ i j : Fin 24, H096 h i j = Htab097 h i j)
    (hdB : ∀ i j : Fin 24, HasDerivAt (fun t : ℝ => Btab097 t i j) (dBtab097 h i j) h)
    (hRt : ∀ i j : Fin 24, Htab097 h i j - dBtab097 h i j = Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = Stab097 h i j)
    (a b : Fin 48) :
    Kphys2_096 h a b = KWJoin097.KtabAsm097 h a b :=
  KWJoin097.phys_eq_asm097 h (R096_eq_Rtab098 h0 h1 hB hH hdB hRt) hS a b

end KWPhysicalBridge098

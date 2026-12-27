/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.FourDimPolarConvKit

/-!
# Worked examples for `FourDimPolarConvKit`

End-to-end demonstrations of 4D torus convolution (`conv4_dft`), Plancherel (`parseval4`),
exact angular-wrapping-invariant polar-log cell volume ratios (`cellVol_ratio`),
high-frequency `J = 2` angular jitter (`jitter1D_high_freq`), and the 2nd-moment Cauchy
mid-frequency multiplier bound (`mid_freq_multiplier_bound`).
-/

namespace GoldbachCircleToolkitExamples

open Finset
open scoped Classical BigOperators
open GoldbachCircleToolkit.FourDimPolarConv

/-- On the 4D torus `(ZMod m₀)^4`, cyclic convolution diagonalizes under `dft4` and
    satisfies the exact Plancherel energy identity. -/
theorem fourDimPolarConvTorusDemo {m₀ : ℕ} [NeZero m₀]
    (a b : Torus m₀ → ℂ) (k : Torus m₀) :
    dft4 (conv4 a b) k = dft4 a k * dft4 b k ∧
    ∑ x : Torus m₀, ‖dft4 a x‖ ^ 2 = (m₀ ^ 4 : ℝ) * ∑ x : Torus m₀, ‖a x‖ ^ 2 :=
  ⟨conv4_dft a b k, parseval4 a⟩

/-- On the angular axis (`c = 0`), high-frequency `J = 2` jitter satisfies `‖jitter1D‖ ≤ 1/2`
    exactly for every `m₀ / 3 ≤ k ≤ m₀ / 2`. -/
theorem fourDimPolarConvAngularJitterDemo {m₀ k : ℕ}
    (hm₀ : 0 < m₀) (hlo : m₀ ≤ 3 * k) (hhi : 2 * k ≤ m₀) (h_g : ℝ) :
    ‖jitter1D m₀ 0 h_g k‖ ≤ 1 / 2 := by
  have h := jitter1D_high_freq hm₀ hlo hhi (c := 0) (h_g := h_g) (by simp)
  simpa using h

/-- Exact polar-log cell volume ratio invariance under wrapped angular shifts. -/
theorem fourDimPolarConvCellRatioDemo {m₀ : ℕ} (h_g : ℝ) (j₄ i₄ : ZMod m₀) :
    cellVol 1 h_g (5 - 1, 3 - 2, 7 - 1, j₄ - i₄) / cellVol 1 h_g (5, 3, 7, j₄) =
      Real.exp (-5 * h_g) := by
  have h := cellVol_ratio (m₀ := m₀) (C₀ := 1) (h_g := h_g) one_ne_zero 5 3 7 1 2 1 j₄ i₄
  rw [h]
  congr 1
  norm_num
  ring

end GoldbachCircleToolkitExamples

# Attribution for `FourDimPolarConvKit`

- **Contributor and license.** `dhw1225`, Apache-2.0.
- **Module and example.** [FourDimPolarConvKit.lean](../../lean/GoldbachCircleToolkit/FourDimPolarConvKit.lean) and [FourDimPolarConvKitDemo.lean](../../lean/Examples/FourDimPolarConvKitDemo.lean).
- **Model and harness.** Formalized with Antigravity (Google DeepMind) and verified against pinned Lean `4.36.0` + Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `#print axioms`, `leanchecker -v`, and the repository deterministic gates.
- **Sources.** Independent pure-Mathlib formalization of 4D discrete torus convolution (`conv4_dft`, `parseval4`), polar-log cell volume ratio invariance (`cellVol_ratio`), `J = 2` high-frequency jitter decay (`jitter1D_high_freq`), Dirichlet kernel bound (`dirichlet_kernel_bound`), and 2nd-moment Cauchy mid-frequency multiplier bound (`mid_freq_multiplier_bound`). No third-party Lean source is adapted.

## Non-duplication

- **Mathlib:** provides abstract Pontryagin/character theory, but not the 4D `(ZMod m₀)^4` cyclic convolution / polar-log volume ratio / `J = 2` jitter / Cauchy mid-frequency multiplier bundle.
- **This repository:** no existing kit covers 4D discrete torus cyclic convolution with angular jitter and bounded-density Cauchy mid-frequency bounds.

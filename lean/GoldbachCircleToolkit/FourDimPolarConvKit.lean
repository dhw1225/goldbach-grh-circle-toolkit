/-
Copyright (c) 2026 dhw1225. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# 4D Polar-Log Torus Convolution, `J = 2` Jitter, and Mid/High-Frequency Multiplier Bounds

Pure-Mathlib 4D discrete harmonic analysis and polar-log torus convolution toolkit:
- 4D discrete Fourier transform `dft4` on `Torus m₀ := Fin 4 → ZMod m₀`, exact Plancherel
  identity `parseval4`, and cyclic convolution identity `conv4_dft`.
- Polar-log cell volume ratio invariance `cellVol_ratio` showing angular wrapping in `ZMod m₀`
  leaves `m_{j-i} / m_j = exp(-h_g (i₁ + i₂ + 2 i₃))` exact.
- 1D `J = 2` jitter bound `jitter1D_high_freq`: for `m₀ / 3 ≤ k ≤ m₀ / 2`,
  `‖(1 + exp(-c h_g / 2) e(k / m₀)) / 2‖ ≤ 1 / 2 + (1 - exp(-c h_g / 2)) / 2`
  (and `≤ 1 / 2` exactly on the angular axis `c = 0`).
- Dirichlet kernel bound `dirichlet_kernel_bound` and the 2nd-moment Cauchy bound
  `mid_freq_multiplier_bound`: for any probability weights `0 ≤ w_t ≤ (2 + ε)/M` (`∑ w_t = 1`),
  `‖∑_{t < M} w_t e(k t / m₀)‖ ≤ S₁ + √((1 + ε) * (1/2 + S₂ / 2))` (`< 0.72` for small `ε, S₁, S₂`).
-/

noncomputable section

open Finset Complex
open scoped Classical BigOperators

namespace GoldbachCircleToolkit.FourDimPolarConv

abbrev Torus (m₀ : ℕ) := Fin 4 → ZMod m₀

/-- Additive character `e(x / m₀) = exp(2π i x / m₀)` on `ZMod m₀`. -/
def ePhase (m₀ : ℕ) (x : ZMod m₀) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (m₀ : ℝ)))

private lemma norm_ePhase (m₀ : ℕ) (x : ZMod m₀) : ‖ePhase m₀ x‖ = 1 := by
  unfold ePhase
  have hrew : (2 : ℂ) * Real.pi * Complex.I * (((x.val : ℝ) : ℂ) / ((m₀ : ℝ) : ℂ)) =
      (((2 * Real.pi * ((x.val : ℝ) / (m₀ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma ePhase_zero (m₀ : ℕ) [NeZero m₀] : ePhase m₀ 0 = 1 := by
  simp [ePhase]

private lemma ePhase_add {m₀ : ℕ} [NeZero m₀] (x y : ZMod m₀) :
    ePhase m₀ (x + y) = ePhase m₀ x * ePhase m₀ y := by
  have hm0 : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₀)
  unfold ePhase
  rw [← Complex.exp_add]
  have hval : (x + y).val = (x.val + y.val) % m₀ := ZMod.val_add x y
  set q : ℕ := (x.val + y.val) / m₀
  have hdiv : (x.val + y.val : ℕ) = (x + y).val + m₀ * q := by
    rw [hval]; exact (Nat.mod_add_div (x.val + y.val) m₀).symm
  have hreal : ((x.val : ℝ) + (y.val : ℝ)) / (m₀ : ℝ) = (((x + y).val : ℝ) / (m₀ : ℝ)) + (q : ℝ) := by
    have hcast : ((x.val : ℝ) + (y.val : ℝ)) = (((x + y).val : ℝ) + (m₀ : ℝ) * (q : ℝ)) := by
      exact_mod_cast hdiv
    rw [hcast]
    field_simp [hm0]
  have hexp : (2 : ℂ) * Real.pi * Complex.I * ((x.val : ℝ) / (m₀ : ℝ)) +
      (2 : ℂ) * Real.pi * Complex.I * ((y.val : ℝ) / (m₀ : ℝ)) =
      (2 : ℂ) * Real.pi * Complex.I * (((x + y).val : ℝ) / (m₀ : ℝ)) +
      (q : ℤ) * (2 * Real.pi * Complex.I) := by
    have hc : (((x.val : ℝ) / (m₀ : ℝ) : ℝ) : ℂ) + (((y.val : ℝ) / (m₀ : ℝ) : ℝ) : ℂ) =
        ((((x + y).val : ℝ) / (m₀ : ℝ) : ℝ) : ℂ) + (q : ℂ) := by
      have : ((x.val : ℝ) / (m₀ : ℝ)) + ((y.val : ℝ) / (m₀ : ℝ)) =
          (((x + y).val : ℝ) / (m₀ : ℝ)) + (q : ℝ) := by rw [← add_div, hreal]
      exact_mod_cast this
    push_cast at hc ⊢
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hc
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma ePhase_neg {m₀ : ℕ} [NeZero m₀] (x : ZMod m₀) :
    ePhase m₀ (-x) = starRingEnd ℂ (ePhase m₀ x) := by
  have h1 : ePhase m₀ (-x) * ePhase m₀ x = 1 := by
    rw [← ePhase_add, neg_add_cancel, ePhase_zero]
  have h2 : starRingEnd ℂ (ePhase m₀ x) * ePhase m₀ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ePhase]
    norm_num
  have hne : ePhase m₀ x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma ePhase_ne_one_of_ne_zero {m₀ : ℕ} [NeZero m₀] {k : ZMod m₀} (hk : k ≠ 0) :
    ePhase m₀ k ≠ 1 := by
  have hm0 : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos m₀)
  have hkv_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk ((ZMod.val_eq_zero k).mp h0)
  have hkv_lt : k.val < m₀ := ZMod.val_lt k
  intro h1
  unfold ePhase at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hrat : ((k.val : ℂ) / (m₀ : ℂ)) = (n : ℂ) := by
    apply mul_left_cancel₀ hpi
    linear_combination hn
  have hreal : (k.val : ℝ) / (m₀ : ℝ) = (n : ℝ) := by
    have : (((k.val : ℝ) / (m₀ : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      push_cast; exact hrat
    exact Complex.ofReal_injective this
  have hlt1 : (k.val : ℝ) / (m₀ : ℝ) < 1 := (div_lt_one hm0).mpr (by exact_mod_cast hkv_lt)
  have hgt0 : (0 : ℝ) < (k.val : ℝ) / (m₀ : ℝ) := div_pos (by exact_mod_cast hkv_pos) hm0
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (hreal ▸ hgt0)
  have hn1 : n < (1 : ℤ) := by exact_mod_cast (hreal ▸ hlt1)
  omega

private theorem sum_ePhase {m₀ : ℕ} [NeZero m₀] (k : ZMod m₀) :
    ∑ x : ZMod m₀, ePhase m₀ (k * x) = if k = 0 then (m₀ : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [ePhase_zero, ZMod.card]
  · have hshift : ePhase m₀ k * ∑ x : ZMod m₀, ePhase m₀ (k * x) =
        ∑ x : ZMod m₀, ePhase m₀ (k * x) := by
      rw [mul_sum]
      calc ∑ x : ZMod m₀, ePhase m₀ k * ePhase m₀ (k * x)
          = ∑ x : ZMod m₀, ePhase m₀ (k * (x + 1)) := by
              refine sum_congr rfl fun x _ => ?_
              rw [← ePhase_add]; congr 1; ring
        _ = ∑ x : ZMod m₀, ePhase m₀ (k * x) := by
              exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m₀)) _ _ fun x => rfl
    have hsub : (ePhase m₀ k - 1) * ∑ x : ZMod m₀, ePhase m₀ (k * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (ePhase_ne_one_of_ne_zero hk))

/-- 4D dot product on `Torus m₀`. -/
def dot4 {m₀ : ℕ} (k x : Torus m₀) : ZMod m₀ := ∑ r : Fin 4, k r * x r

lemma ePhase_dot4_prod {m₀ : ℕ} [NeZero m₀] (k x : Torus m₀) :
    ePhase m₀ (dot4 k x) = ∏ r : Fin 4, ePhase m₀ (k r * x r) := by
  unfold dot4
  rw [Fin.sum_univ_four, Fin.prod_univ_four]
  rw [ePhase_add, ePhase_add, ePhase_add]

theorem sum_ePhase_dot4 {m₀ : ℕ} [NeZero m₀] (k : Torus m₀) :
    ∑ x : Torus m₀, ePhase m₀ (dot4 k x) = if k = 0 then ((m₀ : ℂ) ^ 4) else 0 := by
  have hprod : ∑ x : Torus m₀, ePhase m₀ (dot4 k x) =
      ∏ r : Fin 4, ∑ t : ZMod m₀, ePhase m₀ (k r * t) := by
    trans ∑ x : Torus m₀, ∏ r : Fin 4, ePhase m₀ (k r * x r)
    · exact sum_congr rfl fun x _ => ePhase_dot4_prod k x
    · exact (Fintype.prod_sum fun r t => ePhase m₀ (k r * t)).symm
  rw [hprod]
  split_ifs with hk
  · subst hk
    simp [ePhase_zero]
  · have hex : ∃ r : Fin 4, k r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    obtain ⟨r, hr⟩ := hex
    apply Finset.prod_eq_zero (mem_univ r)
    rw [sum_ePhase]
    simp [hr]

/-- 4D discrete Fourier transform on `Torus m₀`. -/
def dft4 {m₀ : ℕ} [NeZero m₀] (f : Torus m₀ → ℂ) (k : Torus m₀) : ℂ :=
  ∑ x : Torus m₀, f x * ePhase m₀ (dot4 k x)

/-- 4D circular convolution on `Torus m₀`. -/
def conv4 {m₀ : ℕ} [NeZero m₀] (a b : Torus m₀ → ℂ) (y : Torus m₀) : ℂ :=
  ∑ x : Torus m₀, a x * b (y - x)

/-- **4D Convolution Theorem**: `dft4 (conv4 a b) k = dft4 a k * dft4 b k`. -/
theorem conv4_dft {m₀ : ℕ} [NeZero m₀] (a b : Torus m₀ → ℂ) (k : Torus m₀) :
    dft4 (conv4 a b) k = dft4 a k * dft4 b k := by
  unfold dft4 conv4
  rw [sum_mul]
  have hswap : ∑ y : Torus m₀, (∑ x : Torus m₀, a x * b (y - x)) * ePhase m₀ (dot4 k y) =
      ∑ x : Torus m₀, a x * ∑ y : Torus m₀, b (y - x) * ePhase m₀ (dot4 k y) := by
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => by ring
  rw [hswap]
  refine sum_congr rfl fun x _ => ?_
  have hshift : ∑ y : Torus m₀, b (y - x) * ePhase m₀ (dot4 k y) =
      ePhase m₀ (dot4 k x) * ∑ z : Torus m₀, b z * ePhase m₀ (dot4 k z) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
    have hdot : dot4 k y = dot4 k x + dot4 k (y - x) := by
      unfold dot4
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      simp only [Pi.sub_apply]
      ring
    rw [hdot, ePhase_add]
    change b (y - x) * (ePhase m₀ (dot4 k x) * ePhase m₀ (dot4 k (y - x))) =
      ePhase m₀ (dot4 k x) * (b (y - x) * ePhase m₀ (dot4 k (y - x)))
    ring
  rw [hshift]
  ring

/-- **4D Plancherel / Parseval Identity**:
    `∑ k, ‖dft4 f k‖² = m₀⁴ * ∑ x, ‖f x‖²`. -/
theorem parseval4 {m₀ : ℕ} [NeZero m₀] (f : Torus m₀ → ℂ) :
    ∑ k : Torus m₀, ‖dft4 f k‖ ^ 2 = ((m₀ : ℝ) ^ 4) * ∑ x : Torus m₀, ‖f x‖ ^ 2 := by
  have hC : ((∑ k : Torus m₀, ‖dft4 f k‖ ^ 2 : ℝ) : ℂ) =
      ((((m₀ : ℝ) ^ 4) * ∑ x : Torus m₀, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs : ((∑ k : Torus m₀, ‖dft4 f k‖ ^ 2 : ℝ) : ℂ) =
        ∑ k : Torus m₀, dft4 f k * starRingEnd ℂ (dft4 f k) := by
      push_cast
      refine sum_congr rfl fun k _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hlhs]
    have hexp : ∑ k : Torus m₀, dft4 f k * starRingEnd ℂ (dft4 f k) =
        ∑ x : Torus m₀, ∑ y : Torus m₀,
          f x * starRingEnd ℂ (f y) * ∑ k : Torus m₀, ePhase m₀ (dot4 (x - y) k) := by
      unfold dft4
      simp_rw [map_sum, map_mul, ← ePhase_neg, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      refine sum_congr rfl fun k _ => ?_
      have hdot : dot4 k x + -dot4 k y = dot4 (x - y) k := by
        unfold dot4
        rw [← sub_eq_add_neg, ← sum_sub_distrib]
        refine sum_congr rfl fun r _ => ?_
        simp only [Pi.sub_apply]
        ring
      rw [← mul_assoc (f x * ePhase m₀ (dot4 k x)), mul_assoc (f x),
        mul_comm (ePhase m₀ (dot4 k x)), ← mul_assoc (f x), mul_assoc (f x * starRingEnd ℂ (f y)),
        ← ePhase_add, hdot]
    rw [hexp]
    have hinner : ∀ x : Torus m₀,
        (∑ y : Torus m₀, f x * starRingEnd ℂ (f y) * ∑ k : Torus m₀, ePhase m₀ (dot4 (x - y) k)) =
          ((m₀ : ℂ) ^ 4) * (f x * starRingEnd ℂ (f x)) := by
      intro x
      simp_rw [sum_ePhase_dot4]
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hyx
        have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
        simp [hne]
      · intro hx; exact (hx (mem_univ x)).elim
    rw [sum_congr rfl fun x _ => hinner x, ← mul_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact_mod_cast hC

/-! ### Polar-log cell volume ratio invariance under angular wrapping -/

/-- Exact normalized polar-log cell volume `m_j = C₀ exp(h_g (j₁ + j₂ + 2 j₃))`,
    independent of the wrapped angular index `j₄ : ZMod m₀`. -/
def cellVol {m₀ : ℕ} (C₀ h_g : ℝ) (j : ℤ × ℤ × ℤ × ZMod m₀) : ℝ :=
  C₀ * Real.exp (h_g * ((j.1 : ℝ) + (j.2.1 : ℝ) + 2 * (j.2.2.1 : ℝ)))

theorem cellVol_ratio {m₀ : ℕ} {C₀ h_g : ℝ} (hC₀ : C₀ ≠ 0)
    (j₁ j₂ j₃ i₁ i₂ i₃ : ℤ) (j₄ i₄ : ZMod m₀) :
    cellVol C₀ h_g (j₁ - i₁, j₂ - i₂, j₃ - i₃, j₄ - i₄) /
      cellVol C₀ h_g (j₁, j₂, j₃, j₄) =
      Real.exp (-h_g * ((i₁ : ℝ) + (i₂ : ℝ) + 2 * (i₃ : ℝ))) := by
  unfold cellVol
  rw [mul_div_mul_left _ _ hC₀, ← Real.exp_sub]
  congr 1
  push_cast
  ring

/-! ### 1D `J = 2` Jitter Factor and High/Mid-Frequency Bounds -/

/-- 1D `J = 2` jitter factor `(1 + exp(-c h_g / 2) e(k / m₀)) / 2`. -/
def jitter1D (m₀ : ℕ) (c h_g : ℝ) (k : ℕ) : ℂ :=
  (1 + ((Real.exp (-c * h_g / 2) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / (m₀ : ℝ)))) / 2

lemma norm_one_add_exp_I_div_two (θ : ℝ) :
    ‖(1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ ^ 2 = (1 + Real.cos θ) / 2 := by
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- **High-frequency `J = 2` jitter bound**:
    For `m₀ / 3 ≤ k ≤ m₀ / 2` (i.e. `m₀ ≤ 3 * k` and `2 * k ≤ m₀`) and `0 ≤ c * h_g`,
    `‖jitter1D m₀ c h_g k‖ ≤ 1 / 2 + (1 - exp(-c h_g / 2)) / 2`.
    In particular, on the angular axis (`c = 0`), `‖jitter1D m₀ 0 h_g k‖ ≤ 1 / 2` exactly. -/
theorem jitter1D_high_freq {m₀ k : ℕ} (hm₀ : 0 < m₀) (hlo : m₀ ≤ 3 * k) (hhi : 2 * k ≤ m₀)
    {c h_g : ℝ} (hch : 0 ≤ c * h_g) :
    ‖jitter1D m₀ c h_g k‖ ≤ 1 / 2 + (1 - Real.exp (-c * h_g / 2)) / 2 := by
  have hmpos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  set θ : ℝ := 2 * Real.pi * ((k : ℝ) / (m₀ : ℝ))
  have hθ_rew : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) / (m₀ : ℝ)) = (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  have hsplit : jitter1D m₀ c h_g k =
      (1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2 -
      (((1 - Real.exp (-c * h_g / 2)) / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold jitter1D
    rw [hθ_rew]
    push_cast
    ring
  have hcos_le : Real.cos θ ≤ -1 / 2 := by
    have hθ_ge : 2 * Real.pi / 3 ≤ θ := by
      dsimp only [θ]
      have h1 : (1 / 3 : ℝ) ≤ (k : ℝ) / (m₀ : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hmpos]
        have : (m₀ : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hlo
        linarith
      nlinarith [Real.pi_pos]
    have hθ_le : θ ≤ Real.pi := by
      dsimp only [θ]
      have h2 : (k : ℝ) / (m₀ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hmpos (by norm_num)]
        have : 2 * (k : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hhi
        linarith
      nlinarith [Real.pi_pos]
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      ring
    have hmono := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ_le⟩ hθ_ge
    linarith
  have hmain_le : ‖(1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ ≤ 1 / 2 := by
    have hsq := norm_one_add_exp_I_div_two θ
    have hsq_le : ‖(1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith
    nlinarith [norm_nonneg ((1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2)]
  have hexp_le : Real.exp (-c * h_g / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have herr_norm : ‖(((1 - Real.exp (-c * h_g / 2)) / 2 : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I)‖ = (1 - Real.exp (-c * h_g / 2)) / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Dirichlet kernel bound**: for `0 < θ < 2π` (so `sin(θ/2) > 0`),
    `‖∑_{t < M} exp(i t θ)‖ ≤ 1 / sin(θ / 2)`. -/
theorem dirichlet_kernel_bound (M : ℕ) {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    ‖∑ t ∈ range M, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)‖ ≤ 1 / Real.sin (θ / 2) := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow : ∀ t : ℕ, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) = z ^ t := fun t => by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have htel : (∑ t ∈ range M, z ^ t) * (1 - z) = 1 - z ^ M := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_mul, ih]
      ring
  have hnorm_sub : ‖1 - z‖ = 2 * Real.sin (θ / 2) := by
    have hsq : ‖1 - z‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [z]
      simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
      have hcs := Real.cos_sq_add_sin_sq θ
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at this
        have hcs2 := Real.cos_sq_add_sin_sq (θ / 2)
        nlinarith
      nlinarith
    nlinarith [norm_nonneg (1 - z), hsin_pos]
  have hnorm_rhs : ‖1 - z ^ M‖ ≤ 2 := by
    calc ‖1 - z ^ M‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ M‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ M := by rw [norm_one, norm_pow]
      _ = 2 := by
          have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          rw [hz, one_pow]; norm_num
  have hmul_bound : ‖∑ t ∈ range M, z ^ t‖ * (2 * Real.sin (θ / 2)) ≤ 2 := by
    rw [← hnorm_sub, ← norm_mul, htel]
    exact hnorm_rhs
  have hsum_eq : (∑ t ∈ range M, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)) =
      ∑ t ∈ range M, z ^ t := sum_congr rfl fun t _ => hpow t
  rw [hsum_eq, le_div_iff₀ hsin_pos]
  linarith

/-- **Mid-frequency 2nd-moment Cauchy bound**:
    For any probability weights `w : ℕ → ℝ` on `range M` (`0 ≤ w t ≤ (2 + ε) / M`, `∑ w t = 1`),
    and any angle step `θ : ℝ`, letting
    `S₁ = ‖(1/M) ∑_{t < M} exp(i t θ)‖` and `S₂ = ‖(1/M) ∑_{t < M} exp(2 i t θ)‖`,
    we have `‖∑_{t < M} w t * exp(i t θ)‖ ≤ S₁ + √((1 + ε) * (1/2 + S₂ / 2))`.
    When `ε, S₁, S₂ ≤ 0.005`, the RHS is `< 0.72`! -/
theorem mid_freq_multiplier_bound {M : ℕ} (hM : 0 < M) (w : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw0 : ∀ t ∈ range M, 0 ≤ w t)
    (hw_hi : ∀ t ∈ range M, w t ≤ (2 + ε) / (M : ℝ))
    (hw1 : ∑ t ∈ range M, w t = 1) (θ : ℝ) :
    let S₁ : ℝ := ‖∑ t ∈ range M, Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)‖ / (M : ℝ)
    let S₂ : ℝ := ‖∑ t ∈ range M, Complex.exp (((t : ℝ) * (2 * θ) : ℝ) * Complex.I)‖ / (M : ℝ)
    ‖∑ t ∈ range M, (w t : ℂ) * Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)‖ ≤
      S₁ + Real.sqrt ((1 + ε) * (1 / 2 + S₂ / 2)) := by
  intro S₁ S₂
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set Z : ℂ := ∑ t ∈ range M, (w t : ℂ) * Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)
  by_cases hZ0 : Z = 0
  · rw [hZ0, norm_zero]
    have hS1 : 0 ≤ S₁ := div_nonneg (norm_nonneg _) hMpos.le
    have hsq : 0 ≤ Real.sqrt ((1 + ε) * (1 / 2 + S₂ / 2)) := Real.sqrt_nonneg _
    linarith
  · -- Rotate `Z` to a nonnegative real via unit phase `u = Z / ‖Z‖`
    set u : ℂ := Z / (‖Z‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
        div_self (norm_ne_zero_iff.mpr hZ0)]
    have hZ_eq : (‖Z‖ : ℝ) = (starRingEnd ℂ u * Z).re := by
      have h1 : starRingEnd ℂ u * Z = (‖Z‖ : ℂ) := by
        dsimp only [u]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ Z),
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
        have hne : (‖Z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hZ0)
        field_simp [hne]
      rw [h1, Complex.ofReal_re]
    -- Split `w t = 1/M + (w t - 1/M)` inside `Re(ū * Z)`
    let eT : ℕ → ℂ := fun t => Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I)
    let cT : ℕ → ℝ := fun t => (starRingEnd ℂ u * eT t).re
    have hsplit : (starRingEnd ℂ u * Z).re =
        (starRingEnd ℂ u * (∑ t ∈ range M, eT t)).re / (M : ℝ) +
        ∑ t ∈ range M, (w t - 1 / (M : ℝ)) * cT t := by
      have h1 : starRingEnd ℂ u * Z =
          (1 / (M : ℝ) : ℂ) * (starRingEnd ℂ u * ∑ t ∈ range M, eT t) +
          ∑ t ∈ range M, ((w t - 1 / (M : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ u * eT t) := by
        dsimp only [Z, eT]
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        push_cast; ring
      rw [h1, Complex.add_re, Complex.re_sum]
      congr 1
      · rw [show (1 / (M : ℝ) : ℂ) = ((1 / (M : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, one_div, inv_mul_eq_div]
      · refine sum_congr rfl fun t _ => ?_
        rw [Complex.re_ofReal_mul]
    -- Term 1 ≤ S₁
    have hterm1 : (starRingEnd ℂ u * (∑ t ∈ range M, eT t)).re / (M : ℝ) ≤ S₁ := by
      apply div_le_div_of_nonneg_right _ hMpos.le
      calc (starRingEnd ℂ u * (∑ t ∈ range M, eT t)).re
          ≤ ‖starRingEnd ℂ u * (∑ t ∈ range M, eT t)‖ := Complex.re_le_norm _
        _ = ‖∑ t ∈ range M, eT t‖ := by rw [norm_mul, Complex.norm_conj, hu_norm, one_mul]
    -- Variance bound: ∑ (w t - 1/M)^2 ≤ (1 + ε) / M
    have hvar : ∑ t ∈ range M, (w t - 1 / (M : ℝ)) ^ 2 ≤ (1 + ε) / (M : ℝ) := by
      have hexp : ∑ t ∈ range M, (w t - 1 / (M : ℝ)) ^ 2 =
          (∑ t ∈ range M, w t ^ 2) - 1 / (M : ℝ) := by
        have hsq : ∀ t ∈ range M, (w t - 1 / (M : ℝ)) ^ 2 =
            w t ^ 2 - 2 / (M : ℝ) * w t + 1 / (M : ℝ) ^ 2 := fun t _ => by ring
        rw [sum_congr rfl hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw1,
          sum_const, card_range, nsmul_eq_mul]
        field_simp [hMpos.ne']
        ring
      have hsq_le : ∑ t ∈ range M, w t ^ 2 ≤ (2 + ε) / (M : ℝ) := by
        calc ∑ t ∈ range M, w t ^ 2
            ≤ ∑ t ∈ range M, ((2 + ε) / (M : ℝ)) * w t := by
                refine sum_le_sum fun t ht => ?_
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hw_hi t ht) (hw0 t ht)
          _ = (2 + ε) / (M : ℝ) := by rw [← mul_sum, hw1, mul_one]
      rw [hexp, show (1 + ε) / (M : ℝ) = (2 + ε) / (M : ℝ) - 1 / (M : ℝ) by ring]
      linarith
    -- Cosine-square sum bound: ∑ cT(t)^2 ≤ M * (1/2 + S₂ / 2)
    have hcos_sq : ∑ t ∈ range M, (cT t) ^ 2 ≤ (M : ℝ) * (1 / 2 + S₂ / 2) := by
      have hid : ∀ t : ℕ, (cT t) ^ 2 = 1 / 2 + ((starRingEnd ℂ u) ^ 2 * (eT t) ^ 2).re / 2 := by
        intro t
        set z := starRingEnd ℂ u * eT t
        have hz_norm : ‖z‖ = 1 := by
          dsimp only [z, eT]
          rw [norm_mul, Complex.norm_conj, hu_norm, one_mul, Complex.norm_exp_ofReal_mul_I]
        have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq z
          rw [Complex.normSq_apply, hz_norm, one_pow] at this
          linarith
        have hre2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
          rw [sq, Complex.mul_re]; ring
        have hrew : (starRingEnd ℂ u) ^ 2 * (eT t) ^ 2 = z ^ 2 := by dsimp only [z]; ring
        rw [hrew, hre2]
        dsimp only [cT, z]
        linarith
      rw [sum_congr rfl fun t _ => hid t, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← sum_div, ← Complex.re_sum, ← mul_sum]
      have he2 : ∑ t ∈ range M, (eT t) ^ 2 =
          ∑ t ∈ range M, Complex.exp (((t : ℝ) * (2 * θ) : ℝ) * Complex.I) := by
        refine sum_congr rfl fun t _ => ?_
        dsimp only [eT]
        rw [sq, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [he2]
      have hre_le : ((starRingEnd ℂ u) ^ 2 *
          ∑ t ∈ range M, Complex.exp (((t : ℝ) * (2 * θ) : ℝ) * Complex.I)).re ≤ (M : ℝ) * S₂ := by
        calc ((starRingEnd ℂ u) ^ 2 *
              ∑ t ∈ range M, Complex.exp (((t : ℝ) * (2 * θ) : ℝ) * Complex.I)).re
            ≤ ‖(starRingEnd ℂ u) ^ 2 *
                ∑ t ∈ range M, Complex.exp (((t : ℝ) * (2 * θ) : ℝ) * Complex.I)‖ :=
                Complex.re_le_norm _
          _ = ‖∑ t ∈ range M, Complex.exp (((t : ℝ) * (2 * θ) : ℝ) * Complex.I)‖ := by
                rw [norm_mul, norm_pow, Complex.norm_conj, hu_norm, one_pow, one_mul]
          _ = (M : ℝ) * S₂ := by
                dsimp only [S₂]
                exact (mul_div_cancel₀ _ hMpos.ne').symm
      linarith
    -- Apply Cauchy-Schwarz to `∑ (w t - 1/M) * cT t`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range M) (fun t => w t - 1 / (M : ℝ)) cT
    have hprod_le : (∑ t ∈ range M, (w t - 1 / (M : ℝ)) ^ 2) * (∑ t ∈ range M, (cT t) ^ 2) ≤
        (1 + ε) * (1 / 2 + S₂ / 2) := by
      have h1 : 0 ≤ ∑ t ∈ range M, (w t - 1 / (M : ℝ)) ^ 2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ t ∈ range M, (cT t) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h3 : 0 ≤ (1 + ε) / (M : ℝ) := by positivity
      calc (∑ t ∈ range M, (w t - 1 / (M : ℝ)) ^ 2) * (∑ t ∈ range M, (cT t) ^ 2)
          ≤ ((1 + ε) / (M : ℝ)) * ((M : ℝ) * (1 / 2 + S₂ / 2)) :=
              mul_le_mul hvar hcos_sq h2 h3
        _ = (1 + ε) * (1 / 2 + S₂ / 2) := by field_simp [hMpos.ne']
    have hterm2 : ∑ t ∈ range M, (w t - 1 / (M : ℝ)) * cT t ≤
        Real.sqrt ((1 + ε) * (1 / 2 + S₂ / 2)) :=
      Real.le_sqrt_of_sq_le (hcs.trans hprod_le)
    linarith

end GoldbachCircleToolkit.FourDimPolarConv

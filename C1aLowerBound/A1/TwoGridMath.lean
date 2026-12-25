/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.SineSDPMath

/-!
# Analytical Soundness Lemmas for Bin-Free Degree-4 `TwoGrid` SDP (`TwoGridMath`)

Builds directly on `SineSDPMath` to prove every elementary algebraic inequality used by
`TwoGridCore` (box polynomials over `D_BOX = 400`, `100*(Ω - 1) ≤ 38`, `PerMode2x2`
cross-correlations, `6×6` `B_k`, general rank-1 squares, and full `2*K_cov` covariance
`2*(C_{ab} - M_{ab}) ≥ 0`).
-/

@[expose] public section

namespace C1aLower.A1.TwoGridMath

open MeasureTheory Set Real Finset
open C1aLower.A1.SineSDPMath C1aLower.A1.SineSDPMath.NormDensity

/-- Symmetric cross-correlation real part for `(p + t * q)` in `PerMode2x2`. -/
def cReCross (n : ℕ) (pRe pIm qRe_v qIm_v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n - k),
    (pRe j * qRe_v (j + k) + qRe_v j * pRe (j + k) +
     pIm j * qIm_v (j + k) + qIm_v j * pIm (j + k))

/-- Symmetric cross-correlation imaginary part for `(p + t * q)` in `PerMode2x2`. -/
def cImCross (n : ℕ) (pRe pIm qRe_v qIm_v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n - k),
    (pRe j * qIm_v (j + k) + qRe_v j * pIm (j + k) -
     pIm j * qRe_v (j + k) - qIm_v j * pRe (j + k))

lemma qRe_zero_nonneg (n : ℕ) (cRe cIm : ℕ → ℝ) : 0 ≤ qRe n cRe cIm 0 := by
  unfold qRe
  refine Finset.sum_nonneg fun j _ => ?_
  have : cRe j * cRe (j + 0) + cIm j * cIm (j + 0) = cRe j ^ 2 + cIm j ^ 2 := by ring
  rw [this]; positivity

lemma qRe_add_mul (n : ℕ) (pRe pIm qRe_v qIm_v : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    qRe n (fun j => pRe j + t * qRe_v j) (fun j => pIm j + t * qIm_v j) k =
      qRe n pRe pIm k + t * cReCross n pRe pIm qRe_v qIm_v k + t ^ 2 * qRe n qRe_v qIm_v k := by
  unfold qRe cReCross
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma qIm_add_mul (n : ℕ) (pRe pIm qRe_v qIm_v : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    qIm n (fun j => pRe j + t * qRe_v j) (fun j => pIm j + t * qIm_v j) k =
      qIm n pRe pIm k + t * cImCross n pRe pIm qRe_v qIm_v k + t ^ 2 * qIm n qRe_v qIm_v k := by
  unfold qIm cImCross
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma a1_sub_u1_nonneg (D : NormDensity) : 0 ≤ aMom D.h 1 - aMom D.h 1 ^ 2 := by
  have h0 := D.aMom_one_nonneg
  have h1 := (abs_le.mp (D.abs_aMom_le_one 1)).2
  nlinarith

lemma b1_sub_z1_nonneg (D : NormDensity) : 0 ≤ bMom D.h 1 - bMom D.h 1 ^ 2 := by
  have h0 := D.hb1_nonneg
  have h1 := (abs_le.mp (D.abs_bMom_le_one 1)).2
  nlinarith

lemma parseval_excess_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 138 / 100) (Kf : ℕ) :
    0 ≤ (38 : ℝ) - 200 * ∑ k ∈ Finset.Icc 1 Kf, (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 := by
  have hp := D.parseval_le_Omega Kf
  linarith

lemma fejer_OmTg_excess_nonneg (D : NormDensity) (hΩ : D.Ω ≤ 138 / 100)
    (K : ℕ) (cRe cIm : ℕ → ℝ) :
    0 ≤ 38 * qRe (K + 1) cRe cIm 0 - 200 * ∑ k ∈ Finset.Icc 1 K,
      (qRe (K + 1) cRe cIm k * (aMom D.h k ^ 2 - bMom D.h k ^ 2) -
       qIm (K + 1) cRe cIm k * (2 * aMom D.h k * bMom D.h k)) := by
  have hf := D.fejer_OmTg_nonneg K cRe cIm
  have hq0 := qRe_zero_nonneg (K + 1) cRe cIm
  nlinarith

lemma box_poly_nonneg {b lo hi : ℝ} (hlo : lo ≤ 400 * b) (hhi : 400 * b ≤ hi) :
    0 ≤ 400 * b - lo ∧ 0 ≤ hi - 400 * b ∧
    0 ≤ -lo * hi + 400 * (lo + hi) * b - 160000 * b ^ 2 := by
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

lemma box_z_bounds {b lo hi : ℝ} (hlo : lo ≤ 400 * b) (hhi : 400 * b ≤ hi) :
    let zlo : ℝ := if lo ≤ 0 ∧ 0 ≤ hi then 0 else min (lo ^ 2) (hi ^ 2)
    let zhi : ℝ := max (lo ^ 2) (hi ^ 2)
    zlo ≤ 160000 * b ^ 2 ∧ 160000 * b ^ 2 ≤ zhi := by
  intro zlo zhi
  have hsq : 160000 * b ^ 2 = (400 * b) ^ 2 := by ring
  rw [hsq]
  constructor
  · dsimp only [zlo]
    split_ifs with h0
    · positivity
    · rw [min_le_iff]
      by_cases hb : 0 ≤ 400 * b
      · have hlo0 : 0 ≤ lo := by
          by_contra hc; push Not at hc
          have : hi < 0 := by
            by_contra hc2; push Not at hc2; exact h0 ⟨le_of_lt hc, hc2⟩
          linarith
        left; nlinarith
      · have hhi0 : hi ≤ 0 := by
          by_contra hc; push Not at hc
          have : 0 < lo := by
            by_contra hc2; push Not at hc2; exact h0 ⟨hc2, le_of_lt hc⟩
          linarith
        right; nlinarith
  · dsimp only [zhi]
    rw [le_max_iff]
    by_cases hb : 0 ≤ 400 * b
    · right; nlinarith
    · left; nlinarith

lemma box_zq_nonneg {z zlo zhi : ℝ} (h1 : zlo ≤ 160000 * z) (h2 : 160000 * z ≤ zhi) :
    0 ≤ -(zlo * zhi) + 160000 * (zlo + zhi) * z - 25600000000 * z ^ 2 := by
  nlinarith

end C1aLower.A1.TwoGridMath

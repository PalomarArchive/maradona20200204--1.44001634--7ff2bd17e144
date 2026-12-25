/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.TwoGridMath

/-!
# Full `2*K_cov` Joint Cosine–Sine Covariance Positivity (`2*(C_{ab} - M_{ab}) ≥ 0`)
and Rank-1 Square Helpers (`TwoGridCov`)
-/

@[expose] public section

namespace C1aLower.A1.TwoGridMath

open MeasureTheory Set Real Finset
open C1aLower.A1.SineSDPMath

/-- Helper: `2 * ∫ h (cos_m - a_m)(cos_n - a_n) = aMom (n - m) + aMom (m + n) - 2 a_m a_n` for `m ≤ n`. -/
lemma int_two_cc (D : NormDensity) {m n : ℕ} (hmn : m ≤ n) :
    (∫ x, 2 * (D.h x * ((Real.cos (2 * Real.pi * (m : ℝ) * x) - aMom D.h m) *
                        (Real.cos (2 * Real.pi * (n : ℝ) * x) - aMom D.h n)))) =
      aMom D.h (n - m) + aMom D.h (m + n) - 2 * aMom D.h m * aMom D.h n := by
  have htrig : ∀ x : ℝ,
      2 * (Real.cos (2 * Real.pi * (m : ℝ) * x) * Real.cos (2 * Real.pi * (n : ℝ) * x)) =
        Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) +
        Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) := by
    intro x
    have h1 := Real.cos_sub (2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have h2 := Real.cos_add (2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have ha : 2 * Real.pi * ((n - m : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (m : ℝ) * x := by rw [Nat.cast_sub hmn]; ring
    have hb : 2 * Real.pi * ((m + n : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (m : ℝ) * x := by push_cast; ring
    rw [ha, hb, h1, h2]; ring
  have heq : (fun x => 2 * (D.h x * ((Real.cos (2 * Real.pi * (m : ℝ) * x) - aMom D.h m) *
                                     (Real.cos (2 * Real.pi * (n : ℝ) * x) - aMom D.h n)))) =
      fun x => (D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x)) +
               (D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x)) -
               (2 * aMom D.h n) * (D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x)) -
               (2 * aMom D.h m) * (D.h x * Real.cos (2 * Real.pi * (n : ℝ) * x)) +
               (2 * aMom D.h m * aMom D.h n) * D.h x := by
    ext x; linear_combination D.h x * htrig x
  rw [heq]
  have i1 := D.h_mul_cos_integrable (n - m)
  have i2 := D.h_mul_cos_integrable (m + n)
  have i3 := (D.h_mul_cos_integrable m).const_mul (2 * aMom D.h n)
  have i4 := (D.h_mul_cos_integrable n).const_mul (2 * aMom D.h m)
  have i5 := D.hh_int.const_mul (2 * aMom D.h m * aMom D.h n)
  have i12 : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) +
      D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x)) := i1.add i2
  have i123 : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) +
      D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) -
      2 * aMom D.h n * (D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x))) := i12.sub i3
  have i1234 : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) +
      D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) -
      2 * aMom D.h n * (D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x)) -
      2 * aMom D.h m * (D.h x * Real.cos (2 * Real.pi * (n : ℝ) * x))) := i123.sub i4
  rw [integral_add i1234 i5, integral_sub i123 i4, integral_sub i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, D.hh_one]
  change aMom D.h (n - m) + aMom D.h (m + n) - 2 * aMom D.h n * aMom D.h m -
    2 * aMom D.h m * aMom D.h n + 2 * aMom D.h m * aMom D.h n * 1 = _
  ring

/-- Helper: `2 * ∫ h (sin_m - b_m)(sin_n - b_n) = aMom (n - m) - aMom (m + n) - 2 b_m b_n` for `m ≤ n`. -/
lemma int_two_ss (D : NormDensity) {m n : ℕ} (hmn : m ≤ n) :
    (∫ x, 2 * (D.h x * ((Real.sin (2 * Real.pi * (m : ℝ) * x) - bMom D.h m) *
                        (Real.sin (2 * Real.pi * (n : ℝ) * x) - bMom D.h n)))) =
      aMom D.h (n - m) - aMom D.h (m + n) - 2 * bMom D.h m * bMom D.h n := by
  have htrig : ∀ x : ℝ,
      2 * (Real.sin (2 * Real.pi * (m : ℝ) * x) * Real.sin (2 * Real.pi * (n : ℝ) * x)) =
        Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) -
        Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) := by
    intro x
    have h1 := Real.cos_sub (2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have h2 := Real.cos_add (2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have ha : 2 * Real.pi * ((n - m : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (m : ℝ) * x := by rw [Nat.cast_sub hmn]; ring
    have hb : 2 * Real.pi * ((m + n : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (m : ℝ) * x := by push_cast; ring
    rw [ha, hb, h1, h2]; ring
  have heq : (fun x => 2 * (D.h x * ((Real.sin (2 * Real.pi * (m : ℝ) * x) - bMom D.h m) *
                                     (Real.sin (2 * Real.pi * (n : ℝ) * x) - bMom D.h n)))) =
      fun x => (D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x)) -
               (D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x)) -
               (2 * bMom D.h n) * (D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x)) -
               (2 * bMom D.h m) * (D.h x * Real.sin (2 * Real.pi * (n : ℝ) * x)) +
               (2 * bMom D.h m * bMom D.h n) * D.h x := by
    ext x; linear_combination D.h x * htrig x
  rw [heq]
  have i1 := D.h_mul_cos_integrable (n - m)
  have i2 := D.h_mul_cos_integrable (m + n)
  have i3 := (D.h_mul_sin_integrable m).const_mul (2 * bMom D.h n)
  have i4 := (D.h_mul_sin_integrable n).const_mul (2 * bMom D.h m)
  have i5 := D.hh_int.const_mul (2 * bMom D.h m * bMom D.h n)
  have i12 : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) -
      D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x)) := i1.sub i2
  have i123 : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) -
      D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) -
      2 * bMom D.h n * (D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x))) := i12.sub i3
  have i1234 : Integrable (fun x => D.h x * Real.cos (2 * Real.pi * ((n - m : ℕ) : ℝ) * x) -
      D.h x * Real.cos (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) -
      2 * bMom D.h n * (D.h x * Real.sin (2 * Real.pi * (m : ℝ) * x)) -
      2 * bMom D.h m * (D.h x * Real.sin (2 * Real.pi * (n : ℝ) * x))) := i123.sub i4
  rw [integral_add i1234 i5, integral_sub i123 i4, integral_sub i12 i3, integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul, D.hh_one]
  change aMom D.h (n - m) - aMom D.h (m + n) - 2 * bMom D.h n * bMom D.h m -
    2 * bMom D.h m * bMom D.h n + 2 * bMom D.h m * bMom D.h n * 1 = _
  ring

/-- Helper: `2 * ∫ h (cos_m - a_m)(sin_n - b_n) = bMom (m + n) + sgn(n-m)*bMom |n-m| - 2 a_m b_n`. -/
lemma int_two_cs (D : NormDensity) (m n : ℕ) :
    (∫ x, 2 * (D.h x * ((Real.cos (2 * Real.pi * (m : ℝ) * x) - aMom D.h m) *
                        (Real.sin (2 * Real.pi * (n : ℝ) * x) - bMom D.h n)))) =
      bMom D.h (m + n) +
      (if n > m then bMom D.h (n - m) else if n < m then -bMom D.h (m - n) else 0) -
      2 * aMom D.h m * bMom D.h n := by
  have htrig : ∀ x : ℝ,
      2 * (Real.cos (2 * Real.pi * (m : ℝ) * x) * Real.sin (2 * Real.pi * (n : ℝ) * x)) =
        Real.sin (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) +
        (if n > m then Real.sin (2 * Real.pi * ((n - m : ℕ) : ℝ) * x)
         else if n < m then -Real.sin (2 * Real.pi * ((m - n : ℕ) : ℝ) * x) else 0) := by
    intro x
    have hadd := Real.sin_add (2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have hsub := Real.sin_sub (2 * Real.pi * (n : ℝ) * x) (2 * Real.pi * (m : ℝ) * x)
    have ha : 2 * Real.pi * ((m + n : ℕ) : ℝ) * x =
        2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (m : ℝ) * x := by push_cast; ring
    rw [ha]
    split_ifs with h1 h2
    · have hb : 2 * Real.pi * ((n - m : ℕ) : ℝ) * x =
          2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (m : ℝ) * x := by
        rw [Nat.cast_sub (le_of_lt h1)]; ring
      rw [hb, hadd, hsub]; ring
    · have hb : 2 * Real.pi * ((m - n : ℕ) : ℝ) * x =
          -(2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (m : ℝ) * x) := by
        rw [Nat.cast_sub (le_of_lt h2)]; ring
      rw [hb, Real.sin_neg, hadd, hsub]; ring
    · have hmn : n = m := by omega
      subst hmn
      have hsub0 : 2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (n : ℝ) * x = 0 := by ring
      rw [hsub0, Real.sin_zero] at hsub
      rw [hadd]; linarith
  let sgnTerm : ℝ → ℝ := fun x =>
    if n > m then D.h x * Real.sin (2 * Real.pi * ((n - m : ℕ) : ℝ) * x)
    else if n < m then -(D.h x * Real.sin (2 * Real.pi * ((m - n : ℕ) : ℝ) * x))
    else 0
  have isgn : Integrable sgnTerm := by
    dsimp only [sgnTerm]
    split_ifs
    · exact D.h_mul_sin_integrable (n - m)
    · exact (D.h_mul_sin_integrable (m - n)).neg
    · exact integrable_zero _ _ _
  have hsgn_int : (∫ x, sgnTerm x) =
      if n > m then bMom D.h (n - m) else if n < m then -bMom D.h (m - n) else 0 := by
    dsimp only [sgnTerm]
    split_ifs
    · rfl
    · rw [integral_neg]; rfl
    · simp
  have heq : (fun x => 2 * (D.h x * ((Real.cos (2 * Real.pi * (m : ℝ) * x) - aMom D.h m) *
                                     (Real.sin (2 * Real.pi * (n : ℝ) * x) - bMom D.h n)))) =
      fun x => (D.h x * Real.sin (2 * Real.pi * ((m + n : ℕ) : ℝ) * x)) + sgnTerm x -
               (2 * bMom D.h n) * (D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x)) -
               (2 * aMom D.h m) * (D.h x * Real.sin (2 * Real.pi * (n : ℝ) * x)) +
               (2 * aMom D.h m * bMom D.h n) * D.h x := by
    ext x
    have hs : D.h x * (if n > m then Real.sin (2 * Real.pi * ((n - m : ℕ) : ℝ) * x)
                       else if n < m then -Real.sin (2 * Real.pi * ((m - n : ℕ) : ℝ) * x) else 0) =
        sgnTerm x := by dsimp only [sgnTerm]; split_ifs <;> ring
    linear_combination D.h x * htrig x + hs
  rw [heq]
  have i1 := D.h_mul_sin_integrable (m + n)
  have i3 := (D.h_mul_cos_integrable m).const_mul (2 * bMom D.h n)
  have i4 := (D.h_mul_sin_integrable n).const_mul (2 * aMom D.h m)
  have i5 := D.hh_int.const_mul (2 * aMom D.h m * bMom D.h n)
  have i12 : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) + sgnTerm x) := i1.add isgn
  have i123 : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) + sgnTerm x -
      2 * bMom D.h n * (D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x))) := i12.sub i3
  have i1234 : Integrable (fun x => D.h x * Real.sin (2 * Real.pi * ((m + n : ℕ) : ℝ) * x) + sgnTerm x -
      2 * bMom D.h n * (D.h x * Real.cos (2 * Real.pi * (m : ℝ) * x)) -
      2 * aMom D.h m * (D.h x * Real.sin (2 * Real.pi * (n : ℝ) * x))) := i123.sub i4
  rw [integral_add i1234 i5, integral_sub i123 i4, integral_sub i12 i3, integral_add i1 isgn,
      integral_const_mul, integral_const_mul, integral_const_mul, D.hh_one, hsgn_int]
  change bMom D.h (m + n) + _ - 2 * bMom D.h n * aMom D.h m -
    2 * aMom D.h m * bMom D.h n + 2 * aMom D.h m * bMom D.h n * 1 = _
  ring

lemma pm2_bk6_nonneg (a0 a1 b0 b1 g0 g1 br ak bk : ℝ) :
    0 ≤ a0 ^ 2 + 2 * a0 * a1 * br + a1 ^ 2 * br ^ 2 +
      2 * a0 * b0 * ak + 2 * (a0 * b1 + a1 * b0) * (br * ak) + 2 * a1 * b1 * (br ^ 2 * ak) +
      2 * a0 * g0 * bk + 2 * (a0 * g1 + a1 * g0) * (br * bk) + 2 * a1 * g1 * (br ^ 2 * bk) +
      b0 ^ 2 * ak ^ 2 + 2 * b0 * b1 * (br * ak ^ 2) + b1 ^ 2 * (br ^ 2 * ak ^ 2) +
      g0 ^ 2 * bk ^ 2 + 2 * g0 * g1 * (br * bk ^ 2) + g1 ^ 2 * (br ^ 2 * bk ^ 2) +
      2 * b0 * g0 * (ak * bk) + 2 * (b0 * g1 + b1 * g0) * (br * (ak * bk)) +
      2 * b1 * g1 * (br ^ 2 * (ak * bk)) := by
  nlinarith [sq_nonneg ((a0 + a1 * br) + (b0 + b1 * br) * ak + (g0 + g1 * br) * bk)]

/-- Full `2*K_cov` cosine–sine covariance positivity `2 * (C_{ab} - M_{ab}) ≥ 0`. -/
lemma cab_sub_mab_nonneg (D : NormDensity) (Kcov : ℕ) (ca cb : ℕ → ℝ) :
    0 ≤ (∑ m ∈ Finset.Icc 1 Kcov,
          (ca m ^ 2 * (1 + aMom D.h (2 * m) - 2 * aMom D.h m ^ 2) +
           cb m ^ 2 * (1 - aMom D.h (2 * m) - 2 * bMom D.h m ^ 2))) +
      (∑ m ∈ Finset.Icc 1 Kcov, ∑ n ∈ (Finset.Icc 1 Kcov).filter (fun n => m < n),
          (2 * ca m * ca n * (aMom D.h (n - m) + aMom D.h (m + n) - 2 * aMom D.h m * aMom D.h n) +
           2 * cb m * cb n * (aMom D.h (n - m) - aMom D.h (m + n) - 2 * bMom D.h m * bMom D.h n))) +
      (∑ m ∈ Finset.Icc 1 Kcov, ∑ n ∈ Finset.Icc 1 Kcov,
          2 * ca m * cb n * (bMom D.h (m + n) +
            (if n > m then bMom D.h (n - m) else if n < m then -bMom D.h (m - n) else 0) -
            2 * aMom D.h m * bMom D.h n)) := by
  let S := Finset.Icc 1 Kcov
  let X : ℕ → ℝ → ℝ := fun m x => Real.cos (2 * Real.pi * (m : ℝ) * x) - aMom D.h m
  let Y : ℕ → ℝ → ℝ := fun m x => Real.sin (2 * Real.pi * (m : ℝ) * x) - bMom D.h m
  have h0 : 0 ≤ ∫ x, 2 * (D.h x * (∑ m ∈ S, (ca m * X m x + cb m * Y m x)) ^ 2) :=
    integral_nonneg fun x => mul_nonneg (by norm_num) (mul_nonneg (D.hh0 x) (sq_nonneg _))
  have hX_bdd : ∀ m x, |X m x| ≤ 2 := fun m x => by
    have h1 := Real.abs_cos_le_one (2 * Real.pi * (m : ℝ) * x)
    have h2 := D.abs_aMom_le_one m
    rw [abs_le] at *; constructor <;> linarith
  have hY_bdd : ∀ m x, |Y m x| ≤ 2 := fun m x => by
    have h1 := Real.abs_sin_le_one (2 * Real.pi * (m : ℝ) * x)
    have h2 := D.abs_bMom_le_one m
    rw [abs_le] at *; constructor <;> linarith
  have hint_prod : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
      (∀ x, |f x| ≤ 2) → (∀ x, |g x| ≤ 2) →
      Integrable (fun x => 2 * (D.h x * (f x * g x))) := by
    intro f g hf hg hfb hgb
    refine (D.h_mul_cont_integrable (hf.mul hg) ⟨4, fun x => ?_⟩).const_mul 2
    change |f x * g x| ≤ 4
    rw [abs_mul]; nlinarith [abs_nonneg (f x), hfb x, hgb x]
  have hTcc : ∀ m n, Integrable (fun x => (ca m * ca n) * (2 * (D.h x * (X m x * X n x)))) :=
    fun m n => (hint_prod (X m) (X n) (by fun_prop) (by fun_prop) (hX_bdd m) (hX_bdd n)).const_mul _
  have hTss : ∀ m n, Integrable (fun x => (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x)))) :=
    fun m n => (hint_prod (Y m) (Y n) (by fun_prop) (by fun_prop) (hY_bdd m) (hY_bdd n)).const_mul _
  have hTcs : ∀ m n, Integrable (fun x => (2 * ca m * cb n) * (2 * (D.h x * (X m x * Y n x)))) :=
    fun m n => (hint_prod (X m) (Y n) (by fun_prop) (by fun_prop) (hX_bdd m) (hY_bdd n)).const_mul _
  have hexp : (fun x => 2 * (D.h x * (∑ m ∈ S, (ca m * X m x + cb m * Y m x)) ^ 2)) =
      fun x => (∑ m ∈ S, ∑ n ∈ S, (ca m * ca n) * (2 * (D.h x * (X m x * X n x)))) +
               (∑ m ∈ S, ∑ n ∈ S, (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x)))) +
               (∑ m ∈ S, ∑ n ∈ S, (2 * ca m * cb n) * (2 * (D.h x * (X m x * Y n x)))) := by
    ext x
    rw [Finset.sum_add_distrib]
    set A := ∑ m ∈ S, ca m * X m x
    set B := ∑ m ∈ S, cb m * Y m x
    have hsq : 2 * (D.h x * (A + B) ^ 2) =
        2 * D.h x * (A * A) + 2 * D.h x * (B * B) + 4 * D.h x * (A * B) := by ring
    rw [hsq]
    have hAA : 2 * D.h x * (A * A) =
        ∑ m ∈ S, ∑ n ∈ S, (ca m * ca n) * (2 * (D.h x * (X m x * X n x))) := by
      simp only [A, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    have hBB : 2 * D.h x * (B * B) =
        ∑ m ∈ S, ∑ n ∈ S, (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x))) := by
      simp only [B, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    have hAB : 4 * D.h x * (A * B) =
        ∑ m ∈ S, ∑ n ∈ S, (2 * ca m * cb n) * (2 * (D.h x * (X m x * Y n x))) := by
      dsimp only [A, B]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hAA, hBB, hAB]
  let fCC : ℝ → ℝ := fun x => ∑ m ∈ S, ∑ n ∈ S, (ca m * ca n) * (2 * (D.h x * (X m x * X n x)))
  let fSS : ℝ → ℝ := fun x => ∑ m ∈ S, ∑ n ∈ S, (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x)))
  let fCS : ℝ → ℝ := fun x => ∑ m ∈ S, ∑ n ∈ S, (2 * ca m * cb n) * (2 * (D.h x * (X m x * Y n x)))
  have iCC : Integrable fCC :=
    integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hTcc m n
  have iSS : Integrable fSS :=
    integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hTss m n
  have iCS : Integrable fCS :=
    integrable_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hTcs m n
  have hsplit_int : (∫ x, fCC x + fSS x + fCS x) = (∫ x, fCC x) + (∫ x, fSS x) + (∫ x, fCS x) := by
    have h1 : Integrable (fun x => fCC x + fSS x) := iCC.add iSS
    rw [integral_add h1 iCS, integral_add iCC iSS]
  rw [hexp] at h0
  change 0 ≤ ∫ x, fCC x + fSS x + fCS x at h0
  rw [hsplit_int] at h0
  have hsym_split : ∀ (M : ℕ → ℕ → ℝ), (∀ m n, M n m = M m n) →
      (∑ m ∈ S, ∑ n ∈ S, M m n) =
        (∑ m ∈ S, M m m) + 2 * ∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n), M m n := by
    intro M hMsym
    have h2 : (∑ m ∈ S, ∑ n ∈ S, M m n) =
        (∑ m ∈ S, M m m) +
        (∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n), M m n) +
        (∑ m ∈ S, ∑ n ∈ S.filter (fun n => n < m), M m n) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hp : S = insert m (S.filter (fun n => m < n) ∪ S.filter (fun n => n < m)) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hn; by_cases hEq : n = m
          · left; exact hEq
          · right; rcases lt_or_gt_of_ne hEq with hlt | hgt
            · right; exact ⟨hn, hlt⟩
            · left; exact ⟨hn, hgt⟩
        · rintro (rfl | ⟨hn, _⟩ | ⟨hn, _⟩) <;> assumption
      conv_lhs => rw [hp]
      rw [Finset.sum_insert, Finset.sum_union]
      · ring
      · rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      · simp only [Finset.mem_union, Finset.mem_filter]; omega
    have hswap : (∑ m ∈ S, ∑ n ∈ S.filter (fun n => n < m), M m n) =
        ∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n), M m n := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by split_ifs <;> simp [hMsym]
    linarith
  have evalCC : (∫ x, fCC x) =
      (∑ m ∈ S, ca m ^ 2 * (1 + aMom D.h (2 * m) - 2 * aMom D.h m ^ 2)) +
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n),
        2 * ca m * ca n * (aMom D.h (n - m) + aMom D.h (m + n) - 2 * aMom D.h m * aMom D.h n)) := by
    rw [show fCC = fun x => ∑ m ∈ S, ∑ n ∈ S, (ca m * ca n) * (2 * (D.h x * (X m x * X n x))) from rfl,
        integral_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hTcc m n]
    have h1 : (∑ m ∈ S, ∫ x, ∑ n ∈ S, (ca m * ca n) * (2 * (D.h x * (X m x * X n x)))) =
        ∑ m ∈ S, ∑ n ∈ S, ∫ x, (ca m * ca n) * (2 * (D.h x * (X m x * X n x))) :=
      Finset.sum_congr rfl fun m _ => integral_finsetSum S fun n _ => hTcc m n
    rw [h1, hsym_split _ (fun m n => by congr 1; ext x; ring)]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, int_two_cc D (le_refl m), Nat.sub_self, D.aMom_zero, show m + m = 2 * m by omega]
      ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
      rw [integral_const_mul, int_two_cc D (le_of_lt (Finset.mem_filter.mp hn).2)]; ring
  have evalSS : (∫ x, fSS x) =
      (∑ m ∈ S, cb m ^ 2 * (1 - aMom D.h (2 * m) - 2 * bMom D.h m ^ 2)) +
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n),
        2 * cb m * cb n * (aMom D.h (n - m) - aMom D.h (m + n) - 2 * bMom D.h m * bMom D.h n)) := by
    rw [show fSS = fun x => ∑ m ∈ S, ∑ n ∈ S, (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x))) from rfl,
        integral_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hTss m n]
    have h1 : (∑ m ∈ S, ∫ x, ∑ n ∈ S, (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x)))) =
        ∑ m ∈ S, ∑ n ∈ S, ∫ x, (cb m * cb n) * (2 * (D.h x * (Y m x * Y n x))) :=
      Finset.sum_congr rfl fun m _ => integral_finsetSum S fun n _ => hTss m n
    rw [h1, hsym_split _ (fun m n => by congr 1; ext x; ring)]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, int_two_ss D (le_refl m), Nat.sub_self, D.aMom_zero, show m + m = 2 * m by omega]
      ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
      rw [integral_const_mul, int_two_ss D (le_of_lt (Finset.mem_filter.mp hn).2)]; ring
  have evalCS : (∫ x, fCS x) =
      ∑ m ∈ S, ∑ n ∈ S, 2 * ca m * cb n * (bMom D.h (m + n) +
        (if n > m then bMom D.h (n - m) else if n < m then -bMom D.h (m - n) else 0) -
        2 * aMom D.h m * bMom D.h n) := by
    rw [show fCS = fun x => ∑ m ∈ S, ∑ n ∈ S, (2 * ca m * cb n) * (2 * (D.h x * (X m x * Y n x))) from rfl,
        integral_finsetSum S fun m _ => integrable_finsetSum S fun n _ => hTcs m n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum S fun n _ => hTcs m n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, int_two_cs D m n]
  rw [evalCC, evalSS, evalCS] at h0
  rw [Finset.sum_add_distrib]
  have hpair : (∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n),
      (2 * ca m * ca n * (aMom D.h (n - m) + aMom D.h (m + n) - 2 * aMom D.h m * aMom D.h n) +
       2 * cb m * cb n * (aMom D.h (n - m) - aMom D.h (m + n) - 2 * bMom D.h m * bMom D.h n))) =
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n),
        2 * ca m * ca n * (aMom D.h (n - m) + aMom D.h (m + n) - 2 * aMom D.h m * aMom D.h n)) +
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n),
        2 * cb m * cb n * (aMom D.h (n - m) - aMom D.h (m + n) - 2 * bMom D.h m * bMom D.h n)) := by
    simp only [← Finset.sum_add_distrib]
  linarith

end C1aLower.A1.TwoGridMath

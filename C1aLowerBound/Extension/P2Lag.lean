/- Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Odd-lag calculation adapted from M345Period2Math at 484d092. -/
module
public import C1aLowerBound.Extension.P2Positive
import all C1aLowerBound.A1.M345Period2Math
@[expose] public section
namespace C1aLower.A1.M345.Perturbed
open Finset C1aLower.A1.SineSDPMath
def lagQ (m : ℤ) : ℚ :=
  if m.natAbs % 2 = 0 then 0 else
    2 * ((if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1 : ℤ) : ℚ) / (m.natAbs : ℚ)
lemma lag_eq (m : ℤ) : sincExact m = spike m + (lagQ m : ℝ) / Real.pi := by
  by_cases hm0 : m = 0
  · subst m; norm_num [spike,lagQ,sincExact]
  simp only [sincExact,spike,hm0,↓reduceIte,zero_add,lagQ]
  by_cases hev : m.natAbs % 2 = 0
  · simp only [hev,↓reduceIte]
    have hk : ∃ r : ℤ, m = 2 * r := ⟨m / 2, by omega⟩
    rcases hk with ⟨r, rfl⟩
    have hsin : Real.sin (Real.pi * ((2 * r : ℤ) : ℝ) / 2) = 0 := by
      rw [show Real.pi * ((2 * r : ℤ) : ℝ) / 2 = (r : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi r

    rw [hsin]; simp
  · have hkpos : 0 < m.natAbs := by omega
    have hkR : (0 : ℝ) < (m.natAbs : ℝ) := Nat.cast_pos.mpr hkpos
    have hsinc_eq : Real.sin (Real.pi * (m : ℝ) / 2) / (Real.pi * (m : ℝ) / 2) =
        (2 * ((if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1 : ℤ) : ℝ)) / ((m.natAbs : ℝ) * Real.pi) := by
      set r : ℕ := m.natAbs / 2
      have hodd_m : m.natAbs = 2 * r + 1 := by omega
      have hsin_abs : Real.sin (Real.pi * (m.natAbs : ℝ) / 2) =
          ((if (m.natAbs % 4 == 1) = true then (1 : ℤ) else -1 : ℤ) : ℝ) := by
        have hs := (sin_odd_pi_div_two (r : ℤ)).1
        have harg : Real.pi * (m.natAbs : ℝ) / 2 = Real.pi * ((2 * (r : ℤ) + 1 : ℤ) : ℝ) / 2 := by
          rw [hodd_m]; push_cast; ring
        rw [harg, hs, Int.natAbs_natCast]
        by_cases hr2 : r % 2 = 0
        · have h4 : m.natAbs % 4 = 1 := by omega
          simp only [h4, beq_self_eq_true, ↓reduceIte, Int.cast_one]
          rw [show r = 2 * (r / 2) by omega, pow_mul]; norm_num
        · have h4 : m.natAbs % 4 = 3 := by omega
          simp only [h4, beq_iff_eq, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one]
          rw [show r = 2 * (r / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
      rcases Int.natAbs_eq m with hm | hm
      · conv_lhs => rw [hm]
        simp only [Int.cast_natCast, hsin_abs]
        field_simp [Real.pi_ne_zero, hkR.ne']
      · conv_lhs => rw [hm]
        simp only [Int.cast_neg, Int.cast_natCast]
        rw [show Real.pi * -(m.natAbs : ℝ) / 2 = -(Real.pi * (m.natAbs : ℝ) / 2) by ring,
            Real.sin_neg, hsin_abs]
        field_simp [Real.pi_ne_zero, hkR.ne']

    rw [hsinc_eq]
    simp only [hev,↓reduceIte,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,Rat.cast_ofNat]
    ring
#print axioms lag_eq
end C1aLower.A1.M345.Perturbed

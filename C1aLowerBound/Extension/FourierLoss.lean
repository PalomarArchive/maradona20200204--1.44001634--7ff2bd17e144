/-
Adapted from Pavel Akhtyamov, M345SoundBlocks.lean (484d092), Apache-2.0.
The bounds here retain the loss at the larger cap.
-/
module
public import C1aLowerBound.A1.SineSDPMath

@[expose] public section

open C1aLower.A1.SineSDPMath C1aLower.A1.SineSDPMath.NormDensity
namespace C1aLower.A1.Perturb

theorem parseval_loss (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (K : ℕ) :
    -(100 * (817 / 50000000 : ℝ)) ≤
    44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2 := by
  have hsum : ∀ n, ∑ k ∈ Finset.Icc 1 n, (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 =
      ∑ k ∈ Finset.range n, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; ring
  have hp := D.parseval_le_Omega K
  rw [hsum K] at hp
  linarith only [hp,hΩ]

theorem toeplitz_loss (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000)
    (K : ℕ) (a b : ℕ → ℝ) :
    -(817 / 50000000 : ℝ) * qRe (K+1) a b 0 ≤
    qRe (K+1) a b 0 * (144 / 100 - 1) - 2 * ∑ k ∈ Finset.Icc 1 K,
      (qRe (K+1) a b k * (aMom D.h k ^ 2 - bMom D.h k ^ 2) -
       qIm (K+1) a b k * (2 * aMom D.h k * bMom D.h k)) := by
  have hz : 0 ≤ qRe (K+1) a b 0 := by
    simp only [qRe, Nat.add_zero]
    exact Finset.sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  linarith only [D.fejer_OmTg_nonneg K a b, mul_le_mul_of_nonneg_left hΩ hz]

#print axioms parseval_loss
#print axioms toeplitz_loss
end C1aLower.A1.Perturb

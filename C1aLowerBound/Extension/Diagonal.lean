module
public import C1aLowerBound.Extension.WitnessParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
lemma idx_a (D : NormDensity) (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 21) :
    facVal D (facIndex k) = aMom D.h k := by
  rw [← facVal_fc_a D hk (by omega)]
  simp [facIndex,hl,fc,show k ≠ 0 by omega]
lemma idx_b (D : NormDensity) (k : ℕ) (hk : 1 ≤ k) :
    facVal D (facIndex (21+k)) = bMom D.h k := by
  rw [← facVal_fc_b D hk]
  congr 1
  simp [facIndex,show ¬21+k ≤ 21 by omega,fc,show k ≠ 0 by omega]
  <;> omega
theorem diagonal (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) :
    evalWTerms D diag43 ≤ 3155 / 1000 := by
  let x := fun j => aMom D.h (j+1)^2 + bMom D.h (j+1)^2
  have h : evalWTerms D diag43 = 1 + ∑ j ∈ range 21, x j := by
    unfold diag43
    rw [ev_series,show 43 = 22+21 by decide,sum_range_add,show 22 = 21+1 by decide,
        sum_range_succ',add_comm _ (evalWTerms D (atom (facIndex 0) (facIndex 0) 1)),add_assoc,← sum_add_distrib]
    congr 1
    · simp [ev_atom,facIndex,facVal_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [show 21+1+j = 21+(j+1) by omega]
    simp only [ev_atom,idx_a D _ (Nat.succ_pos j) (by omega),idx_b D _ (Nat.succ_pos j),x,
      Int.cast_one,one_mul,pow_two]
  rw [h]
  have ht : ∑ j ∈ range 21, x j ≤ ∑ j ∈ range 21, (5*x j^2 + 1/20) := by
    refine sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (x j - 1/10)]
  conv_rhs at ht => rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have hp := C1aLower.A1.Perturb.parseval_loss D hΩ 21
  unfold x at *
  linarith only [ht,hp]
#print axioms diagonal
end C1aLower.A1.M345.Loss

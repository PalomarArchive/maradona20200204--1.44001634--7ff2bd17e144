module
public import C1aLowerBound.Extension.P2Rat

@[expose] public section

namespace C1aLower.A1.M345.Perturbed
open Finset C1aLower.A1.SineSDPMath
def piEdge (q : ℚ) : ℚ := if 0 < q then 31415926535/10^10 else 31415926536/10^10
def capped (a b : ℚ) : ℤ := ⌈a + b / piEdge b⌉
lemma capped_le (a b : ℚ) :
    (a : ℝ) + Real.pi⁻¹ * (b : ℝ) ≤ (capped a b : ℝ) := by
  have h : ((a + b / piEdge b : ℚ) : ℝ) ≤ (capped a b : ℝ) := by
    exact_mod_cast Int.le_ceil (a + b / piEdge b)
  apply le_trans _ h
  rw [Rat.cast_add,Rat.cast_div,mul_comm,← div_eq_mul_inv]
  apply add_le_add_right
  unfold piEdge
  split
  · rename_i hb
    push_cast
    apply div_le_div_of_nonneg_left (by exact_mod_cast hb.le) (by norm_num)
    linarith [pi_gt_machin]
  · rename_i hb
    push_cast
    have hn : (b : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hb
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]
    exact mul_le_mul_of_nonpos_left (by linarith [pi_lt_machin]) hn
def fee (k n : ℕ) (rows : List (List Int)) :=
  capped (totalQ (modQ k spikeQ) n rows) (totalQ (modQ k lagQ) n rows)
def autoFee (rows : List (List Int)) : ℤ :=
  ∑ c ∈ range (rows.headD []).length, 4 * ∑ i ∈ range 20, (idxU rows c i)^2
def periodFee (p : P2Cert) : ℤ :=
  (lastWeight p : ℤ) + fee 0 20 p.gramR + fee 1 19 p.gramCos + autoFee p.gramAuto
lemma fee_bound (D : NormDensity) (k n : ℕ) (hk : k ≤ 1) (rows : List (List Int)) :
    changeQ D k n rows ≤ 200 * unitCost * (fee k n rows : ℝ) := by
  rw [change_eq D k n hk]
  exact mul_le_mul_of_nonneg_left (capped_le _ _) (by norm_num [unitCost,LSCALE])
lemma auto_fee (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (rows : List (List Int)) :
    changeQ D 2 20 rows ≤ 200 * unitCost * (autoFee rows : ℝ) := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [autoFee,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [Finset.mul_sum]
  exact sum_le_sum fun c _ => auto_bound D hΩ (fun i => idxU rows c i)
theorem checkP2_integer {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {p : P2Cert} {negB : BucketsAcc} (h : checkP2EqB p negB = true) :
    evalBucketsAcc (varVal D) negB ≤ 200 * unitCost * (periodFee p : ℝ) := by
  apply (checkP2EqB_sound hΩ h).trans
  unfold p2Loss periodFee
  push_cast
  simp only [mul_add]
  refine add_le_add (add_le_add (add_le_add ?_ (fee_bound D 0 20 (by decide) _))
    (fee_bound D 1 19 (by decide) _)) (auto_fee D hΩ _)
  unfold bCost unitCost
  exact le_of_eq (by ring)
#check @checkP2_integer
#print axioms checkP2_integer
end C1aLower.A1.M345.Perturbed

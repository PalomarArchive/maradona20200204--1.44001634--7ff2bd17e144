module
public import C1aLowerBound.Extension.WeightTable

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
variable {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
include hΩ
lemma small_fac (k : Nat) (hk : k ≠ 0) : |facVal D k| ≤ 62/100 := by
  unfold facVal
  simp only [beq_iff_eq,hk,↓reduceIte]
  split
  · nlinarith [amplitude D hΩ k (by omega),sq_nonneg (bMom D.h k),sq_abs (aMom D.h k)]
  · nlinarith [amplitude D hΩ (k-208) (by omega),sq_nonneg (aMom D.h (k-208)),sq_abs (bMom D.h (k-208))]
lemma pair_abs (a b : Nat) : |facVal D a * facVal D b| ≤ (pairWeight (a,b):ℝ)/10000 := by
  rw [abs_mul]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · norm_num [ha,hb,facVal_zero,pairWeight]
  · norm_num [ha,hb,facVal_zero,pairWeight]; linarith [small_fac hΩ b hb]
  · norm_num [ha,hb,facVal_zero,pairWeight]; linarith [small_fac hΩ a ha]
  · norm_num [ha,hb,pairWeight]
    nlinarith [mul_le_mul (small_fac hΩ a ha) (small_fac hΩ b hb) (abs_nonneg _) (by norm_num)]
lemma fourth (k : Nat) (hk : 1 ≤ k) :
    |(aMom D.h k ^ 2 + bMom D.h k ^ 2)^2| ≤ 15/100 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := amplitude D hΩ k hk
  nlinarith [sq_nonneg (aMom D.h k),sq_nonneg (bMom D.h k)]
lemma sc_pair (p : Nat × Nat) :
    |facVal D (unsc p.1) * facVal D (unsc p.2)| ≤ (pairWeight p:ℝ)/10000 := by
  have he (n : Nat) : (unsc n == 0) = (n == 0) := by
    simp only [unsc]; split <;> simp_all <;> omega
  simpa only [pairWeight,he] using pair_abs hΩ (unsc p.1) (unsc p.2)
lemma var_factor (k : Nat) : |varVal D k| ≤ (factor k:ℝ)/10000 := by
  have h := abs_varVal_le_one D k
  unfold factor
  split
  · rename_i h1
    rw [varVal,ite_eq_left h1]
    exact pair_abs hΩ _ _
  split
  · split
    · norm_num; exact h
    rw [varVal,ite_eq_right (by omega),ite_eq_left (by omega)]
    norm_num; linarith [(abs_le.mp (fourth hΩ (k-88000) (by simp_all; omega))).2]
  split
  · norm_num; exact h
  split
  · split
    · norm_num; exact h
    rw [varVal,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have h4 := fourth hΩ ((k-90000)/1849) (by omega)
    rw [abs_mul,abs_mul]
    rw [abs_of_nonneg (sq_nonneg _)] at h4
    norm_num
    exact (mul_le_of_le_one_right (by positivity) (abs_facVal_le_one D _)).trans
      ((mul_le_of_le_one_right (by positivity) (abs_facVal_le_one D _)).trans (by linarith))
  unfold quart
  dsimp only
  split
  · rename_i hc
    have he : (pairWeight (unTri ((k-140000)/946)):ℝ) * pairWeight (unTri ((k-140000)%946)) ≤ 24000000 := by exact_mod_cast hc
    rw [varVal,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [mul_assoc (_ * _),abs_mul]
    refine (mul_le_mul (sc_pair hΩ _) (sc_pair hΩ _) (abs_nonneg _) (by positivity)).trans ?_
    push_cast; linarith
  · norm_num; exact h
lemma term_weight (k : Nat) (v : Int) :
    10000*((v:ℝ)*varVal D k) ≤ (weightedPair k v:ℝ) := by
  by_cases hk : k = 0
  · have h : varVal D 0 = 1 := by
      rw [varVal,ite_eq_left (by decide),show unTri 0 = (0,0) by decide +kernel]
      simp [facVal_zero]
    simp [hk,h,weightedPair]
  have h := mul_le_mul_of_nonneg_left (var_factor hΩ k) (abs_nonneg (v:ℝ))
  simp only [weightedPair,beq_iff_eq,hk,↓reduceIte,Int.cast_mul,Int.cast_abs,Int.cast_natCast]
  have he := le_abs_self ((v:ℝ)*varVal D k)
  rw [abs_mul] at he
  linarith
lemma row_weight (xs : List (Nat × Nat × Int)) :
    10000 * evalPairs (varVal D) xs ≤ (weightRow xs:ℝ) := by
  induction xs with
  | nil => simp [evalPairs,weightRow]
  | cons x xs ih =>
    rcases x with ⟨i,k,v⟩
    rw [evalPairs,weightRow,Int.cast_add,mul_add]
    exact add_le_add (term_weight hΩ k v) ih
lemma bucket_bound (p : BucketsAcc) :
    10000 * evalBucketsAcc (varVal D) p ≤ (chargeB p:ℝ) := by
  have h (bs : List (List (Nat × Nat × Int))) :
      10000 * evalBuckets (varVal D) bs ≤ ((bs.map weightRow).sum:ℤ) := by
    induction bs with
    | nil => simp [evalBuckets]
    | cons b bs ih =>
      rw [evalBuckets,List.map_cons,List.sum_cons,Int.cast_add,mul_add]
      exact add_le_add (row_weight hΩ b) ih
  rw [evalBucketsAcc,chargeB,mul_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  exact add_le_add le_rfl (h _)
omit hΩ in
lemma joined_eq (D : NormDensity) (bs : List BucketsAcc) (w : BucketsAcc) (ep : Acc) :
    evalBucketsAcc (varVal D) (joined bs w ep) =
      evalAcc (varVal D) ep - 10^8*(bs.map (evalBucketsAcc (varVal D))).sum - evalBucketsAcc (varVal D) w := by
  rw [joined,mergeBucketsAcc_eval,mergeBucketsAcc_eval,← mergeBucketsLoop_eval _ 10]
  simp only [evalBucketsAcc,evalBuckets_map_scale,evalBuckets_map_neg,evalBuckets_toBuckets16,evalAcc,
    Int.cast_neg,Int.cast_mul,BSCALE2,Int.cast_ofNat]
  ring
theorem budget_bridge {bs : List BucketsAcc} {w : BucketsAcc} {eps : List (Nat × Nat)}
    {gain budget : Int} (check : certifiedBudget bs w eps gain = some budget)
    (strict : 10^8*(bs.map (evalBucketsAcc (varVal D))).sum + evalBucketsAcc (varVal D) w < (budget:ℝ)) :
    ∃ ep, runEndpoints eps = some ep ∧ evalAcc (varVal D) ep < 200*(gain:ℝ) := by
  unfold certifiedBudget at check
  cases he : runEndpoints eps with
  | none => simp [he] at check
  | some ep =>
    simp [he] at check
    refine ⟨ep,rfl,?_⟩
    have h := bucket_bound hΩ (joined bs w ep)
    rw [joined_eq] at h
    have hz : chargeB (joined bs w ep) ≤ 10000 * (200*gain-budget) := by omega
    have hr : (chargeB (joined bs w ep):ℝ) ≤ 10000 * (200*(gain:ℝ)-budget) := by exact_mod_cast hz
    linarith only [strict,h,hr]
#print axioms budget_bridge
end C1aLower.A1.M345.Loss

/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345SoundToep (484d092) with explicit perturbation losses.
-/
module
public import C1aLowerBound.A1.M345SoundToep

@[expose] public section

namespace C1aLower.A1.M345
open MeasureTheory Set Real Finset C1aLower.A1.SineSDPMath

noncomputable def charge (blk : Nat) : ℝ :=
  if blk == 0 then 0 else if blk == 1 then 0 else 100 * (817 / 50000000)

lemma weight_loss {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000) (blk : Nat)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : -charge blk ≤ blkWeight D blk x := by
  unfold blkWeight charge
  split_ifs <;> try rw [neg_zero]
  · exact D.hh0 x
  · by_cases h4 : 1 / 4 < |x|
    · rw [D.hh_supp x h4]; simp
    · have habs : |x| ≤ 1 / 4 := not_lt.mp h4
      have hx' := abs_le.mp habs
      have hcos : 0 ≤ Real.cos (2 * Real.pi * x) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      exact mul_nonneg (mul_nonneg (by norm_num) (D.hh0 x)) hcos
  · have hconv := D.hΩ_bdd x hx
    linarith


lemma integral_loss {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    (blk : Nat) {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    -charge blk * (∫ x in (-1/2 : ℝ)..(1/2), f x) ≤
    ∫ x in (-1/2 : ℝ)..(1/2), blkWeight D blk x * f x := by
  have hi : IntervalIntegrable (blkWeight D blk) volume (-1/2 : ℝ) (1/2) := by
    simpa using blkWeight_mul_cont_intervalIntegrable D blk
      (φ := fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (by norm_num)
    ((hc.const_mul (-charge blk)).intervalIntegrable _ _)
    (hi.mul_continuousOn hc.continuousOn)
    (fun x hx => mul_le_mul_of_nonneg_right (weight_loss hΩ blk hx) (hn x))

private lemma matrix_cont (D : NormDensity) (n : Nat) (z : List (Nat × List Int × List Int)) :
    Continuous (fun x => matPolyRe D n x z) ∧ Continuous (fun x => matPolyIm D n x z) := by
  induction z with
  | nil => exact ⟨continuous_const, continuous_const⟩
  | cons hd tl ih =>
      rcases hd with ⟨bp, rp, ip⟩
      simp only [matPolyRe, matPolyIm, poly1DRe, poly1DIm]
      exact ⟨(continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)).add ih.1,
             (continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)).add ih.2⟩

lemma emitToepWeighted_autocorr_loss {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {blk : Nat} (hblk : blk ≤ 2) {wTerms : List (Nat × Nat × Int)} {mult : Int}
    (hwNN : 0 ≤ (mult : ℝ) * evalWTerms D wTerms)
    {reV imV : List Int} (hEq : reV.length = imV.length)
    (hbd : if blk == 1 then reV.length ≤ 208 else reV.length ≤ 209)
    (hwValid : (∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
      ((if blk == 1 then reV.length ≤ 21 else reV.length ≤ 22) ∧
       ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true))
    {st : Acc} (hwf : st.WF) :
    (emitToepWeighted st blk (autocorr reV imV) wTerms mult).WF ∧
    evalAcc (varVal D) st ≤ evalAcc (varVal D) (emitToepWeighted st blk (autocorr reV imV) wTerms mult) +
      (mult : ℝ) * evalWTerms D wTerms * (charge blk * (∫ x in (-1/2 : ℝ)..(1/2), poly1DRe reV imV reV.length x ^ 2 + poly1DIm reV imV reV.length x ^ 2)) := by
  have hlen : (autocorr reV imV).length = reV.length := autocorrLoop_length reV imV reV imV hEq
  unfold emitToepWeighted
  obtain ⟨hwf', he'⟩ := emitToepWeightedLoop_eval D hblk wTerms mult 0 (autocorr reV imV) st hwf
    (by simpa [hlen] using hbd) (by simpa [hlen] using hwValid)
  refine ⟨hwf', ?_⟩
  rw [he', hlen]
  simp only [Nat.zero_add]
  rw [autocorr_sum_eq_integral D blk rfl hEq.symm]
  have h := integral_loss hΩ blk (f := fun x => poly1DRe reV imV reV.length x ^ 2 + poly1DIm reV imV reV.length x ^ 2)
    (by unfold poly1DRe poly1DIm; fun_prop) (fun x => by positivity)
  linarith only [mul_le_mul_of_nonneg_left h hwNN]
#print axioms emitToepWeighted_autocorr_loss

lemma emitMatToepOne_loss {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000) {blk n : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) {mult : Int} (hmult : 0 ≤ mult)
    {z : List (Nat × List Int × List Int)}
    (hz : ∀ t ∈ z, smallFac t.1 = true ∧ t.2.1.length = n ∧ t.2.2.length = n)
    {st : Acc} (hwf : st.WF) :
    (emitMatToepOne blk mult z st).WF ∧
    evalAcc (varVal D) st ≤ evalAcc (varVal D) (emitMatToepOne blk mult z st) +
      (mult : ℝ) * (charge blk * (∫ x in (-1/2 : ℝ)..(1/2), matPolyRe D n x z ^ 2 + matPolyIm D n x z ^ 2)) := by
  obtain ⟨hwf', he'⟩ := emitMatToepOne_eval D hblk hn mult z st hwf hz
  refine ⟨hwf', ?_⟩
  rw [he']
  have hm0 : (0 : ℝ) ≤ (mult : ℝ) := by exact_mod_cast hmult
  have h := integral_loss hΩ blk (f := fun x => matPolyRe D n x z ^ 2 + matPolyIm D n x z ^ 2)
    (by exact ((matrix_cont D n z).1.pow 2).add ((matrix_cont D n z).2.pow 2)) (fun x => by positivity)
  linarith only [mul_le_mul_of_nonneg_left h hm0]
#print axioms emitMatToepOne_loss

end C1aLower.A1.M345


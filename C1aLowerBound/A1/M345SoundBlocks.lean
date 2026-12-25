/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345VarVal

/-!
# Soundness of Scalars, SOC3, `WPoly`, `Gram`, `C_ab`, `matP_schur`, `matP_bound` (`M345SoundBlocks`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Real Finset C1aLower.A1.SineSDPMath C1aLower.A1.TwoGridMath

lemma smallFac_zero : smallFac 0 = true := by decide
lemma validFac_zero : validFac 0 = true := by decide

lemma smallFac_fc_a {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 21) : smallFac (fc false k) = true := by
  have hk0 : (k == 0) = false := by simp; omega
  unfold smallFac fc; simp only [hk0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]; left; right; exact ⟨hk1, hk2⟩

lemma smallFac_fc_b {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 21) : smallFac (fc true k) = true := by
  have hk0 : (k == 0) = false := by simp; omega
  unfold smallFac fc; simp only [hk0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]; right; omega

lemma smallFac_fc (isB : Bool) {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 21) : smallFac (fc isB k) = true := by
  cases isB
  · exact smallFac_fc_a hk1 hk2
  · exact smallFac_fc_b hk1 hk2

lemma validFac_fc_a {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 208) : validFac (fc false k) = true := by
  have hk0 : (k == 0) = false := by simp; omega
  unfold validFac fc; simp only [hk0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]; left; right; exact ⟨hk1, hk2⟩

lemma validFac_fc_b {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 208) : validFac (fc true k) = true := by
  have hk0 : (k == 0) = false := by simp; omega
  unfold validFac fc; simp only [hk0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]; right; omega

lemma validFac_fc (isB : Bool) {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 208) : validFac (fc isB k) = true := by
  cases isB
  · exact validFac_fc_a hk1 hk2
  · exact validFac_fc_b hk1 hk2

lemma parseval_scaled_nonneg {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100) (K : Nat) :
    0 ≤ 44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2 := by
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
  rw [hsum K] at hp; linarith

lemma addParsevalLoop_wf {st : Acc} (hwf : st.WF) (w : Int) :
    ∀ K, (addParsevalLoop w K st).WF
  | 0 => hwf
  | k + 1 => addParsevalLoop_wf (addVMono_wf hwf _ _ _ _) w k

lemma evalAcc_addParsevalLoop (D : NormDensity) (w : Int) :
    ∀ K (st : Acc), st.WF → K ≤ 208 →
      evalAcc (varVal D) (addParsevalLoop w K st) =
        evalAcc (varVal D) st -
        200 * (w : ℝ) * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2
  | 0, st, _, _ => by simp [addParsevalLoop]
  | k + 1, st, hwf, hK => by
      simp only [addParsevalLoop]
      rw [evalAcc_addParsevalLoop D w k _ (addVMono_wf hwf _ _ _ _) (by omega),
          evalAcc_addVMono D hwf (Or.inl ⟨rfl, rfl, hK⟩),
          facVal_zero, Finset.sum_range_succ]
      push_cast; ring

lemma addParsevalFacLoop_wf {st : Acc} (hwf : st.WF) (f : Nat) (w : Int) :
    ∀ K, (addParsevalFacLoop f w K st).WF
  | 0 => hwf
  | k + 1 => addParsevalFacLoop_wf (addVMono_wf hwf _ _ _ _) f w k

lemma evalAcc_addParsevalFacLoop (D : NormDensity) {f : Nat} (hf : smallFac f = true) (w : Int) :
    ∀ K (st : Acc), st.WF → K ≤ 21 →
      evalAcc (varVal D) (addParsevalFacLoop f w K st) =
        evalAcc (varVal D) st -
        200 * (w : ℝ) * (facVal D f ^ 2 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2)
  | 0, st, _, _ => by simp [addParsevalFacLoop]
  | k + 1, st, hwf, hK => by
      simp only [addParsevalFacLoop]
      rw [evalAcc_addParsevalFacLoop D hf w k _ (addVMono_wf hwf _ _ _ _) (by omega),
          evalAcc_addVMono D hwf (Or.inr ⟨hK, hf, hf⟩), Finset.sum_range_succ]
      push_cast; ring

lemma stepScalar_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {st st' : Acc} (hwf : st.WF) (term : ScalarTerm)
    (hstep : stepScalar st term = some st') :
    st'.WF ∧ evalAcc (varVal D) st ≤ evalAcc (varVal D) st' := by
  have hM200 : (0 : ℝ) ≤ (M200S2 : ℝ) := by norm_num [M200S2, BSCALE2]
  have hM100 : (0 : ℝ) ≤ (M100S2 : ℝ) := by norm_num [M100S2, BSCALE2]
  have hM2 : (0 : ℝ) ≤ (M2S2 : ℝ) := by norm_num [M2S2, BSCALE2]
  cases term with
  | constHalf w =>
      simp only [stepScalar, Option.some.injEq] at hstep; subst hstep
      refine ⟨addConst_wf hwf _, ?_⟩
      rw [evalAcc_addConst]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      push_cast; nlinarith
  | b1 w =>
      simp only [stepScalar, Option.some.injEq] at hstep; subst hstep
      refine ⟨addMono_wf hwf _ _ _ _ _, ?_⟩
      rw [evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, validFac_fc_b (by omega) (by omega)⟩)]
      rw [facVal_zero, facVal_fc_b D (by omega)]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hb := D.hb1_nonneg
      push_cast; nlinarith [mul_nonneg hM200 hw]
  | a1u1 w =>
      simp only [stepScalar, Option.some.injEq] at hstep; subst hstep
      have hwf1 := addMono_wf hwf 0 0 0 (fc false 1) (M200S2 * (w : Int))
      refine ⟨addMono_wf hwf1 _ _ _ _ _, ?_⟩
      have hv1 : validMono4 0 0 0 (fc false 1) := Or.inl ⟨rfl, rfl, validFac_zero, validFac_fc_a (by omega) (by omega)⟩
      have hv2 : validMono4 0 0 (fc false 1) (fc false 1) :=
        Or.inl ⟨rfl, rfl, validFac_fc_a (by omega) (by omega), validFac_fc_a (by omega) (by omega)⟩
      rw [evalAcc_addMono D hwf1 hv2, evalAcc_addMono D hwf hv1, facVal_zero, facVal_fc_a D (by omega) (by omega)]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have ha0 := D.aMom_one_nonneg; have ha1 := (abs_le.mp (D.abs_aMom_le_one 1)).2
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw) (mul_nonneg ha0 (sub_nonneg.mpr ha1))]
  | b1z1 w =>
      simp only [stepScalar, Option.some.injEq] at hstep; subst hstep
      have hwf1 := addMono_wf hwf 0 0 0 (fc true 1) (M200S2 * (w : Int))
      refine ⟨addMono_wf hwf1 _ _ _ _ _, ?_⟩
      have hv1 : validMono4 0 0 0 (fc true 1) := Or.inl ⟨rfl, rfl, validFac_zero, validFac_fc_b (by omega) (by omega)⟩
      have hv2 : validMono4 0 0 (fc true 1) (fc true 1) :=
        Or.inl ⟨rfl, rfl, validFac_fc_b (by omega) (by omega), validFac_fc_b (by omega) (by omega)⟩
      rw [evalAcc_addMono D hwf1 hv2, evalAcc_addMono D hwf hv1, facVal_zero, facVal_fc_b D (by omega)]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hb0 := D.hb1_nonneg; have hb1 := (abs_le.mp (D.abs_bMom_le_one 1)).2
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw) (mul_nonneg hb0 (sub_nonneg.mpr hb1))]
  | uz1 k w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [Option.some.injEq] at hstep; subst hstep
      have hwf0 := addConst_wf hwf (M200S2 * (w : Int))
      have hwf1 := addMono_wf hwf0 0 0 (fc false k) (fc false k) (-(M200S2 * (w : Int)))
      refine ⟨addMono_wf hwf1 _ _ _ _ _, ?_⟩
      have hva : validMono4 0 0 (fc false k) (fc false k) :=
        Or.inl ⟨rfl, rfl, validFac_fc_a hk.1 hk.2, validFac_fc_a hk.1 hk.2⟩
      have hvb : validMono4 0 0 (fc true k) (fc true k) :=
        Or.inl ⟨rfl, rfl, validFac_fc_b hk.1 hk.2, validFac_fc_b hk.1 hk.2⟩
      rw [evalAcc_addMono D hwf1 hvb, evalAcc_addMono D hwf0 hva, evalAcc_addConst,
          facVal_zero, facVal_fc_a D hk.1 hk.2, facVal_fc_b D hk.1]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hsq := D.sq_add_sq_le_one k
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw) (sub_nonneg.mpr hsq)]
  | vk k w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨addVMono_wf hwf _ _ _ _, ?_⟩
      rw [evalAcc_addVMono D hwf (Or.inl ⟨rfl, rfl, hk.2⟩), facVal_zero]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw) (sq_nonneg (aMom D.h k ^ 2 + bMom D.h k ^ 2))]
  | v2z r k w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨addVMono_wf hwf _ _ _ _, ?_⟩
      have hbr := smallFac_fc_b h.1.1.1 h.1.1.2
      rw [evalAcc_addVMono D hwf (Or.inr ⟨h.2, hbr, hbr⟩), facVal_fc_b D h.1.1.1]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw)
        (mul_nonneg (sq_nonneg (aMom D.h k ^ 2 + bMom D.h k ^ 2)) (sq_nonneg (bMom D.h r)))]
  | v2u r k w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨addVMono_wf hwf _ _ _ _, ?_⟩
      have har := smallFac_fc_a h.1.1.1 h.1.1.2
      rw [evalAcc_addVMono D hwf (Or.inr ⟨h.2, har, har⟩), facVal_fc_a D h.1.1.1 (by omega)]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw)
        (mul_nonneg (sq_nonneg (aMom D.h k ^ 2 + bMom D.h k ^ 2)) (sq_nonneg (aMom D.h r)))]
  | uzwNN K i j w =>
      simp only [stepScalar] at hstep
      by_cases h : (K ≤ 21 && 1 ≤ i && i ≤ j && j ≤ 2 * K) = true
      · simp only [h, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        set fi := if i ≤ K then fc false i else fc true (i - K)
        set fj := if j ≤ K then fc false j else fc true (j - K)
        have hfi : smallFac fi = true := by
          dsimp only [fi]; split_ifs
          · exact smallFac_fc_a (by omega) (by omega)
          · exact smallFac_fc_b (by omega) (by omega)
        have hfj : smallFac fj = true := by
          dsimp only [fj]; split_ifs
          · exact smallFac_fc_a (by omega) (by omega)
          · exact smallFac_fc_b (by omega) (by omega)
        refine ⟨addMono_wf hwf _ _ _ _ _, ?_⟩
        rw [evalAcc_addMono D hwf (Or.inr (Or.inr ⟨hfi, hfi, hfj, hfj⟩))]
        have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
        push_cast
        have hsq : 0 ≤ facVal D fi * facVal D fi * facVal D fj * facVal D fj := by
          have h1 := mul_self_nonneg (facVal D fi)
          have h2 := mul_self_nonneg (facVal D fj)
          nlinarith
        nlinarith [mul_nonneg (mul_nonneg hM200 hw) hsq]
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  | parseval Kf w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with hK
      simp only [Option.some.injEq] at hstep; subst hstep
      have hwf0 := addConst_wf hwf (44 * (M2S2 * (w : Int)))
      refine ⟨addParsevalLoop_wf hwf0 _ _, ?_⟩
      rw [evalAcc_addParsevalLoop D _ Kf _ hwf0 hK, evalAcc_addConst]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hp := parseval_scaled_nonneg hΩ Kf
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM2 hw) hp]
  | parsevalZ r K w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Option.some.injEq] at hstep; subst hstep
      have hbr := smallFac_fc_b h.1.1 h.1.2
      have hwf0 := addMono_wf hwf 0 0 (fc true r) (fc true r) (44 * (M2S2 * (w : Int)))
      refine ⟨addParsevalFacLoop_wf hwf0 _ _ _, ?_⟩
      rw [evalAcc_addParsevalFacLoop D hbr _ K _ hwf0 h.2,
          evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, hbr, hbr⟩)), facVal_zero]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hp := parseval_scaled_nonneg hΩ K
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM2 hw) (mul_nonneg (sq_nonneg (facVal D (fc true r))) hp)]
  | parsevalU r K w =>
      simp only [stepScalar] at hstep; split_ifs at hstep with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Option.some.injEq] at hstep; subst hstep
      have har := smallFac_fc_a h.1.1 h.1.2
      have hwf0 := addMono_wf hwf 0 0 (fc false r) (fc false r) (44 * (M2S2 * (w : Int)))
      refine ⟨addParsevalFacLoop_wf hwf0 _ _ _, ?_⟩
      rw [evalAcc_addParsevalFacLoop D har _ K _ hwf0 h.2,
          evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, har, har⟩)), facVal_zero]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hp := parseval_scaled_nonneg hΩ K
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM2 hw) (mul_nonneg (sq_nonneg (facVal D (fc false r))) hp)]

lemma soc3_quad_nonneg {al be ga r2 : ℝ} (hal : 0 ≤ al) (hcone : be ^ 2 + ga ^ 2 ≤ al ^ 2) :
    0 ≤ (al + be) + (al - be) * r2 ^ 2 + 2 * ga * r2 := by
  have h1 : 0 ≤ al * (1 + r2 ^ 2) := mul_nonneg hal (by positivity)
  have h2 : (-(be * (1 - r2 ^ 2) + 2 * ga * r2)) ^ 2 ≤ (al * (1 + r2 ^ 2)) ^ 2 := by
    have hcs : (be * (1 - r2 ^ 2) + 2 * ga * r2) ^ 2 ≤ (be ^ 2 + ga ^ 2) * ((1 - r2 ^ 2) ^ 2 + (2 * r2) ^ 2) := by
      nlinarith [sq_nonneg (be * (2 * r2) - ga * (1 - r2 ^ 2))]
    have hid : (1 - r2 ^ 2) ^ 2 + (2 * r2) ^ 2 = (1 + r2 ^ 2) ^ 2 := by ring
    rw [hid] at hcs
    nlinarith [sq_nonneg (1 + r2 ^ 2)]
  nlinarith

noncomputable def evalWTerms (D : NormDensity) : List (Nat × Nat × Int) → ℝ
  | [] => 0
  | (f1, f2, c) :: rest => (c : ℝ) * (facVal D f1 * facVal D f2) + evalWTerms D rest

lemma wPolyDecode_sound {D : NormDensity} {bb : Box15} (hbb : bb.holdsB D)
    {wp : WPoly} {wTerms : List (Nat × Nat × Int)} {mult : Int} {isFine : Bool}
    (hdec : wPolyDecode bb wp = some (wTerms, mult, isFine)) :
    0 ≤ (mult : ℝ) * evalWTerms D wTerms ∧
    (isFine = true → ∀ t ∈ wTerms, t.1 = 0 ∧ t.2.1 = 0) ∧
    (∀ t ∈ wTerms, smallFac t.1 = true ∧ smallFac t.2.1 = true) := by
  have hB1 : (BSCALE : ℝ) = 10000 := by norm_num [BSCALE]
  have hB2 : (BSCALE2 : ℝ) = 100000000 := by norm_num [BSCALE2]
  cases wp with
  | one =>
      simp only [wPolyDecode, Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [evalWTerms, facVal_zero, hB2]
      · intro _ t ht; simp at ht; rw [ht]; exact ⟨rfl, rfl⟩
      · intro t ht; simp at ht; rw [ht]; exact ⟨smallFac_zero, smallFac_zero⟩
  | boxLo r =>
      simp only [wPolyDecode] at hdec
      by_cases hr : (1 ≤ r && r ≤ 15) = true
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        refine ⟨?_, by simp, ?_⟩
        · simp only [evalWTerms, facVal_zero, facVal_fc_b D hr.1, one_mul, add_zero, Int.cast_neg]
          obtain ⟨hlo, _⟩ := Box15.get_holdsB hbb r
          rw [hB1]; nlinarith
        · intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact ⟨smallFac_zero, smallFac_zero⟩
          · exact ⟨smallFac_zero, smallFac_fc_b hr.1 (by omega)⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
  | boxHi r =>
      simp only [wPolyDecode] at hdec
      by_cases hr : (1 ≤ r && r ≤ 15) = true
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        refine ⟨?_, by simp, ?_⟩
        · simp only [evalWTerms, facVal_zero, facVal_fc_b D hr.1, one_mul, add_zero, Int.cast_neg]
          obtain ⟨_, hhi⟩ := Box15.get_holdsB hbb r
          rw [hB1]; nlinarith
        · intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact ⟨smallFac_zero, smallFac_zero⟩
          · exact ⟨smallFac_zero, smallFac_fc_b hr.1 (by omega)⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec
  | boxQ r =>
      simp only [wPolyDecode] at hdec
      by_cases hr : (1 ≤ r && r ≤ 15) = true
      · simp only [hr, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdec
        rcases hdec with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        refine ⟨?_, by simp, ?_⟩
        · simp only [evalWTerms, facVal_zero, facVal_fc_b D hr.1, one_mul, add_zero, Int.cast_one, Int.cast_neg, Int.cast_mul, Int.cast_add]
          obtain ⟨hlo, hhi⟩ := Box15.get_holdsB hbb r
          rw [hB1, hB2]; nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
        · intro t ht; simp at ht; rcases ht with rfl | rfl | rfl
          · exact ⟨smallFac_zero, smallFac_zero⟩
          · exact ⟨smallFac_zero, smallFac_fc_b hr.1 (by omega)⟩
          · exact ⟨smallFac_fc_b hr.1 (by omega), smallFac_fc_b hr.1 (by omega)⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hdec; cases hdec

lemma dotList_eq_sum : ∀ {n : Nat} (u v : List Int), u.length = n → v.length = n →
    (dotList u v : ℝ) = ∑ r ∈ Finset.range n, (u.getD r 0 : ℝ) * (v.getD r 0 : ℝ)
  | 0, [], [], _, _ => by simp [dotList]
  | n + 1, a :: as, b :: bs, hu, hv => by
      simp only [List.length_cons, Nat.succ.injEq] at hu hv
      simp only [dotList, Int.cast_add, Int.cast_mul, Finset.sum_range_succ']
      rw [dotList_eq_sum as bs hu hv]
      simp [List.getD]; ring

noncomputable def gramRowSum (D : NormDensity) (r : Nat) : List (Nat × Nat × List Int) → ℝ
  | [] => 0
  | (f1, f2, v) :: rest => (v.getD r 0 : ℝ) * (facVal D f1 * facVal D f2) + gramRowSum D r rest

lemma emitGramInner_eval (D : NormDensity) (fi1 fi2 : Nat) (ci : List Int) (mult : Int) (rk : Nat)
    (hci : ci.length = rk) :
    ∀ (cols : List (Nat × Nat × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, validMono4 fi1 fi2 c.1 c.2.1 ∧ c.2.2.length = rk) →
      (emitGramInner fi1 fi2 ci mult cols st).WF ∧
      evalAcc (varVal D) (emitGramInner fi1 fi2 ci mult cols st) =
        evalAcc (varVal D) st + 2 * (mult : ℝ) *
          ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * (facVal D fi1 * facVal D fi2)) * gramRowSum D r cols
  | [], st, hwf, _ => by simp [emitGramInner, gramRowSum, hwf]
  | (fj1, fj2, cj) :: rest, st, hwf, hcols => by
      have hhead := hcols (fj1, fj2, cj) (by simp)
      have htail : ∀ c ∈ rest, validMono4 fi1 fi2 c.1 c.2.1 ∧ c.2.2.length = rk := fun c hc => hcols c (by simp [hc])
      simp only [emitGramInner]
      set g := dotList ci cj
      set st1 := if g == 0 then st else addMono st fi1 fi2 fj1 fj2 (2 * mult * g)
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      have heval1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          2 * (mult : ℝ) * (g : ℝ) * (facVal D fi1 * facVal D fi2 * facVal D fj1 * facVal D fj2) := by
        dsimp only [st1]; split_ifs with hg
        · have hg0 : g = 0 := beq_iff_eq.mp hg; simp [hg0]
        · rw [evalAcc_addMono D hwf hhead.1]; push_cast; ring
      obtain ⟨hwf2, heval2⟩ := emitGramInner_eval D fi1 fi2 ci mult rk hci rest st1 hwf1 htail
      refine ⟨hwf2, ?_⟩
      rw [heval2, heval1]
      have hdot := dotList_eq_sum ci cj hci hhead.2
      have hsum : ∑ r ∈ Finset.range rk,
          ((ci.getD r 0 : ℝ) * (facVal D fi1 * facVal D fi2)) * gramRowSum D r ((fj1, fj2, cj) :: rest) =
          (∑ r ∈ Finset.range rk, (ci.getD r 0 : ℝ) * (cj.getD r 0 : ℝ)) *
            (facVal D fi1 * facVal D fi2 * facVal D fj1 * facVal D fj2) +
          ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * (facVal D fi1 * facVal D fi2)) * gramRowSum D r rest := by
        simp only [gramRowSum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum, ← hdot]; ring

lemma emitGramCols_eval (D : NormDensity) (mult : Int) (rk : Nat) :
    ∀ (cols : List (Nat × Nat × List Int)) (st : Acc), st.WF →
      ((∀ c ∈ cols, c.1 = 0 ∧ validFac c.2.1 = true) ∨
       (∀ c ∈ cols, smallFac c.1 = true ∧ smallFac c.2.1 = true)) →
      (∀ c ∈ cols, c.2.2.length = rk) →
      (emitGramCols mult cols st).WF ∧
      evalAcc (varVal D) (emitGramCols mult cols st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk, gramRowSum D r cols ^ 2
  | [], st, hwf, _, _ => by simp [emitGramCols, gramRowSum, hwf]
  | (fi1, fi2, ci) :: rest, st, hwf, htyp, hlen => by
      have hci : ci.length = rk := hlen (fi1, fi2, ci) (by simp)
      have hpair : ∀ fj1 fj2, (fj1, fj2) = (fi1, fi2) ∨ (∃ cj, (fj1, fj2, cj) ∈ rest) →
          validMono4 fi1 fi2 fj1 fj2 := by
        intro fj1 fj2 hmem
        rcases htyp with hdeg1 | hsmall
        · have hi := hdeg1 (fi1, fi2, ci) (by simp)
          rcases hmem with h | ⟨cj, hcj⟩
          · injection h with h1 h2; subst h1; subst h2
            exact Or.inr (Or.inl ⟨hi.1, hi.1, hi.2, hi.2⟩)
          · have hj := hdeg1 (fj1, fj2, cj) (by simp [hcj])
            exact Or.inr (Or.inl ⟨hi.1, hj.1, hi.2, hj.2⟩)
        · have hi := hsmall (fi1, fi2, ci) (by simp)
          rcases hmem with h | ⟨cj, hcj⟩
          · injection h with h1 h2; subst h1; subst h2
            exact Or.inr (Or.inr ⟨hi.1, hi.2, hi.1, hi.2⟩)
          · have hj := hsmall (fj1, fj2, cj) (by simp [hcj])
            exact Or.inr (Or.inr ⟨hi.1, hi.2, hj.1, hj.2⟩)
      simp only [emitGramCols]
      set g := dotList ci ci
      set st1 := if g == 0 then st else addMono st fi1 fi2 fi1 fi2 (mult * g)
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      have heval1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          (mult : ℝ) * (g : ℝ) * (facVal D fi1 * facVal D fi2) ^ 2 := by
        dsimp only [st1]; split_ifs with hg
        · have hg0 : g = 0 := beq_iff_eq.mp hg; simp [hg0]
        · rw [evalAcc_addMono D hwf (hpair fi1 fi2 (Or.inl rfl))]; push_cast; ring
      obtain ⟨hwf2, heval2⟩ := emitGramInner_eval D fi1 fi2 ci mult rk hci rest st1 hwf1
        (fun c hc => ⟨hpair c.1 c.2.1 (Or.inr ⟨c.2.2, hc⟩), hlen c (by simp [hc])⟩)
      have htyp' : (∀ c ∈ rest, c.1 = 0 ∧ validFac c.2.1 = true) ∨
          (∀ c ∈ rest, smallFac c.1 = true ∧ smallFac c.2.1 = true) :=
        htyp.imp (fun h c hc => h c (by simp [hc])) (fun h c hc => h c (by simp [hc]))
      obtain ⟨hwf3, heval3⟩ := emitGramCols_eval D mult rk rest _ hwf2 htyp' (fun c hc => hlen c (by simp [hc]))
      refine ⟨hwf3, ?_⟩
      rw [heval3, heval2, heval1]
      have hdot := dotList_eq_sum ci ci hci hci
      have hexp : ∑ r ∈ Finset.range rk, gramRowSum D r ((fi1, fi2, ci) :: rest) ^ 2 =
          (∑ r ∈ Finset.range rk, (ci.getD r 0 : ℝ) * (ci.getD r 0 : ℝ)) * (facVal D fi1 * facVal D fi2) ^ 2 +
          2 * ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * (facVal D fi1 * facVal D fi2)) * gramRowSum D r rest +
          ∑ r ∈ Finset.range rk, gramRowSum D r rest ^ 2 := by
        simp only [gramRowSum, add_sq, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · refine Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, ← hdot]; ring

lemma addMonoTerms_wf {st : Acc} (hwf : st.WF) (wf1 wf2 : Nat) (vBase : Int) :
    ∀ ts, (addMonoTerms st wf1 wf2 vBase ts).WF
  | [] => hwf
  | _ :: rest => addMonoTerms_wf (addMono_wf hwf _ _ _ _ _) wf1 wf2 vBase rest

lemma evalAcc_addMonoTerms_small (D : NormDensity) {wf1 wf2 : Nat}
    (hw1 : smallFac wf1 = true) (hw2 : smallFac wf2 = true) (vBase : Int) :
    ∀ (ts : List (Nat × Nat × Int)) (st : Acc), st.WF →
      (∀ t ∈ ts, smallFac t.1 = true ∧ smallFac t.2.1 = true) →
      evalAcc (varVal D) (addMonoTerms st wf1 wf2 vBase ts) =
        evalAcc (varVal D) st + (vBase : ℝ) * (facVal D wf1 * facVal D wf2) * evalWTerms D ts
  | [], st, _, _ => by simp [addMonoTerms, evalWTerms]
  | (tf1, tf2, tc) :: rest, st, hwf, hts => by
      have hh := hts (tf1, tf2, tc) (by simp)
      have htail : ∀ t ∈ rest, smallFac t.1 = true ∧ smallFac t.2.1 = true := fun t ht => hts t (by simp [ht])
      simp only [addMonoTerms, evalWTerms]
      rw [evalAcc_addMonoTerms_small D hw1 hw2 vBase rest _ (addMono_wf hwf _ _ _ _ _) htail,
          evalAcc_addMono D hwf (Or.inr (Or.inr ⟨hw1, hw2, hh.1, hh.2⟩))]
      push_cast; ring

noncomputable def wGramRowSum (D : NormDensity) (r : Nat) : List (Nat × List Int) → ℝ
  | [] => 0
  | (f, v) :: rest => (v.getD r 0 : ℝ) * facVal D f + wGramRowSum D r rest

lemma emitWGramInner_eval (D : NormDensity) (wTerms : List (Nat × Nat × Int))
    (hwTerms : ∀ t ∈ wTerms, smallFac t.1 = true ∧ smallFac t.2.1 = true)
    {fi : Nat} (hfi : smallFac fi = true) (ci : List Int) (mult : Int) (rk : Nat)
    (hci : ci.length = rk) :
    ∀ (cols : List (Nat × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, smallFac c.1 = true ∧ c.2.length = rk) →
      (emitWGramInner wTerms fi ci mult cols st).WF ∧
      evalAcc (varVal D) (emitWGramInner wTerms fi ci mult cols st) =
        evalAcc (varVal D) st + 2 * (mult : ℝ) * evalWTerms D wTerms *
          ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * facVal D fi) * wGramRowSum D r cols
  | [], st, hwf, _ => by simp [emitWGramInner, wGramRowSum, hwf]
  | (fj, cj) :: rest, st, hwf, hcols => by
      have hhead := hcols (fj, cj) (by simp)
      have htail : ∀ c ∈ rest, smallFac c.1 = true ∧ c.2.length = rk := fun c hc => hcols c (by simp [hc])
      simp only [emitWGramInner]
      set g := dotList ci cj
      set st1 := if g == 0 then st else addMonoTerms st fi fj (2 * mult * g) wTerms
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMonoTerms_wf hwf _ _ _ _
      have heval1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          2 * (mult : ℝ) * evalWTerms D wTerms * (g : ℝ) * (facVal D fi * facVal D fj) := by
        dsimp only [st1]; split_ifs with hg
        · have hg0 : g = 0 := beq_iff_eq.mp hg; simp [hg0]
        · rw [evalAcc_addMonoTerms_small D hfi hhead.1 _ wTerms st hwf hwTerms]; push_cast; ring
      obtain ⟨hwf2, heval2⟩ := emitWGramInner_eval D wTerms hwTerms hfi ci mult rk hci rest st1 hwf1 htail
      refine ⟨hwf2, ?_⟩
      rw [heval2, heval1]
      have hdot := dotList_eq_sum ci cj hci hhead.2
      have hsum : ∑ r ∈ Finset.range rk,
          ((ci.getD r 0 : ℝ) * facVal D fi) * wGramRowSum D r ((fj, cj) :: rest) =
          (∑ r ∈ Finset.range rk, (ci.getD r 0 : ℝ) * (cj.getD r 0 : ℝ)) * (facVal D fi * facVal D fj) +
          ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * facVal D fi) * wGramRowSum D r rest := by
        simp only [wGramRowSum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum, ← hdot]; ring

lemma emitWGramCols_eval (D : NormDensity) (wTerms : List (Nat × Nat × Int))
    (hwTerms : ∀ t ∈ wTerms, smallFac t.1 = true ∧ smallFac t.2.1 = true)
    (mult : Int) (rk : Nat) :
    ∀ (cols : List (Nat × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, smallFac c.1 = true ∧ c.2.length = rk) →
      (emitWGramCols wTerms mult cols st).WF ∧
      evalAcc (varVal D) (emitWGramCols wTerms mult cols st) =
        evalAcc (varVal D) st + (mult : ℝ) * evalWTerms D wTerms *
          ∑ r ∈ Finset.range rk, wGramRowSum D r cols ^ 2
  | [], st, hwf, _ => by simp [emitWGramCols, wGramRowSum, hwf]
  | (fi, ci) :: rest, st, hwf, hcols => by
      have hh := hcols (fi, ci) (by simp)
      have htail : ∀ c ∈ rest, smallFac c.1 = true ∧ c.2.length = rk := fun c hc => hcols c (by simp [hc])
      simp only [emitWGramCols]
      set g := dotList ci ci
      set st1 := if g == 0 then st else addMonoTerms st fi fi (mult * g) wTerms
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMonoTerms_wf hwf _ _ _ _
      have heval1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          (mult : ℝ) * evalWTerms D wTerms * (g : ℝ) * facVal D fi ^ 2 := by
        dsimp only [st1]; split_ifs with hg
        · have hg0 : g = 0 := beq_iff_eq.mp hg; simp [hg0]
        · rw [evalAcc_addMonoTerms_small D hh.1 hh.1 _ wTerms st hwf hwTerms]; push_cast; ring
      obtain ⟨hwf2, heval2⟩ := emitWGramInner_eval D wTerms hwTerms hh.1 ci mult rk hh.2 rest st1 hwf1 htail
      obtain ⟨hwf3, heval3⟩ := emitWGramCols_eval D wTerms hwTerms mult rk rest _ hwf2 htail
      refine ⟨hwf3, ?_⟩
      rw [heval3, heval2, heval1]
      have hdot := dotList_eq_sum ci ci hh.2 hh.2
      have hexp : ∑ r ∈ Finset.range rk, wGramRowSum D r ((fi, ci) :: rest) ^ 2 =
          (∑ r ∈ Finset.range rk, (ci.getD r 0 : ℝ) * (ci.getD r 0 : ℝ)) * facVal D fi ^ 2 +
          2 * ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * facVal D fi) * wGramRowSum D r rest +
          ∑ r ∈ Finset.range rk, wGramRowSum D r rest ^ 2 := by
        simp only [wGramRowSum, add_sq, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · refine Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, ← hdot]; ring

noncomputable def schurRowSum (D : NormDensity) (k r : Nat) : List (Nat × List Int × List Int) → ℝ
  | [] => 0
  | (fp, cp, dp) :: rest =>
      ((cp.getD r 0 : ℝ) + (aMom D.h k ^ 2 + bMom D.h k ^ 2) * (dp.getD r 0 : ℝ)) * facVal D fp +
      schurRowSum D k r rest

lemma emitMatPSchurInner_eval (D : NormDensity) {k fp : Nat} (hk1 : 1 ≤ k) (hk21 : k ≤ 21)
    (hfp : smallFac fp = true) (cp dp : List Int) (mult : Int) (rk : Nat)
    (hcp : cp.length = rk) (hdp : dp.length = rk) :
    ∀ (cols : List (Nat × List Int × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, smallFac c.1 = true ∧ c.2.1.length = rk ∧ c.2.2.length = rk) →
      (emitMatPSchurInner k fp cp dp mult cols st).WF ∧
      evalAcc (varVal D) (emitMatPSchurInner k fp cp dp mult cols st) =
        evalAcc (varVal D) st + 2 * (mult : ℝ) *
          ∑ r ∈ Finset.range rk,
            (((cp.getD r 0 : ℝ) + (aMom D.h k ^ 2 + bMom D.h k ^ 2) * (dp.getD r 0 : ℝ)) * facVal D fp) *
            schurRowSum D k r cols
  | [], st, hwf, _ => by simp [emitMatPSchurInner, schurRowSum, hwf]
  | (fq, cq, dq) :: rest, st, hwf, hcols => by
      have hh := hcols (fq, cq, dq) (by simp)
      have htail : ∀ c ∈ rest, smallFac c.1 = true ∧ c.2.1.length = rk ∧ c.2.2.length = rk :=
        fun c hc => hcols c (by simp [hc])
      simp only [emitMatPSchurInner]
      set gcc := dotList cp cq; set gdd := dotList dp dq; set gcd := dotList cp dq + dotList cq dp
      set st1 := if gcc == 0 then st else addMono st 0 0 fp fq (2 * mult * gcc)
      set st2 := if gdd == 0 then st1 else addVMono st1 k fp fq (2 * mult * gdd)
      set st3 := if gcd == 0 then st2 else
        addMono (addMono st2 (fc false k) (fc false k) fp fq (2 * mult * gcd))
          (fc true k) (fc true k) fp fq (2 * mult * gcd)
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      have hwf2 : st2.WF := by dsimp only [st2]; split_ifs; exact hwf1; exact addVMono_wf hwf1 _ _ _ _
      have hwf3 : st3.WF := by dsimp only [st3]; split_ifs; exact hwf2; exact addMono_wf (addMono_wf hwf2 _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st + 2 * (mult : ℝ) * (gcc : ℝ) * (facVal D fp * facVal D fq) := by
        dsimp only [st1]; split_ifs with h
        · simp [beq_iff_eq.mp h]
        · rw [evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, hfp, hh.1⟩)), facVal_zero]; push_cast; ring
      have he2 : evalAcc (varVal D) st2 = evalAcc (varVal D) st1 +
          2 * (mult : ℝ) * (gdd : ℝ) * ((aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * facVal D fp * facVal D fq) := by
        dsimp only [st2]; split_ifs with h
        · simp [beq_iff_eq.mp h]
        · rw [evalAcc_addVMono D hwf1 (Or.inr ⟨hk21, hfp, hh.1⟩)]; push_cast; ring
      have he3 : evalAcc (varVal D) st3 = evalAcc (varVal D) st2 +
          2 * (mult : ℝ) * (gcd : ℝ) * ((aMom D.h k ^ 2 + bMom D.h k ^ 2) * facVal D fp * facVal D fq) := by
        dsimp only [st3]; split_ifs with h
        · simp [beq_iff_eq.mp h]
        · have hak := smallFac_fc_a hk1 hk21; have hbk := smallFac_fc_b hk1 hk21
          have hwfa := addMono_wf hwf2 (fc false k) (fc false k) fp fq (2 * mult * gcd)
          rw [evalAcc_addMono D hwfa (Or.inr (Or.inr ⟨hbk, hbk, hfp, hh.1⟩)),
              evalAcc_addMono D hwf2 (Or.inr (Or.inr ⟨hak, hak, hfp, hh.1⟩)),
              facVal_fc_a D hk1 (by omega), facVal_fc_b D hk1]
          push_cast; ring
      obtain ⟨hwf4, he4⟩ := emitMatPSchurInner_eval D hk1 hk21 hfp cp dp mult rk hcp hdp rest st3 hwf3 htail
      refine ⟨hwf4, ?_⟩
      rw [he4, he3, he2, he1]
      have hcc := dotList_eq_sum cp cq hcp hh.2.1
      have hdd := dotList_eq_sum dp dq hdp hh.2.2
      have hcd1 := dotList_eq_sum cp dq hcp hh.2.2
      have hcd2 := dotList_eq_sum cq dp hh.2.1 hdp
      have hgcd : (gcd : ℝ) = (dotList cp dq : ℝ) + (dotList cq dp : ℝ) := by push_cast [gcd]; ring
      set R := aMom D.h k ^ 2 + bMom D.h k ^ 2
      have hsum : ∑ r ∈ Finset.range rk,
          (((cp.getD r 0 : ℝ) + R * (dp.getD r 0 : ℝ)) * facVal D fp) * schurRowSum D k r ((fq, cq, dq) :: rest) =
          (∑ r ∈ Finset.range rk, (cp.getD r 0 : ℝ) * (cq.getD r 0 : ℝ)) * (facVal D fp * facVal D fq) +
          (∑ r ∈ Finset.range rk, (dp.getD r 0 : ℝ) * (dq.getD r 0 : ℝ)) * (R ^ 2 * facVal D fp * facVal D fq) +
          ((∑ r ∈ Finset.range rk, (cp.getD r 0 : ℝ) * (dq.getD r 0 : ℝ)) +
           (∑ r ∈ Finset.range rk, (cq.getD r 0 : ℝ) * (dp.getD r 0 : ℝ))) * (R * facVal D fp * facVal D fq) +
          ∑ r ∈ Finset.range rk, (((cp.getD r 0 : ℝ) + R * (dp.getD r 0 : ℝ)) * facVal D fp) * schurRowSum D k r rest := by
        simp only [schurRowSum, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by dsimp only [R]; ring
      rw [hsum, ← hcc, ← hdd, ← hcd1, ← hcd2, ← hgcd]; ring

lemma emitMatPSchurCols_eval (D : NormDensity) {k : Nat} (hk1 : 1 ≤ k) (hk21 : k ≤ 21)
    (mult : Int) (rk : Nat) :
    ∀ (cols : List (Nat × List Int × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, smallFac c.1 = true ∧ c.2.1.length = rk ∧ c.2.2.length = rk) →
      (emitMatPSchurCols k mult cols st).WF ∧
      evalAcc (varVal D) (emitMatPSchurCols k mult cols st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk, schurRowSum D k r cols ^ 2
  | [], st, hwf, _ => by simp [emitMatPSchurCols, schurRowSum, hwf]
  | (fp, cp, dp) :: rest, st, hwf, hcols => by
      have hh := hcols (fp, cp, dp) (by simp)
      have htail : ∀ c ∈ rest, smallFac c.1 = true ∧ c.2.1.length = rk ∧ c.2.2.length = rk :=
        fun c hc => hcols c (by simp [hc])
      simp only [emitMatPSchurCols]
      set gcc := dotList cp cp; set gdd := dotList dp dp; set gcd := dotList cp dp
      set st1 := if gcc == 0 then st else addMono st 0 0 fp fp (mult * gcc)
      set st2 := if gdd == 0 then st1 else addVMono st1 k fp fp (mult * gdd)
      set st3 := if gcd == 0 then st2 else
        addMono (addMono st2 (fc false k) (fc false k) fp fp (2 * mult * gcd))
          (fc true k) (fc true k) fp fp (2 * mult * gcd)
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      have hwf2 : st2.WF := by dsimp only [st2]; split_ifs; exact hwf1; exact addVMono_wf hwf1 _ _ _ _
      have hwf3 : st3.WF := by dsimp only [st3]; split_ifs; exact hwf2; exact addMono_wf (addMono_wf hwf2 _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st + (mult : ℝ) * (gcc : ℝ) * (facVal D fp * facVal D fp) := by
        dsimp only [st1]; split_ifs with h
        · simp [beq_iff_eq.mp h]
        · rw [evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, hh.1, hh.1⟩)), facVal_zero]; push_cast; ring
      have he2 : evalAcc (varVal D) st2 = evalAcc (varVal D) st1 +
          (mult : ℝ) * (gdd : ℝ) * ((aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * facVal D fp * facVal D fp) := by
        dsimp only [st2]; split_ifs with h
        · simp [beq_iff_eq.mp h]
        · rw [evalAcc_addVMono D hwf1 (Or.inr ⟨hk21, hh.1, hh.1⟩)]; push_cast; ring
      have he3 : evalAcc (varVal D) st3 = evalAcc (varVal D) st2 +
          2 * (mult : ℝ) * (gcd : ℝ) * ((aMom D.h k ^ 2 + bMom D.h k ^ 2) * facVal D fp * facVal D fp) := by
        dsimp only [st3]; split_ifs with h
        · simp [beq_iff_eq.mp h]
        · have hak := smallFac_fc_a hk1 hk21; have hbk := smallFac_fc_b hk1 hk21
          have hwfa := addMono_wf hwf2 (fc false k) (fc false k) fp fp (2 * mult * gcd)
          rw [evalAcc_addMono D hwfa (Or.inr (Or.inr ⟨hbk, hbk, hh.1, hh.1⟩)),
              evalAcc_addMono D hwf2 (Or.inr (Or.inr ⟨hak, hak, hh.1, hh.1⟩)),
              facVal_fc_a D hk1 (by omega), facVal_fc_b D hk1]
          push_cast; ring
      obtain ⟨hwf4, he4⟩ := emitMatPSchurInner_eval D hk1 hk21 hh.1 cp dp mult rk hh.2.1 hh.2.2 rest st3 hwf3 htail
      obtain ⟨hwf5, he5⟩ := emitMatPSchurCols_eval D hk1 hk21 mult rk rest _ hwf4 htail
      refine ⟨hwf5, ?_⟩
      rw [he5, he4, he3, he2, he1]
      have hcc := dotList_eq_sum cp cp hh.2.1 hh.2.1
      have hdd := dotList_eq_sum dp dp hh.2.2 hh.2.2
      have hcd := dotList_eq_sum cp dp hh.2.1 hh.2.2
      set R := aMom D.h k ^ 2 + bMom D.h k ^ 2
      have hexp : ∑ r ∈ Finset.range rk, schurRowSum D k r ((fp, cp, dp) :: rest) ^ 2 =
          (∑ r ∈ Finset.range rk, (cp.getD r 0 : ℝ) * (cp.getD r 0 : ℝ)) * (facVal D fp * facVal D fp) +
          (∑ r ∈ Finset.range rk, (dp.getD r 0 : ℝ) * (dp.getD r 0 : ℝ)) * (R ^ 2 * facVal D fp * facVal D fp) +
          2 * (∑ r ∈ Finset.range rk, (cp.getD r 0 : ℝ) * (dp.getD r 0 : ℝ)) * (R * facVal D fp * facVal D fp) +
          2 * ∑ r ∈ Finset.range rk, (((cp.getD r 0 : ℝ) + R * (dp.getD r 0 : ℝ)) * facVal D fp) * schurRowSum D k r rest +
          ∑ r ∈ Finset.range rk, schurRowSum D k r rest ^ 2 := by
        simp only [schurRowSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by dsimp only [R]; ring
      rw [hexp, ← hcc, ← hdd, ← hcd]; ring

noncomputable def pbRowSum (D : NormDensity) (r : Nat) : List (Nat × List Int) → ℝ
  | [] => 0
  | (fp, cp) :: rest => (cp.getD r 0 : ℝ) * facVal D fp + pbRowSum D r rest

lemma addMatPBoundPair_eval (D : NormDensity) {K fp fq : Nat} (hK : K ≤ 21)
    (hfp : smallFac fp = true) (hfq : smallFac fq = true) (s : Int) {st : Acc} (hwf : st.WF) :
    (addMatPBoundPair K fp fq s st).WF ∧
    evalAcc (varVal D) (addMatPBoundPair K fp fq s st) =
      evalAcc (varVal D) st + (s : ℝ) *
        (44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2) *
        (facVal D fp * facVal D fq) := by
  have hgo : ∀ (n : Nat) (st0 : Acc), st0.WF → n ≤ 21 →
      (addMatPBoundPair.go fp fq s n st0).WF ∧
      evalAcc (varVal D) (addMatPBoundPair.go fp fq s n st0) =
        evalAcc (varVal D) st0 - 200 * (s : ℝ) *
          (∑ k ∈ Finset.range n, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2) *
          (facVal D fp * facVal D fq) := by
    intro n; induction n with
    | zero => intro st0 hwf0 _; simp [addMatPBoundPair.go, hwf0]
    | succ m ih =>
        intro st0 hwf0 hm
        simp only [addMatPBoundPair.go]
        obtain ⟨hwf1, he1⟩ := ih _ (addVMono_wf hwf0 _ _ _ _) (by omega)
        refine ⟨hwf1, ?_⟩
        rw [he1, evalAcc_addVMono D hwf0 (Or.inr ⟨hm, hfp, hfq⟩), Finset.sum_range_succ]
        push_cast; ring
  unfold addMatPBoundPair
  have hwf0 := addMono_wf hwf 0 0 fp fq (44 * s)
  obtain ⟨hwf1, he1⟩ := hgo K _ hwf0 hK
  refine ⟨hwf1, ?_⟩
  rw [he1, evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, hfp, hfq⟩)), facVal_zero]
  push_cast; ring

lemma emitMatPBoundInner_eval (D : NormDensity) {K fp : Nat} (hK : K ≤ 21)
    (hfp : smallFac fp = true) (cp : List Int) (mult : Int) (rk : Nat) (hcp : cp.length = rk) :
    ∀ (cols : List (Nat × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, smallFac c.1 = true ∧ c.2.length = rk) →
      (emitMatPBoundInner K fp cp mult cols st).WF ∧
      evalAcc (varVal D) (emitMatPBoundInner K fp cp mult cols st) =
        evalAcc (varVal D) st + 2 * (mult : ℝ) *
          (44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2) *
          ∑ r ∈ Finset.range rk, ((cp.getD r 0 : ℝ) * facVal D fp) * pbRowSum D r cols
  | [], st, hwf, _ => by simp [emitMatPBoundInner, pbRowSum, hwf]
  | (fq, cq) :: rest, st, hwf, hcols => by
      have hh := hcols (fq, cq) (by simp)
      have htail : ∀ c ∈ rest, smallFac c.1 = true ∧ c.2.length = rk := fun c hc => hcols c (by simp [hc])
      simp only [emitMatPBoundInner]
      set g := dotList cp cq
      set st1 := if g == 0 then st else addMatPBoundPair K fp fq (2 * mult * g) st
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs; exact hwf; exact (addMatPBoundPair_eval D hK hfp hh.1 _ hwf).1
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st + 2 * (mult : ℝ) * (g : ℝ) *
          (44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2) *
          (facVal D fp * facVal D fq) := by
        dsimp only [st1]; split_ifs with hg
        · simp [beq_iff_eq.mp hg]
        · rw [(addMatPBoundPair_eval D hK hfp hh.1 _ hwf).2]; push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitMatPBoundInner_eval D hK hfp cp mult rk hcp rest st1 hwf1 htail
      refine ⟨hwf2, ?_⟩
      rw [he2, he1]
      have hdot := dotList_eq_sum cp cq hcp hh.2
      have hsum : ∑ r ∈ Finset.range rk, ((cp.getD r 0 : ℝ) * facVal D fp) * pbRowSum D r ((fq, cq) :: rest) =
          (∑ r ∈ Finset.range rk, (cp.getD r 0 : ℝ) * (cq.getD r 0 : ℝ)) * (facVal D fp * facVal D fq) +
          ∑ r ∈ Finset.range rk, ((cp.getD r 0 : ℝ) * facVal D fp) * pbRowSum D r rest := by
        simp only [pbRowSum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsum, ← hdot]; ring

lemma emitMatPBoundCols_eval (D : NormDensity) {K : Nat} (hK : K ≤ 21) (mult : Int) (rk : Nat) :
    ∀ (cols : List (Nat × List Int)) (st : Acc), st.WF →
      (∀ c ∈ cols, smallFac c.1 = true ∧ c.2.length = rk) →
      (emitMatPBoundCols K mult cols st).WF ∧
      evalAcc (varVal D) (emitMatPBoundCols K mult cols st) =
        evalAcc (varVal D) st + (mult : ℝ) *
          (44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2) *
          ∑ r ∈ Finset.range rk, pbRowSum D r cols ^ 2
  | [], st, hwf, _ => by simp [emitMatPBoundCols, pbRowSum, hwf]
  | (fp, cp) :: rest, st, hwf, hcols => by
      have hh := hcols (fp, cp) (by simp)
      have htail : ∀ c ∈ rest, smallFac c.1 = true ∧ c.2.length = rk := fun c hc => hcols c (by simp [hc])
      simp only [emitMatPBoundCols]
      set g := dotList cp cp
      set st1 := if g == 0 then st else addMatPBoundPair K fp fp (mult * g) st
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs; exact hwf; exact (addMatPBoundPair_eval D hK hh.1 hh.1 _ hwf).1
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st + (mult : ℝ) * (g : ℝ) *
          (44 - 200 * ∑ k ∈ Finset.range K, (aMom D.h (k + 1) ^ 2 + bMom D.h (k + 1) ^ 2) ^ 2) *
          (facVal D fp * facVal D fp) := by
        dsimp only [st1]; split_ifs with hg
        · simp [beq_iff_eq.mp hg]
        · rw [(addMatPBoundPair_eval D hK hh.1 hh.1 _ hwf).2]; push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitMatPBoundInner_eval D hK hh.1 cp mult rk hh.2 rest st1 hwf1 htail
      obtain ⟨hwf3, he3⟩ := emitMatPBoundCols_eval D hK mult rk rest _ hwf2 htail
      refine ⟨hwf3, ?_⟩
      rw [he3, he2, he1]
      have hdot := dotList_eq_sum cp cp hh.2 hh.2
      have hexp : ∑ r ∈ Finset.range rk, pbRowSum D r ((fp, cp) :: rest) ^ 2 =
          (∑ r ∈ Finset.range rk, (cp.getD r 0 : ℝ) * (cp.getD r 0 : ℝ)) * (facVal D fp * facVal D fp) +
          2 * ∑ r ∈ Finset.range rk, ((cp.getD r 0 : ℝ) * facVal D fp) * pbRowSum D r rest +
          ∑ r ∈ Finset.range rk, pbRowSum D r rest ^ 2 := by
        simp only [pbRowSum, add_sq, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · refine Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, ← hdot]; ring

/-! ### `emitCabCols` Soundness via `TwoGridMath.cab_sub_mab_nonneg` -/

private def colCoeff (cols : List (List Int)) (r idx : Nat) : ℝ :=
  if idx == 0 then 0 else ((cols.getD (idx - 1) []).getD r 0 : ℝ)

private lemma emitCabCC_eval (D : NormDensity) (m : Nat) (cm : List Int) (mult : Int) (rk : Nat)
    (hm1 : 1 ≤ m) (hcm : cm.length = rk) :
    ∀ (n0 : Nat) (cols : List (List Int)) (st : Acc), st.WF →
      m < n0 → m + n0 + cols.length ≤ 209 → (∀ c ∈ cols, c.length = rk) →
      (emitCabCC m cm mult n0 cols st).WF ∧
      evalAcc (varVal D) (emitCabCC m cm mult n0 cols st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk,
          ∑ j ∈ Finset.range cols.length,
            2 * (cm.getD r 0 : ℝ) * ((cols.getD j []).getD r 0 : ℝ) *
            (aMom D.h (n0 + j - m) + aMom D.h (m + (n0 + j)) - 2 * aMom D.h m * aMom D.h (n0 + j))
  | _, [], st, hwf, _, _, _ => by simp [emitCabCC, hwf]
  | n0, cn :: rest, st, hwf, hmn, hbd, hlen => by
      simp only [List.length_cons] at hbd
      have hcn : cn.length = rk := hlen cn (by simp)
      simp only [emitCabCC]
      set g := dotList cm cn
      set st1 := if g == 0 then st else
        let s := 2 * mult * g
        addMono (addMono (addMono st 0 0 0 (fc false (n0 - m)) s) 0 0 0 (fc false (m + n0)) s)
          0 0 (fc false m) (fc false n0) (-2 * s)
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs; exact hwf
        exact addMono_wf (addMono_wf (addMono_wf hwf _ _ _ _ _) _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          2 * (mult : ℝ) * (g : ℝ) * (aMom D.h (n0 - m) + aMom D.h (m + n0) - 2 * aMom D.h m * aMom D.h n0) := by
        dsimp only [st1]; split_ifs with hg
        · simp [beq_iff_eq.mp hg]
        · have hv1 := validFac_fc_a (k := n0 - m) (by omega) (by omega)
          have hv2 := validFac_fc_a (k := m + n0) (by omega) (by omega)
          have hvm := validFac_fc_a (k := m) hm1 (by omega)
          have hvn := validFac_fc_a (k := n0) (by omega) (by omega)
          have w1 := addMono_wf hwf 0 0 0 (fc false (n0 - m)) (2 * mult * g)
          have w2 := addMono_wf w1 0 0 0 (fc false (m + n0)) (2 * mult * g)
          rw [evalAcc_addMono D w2 (Or.inl ⟨rfl, rfl, hvm, hvn⟩),
              evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, validFac_zero, hv2⟩),
              evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, hv1⟩),
              facVal_zero, facVal_fc_a D (k := n0 - m) (by omega) (by omega), facVal_fc_a D (k := m + n0) (by omega) (by omega),
              facVal_fc_a D hm1 (by omega), facVal_fc_a D (k := n0) (by omega) (by omega)]
          push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitCabCC_eval D m cm mult rk hm1 hcm (n0 + 1) rest st1 hwf1
        (by omega) (by omega) (fun c hc => hlen c (by simp [hc]))
      refine ⟨hwf2, ?_⟩
      rw [he2, he1, dotList_eq_sum cm cn hcm hcn]
      have hhead : 2 * (mult : ℝ) * (∑ r ∈ Finset.range rk, (cm.getD r 0 : ℝ) * (cn.getD r 0 : ℝ)) *
          (aMom D.h (n0 - m) + aMom D.h (m + n0) - 2 * aMom D.h m * aMom D.h n0) =
          (mult : ℝ) * ∑ r ∈ Finset.range rk, (2 * (cm.getD r 0 : ℝ) * (cn.getD r 0 : ℝ) *
            (aMom D.h (n0 - m) + aMom D.h (m + n0) - 2 * aMom D.h m * aMom D.h n0)) := by
        rw [mul_comm 2 (mult : ℝ), mul_assoc, mul_assoc]
        congr 1; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hhead, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, List.getD, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_cons_succ]
      rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hsh : n0 + (j + 1) = n0 + 1 + j := by omega
      rw [hsh]

private lemma emitCabSS_eval (D : NormDensity) (m : Nat) (cm : List Int) (mult : Int) (rk : Nat)
    (hm1 : 1 ≤ m) (hcm : cm.length = rk) :
    ∀ (n0 : Nat) (cols : List (List Int)) (st : Acc), st.WF →
      m < n0 → m + n0 + cols.length ≤ 209 → (∀ c ∈ cols, c.length = rk) →
      (emitCabSS m cm mult n0 cols st).WF ∧
      evalAcc (varVal D) (emitCabSS m cm mult n0 cols st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk,
          ∑ j ∈ Finset.range cols.length,
            2 * (cm.getD r 0 : ℝ) * ((cols.getD j []).getD r 0 : ℝ) *
            (aMom D.h (n0 + j - m) - aMom D.h (m + (n0 + j)) - 2 * bMom D.h m * bMom D.h (n0 + j))
  | _, [], st, hwf, _, _, _ => by simp [emitCabSS, hwf]
  | n0, cn :: rest, st, hwf, hmn, hbd, hlen => by
      simp only [List.length_cons] at hbd
      have hcn : cn.length = rk := hlen cn (by simp)
      simp only [emitCabSS]
      set g := dotList cm cn
      set st1 := if g == 0 then st else
        let s := 2 * mult * g
        addMono (addMono (addMono st 0 0 0 (fc false (n0 - m)) s) 0 0 0 (fc false (m + n0)) (-s))
          0 0 (fc true m) (fc true n0) (-2 * s)
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs; exact hwf
        exact addMono_wf (addMono_wf (addMono_wf hwf _ _ _ _ _) _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          2 * (mult : ℝ) * (g : ℝ) * (aMom D.h (n0 - m) - aMom D.h (m + n0) - 2 * bMom D.h m * bMom D.h n0) := by
        dsimp only [st1]; split_ifs with hg
        · simp [beq_iff_eq.mp hg]
        · have hv1 := validFac_fc_a (k := n0 - m) (by omega) (by omega)
          have hv2 := validFac_fc_a (k := m + n0) (by omega) (by omega)
          have hvm := validFac_fc_b (k := m) hm1 (by omega)
          have hvn := validFac_fc_b (k := n0) (by omega) (by omega)
          have w1 := addMono_wf hwf 0 0 0 (fc false (n0 - m)) (2 * mult * g)
          have w2 := addMono_wf w1 0 0 0 (fc false (m + n0)) (-(2 * mult * g))
          rw [evalAcc_addMono D w2 (Or.inl ⟨rfl, rfl, hvm, hvn⟩),
              evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, validFac_zero, hv2⟩),
              evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, hv1⟩),
              facVal_zero, facVal_fc_a D (k := n0 - m) (by omega) (by omega), facVal_fc_a D (k := m + n0) (by omega) (by omega),
              facVal_fc_b D hm1, facVal_fc_b D (k := n0) (by omega)]
          push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitCabSS_eval D m cm mult rk hm1 hcm (n0 + 1) rest st1 hwf1
        (by omega) (by omega) (fun c hc => hlen c (by simp [hc]))
      refine ⟨hwf2, ?_⟩
      rw [he2, he1, dotList_eq_sum cm cn hcm hcn]
      have hhead : 2 * (mult : ℝ) * (∑ r ∈ Finset.range rk, (cm.getD r 0 : ℝ) * (cn.getD r 0 : ℝ)) *
          (aMom D.h (n0 - m) - aMom D.h (m + n0) - 2 * bMom D.h m * bMom D.h n0) =
          (mult : ℝ) * ∑ r ∈ Finset.range rk, (2 * (cm.getD r 0 : ℝ) * (cn.getD r 0 : ℝ) *
            (aMom D.h (n0 - m) - aMom D.h (m + n0) - 2 * bMom D.h m * bMom D.h n0)) := by
        rw [mul_comm 2 (mult : ℝ), mul_assoc, mul_assoc]
        congr 1; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hhead, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, List.getD, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_cons_succ]
      rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hsh : n0 + (j + 1) = n0 + 1 + j := by omega
      rw [hsh]

private lemma emitCabCS_eval (D : NormDensity) (m : Nat) (cm : List Int) (mult : Int) (rk : Nat)
    (hm1 : 1 ≤ m) (hcm : cm.length = rk) :
    ∀ (n0 : Nat) (cols : List (List Int)) (st : Acc), st.WF →
      1 ≤ n0 → m + n0 + cols.length ≤ 209 → (∀ c ∈ cols, c.length = rk) →
      (emitCabCS m cm mult n0 cols st).WF ∧
      evalAcc (varVal D) (emitCabCS m cm mult n0 cols st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk,
          ∑ j ∈ Finset.range cols.length,
            2 * (cm.getD r 0 : ℝ) * ((cols.getD j []).getD r 0 : ℝ) *
            (bMom D.h (m + (n0 + j)) +
              (if n0 + j > m then bMom D.h (n0 + j - m)
               else if n0 + j < m then -bMom D.h (m - (n0 + j)) else 0) -
              2 * aMom D.h m * bMom D.h (n0 + j))
  | _, [], st, hwf, _, _, _ => by simp [emitCabCS, hwf]
  | n0, cn :: rest, st, hwf, hn0, hbd, hlen => by
      simp only [List.length_cons] at hbd
      have hcn : cn.length = rk := hlen cn (by simp)
      simp only [emitCabCS]
      set g := dotList cm cn
      set st1 := if g == 0 then st else
        let s := 2 * mult * g
        let st' := addMono (addMono st 0 0 0 (fc true (m + n0)) s) 0 0 (fc false m) (fc true n0) (-2 * s)
        if n0 > m then addMono st' 0 0 0 (fc true (n0 - m)) s
        else if n0 < m then addMono st' 0 0 0 (fc true (m - n0)) (-s)
        else st'
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs
        · exact hwf
        · exact addMono_wf (addMono_wf (addMono_wf hwf _ _ _ _ _) _ _ _ _ _) _ _ _ _ _
        · exact addMono_wf (addMono_wf (addMono_wf hwf _ _ _ _ _) _ _ _ _ _) _ _ _ _ _
        · exact addMono_wf (addMono_wf hwf _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          2 * (mult : ℝ) * (g : ℝ) * (bMom D.h (m + n0) +
            (if n0 > m then bMom D.h (n0 - m) else if n0 < m then -bMom D.h (m - n0) else 0) -
            2 * aMom D.h m * bMom D.h n0) := by
        dsimp only [st1]
        by_cases hg : (g == 0) = true
        · simp only [hg, ↓reduceIte]; have hg0 := beq_iff_eq.mp hg; simp [hg0]
        · simp only [hg, Bool.false_eq_true, ↓reduceIte]
          have hv1 := validFac_fc_b (k := m + n0) (by omega) (by omega)
          have hvm := validFac_fc_a (k := m) hm1 (by omega)
          have hvn := validFac_fc_b (k := n0) hn0 (by omega)
          have w1 := addMono_wf hwf 0 0 0 (fc true (m + n0)) (2 * mult * g)
          have w2 := addMono_wf w1 0 0 (fc false m) (fc true n0) (-2 * (2 * mult * g))
          split_ifs with hgt hlt
          · have hvd := validFac_fc_b (k := n0 - m) (by omega) (by omega)
            rw [evalAcc_addMono D w2 (Or.inl ⟨rfl, rfl, validFac_zero, hvd⟩),
                evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, hvm, hvn⟩),
                evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, hv1⟩),
                facVal_zero, facVal_fc_b D (k := m + n0) (by omega), facVal_fc_a D hm1 (by omega),
                facVal_fc_b D hn0, facVal_fc_b D (k := n0 - m) (by omega)]
            push_cast; ring
          · have hvd := validFac_fc_b (k := m - n0) (by omega) (by omega)
            rw [evalAcc_addMono D w2 (Or.inl ⟨rfl, rfl, validFac_zero, hvd⟩),
                evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, hvm, hvn⟩),
                evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, hv1⟩),
                facVal_zero, facVal_fc_b D (k := m + n0) (by omega), facVal_fc_a D hm1 (by omega),
                facVal_fc_b D hn0, facVal_fc_b D (k := m - n0) (by omega)]
            push_cast; ring
          · rw [evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, hvm, hvn⟩),
                evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, hv1⟩),
                facVal_zero, facVal_fc_b D (k := m + n0) (by omega), facVal_fc_a D hm1 (by omega), facVal_fc_b D hn0]
            push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitCabCS_eval D m cm mult rk hm1 hcm (n0 + 1) rest st1 hwf1
        (by omega) (by omega) (fun c hc => hlen c (by simp [hc]))
      refine ⟨hwf2, ?_⟩
      rw [he2, he1, dotList_eq_sum cm cn hcm hcn]
      have hhead : 2 * (mult : ℝ) * (∑ r ∈ Finset.range rk, (cm.getD r 0 : ℝ) * (cn.getD r 0 : ℝ)) *
          (bMom D.h (m + n0) +
            (if n0 > m then bMom D.h (n0 - m) else if n0 < m then -bMom D.h (m - n0) else 0) -
            2 * aMom D.h m * bMom D.h n0) =
          (mult : ℝ) * ∑ r ∈ Finset.range rk, (2 * (cm.getD r 0 : ℝ) * (cn.getD r 0 : ℝ) *
            (bMom D.h (m + n0) +
              (if n0 > m then bMom D.h (n0 - m) else if n0 < m then -bMom D.h (m - n0) else 0) -
              2 * aMom D.h m * bMom D.h n0)) := by
        rw [mul_comm 2 (mult : ℝ), mul_assoc, mul_assoc]
        congr 1; rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hhead, add_assoc, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero, List.getD, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_cons_succ]
      rw [add_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hsh : n0 + (j + 1) = n0 + 1 + j := by omega
      rw [hsh]

private lemma emitCabALoop_eval (D : NormDensity) (colsB : List (List Int)) (mult : Int) (rk : Nat)
    (hBlen : ∀ c ∈ colsB, c.length = rk) :
    ∀ (m0 : Nat) (colsA : List (List Int)) (st : Acc), st.WF →
      1 ≤ m0 → m0 + colsA.length ≤ 33 → colsB.length ≤ 32 → (∀ c ∈ colsA, c.length = rk) →
      (emitCabALoop colsB mult m0 colsA st).WF ∧
      evalAcc (varVal D) (emitCabALoop colsB mult m0 colsA st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk,
          ((∑ i ∈ Finset.range colsA.length,
              ((colsA.getD i []).getD r 0 : ℝ) ^ 2 *
              (1 + aMom D.h (2 * (m0 + i)) - 2 * aMom D.h (m0 + i) ^ 2)) +
           (∑ i ∈ Finset.range colsA.length, ∑ j ∈ Finset.range (colsA.length - 1 - i),
              2 * ((colsA.getD i []).getD r 0 : ℝ) * ((colsA.getD (i + 1 + j) []).getD r 0 : ℝ) *
              (aMom D.h (m0 + (i + 1 + j) - (m0 + i)) + aMom D.h ((m0 + i) + (m0 + (i + 1 + j))) -
               2 * aMom D.h (m0 + i) * aMom D.h (m0 + (i + 1 + j)))) +
           (∑ i ∈ Finset.range colsA.length, ∑ j ∈ Finset.range colsB.length,
              2 * ((colsA.getD i []).getD r 0 : ℝ) * ((colsB.getD j []).getD r 0 : ℝ) *
              (bMom D.h ((m0 + i) + (1 + j)) +
                (if 1 + j > m0 + i then bMom D.h (1 + j - (m0 + i))
                 else if 1 + j < m0 + i then -bMom D.h ((m0 + i) - (1 + j)) else 0) -
                2 * aMom D.h (m0 + i) * bMom D.h (1 + j))))
  | _, [], st, hwf, _, _, _, _ => by simp [emitCabALoop, hwf]
  | m0, cm :: rest, st, hwf, hm0, hbdA, hbdB, hAlen => by
      simp only [List.length_cons] at hbdA
      have hcm : cm.length = rk := hAlen cm (by simp)
      simp only [emitCabALoop]
      set g := dotList cm cm
      set st1 := if g == 0 then st else
        let s := mult * g
        addMono (addMono (addConst st s) 0 0 0 (fc false (2 * m0)) s) 0 0 (fc false m0) (fc false m0) (-2 * s)
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs; exact hwf
        exact addMono_wf (addMono_wf (addConst_wf hwf _) _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          (mult : ℝ) * (g : ℝ) * (1 + aMom D.h (2 * m0) - 2 * aMom D.h m0 ^ 2) := by
        dsimp only [st1]; split_ifs with hg
        · simp [beq_iff_eq.mp hg]
        · have hv2 := validFac_fc_a (k := 2 * m0) (by omega) (by omega)
          have hvm := validFac_fc_a (k := m0) hm0 (by omega)
          have w1 := addConst_wf hwf (mult * g)
          have w2 := addMono_wf w1 0 0 0 (fc false (2 * m0)) (mult * g)
          rw [evalAcc_addMono D w2 (Or.inl ⟨rfl, rfl, hvm, hvm⟩),
              evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, validFac_zero, hv2⟩),
              evalAcc_addConst, facVal_zero, facVal_fc_a D (k := 2 * m0) (by omega) (by omega), facVal_fc_a D hm0 (by omega)]
          push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitCabCC_eval D m0 cm mult rk hm0 hcm (m0 + 1) rest st1 hwf1
        (by omega) (by omega) (fun c hc => hAlen c (by simp [hc]))
      obtain ⟨hwf3, he3⟩ := emitCabCS_eval D m0 cm mult rk hm0 hcm 1 colsB _ hwf2
        (by omega) (by omega) hBlen
      obtain ⟨hwf4, he4⟩ := emitCabALoop_eval D colsB mult rk hBlen (m0 + 1) rest _ hwf3
        (by omega) (by omega) hbdB (fun c hc => hAlen c (by simp [hc]))
      refine ⟨hwf4, ?_⟩
      rw [he4, he3, he2, he1, dotList_eq_sum cm cm hcm hcm]
      have hdiag : (mult : ℝ) * (∑ r ∈ Finset.range rk, (cm.getD r 0 : ℝ) * (cm.getD r 0 : ℝ)) *
          (1 + aMom D.h (2 * m0) - 2 * aMom D.h m0 ^ 2) =
          (mult : ℝ) * ∑ r ∈ Finset.range rk,
            (cm.getD r 0 : ℝ) ^ 2 * (1 + aMom D.h (2 * m0) - 2 * aMom D.h m0 ^ 2) := by
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hdiag, add_assoc, add_assoc, add_assoc, ← mul_add, ← mul_add, ← mul_add,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.length_cons]
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.zero_add, List.getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ, Nat.add_sub_cancel, Nat.sub_zero]
      have ha1 : ∑ k ∈ Finset.range rest.length,
          ((rest[k]?.getD [])[r]?.getD 0 : ℝ) ^ 2 * (1 + aMom D.h (2 * (m0 + (k + 1))) - 2 * aMom D.h (m0 + (k + 1)) ^ 2) =
          ∑ i ∈ Finset.range rest.length,
          ((rest[i]?.getD [])[r]?.getD 0 : ℝ) ^ 2 * (1 + aMom D.h (2 * (m0 + 1 + i)) - 2 * aMom D.h (m0 + 1 + i) ^ 2) :=
        Finset.sum_congr rfl fun i _ => by rw [show m0 + (i + 1) = m0 + 1 + i by omega]
      have ha2 : ∑ k ∈ Finset.range rest.length, ∑ j ∈ Finset.range (rest.length - (k + 1)),
          2 * ((rest[k]?.getD [])[r]?.getD 0 : ℝ) * (((cm :: rest)[k + 1 + 1 + j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + (k + 1 + 1 + j) - (m0 + (k + 1))) + aMom D.h (m0 + (k + 1) + (m0 + (k + 1 + 1 + j))) -
           2 * aMom D.h (m0 + (k + 1)) * aMom D.h (m0 + (k + 1 + 1 + j))) =
          ∑ i ∈ Finset.range rest.length, ∑ j ∈ Finset.range (rest.length - 1 - i),
          2 * ((rest[i]?.getD [])[r]?.getD 0 : ℝ) * ((rest[i + 1 + j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + 1 + (i + 1 + j) - (m0 + 1 + i)) + aMom D.h (m0 + 1 + i + (m0 + 1 + (i + 1 + j))) -
           2 * aMom D.h (m0 + 1 + i) * aMom D.h (m0 + 1 + (i + 1 + j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show rest.length - (i + 1) = rest.length - 1 - i by omega]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, show m0 + (i + 1) = m0 + 1 + i by omega,
            show m0 + (i + 1 + j + 1) = m0 + 1 + (i + 1 + j) by omega]; rfl
      have ha3 : ∑ j ∈ Finset.range rest.length,
          2 * (cm[r]?.getD 0 : ℝ) * (((cm :: rest)[1 + j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + (1 + j) - m0) + aMom D.h (m0 + (m0 + (1 + j))) -
           2 * aMom D.h m0 * aMom D.h (m0 + (1 + j))) =
          ∑ j ∈ Finset.range rest.length,
          2 * (cm[r]?.getD 0 : ℝ) * ((rest[j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + 1 + j - m0) + aMom D.h (m0 + (m0 + 1 + j)) -
           2 * aMom D.h m0 * aMom D.h (m0 + 1 + j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show 1 + j = j + 1 by omega, show m0 + (j + 1) = m0 + 1 + j by omega]; rfl
      have ha4 : ∑ k ∈ Finset.range rest.length, ∑ j ∈ Finset.range colsB.length,
          2 * ((rest[k]?.getD [])[r]?.getD 0 : ℝ) * ((colsB[j]?.getD [])[r]?.getD 0 : ℝ) *
          (bMom D.h (m0 + (k + 1) + (1 + j)) +
            (if 1 + j > m0 + (k + 1) then bMom D.h (1 + j - (m0 + (k + 1)))
             else if 1 + j < m0 + (k + 1) then -bMom D.h (m0 + (k + 1) - (1 + j)) else 0) -
            2 * aMom D.h (m0 + (k + 1)) * bMom D.h (1 + j)) =
          ∑ i ∈ Finset.range rest.length, ∑ j ∈ Finset.range colsB.length,
          2 * ((rest[i]?.getD [])[r]?.getD 0 : ℝ) * ((colsB[j]?.getD [])[r]?.getD 0 : ℝ) *
          (bMom D.h (m0 + 1 + i + (1 + j)) +
            (if 1 + j > m0 + 1 + i then bMom D.h (1 + j - (m0 + 1 + i))
             else if 1 + j < m0 + 1 + i then -bMom D.h (m0 + 1 + i - (1 + j)) else 0) -
            2 * aMom D.h (m0 + 1 + i) * bMom D.h (1 + j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [show m0 + (i + 1) = m0 + 1 + i by omega]
      rw [ha1, ha2, ha3, ha4]; ring

private lemma emitCabBLoop_eval (D : NormDensity) (mult : Int) (rk : Nat) :
    ∀ (m0 : Nat) (colsB : List (List Int)) (st : Acc), st.WF →
      1 ≤ m0 → m0 + colsB.length ≤ 33 → (∀ c ∈ colsB, c.length = rk) →
      (emitCabBLoop mult m0 colsB st).WF ∧
      evalAcc (varVal D) (emitCabBLoop mult m0 colsB st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ r ∈ Finset.range rk,
          ((∑ i ∈ Finset.range colsB.length,
              ((colsB.getD i []).getD r 0 : ℝ) ^ 2 *
              (1 - aMom D.h (2 * (m0 + i)) - 2 * bMom D.h (m0 + i) ^ 2)) +
           (∑ i ∈ Finset.range colsB.length, ∑ j ∈ Finset.range (colsB.length - 1 - i),
              2 * ((colsB.getD i []).getD r 0 : ℝ) * ((colsB.getD (i + 1 + j) []).getD r 0 : ℝ) *
              (aMom D.h (m0 + (i + 1 + j) - (m0 + i)) - aMom D.h ((m0 + i) + (m0 + (i + 1 + j))) -
               2 * bMom D.h (m0 + i) * bMom D.h (m0 + (i + 1 + j)))))
  | _, [], st, hwf, _, _, _ => by simp [emitCabBLoop, hwf]
  | m0, cm :: rest, st, hwf, hm0, hbdB, hBlen => by
      simp only [List.length_cons] at hbdB
      have hcm : cm.length = rk := hBlen cm (by simp)
      simp only [emitCabBLoop]
      set g := dotList cm cm
      set st1 := if g == 0 then st else
        let s := mult * g
        addMono (addMono (addConst st s) 0 0 0 (fc false (2 * m0)) (-s)) 0 0 (fc true m0) (fc true m0) (-2 * s)
      have hwf1 : st1.WF := by
        dsimp only [st1]; split_ifs; exact hwf
        exact addMono_wf (addMono_wf (addConst_wf hwf _) _ _ _ _ _) _ _ _ _ _
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st +
          (mult : ℝ) * (g : ℝ) * (1 - aMom D.h (2 * m0) - 2 * bMom D.h m0 ^ 2) := by
        dsimp only [st1]; split_ifs with hg
        · simp [beq_iff_eq.mp hg]
        · have hv2 := validFac_fc_a (k := 2 * m0) (by omega) (by omega)
          have hvm := validFac_fc_b (k := m0) hm0 (by omega)
          have w1 := addConst_wf hwf (mult * g)
          have w2 := addMono_wf w1 0 0 0 (fc false (2 * m0)) (-(mult * g))
          rw [evalAcc_addMono D w2 (Or.inl ⟨rfl, rfl, hvm, hvm⟩),
              evalAcc_addMono D w1 (Or.inl ⟨rfl, rfl, validFac_zero, hv2⟩),
              evalAcc_addConst, facVal_zero, facVal_fc_a D (k := 2 * m0) (by omega) (by omega), facVal_fc_b D hm0]
          push_cast; ring
      obtain ⟨hwf2, he2⟩ := emitCabSS_eval D m0 cm mult rk hm0 hcm (m0 + 1) rest st1 hwf1
        (by omega) (by omega) (fun c hc => hBlen c (by simp [hc]))
      obtain ⟨hwf3, he3⟩ := emitCabBLoop_eval D mult rk (m0 + 1) rest _ hwf2
        (by omega) (by omega) (fun c hc => hBlen c (by simp [hc]))
      refine ⟨hwf3, ?_⟩
      rw [he3, he2, he1, dotList_eq_sum cm cm hcm hcm]
      have hdiag : (mult : ℝ) * (∑ r ∈ Finset.range rk, (cm.getD r 0 : ℝ) * (cm.getD r 0 : ℝ)) *
          (1 - aMom D.h (2 * m0) - 2 * bMom D.h m0 ^ 2) =
          (mult : ℝ) * ∑ r ∈ Finset.range rk,
            (cm.getD r 0 : ℝ) ^ 2 * (1 - aMom D.h (2 * m0) - 2 * bMom D.h m0 ^ 2) := by
        rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hdiag, add_assoc, add_assoc, ← mul_add, ← mul_add,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      simp only [List.length_cons]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_zero, Nat.zero_add, List.getD, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_cons_succ, Nat.add_sub_cancel, Nat.sub_zero]
      have hb1 : ∑ k ∈ Finset.range rest.length,
          ((rest[k]?.getD [])[r]?.getD 0 : ℝ) ^ 2 * (1 - aMom D.h (2 * (m0 + (k + 1))) - 2 * bMom D.h (m0 + (k + 1)) ^ 2) =
          ∑ i ∈ Finset.range rest.length,
          ((rest[i]?.getD [])[r]?.getD 0 : ℝ) ^ 2 * (1 - aMom D.h (2 * (m0 + 1 + i)) - 2 * bMom D.h (m0 + 1 + i) ^ 2) :=
        Finset.sum_congr rfl fun i _ => by rw [show m0 + (i + 1) = m0 + 1 + i by omega]
      have hb2 : ∑ k ∈ Finset.range rest.length, ∑ j ∈ Finset.range (rest.length - (k + 1)),
          2 * ((rest[k]?.getD [])[r]?.getD 0 : ℝ) * (((cm :: rest)[k + 1 + 1 + j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + (k + 1 + 1 + j) - (m0 + (k + 1))) - aMom D.h (m0 + (k + 1) + (m0 + (k + 1 + 1 + j))) -
           2 * bMom D.h (m0 + (k + 1)) * bMom D.h (m0 + (k + 1 + 1 + j))) =
          ∑ i ∈ Finset.range rest.length, ∑ j ∈ Finset.range (rest.length - 1 - i),
          2 * ((rest[i]?.getD [])[r]?.getD 0 : ℝ) * ((rest[i + 1 + j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + 1 + (i + 1 + j) - (m0 + 1 + i)) - aMom D.h (m0 + 1 + i + (m0 + 1 + (i + 1 + j))) -
           2 * bMom D.h (m0 + 1 + i) * bMom D.h (m0 + 1 + (i + 1 + j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show rest.length - (i + 1) = rest.length - 1 - i by omega]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i + 1 + 1 + j = (i + 1 + j) + 1 by omega, show m0 + (i + 1) = m0 + 1 + i by omega,
            show m0 + (i + 1 + j + 1) = m0 + 1 + (i + 1 + j) by omega]; rfl
      have hb3 : ∑ j ∈ Finset.range rest.length,
          2 * (cm[r]?.getD 0 : ℝ) * (((cm :: rest)[1 + j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + (1 + j) - m0) - aMom D.h (m0 + (m0 + (1 + j))) -
           2 * bMom D.h m0 * bMom D.h (m0 + (1 + j))) =
          ∑ j ∈ Finset.range rest.length,
          2 * (cm[r]?.getD 0 : ℝ) * ((rest[j]?.getD [])[r]?.getD 0 : ℝ) *
          (aMom D.h (m0 + 1 + j - m0) - aMom D.h (m0 + (m0 + 1 + j)) -
           2 * bMom D.h m0 * bMom D.h (m0 + 1 + j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show 1 + j = j + 1 by omega, show m0 + (j + 1) = m0 + 1 + j by omega]; rfl
      rw [hb1, hb2, hb3]; ring

lemma emitCabCols_sound (D : NormDensity) {mult : Int} (hmult : 0 ≤ mult) {rk : Nat}
    {colsA colsB : List (List Int)} (heqLen : colsA.length = colsB.length)
    (hk1 : 1 ≤ colsA.length) (hk32 : colsA.length ≤ 32)
    (hA : ∀ c ∈ colsA, c.length = rk) (hB : ∀ c ∈ colsB, c.length = rk)
    {st : Acc} (hwf : st.WF) :
    (emitCabCols mult colsA colsB st).WF ∧
    evalAcc (varVal D) st ≤ evalAcc (varVal D) (emitCabCols mult colsA colsB st) := by
  unfold emitCabCols
  obtain ⟨hwf1, he1⟩ := emitCabALoop_eval D colsB mult rk hB 1 colsA st hwf (by omega) (by omega) (by omega) hA
  obtain ⟨hwf2, he2⟩ := emitCabBLoop_eval D mult rk 1 colsB _ hwf1 (by omega) (by omega) hB
  refine ⟨hwf2, ?_⟩
  rw [he2, he1]
  have hm0 : (0 : ℝ) ≤ (mult : ℝ) := by exact_mod_cast hmult
  rw [add_assoc, ← mul_add, ← Finset.sum_add_distrib]
  refine le_add_of_nonneg_right (mul_nonneg hm0 (Finset.sum_nonneg fun r _ => ?_))
  set K := colsA.length
  let ca : ℕ → ℝ := fun m => ((colsA.getD (m - 1) []).getD r 0 : ℝ)
  let cb : ℕ → ℝ := fun m => ((colsB.getD (m - 1) []).getD r 0 : ℝ)
  have hcab := TwoGridMath.cab_sub_mab_nonneg D K ca cb
  have hIcc_range : ∀ (f : ℕ → ℝ), (∑ m ∈ Finset.Icc 1 K, f m) = ∑ i ∈ Finset.range K, f (1 + i) := by
    intro f
    refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; dsimp only at heq; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
      exact ⟨1 + i, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm; congr 1; omega
  have hFilt_range : ∀ (i : ℕ) (hi : i < K) (f : ℕ → ℝ),
      (∑ n ∈ (Finset.Icc 1 K).filter (fun n => 1 + i < n), f n) =
        ∑ j ∈ Finset.range (K - 1 - i), f (1 + (i + 1 + j)) := by
    intro i hi f
    refine Finset.sum_nbij (fun n => n - (i + 2)) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n1 hn1 n2 hn2 heq; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2; dsimp only at heq; omega
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨1 + (i + 1 + j), by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn; congr 1; omega
  rw [hIcc_range, hIcc_range, hIcc_range] at hcab
  have h1 : (∑ i ∈ Finset.range K, (ca (1 + i) ^ 2 * (1 + aMom D.h (2 * (1 + i)) - 2 * aMom D.h (1 + i) ^ 2) +
      cb (1 + i) ^ 2 * (1 - aMom D.h (2 * (1 + i)) - 2 * bMom D.h (1 + i) ^ 2))) =
      (∑ i ∈ Finset.range colsA.length, ((colsA.getD i []).getD r 0 : ℝ) ^ 2 *
        (1 + aMom D.h (2 * (1 + i)) - 2 * aMom D.h (1 + i) ^ 2)) +
      (∑ i ∈ Finset.range colsB.length, ((colsB.getD i []).getD r 0 : ℝ) ^ 2 *
        (1 - aMom D.h (2 * (1 + i)) - 2 * bMom D.h (1 + i) ^ 2)) := by
    rw [Finset.sum_add_distrib, ← heqLen]; congr 1 <;>
      refine Finset.sum_congr rfl fun i _ => by simp [ca, cb]
  have h2 : (∑ i ∈ Finset.range K, ∑ n ∈ (Finset.Icc 1 K).filter (fun n => 1 + i < n),
      (2 * ca (1 + i) * ca n * (aMom D.h (n - (1 + i)) + aMom D.h (1 + i + n) - 2 * aMom D.h (1 + i) * aMom D.h n) +
       2 * cb (1 + i) * cb n * (aMom D.h (n - (1 + i)) - aMom D.h (1 + i + n) - 2 * bMom D.h (1 + i) * bMom D.h n))) =
      (∑ i ∈ Finset.range colsA.length, ∑ j ∈ Finset.range (colsA.length - 1 - i),
        2 * ((colsA.getD i []).getD r 0 : ℝ) * ((colsA.getD (i + 1 + j) []).getD r 0 : ℝ) *
        (aMom D.h (1 + (i + 1 + j) - (1 + i)) + aMom D.h (1 + i + (1 + (i + 1 + j))) -
         2 * aMom D.h (1 + i) * aMom D.h (1 + (i + 1 + j)))) +
      (∑ i ∈ Finset.range colsB.length, ∑ j ∈ Finset.range (colsB.length - 1 - i),
        2 * ((colsB.getD i []).getD r 0 : ℝ) * ((colsB.getD (i + 1 + j) []).getD r 0 : ℝ) *
        (aMom D.h (1 + (i + 1 + j) - (1 + i)) - aMom D.h (1 + i + (1 + (i + 1 + j))) -
         2 * bMom D.h (1 + i) * bMom D.h (1 + (i + 1 + j)))) := by
    rw [← heqLen, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hFilt_range i (Finset.mem_range.mp hi), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp [ca, cb]
  have h3 : (∑ i ∈ Finset.range K, ∑ n ∈ Finset.Icc 1 K,
      2 * ca (1 + i) * cb n * (bMom D.h (1 + i + n) +
        (if n > 1 + i then bMom D.h (n - (1 + i)) else if n < 1 + i then -bMom D.h (1 + i - n) else 0) -
        2 * aMom D.h (1 + i) * bMom D.h n)) =
      ∑ i ∈ Finset.range colsA.length, ∑ j ∈ Finset.range colsB.length,
        2 * ((colsA.getD i []).getD r 0 : ℝ) * ((colsB.getD j []).getD r 0 : ℝ) *
        (bMom D.h (1 + i + (1 + j)) +
          (if 1 + j > 1 + i then bMom D.h (1 + j - (1 + i))
           else if 1 + j < 1 + i then -bMom D.h (1 + i - (1 + j)) else 0) -
          2 * aMom D.h (1 + i) * bMom D.h (1 + j)) := by
    rw [← heqLen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hIcc_range]
    refine Finset.sum_congr rfl fun j _ => by simp [ca, cb]
  rw [h1, h2, h3] at hcab; linarith

end C1aLower.A1.M345

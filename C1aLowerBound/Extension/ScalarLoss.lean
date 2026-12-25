/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345SoundBlocks.stepScalar_sound (484d092).
Modified to account for Parseval losses at 72000817/50000000.
-/
module
public import C1aLowerBound.A1.M345SoundBlocks
public import C1aLowerBound.Extension.FourierLoss

@[expose] public section

namespace C1aLower.A1.M345
open Real Finset C1aLower.A1.SineSDPMath C1aLower.A1.TwoGridMath

noncomputable def scalarLoss (D : NormDensity) : ScalarTerm → ℝ
  | .parseval _ w => M2S2 * (w : ℝ) * (100 * (817 / 50000000))
  | .parsevalZ r _ w => M2S2 * (w : ℝ) * facVal D (fc true r)^2 * (100 * (817 / 50000000))
  | .parsevalU r _ w => M2S2 * (w : ℝ) * facVal D (fc false r)^2 * (100 * (817 / 50000000))
  | _ => 0

lemma stepScalar_loss {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {st st' : Acc} (hwf : st.WF) (term : ScalarTerm)
    (hstep : stepScalar st term = some st') :
    st'.WF ∧ evalAcc (varVal D) st ≤ evalAcc (varVal D) st' + scalarLoss D term := by
  have hM200 : (0 : ℝ) ≤ (M200S2 : ℝ) := by norm_num [M200S2, BSCALE2]
  have hM100 : (0 : ℝ) ≤ (M100S2 : ℝ) := by norm_num [M100S2, BSCALE2]
  have hM2 : (0 : ℝ) ≤ (M2S2 : ℝ) := by norm_num [M2S2, BSCALE2]
  cases term with
  | constHalf w =>
      simp only [scalarLoss, add_zero]
      simp only [stepScalar, Option.some.injEq] at hstep; subst hstep
      refine ⟨addConst_wf hwf _, ?_⟩
      rw [evalAcc_addConst]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      push_cast; nlinarith
  | b1 w =>
      simp only [scalarLoss, add_zero]
      simp only [stepScalar, Option.some.injEq] at hstep; subst hstep
      refine ⟨addMono_wf hwf _ _ _ _ _, ?_⟩
      rw [evalAcc_addMono D hwf (Or.inl ⟨rfl, rfl, validFac_zero, validFac_fc_b (by omega) (by omega)⟩)]
      rw [facVal_zero, facVal_fc_b D (by omega)]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hb := D.hb1_nonneg
      push_cast; nlinarith [mul_nonneg hM200 hw]
  | a1u1 w =>
      simp only [scalarLoss, add_zero]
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
      simp only [scalarLoss, add_zero]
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
      simp only [scalarLoss, add_zero]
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
      simp only [scalarLoss, add_zero]
      simp only [stepScalar] at hstep; split_ifs at hstep with hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨addVMono_wf hwf _ _ _ _, ?_⟩
      rw [evalAcc_addVMono D hwf (Or.inl ⟨rfl, rfl, hk.2⟩), facVal_zero]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM200 hw) (sq_nonneg (aMom D.h k ^ 2 + bMom D.h k ^ 2))]
  | v2z r k w =>
      simp only [scalarLoss, add_zero]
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
      simp only [scalarLoss, add_zero]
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
      simp only [scalarLoss, add_zero]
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
      simp only [scalarLoss, add_zero]
      simp only [stepScalar] at hstep; split_ifs at hstep with hK
      simp only [Option.some.injEq] at hstep; subst hstep
      have hwf0 := addConst_wf hwf (44 * (M2S2 * (w : Int)))
      refine ⟨addParsevalLoop_wf hwf0 _ _, ?_⟩
      rw [evalAcc_addParsevalLoop D _ Kf _ hwf0 hK, evalAcc_addConst]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hp := C1aLower.A1.Perturb.parseval_loss D hΩ Kf
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM2 hw) (sub_nonneg.mpr hp)]
  | parsevalZ r K w =>
      simp only [scalarLoss, add_zero]
      simp only [stepScalar] at hstep; split_ifs at hstep with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Option.some.injEq] at hstep; subst hstep
      have hbr := smallFac_fc_b h.1.1 h.1.2
      have hwf0 := addMono_wf hwf 0 0 (fc true r) (fc true r) (44 * (M2S2 * (w : Int)))
      refine ⟨addParsevalFacLoop_wf hwf0 _ _ _, ?_⟩
      rw [evalAcc_addParsevalFacLoop D hbr _ K _ hwf0 h.2,
          evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, hbr, hbr⟩)), facVal_zero]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hp := C1aLower.A1.Perturb.parseval_loss D hΩ K
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM2 hw) (mul_nonneg (sq_nonneg (facVal D (fc true r))) (sub_nonneg.mpr hp))]
  | parsevalU r K w =>
      simp only [scalarLoss, add_zero]
      simp only [stepScalar] at hstep; split_ifs at hstep with h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Option.some.injEq] at hstep; subst hstep
      have har := smallFac_fc_a h.1.1 h.1.2
      have hwf0 := addMono_wf hwf 0 0 (fc false r) (fc false r) (44 * (M2S2 * (w : Int)))
      refine ⟨addParsevalFacLoop_wf hwf0 _ _ _, ?_⟩
      rw [evalAcc_addParsevalFacLoop D har _ K _ hwf0 h.2,
          evalAcc_addMono D hwf (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, har, har⟩)), facVal_zero]
      have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      have hp := C1aLower.A1.Perturb.parseval_loss D hΩ K
      push_cast; nlinarith [mul_nonneg (mul_nonneg hM2 hw) (mul_nonneg (sq_nonneg (facVal D (fc false r))) (sub_nonneg.mpr hp))]


#check @stepScalar_loss
#print axioms stepScalar_loss
end C1aLower.A1.M345

namespace C1aLower.A1.M345
open C1aLower.A1.SineSDPMath
theorem foldScalar_loss {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    (ts : List ScalarTerm) {s t : Acc} (hs : s.WF)
    (run : foldOpt stepScalar ts s = some t) :
    t.WF ∧ evalAcc (varVal D) s ≤ evalAcc (varVal D) t + (ts.map (scalarLoss D)).sum := by
  induction ts generalizing s with
  | nil =>
    simp only [foldOpt, Option.some.injEq] at run
    subst t
    simpa using hs
  | cons x xs ih =>
    cases h : stepScalar s x with
    | none => simp [foldOpt,h] at run
    | some mid =>
      simp only [foldOpt,h] at run
      obtain ⟨hm,h₁⟩ := stepScalar_loss hΩ hs x h
      obtain ⟨ht,h₂⟩ := ih hm run
      refine ⟨ht, ?_⟩
      rw [List.map_cons,List.sum_cons]
      linarith only [h₁,h₂]
#check @foldScalar_loss
#print axioms foldScalar_loss
end C1aLower.A1.M345

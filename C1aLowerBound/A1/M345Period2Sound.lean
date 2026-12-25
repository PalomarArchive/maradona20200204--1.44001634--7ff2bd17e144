/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Period2Core
public import C1aLowerBound.A1.M345Period2Math
public import C1aLowerBound.A1.M345SwarSound

/-!
# Soundness of Period-2 Half-Frequency Checker (`M345Period2Sound`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Finset Real C1aLower.A1.SineSDPMath

/-! ## Section 1: `fieldVal` and `emitFieldUnit` -/

noncomputable def fieldVal (D : NormDensity) (t : Nat) (m : Int) : ℝ :=
  match t with
  | 0 => AHalf D m
  | 1 => CHalf D m
  | 2 => SHalf D m
  | _ => VHalf D m

private lemma validFac_fc_le (isB : Bool) {k : Nat} (hk : k ≤ 208) : validFac (fc isB k) = true := by
  unfold fc validFac
  by_cases h0 : k = 0
  · subst h0; simp
  · cases isB <;> simp [h0] <;> omega

private lemma facVal_fc_false (D : NormDensity) {k : Nat} (hk : k ≤ 208) :
    facVal D (fc false k) = aMom D.h k := by
  by_cases h0 : k = 0
  · subst h0; simp [fc, facVal_zero, aMom, D.hh_one]
  · exact facVal_fc_a D (by omega) hk

private lemma aHalfV_eq (D : NormDensity) (idx : Nat) :
    aHalfV D idx = aHalf D (2 * (idx : Int) + 1) := by
  simp [aHalfV, aHalf]

private lemma bHalfV_eq (D : NormDensity) (idx : Nat) :
    bHalfV D idx = bHalf D (2 * (idx : Int) + 1) := by
  simp [bHalfV, bHalf]

lemma halfVal_eq_fieldVal (D : NormDensity) (t idx : Nat) :
    halfVal D t idx = fieldVal D t (2 * (idx : Int) + 1) := by
  unfold halfVal fieldVal
  rw [aHalfV_eq, bHalfV_eq]
  cases t with
  | zero => rfl
  | succ t1 =>
    cases t1 with
    | zero => rfl
    | succ t2 =>
      cases t2 with
      | zero => rfl
      | succ _ => rfl

lemma fieldVal_neg (D : NormDensity) (t : Nat) (m : Int) :
    fieldVal D t (-m) = if t == 2 then -fieldVal D t m else fieldVal D t m := by
  cases t with
  | zero => simp [fieldVal, AHalf_neg]
  | succ t1 =>
    cases t1 with
    | zero => simp [fieldVal, CHalf_neg]
    | succ t2 =>
      cases t2 with
      | zero => simp [fieldVal, SHalf_neg]
      | succ _ => simp [fieldVal, VHalf_neg]

lemma fieldVal_zero (D : NormDensity) (t : Nat) :
    fieldVal D t 0 = if t == 2 then 0 else 1 := by
  cases t with
  | zero => simp [fieldVal, AHalf_zero]
  | succ t1 =>
    cases t1 with
    | zero => simp [fieldVal, CHalf_zero]
    | succ t2 =>
      cases t2 with
      | zero => simp [fieldVal, SHalf_zero]
      | succ _ => simp [fieldVal, VHalf_zero]

lemma emitFieldUnit_wf (t : Nat) (m w : Int) {st : Acc} (hwf : st.WF) :
    (emitFieldUnit t m w st).WF := by
  unfold emitFieldUnit
  repeat (dsimp only; split_ifs)
  all_goals first
    | exact hwf
    | exact addHalf_wf hwf _ _ _
    | exact addConst_wf hwf _
    | exact addVMono_wf hwf _ _ _ _
    | exact addMono_wf hwf _ _ _ _ _
    | exact addMono_wf (addMono_wf hwf _ _ _ _ _) _ _ _ _ _

private lemma emitFieldUnit_pos_eval (D : NormDensity) {t am : Nat} (ht : t < 4)
    (ham : am ≤ 416) (hodd : am % 2 = 1 → am < 20) (w : Int) {st : Acc} (hwf : st.WF) :
    evalAcc (varVal D) (if am % 2 == 1 then addHalf st t ((am - 1) / 2) w
      else
        let j := am / 2
        if j == 0 then (if t == 2 then st else addConst st w)
        else if t == 3 then addVMono st j 0 0 w
        else if t == 2 then addMono st 0 0 (fc false j) (fc true j) (2 * w)
        else if t == 0 then
          addMono (addMono st 0 0 (fc false j) (fc false j) w) 0 0 (fc true j) (fc true j) w
        else
          addMono (addMono st 0 0 (fc false j) (fc false j) w) 0 0 (fc true j) (fc true j) (-w)) =
    evalAcc (varVal D) st + (w : ℝ) * fieldVal D t (am : Int) := by
  by_cases h1 : am % 2 = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    have hlt : am < 20 := hodd h1
    rw [evalAcc_addHalf D hwf ht (by omega) w, halfVal_eq_fieldVal]
    rw [show 2 * (((am - 1) / 2 : Nat) : Int) + 1 = (am : Int) by omega]
  · have h1b : (am % 2 == 1) = false := beq_false_of_ne h1
    simp only [h1b, Bool.false_eq_true, ↓reduceIte]
    set j := am / 2
    have ham_eq : (am : Int) = 2 * (j : Int) := by omega
    have hj208 : j ≤ 208 := by omega
    rw [ham_eq]
    by_cases hj0 : j = 0
    · rw [hj0]
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero, fieldVal_zero]
      by_cases ht2 : t = 2
      · subst ht2; simp
      · have ht2b : (t == 2) = false := beq_false_of_ne ht2
        simp [ht2b, evalAcc_addConst]
    · have hj0b : (j == 0) = false := beq_false_of_ne hj0
      have hj1 : 1 ≤ j := by omega
      simp only [hj0b, Bool.false_eq_true, ↓reduceIte]
      have hvm_aa : validMono4 0 0 (fc false j) (fc false j) :=
        Or.inl ⟨rfl, rfl, validFac_fc_le false hj208, validFac_fc_le false hj208⟩
      have hvm_bb : validMono4 0 0 (fc true j) (fc true j) :=
        Or.inl ⟨rfl, rfl, validFac_fc_le true hj208, validFac_fc_le true hj208⟩
      have hvm_ab : validMono4 0 0 (fc false j) (fc true j) :=
        Or.inl ⟨rfl, rfl, validFac_fc_le false hj208, validFac_fc_le true hj208⟩
      have hfa := facVal_fc_a D hj1 hj208
      have hfb := facVal_fc_b D hj1
      by_cases ht3 : t = 3
      · subst ht3
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [evalAcc_addVMono D hwf (Or.inl ⟨rfl, rfl, hj208⟩) w]
        simp [facVal_zero, fieldVal, VHalf_two_mul]
      · have ht3b : (t == 3) = false := beq_false_of_ne ht3
        simp only [ht3b, Bool.false_eq_true, ↓reduceIte]
        by_cases ht2 : t = 2
        · subst ht2
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [evalAcc_addMono D hwf hvm_ab (2 * w)]
          simp only [facVal_zero, hfa, hfb, Int.cast_mul, Int.cast_ofNat, fieldVal, SHalf_two_mul]; ring
        · have ht2b : (t == 2) = false := beq_false_of_ne ht2
          simp only [ht2b, Bool.false_eq_true, ↓reduceIte]
          by_cases ht0 : t = 0
          · subst ht0
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [evalAcc_addMono D (addMono_wf hwf _ _ _ _ _) hvm_bb w,
                evalAcc_addMono D hwf hvm_aa w]
            simp only [facVal_zero, hfa, hfb, fieldVal, AHalf_two_mul]; ring
          · have ht1 : t = 1 := by omega
            subst ht1
            simp only [show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
            rw [evalAcc_addMono D (addMono_wf hwf _ _ _ _ _) hvm_bb (-w),
                evalAcc_addMono D hwf hvm_aa w]
            simp only [facVal_zero, hfa, hfb, Int.cast_neg, fieldVal, CHalf_two_mul]; ring

lemma emitFieldUnit_eval (D : NormDensity) {t : Nat} (ht : t < 4) {m : Int}
    (hm : m.natAbs ≤ 416) (hodd : m.natAbs % 2 = 1 → m.natAbs < 20) (w : Int)
    {st : Acc} (hwf : st.WF) :
    evalAcc (varVal D) (emitFieldUnit t m w st) =
      evalAcc (varVal D) st + (w : ℝ) * fieldVal D t m := by
  unfold emitFieldUnit
  by_cases hw : w = 0
  · subst hw; simp
  · have hwb : (w == 0) = false := beq_false_of_ne hw
    simp only [hwb, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg : m < 0
    · simp only [hneg, ↓reduceIte]
      have ham_eq : (-m).toNat = m.natAbs := by omega
      have hm_eq : m = -(((-m).toNat : Nat) : Int) := by omega
      rw [emitFieldUnit_pos_eval D ht (by omega) (by omega) _ hwf]
      conv_rhs => rw [hm_eq, fieldVal_neg]
      by_cases ht2 : t = 2
      · subst ht2; simp
      · have ht2b : (t == 2) = false := beq_false_of_ne ht2
        simp [ht2b]
    · simp only [hneg, ↓reduceIte]
      have ham_eq : m.toNat = m.natAbs := by omega
      have hm_eq : ((m.toNat : Nat) : Int) = m := by omega
      rw [emitFieldUnit_pos_eval D ht (by omega) (by omega) w hwf, hm_eq]

/-! ## Section 2: Precomputed Table Equivalence & Sampling Soundness -/

lemma seamKernel3Fast_eq {m : Nat} (hm : m ≤ 216) : seamKernel3Fast m = seamKernel3 m := by
  have h := List.all_eq_true.mp seamKernel3Fast_ok m (List.mem_range.mpr (by omega))
  exact beq_iff_eq.mp h

lemma seamKernel5Fast_eq {m : Nat} (hm : m ≤ 215) : seamKernel5Fast m = seamKernel5 m := by
  have h := List.all_eq_true.mp seamKernel5Fast_ok m (List.mem_range.mpr (by omega))
  exact beq_iff_eq.mp h

lemma samplingAllowanceFast_eq {d : Nat} (hd1 : 6 ≤ d) (hd2 : d ≤ 14) :
    samplingAllowanceFast d = if d = 14 then windowAllowance else samplingAllowance d := by
  have hok := (Bool.and_eq_true _ _).mp samplingAllowanceFast_ok
  by_cases h14 : d = 14
  · subst h14; simp [beq_iff_eq.mp hok.2]
  · simp only [h14, ↓reduceIte]
    have h := List.all_eq_true.mp hok.1 (d - 6) (List.mem_range.mpr (by omega))
    rw [show d - 6 + 6 = d by omega] at h
    exact beq_iff_eq.mp h

private lemma sincFast_all {m : Int} (hm : m.natAbs ≤ 20) :
    sincMFast m = sincM m ∧ sincMSqFast m = sincMSq m ∧ sincM2NegFast m = sincM2Neg m := by
  have hi : (m + 20).toNat < 41 := by omega
  have h := List.all_eq_true.mp sincFast_ok (m + 20).toNat (List.mem_range.mpr hi)
  have hm_eq : (((m + 20).toNat : Nat) : Int) - 20 = m := by omega
  simp only [hm_eq, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

lemma sincMFast_eq {m : Int} (hm : m.natAbs ≤ 20) : sincMFast m = sincM m :=
  (sincFast_all hm).1

lemma sincMSqFast_eq {m : Int} (hm : m.natAbs ≤ 20) : sincMSqFast m = sincMSq m :=
  (sincFast_all hm).2.1

lemma sincM2NegFast_eq {m : Int} (hm : m.natAbs ≤ 20) : sincM2NegFast m = sincM2Neg m :=
  (sincFast_all hm).2.2

lemma p2SamplingTbl_ok {j d : Nat} {aa bb ab : BucketsAcc}
    (h : p2SamplingTbl j d = some (aa, bb, ab)) :
    checkSamplingPairEq j d aa bb ab = true := by
  unfold p2SamplingTbl at h
  split at h
  all_goals try (simp only [reduceCtorEq] at h)
  all_goals simp only [Option.some.injEq, Prod.mk.injEq] at h
  all_goals rcases h with ⟨rfl, rfl, rfl⟩
  · exact p2Samp_0_14_ok
  · exact p2Samp_1_14_ok
  · exact p2Samp_2_13_ok
  · exact p2Samp_2_14_ok
  · exact p2Samp_3_12_ok
  · exact p2Samp_3_13_ok
  · exact p2Samp_3_14_ok
  · exact p2Samp_4_11_ok
  · exact p2Samp_4_12_ok
  · exact p2Samp_4_13_ok
  · exact p2Samp_4_14_ok
  · exact p2Samp_5_10_ok
  · exact p2Samp_5_11_ok
  · exact p2Samp_5_12_ok
  · exact p2Samp_5_13_ok
  · exact p2Samp_5_14_ok
  · exact p2Samp_6_9_ok
  · exact p2Samp_6_10_ok
  · exact p2Samp_6_11_ok
  · exact p2Samp_6_12_ok
  · exact p2Samp_6_13_ok
  · exact p2Samp_6_14_ok
  · exact p2Samp_7_8_ok
  · exact p2Samp_7_9_ok
  · exact p2Samp_7_10_ok
  · exact p2Samp_7_11_ok
  · exact p2Samp_7_12_ok
  · exact p2Samp_7_13_ok
  · exact p2Samp_7_14_ok
  · exact p2Samp_8_7_ok
  · exact p2Samp_8_8_ok
  · exact p2Samp_8_9_ok
  · exact p2Samp_8_10_ok
  · exact p2Samp_8_11_ok
  · exact p2Samp_8_12_ok
  · exact p2Samp_8_13_ok
  · exact p2Samp_9_6_ok
  · exact p2Samp_9_7_ok
  · exact p2Samp_9_8_ok
  · exact p2Samp_9_9_ok
  · exact p2Samp_9_10_ok
  · exact p2Samp_9_11_ok
  · exact p2Samp_9_12_ok

lemma checkProdBucketsEq_eval (D : NormDensity) (isB1 isB2 : Bool) (den : Int)
    (xs ys : List (Nat × Int)) (b : BucketsAcc)
    (h : checkProdBucketsEq isB1 isB2 den xs ys b = true) :
    evalBucketsAcc (varVal D) b = evalAcc (varVal D) (emitProdMat isB1 isB2 1 den xs ys) := by
  unfold checkProdBucketsEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hb := eqNegBuckets_sound (varVal D) _ _ h.1
  rw [evalBuckets_toBuckets16, evalBuckets_map_neg] at hb
  unfold evalBucketsAcc evalAcc
  rw [h.2]; linarith

lemma scaleBucketsAcc_eval (val : Nat → ℝ) (s : Int) (b : BucketsAcc) :
    evalBucketsAcc val (scaleBucketsAcc s b) = (s : ℝ) * evalBucketsAcc val b := by
  simp only [scaleBucketsAcc, evalBucketsAcc, evalBuckets_map_scale, Int.cast_mul]; ring

private lemma evalProdRound_append_s (D : NormDensity) (isB1 isB2 : Bool) :
    ∀ (xs ys : List (Nat × Nat × Int)),
      evalProdRound D isB1 isB2 (xs ++ ys) =
        evalProdRound D isB1 isB2 xs + evalProdRound D isB1 isB2 ys
  | [], _ => by simp [evalProdRound]
  | (k1, k2, c) :: xs, ys => by
      simp only [List.cons_append, evalProdRound, evalProdRound_append_s D isB1 isB2 xs ys]; ring

private lemma facVal_fc_eq (D : NormDensity) (isB : Bool) {k : Nat}
    (hk : k ≤ 208) (hb : isB = true → 1 ≤ k) :
    facVal D (fc isB k) = if isB then bMom D.h k else aMom D.h k := by
  cases isB
  · simpa using facVal_fc_false D hk
  · simpa using facVal_fc_b D (hb rfl)

private lemma emitProdRow_eval (D : NormDensity) (isB1 isB2 : Bool) (mult den2 : Int)
    {k1 : Nat} (hk1 : k1 ≤ 208) (hb1 : isB1 = true → 1 ≤ k1) (v : Int) :
    ∀ (ys : List (Nat × Int)) (st : Acc),
      st.WF → (∀ p ∈ ys, p.1 ≤ 208 ∧ (isB2 = true → 1 ≤ p.1)) →
      (emitProdRow isB1 isB2 mult den2 k1 v ys st).WF ∧
      evalAcc (varVal D) (emitProdRow isB1 isB2 mult den2 k1 v ys st) =
        evalAcc (varVal D) st + (mult : ℝ) *
          evalProdRound D isB1 isB2 (ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) den2))
  | [], st, hwf, _ => ⟨hwf, by simp [emitProdRow, evalProdRound]⟩
  | (k2, w) :: ys, st, hwf, hys => by
      have hk2 := hys (k2, w) (by simp); dsimp only at hk2
      have hys' : ∀ p ∈ ys, p.1 ≤ 208 ∧ (isB2 = true → 1 ≤ p.1) := fun p hp => hys p (by simp [hp])
      set c := roundDiv (LSCALE * v * w) den2
      set st' := if c == 0 then st else addMono st 0 0 (fc isB1 k1) (fc isB2 k2) (mult * c)
      have hwf' : st'.WF := by
        dsimp only [st']; split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      have heval' : evalAcc (varVal D) st' =
          evalAcc (varVal D) st + (mult : ℝ) * ((c : ℝ) *
            (if isB1 then bMom D.h k1 else aMom D.h k1) *
            (if isB2 then bMom D.h k2 else aMom D.h k2)) := by
        dsimp only [st']
        by_cases hc : (c == 0) = true
        · simp only [hc, ↓reduceIte]
          have hc0 : c = 0 := beq_iff_eq.mp hc; simp [hc0]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hvm : validMono4 0 0 (fc isB1 k1) (fc isB2 k2) :=
            Or.inl ⟨rfl, rfl, validFac_fc_le isB1 hk1, validFac_fc_le isB2 hk2.1⟩
          rw [evalAcc_addMono D hwf hvm (mult * c), facVal_zero,
              facVal_fc_eq D isB1 hk1 hb1, facVal_fc_eq D isB2 hk2.1 hk2.2]
          push_cast; ring
      obtain ⟨hwfR, hevalR⟩ := emitProdRow_eval D isB1 isB2 mult den2 hk1 hb1 v ys st' hwf' hys'
      refine ⟨hwfR, ?_⟩
      simp only [emitProdRow, List.map_cons, evalProdRound]
      rw [hevalR, heval']; ring

private lemma emitProdRows_eval (D : NormDensity) (isB1 isB2 : Bool) (mult den2 : Int)
    {ys : List (Nat × Int)} (hys : ∀ p ∈ ys, p.1 ≤ 208 ∧ (isB2 = true → 1 ≤ p.1)) :
    ∀ (xs : List (Nat × Int)) (accs : List Acc),
      (∀ p ∈ xs, p.1 ≤ 208 ∧ (isB1 = true → 1 ≤ p.1)) →
      (∀ a ∈ accs, a.WF) →
      (∀ a ∈ emitProdRows isB1 isB2 mult den2 ys xs accs, a.WF) ∧
      ((emitProdRows isB1 isB2 mult den2 ys xs accs).map (evalAcc (varVal D))).sum =
        (accs.map (evalAcc (varVal D))).sum + (mult : ℝ) *
          evalProdRound D isB1 isB2
            (xs.flatMap fun (k1, v) => ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) den2))
  | [], accs, _, haccs => ⟨haccs, by simp [emitProdRows, evalProdRound]⟩
  | (k1, v) :: xs, accs, hxs, haccs => by
      have hk1 := hxs (k1, v) (by simp); dsimp only at hk1
      have hxs' : ∀ p ∈ xs, p.1 ≤ 208 ∧ (isB1 = true → 1 ≤ p.1) := fun p hp => hxs p (by simp [hp])
      have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
      obtain ⟨hwfRow, hevalRow⟩ := emitProdRow_eval D isB1 isB2 mult den2 hk1.1 hk1.2 v ys (.empty, 0) hempty hys
      obtain ⟨hwfAll, hevalAll⟩ := emitProdRows_eval D isB1 isB2 mult den2 hys xs
        (emitProdRow isB1 isB2 mult den2 k1 v ys (.empty, 0) :: accs) hxs' (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha; exact hwfRow; exact haccs a ha)
      refine ⟨hwfAll, ?_⟩
      simp only [emitProdRows, List.flatMap_cons, evalProdRound_append_s]
      rw [hevalAll]; simp only [List.map_cons, List.sum_cons]
      rw [hevalRow]; simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add]
      ring

lemma emitProdMat_eval (D : NormDensity) (isB1 isB2 : Bool) (mult den : Int)
    {xs ys : List (Nat × Int)}
    (hxs : ∀ p ∈ xs, p.1 ≤ 208 ∧ (isB1 = true → 1 ≤ p.1))
    (hys : ∀ p ∈ ys, p.1 ≤ 208 ∧ (isB2 = true → 1 ≤ p.1)) :
    (emitProdMat isB1 isB2 mult den xs ys).WF ∧
    evalAcc (varVal D) (emitProdMat isB1 isB2 mult den xs ys) =
      (mult : ℝ) * evalProdRound D isB1 isB2 (prodRoundTerms den xs ys) := by
  unfold emitProdMat prodRoundTerms
  obtain ⟨hwfRows, hevalRows⟩ := emitProdRows_eval D isB1 isB2 mult (den * den) hys xs [] hxs (fun _ h => by cases h)
  obtain ⟨hwfM, hevalM⟩ := mergeAccs_sound (varVal D) _ hwfRows
  refine ⟨hwfM, ?_⟩
  rw [hevalM, hevalRows]; simp

private lemma addAssoc_keys {P : Nat → Prop} {k : Nat} (hk : P k) (v : Int) :
    ∀ {xs : List (Nat × Int)}, (∀ p ∈ xs, P p.1) → ∀ p ∈ addAssoc k v xs, P p.1
  | [], _, p, hp => by simp only [addAssoc, List.mem_singleton] at hp; subst hp; exact hk
  | (k', v') :: rest, hxs, p, hp => by
      unfold addAssoc at hp; split_ifs at hp with h
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hxs (k', v') (by simp)
        · exact hxs p (by simp [hp])
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hxs (k', v') (by simp)
        · exact addAssoc_keys hk v (fun q hq => hxs q (by simp [hq])) p hp

private lemma groupSamplingABLoop_keys {j d : Nat} (hj : j ≤ 9) (hd : d ≤ 14) :
    ∀ (idx : Nat) (vs : List Int) (aAcc bAcc : List (Nat × Int)),
      idx + vs.length = 2 * d + 1 →
      (∀ p ∈ aAcc, p.1 ≤ 208) → (∀ p ∈ bAcc, 1 ≤ p.1 ∧ p.1 ≤ 208) →
      (∀ p ∈ (groupSamplingABLoop j d idx vs (aAcc, bAcc)).1, p.1 ≤ 208) ∧
      (∀ p ∈ (groupSamplingABLoop j d idx vs (aAcc, bAcc)).2, 1 ≤ p.1 ∧ p.1 ≤ 208)
  | _, [], _, _, _, ha, hb => ⟨ha, hb⟩
  | idx, v :: vs, aAcc, bAcc, hlen, ha, hb => by
      simp only [List.length_cons] at hlen
      set m : Int := (j : Int) + (idx : Int) - (d : Int)
      have hm208 : m.natAbs ≤ 208 := by omega
      have ha' : ∀ p ∈ addAssoc m.natAbs v aAcc, p.1 ≤ 208 :=
        addAssoc_keys (P := fun k => k ≤ 208) hm208 v ha
      have hb' : ∀ p ∈ (if m == 0 then bAcc else addAssoc m.natAbs (if 0 < m then v else -v) bAcc),
          1 ≤ p.1 ∧ p.1 ≤ 208 := by
        by_cases hm0 : (m == 0) = true
        · simp only [hm0, ↓reduceIte]; exact hb
        · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
          have hmne : m ≠ 0 := by intro h; simp [h] at hm0
          exact addAssoc_keys (P := fun k => 1 ≤ k ∧ k ≤ 208) ⟨by omega, hm208⟩ _ hb
      exact groupSamplingABLoop_keys hj hd (idx + 1) vs _ _ (by omega) ha' hb'

private lemma groupSamplingAB_keys {j d : Nat} (hj : j ≤ 9) (hd : d ≤ 14)
    {taps : List Int} (hlen : taps.length = 2 * d + 1) :
    (∀ p ∈ (groupSamplingAB j d taps).1, p.1 ≤ 208) ∧
    (∀ p ∈ (groupSamplingAB j d taps).2, 1 ≤ p.1 ∧ p.1 ≤ 208) :=
  groupSamplingABLoop_keys hj hd 0 taps [] [] (by omega) (fun _ h => by cases h) (fun _ h => by cases h)

private lemma samplingTapsNum_length_le13 {d : Nat} (hd1 : 6 ≤ d) (hd2 : d ≤ 13) :
    (samplingTapsNum d).length = 2 * d + 1 := by
  interval_cases d <;> decide

lemma emitP2SamplingOne_sound (D : NormDensity) {K j : Nat}
    (hK1 : 15 ≤ K) (hK2 : K ≤ 21) (hj : j < 10)
    (wAp wAm wCp wCm wSp wSm : Nat) :
    0 ≤ ((emitP2SamplingOne K j wAp wAm wCp wCm wSp wSm).map (evalBucketsAcc (varVal D))).sum := by
  unfold emitP2SamplingOne
  set wSum : Int := (wAp : Int) + wAm + wCp + wCm + wSp + wSm
  by_cases hsum0 : wSum == 0
  · simp [hsum0]
  · simp only [hsum0, Bool.false_eq_true, ↓reduceIte]
    set wA : Int := (wAp : Int) - wAm
    set wC : Int := (wCp : Int) - wCm
    set wS : Int := (wSp : Int) - wSm
    set d : Nat := if j + 14 ≤ K then 14 else K - j
    have hd1 : 6 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hd2 : d ≤ 14 := by dsimp only [d]; split_ifs <;> omega
    have herr_eq : samplingAllowanceFast d = if d = 14 then windowAllowance else samplingAllowance d :=
      samplingAllowanceFast_eq hd1 hd2
    set err : Int := samplingAllowanceFast d
    set mOdd : Int := ((2 * j + 1 : Nat) : Int)
    have hmOdd_eq : mOdd = 2 * (j : Int) + 1 := by dsimp only [mOdd]; push_cast; ring
    have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
    set st0 := emitFieldUnit 2 mOdd (-200 * wS * LSCALE)
      (emitFieldUnit 1 mOdd (-200 * wC * LSCALE)
        (emitFieldUnit 0 mOdd (-200 * wA * LSCALE)
          (addConst (.empty, 0) (200 * wSum * err))))
    have hst0_wf : st0.WF :=
      emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (addConst_wf hempty _)))
    have hst0_eval : evalAcc (varVal D) st0 =
        200 * (wSum : ℝ) * (err : ℝ) -
        200 * (wA : ℝ) * (LSCALE : ℝ) * AHalf D (2 * (j : Int) + 1) -
        200 * (wC : ℝ) * (LSCALE : ℝ) * CHalf D (2 * (j : Int) + 1) -
        200 * (wS : ℝ) * (LSCALE : ℝ) * SHalf D (2 * (j : Int) + 1) := by
      have hm416 : mOdd.natAbs ≤ 416 := by dsimp only [mOdd]; omega
      have hmodd : mOdd.natAbs % 2 = 1 → mOdd.natAbs < 20 := fun _ => by dsimp only [mOdd]; omega
      dsimp only [st0]
      rw [emitFieldUnit_eval D (by omega) hm416 hmodd _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (addConst_wf hempty _))),
          emitFieldUnit_eval D (by omega) hm416 hmodd _ (emitFieldUnit_wf _ _ _ (addConst_wf hempty _)),
          emitFieldUnit_eval D (by omega) hm416 hmodd _ (addConst_wf hempty _),
          evalAcc_addConst]
      simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add, hmOdd_eq, fieldVal]
      push_cast; ring
    set tapsNum := (if d == 14 then (windowTaps29, WSCALE) else (samplingTapsNum d, samplingDen d)).1
    set den := (if d == 14 then (windowTaps29, WSCALE) else (samplingTapsNum d, samplingDen d)).2
    set aList := (groupSamplingAB j d tapsNum).1
    set bList := (groupSamplingAB j d tapsNum).2
    have hlenTaps : tapsNum.length = 2 * d + 1 := by
      dsimp only [tapsNum]; by_cases h14 : d = 14
      · rw [h14]; decide
      · have h14b : (d == 14) = false := beq_false_of_ne h14
        simp only [h14b, Bool.false_eq_true, ↓reduceIte]
        exact samplingTapsNum_length_le13 hd1 (by omega)
    have hkeys := groupSamplingAB_keys (by omega : j ≤ 9) hd2 hlenTaps
    have haKeys : ∀ p ∈ aList, p.1 ≤ 208 ∧ (false = true → 1 ≤ p.1) := fun p hp => ⟨hkeys.1 p hp, by simp⟩
    have hbKeys : ∀ p ∈ bList, p.1 ≤ 208 ∧ (true = true → 1 ≤ p.1) := fun p hp => ⟨(hkeys.2 p hp).2, fun _ => (hkeys.2 p hp).1⟩
    set aaV := evalProdRound D false false (prodRoundTerms den aList aList)
    set bbV := evalProdRound D true true (prodRoundTerms den bList bList)
    set abV := evalProdRound D false true (prodRoundTerms den aList bList)
    have hACS : |aaV + bbV - (LSCALE : ℝ) * AHalf D (2 * (j : Int) + 1)| ≤ (err : ℝ) ∧
        |aaV - bbV - (LSCALE : ℝ) * CHalf D (2 * (j : Int) + 1)| ≤ (err : ℝ) ∧
        |2 * abV - (LSCALE : ℝ) * SHalf D (2 * (j : Int) + 1)| ≤ (err : ℝ) := by
      by_cases h14 : d = 14
      · have herr14 : err = windowAllowance := by simp [err, herr_eq, h14]
        have ht14 : tapsNum = windowTaps29 := by simp [tapsNum, h14]
        have hd14 : den = WSCALE := by simp [den, h14]
        rw [herr14]
        simpa [aaV, bbV, abV, aList, bList, ht14, hd14, h14] using windowTaps29_sampling_ACS D j
      · have h14b : (d == 14) = false := beq_false_of_ne h14
        have herrD : err = samplingAllowance d := by simp [err, herr_eq, h14]
        rw [herrD]
        simpa [aaV, bbV, abV, aList, bList, tapsNum, den, h14b] using
          samplingTaps_sampling_ACS D j (by omega : 1 ≤ d) hd2
    have hfinal_nonneg : 0 ≤ evalAcc (varVal D) st0 +
        (200 * (wA + wC) : ℝ) * aaV + (200 * (wA - wC) : ℝ) * bbV + (400 * wS : ℝ) * abV := by
      rw [hst0_eval]
      have hA := abs_le.mp hACS.1
      have hC := abs_le.mp hACS.2.1
      have hS := abs_le.mp hACS.2.2
      have hcomb : 200 * (wSum : ℝ) * (err : ℝ) -
          200 * (wA : ℝ) * (LSCALE : ℝ) * AHalf D (2 * (j : Int) + 1) -
          200 * (wC : ℝ) * (LSCALE : ℝ) * CHalf D (2 * (j : Int) + 1) -
          200 * (wS : ℝ) * (LSCALE : ℝ) * SHalf D (2 * (j : Int) + 1) +
          (200 * ((wA : ℝ) + (wC : ℝ))) * aaV + (200 * ((wA : ℝ) - (wC : ℝ))) * bbV + (400 * (wS : ℝ)) * abV =
          200 * ((wAp : ℝ) * ((err : ℝ) + (aaV + bbV - (LSCALE : ℝ) * AHalf D (2 * (j : Int) + 1))) +
                 (wAm : ℝ) * ((err : ℝ) - (aaV + bbV - (LSCALE : ℝ) * AHalf D (2 * (j : Int) + 1))) +
                 (wCp : ℝ) * ((err : ℝ) + (aaV - bbV - (LSCALE : ℝ) * CHalf D (2 * (j : Int) + 1))) +
                 (wCm : ℝ) * ((err : ℝ) - (aaV - bbV - (LSCALE : ℝ) * CHalf D (2 * (j : Int) + 1))) +
                 (wSp : ℝ) * ((err : ℝ) + (2 * abV - (LSCALE : ℝ) * SHalf D (2 * (j : Int) + 1))) +
                 (wSm : ℝ) * ((err : ℝ) - (2 * abV - (LSCALE : ℝ) * SHalf D (2 * (j : Int) + 1)))) := by
        dsimp only [wSum, wA, wC, wS]; push_cast; ring
      rw [hcomb]
      have hw0 : (0 : ℝ) ≤ (wAp : ℝ) ∧ (0 : ℝ) ≤ (wAm : ℝ) ∧ (0 : ℝ) ≤ (wCp : ℝ) ∧
                 (0 : ℝ) ≤ (wCm : ℝ) ∧ (0 : ℝ) ≤ (wSp : ℝ) ∧ (0 : ℝ) ≤ (wSm : ℝ) := by
        exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
               Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩
      nlinarith
    cases htbl : p2SamplingTbl j d with
    | some triple =>
        rcases triple with ⟨aa, bb, ab⟩
        have hchk := p2SamplingTbl_ok htbl
        unfold checkSamplingPairEq at hchk
        simp only [Bool.and_eq_true] at hchk
        have haaEq : evalBucketsAcc (varVal D) aa = aaV := by
          rw [checkProdBucketsEq_eval D false false den aList aList aa hchk.1.1]
          simpa [aaV] using (emitProdMat_eval D false false 1 den haKeys haKeys).2
        have hbbEq : evalBucketsAcc (varVal D) bb = bbV := by
          rw [checkProdBucketsEq_eval D true true den bList bList bb hchk.1.2]
          simpa [bbV] using (emitProdMat_eval D true true 1 den hbKeys hbKeys).2
        have habEq : evalBucketsAcc (varVal D) ab = abV := by
          rw [checkProdBucketsEq_eval D false true den aList bList ab hchk.2]
          simpa [abV] using (emitProdMat_eval D false true 1 den haKeys hbKeys).2
        have hb0Eq : evalBucketsAcc (varVal D) (st0.1.toBuckets16, st0.2) = evalAcc (varVal D) st0 := by
          simp [evalBucketsAcc, evalBuckets_toBuckets16, evalAcc]
        dsimp only
        have hsum_eq :
            ((if wS == 0 then
                (if wA - wC == 0 then
                  (if wA + wC == 0 then [(st0.1.toBuckets16, st0.2)]
                   else scaleBucketsAcc (200 * (wA + wC)) aa :: [(st0.1.toBuckets16, st0.2)])
                 else scaleBucketsAcc (200 * (wA - wC)) bb ::
                  (if wA + wC == 0 then [(st0.1.toBuckets16, st0.2)]
                   else scaleBucketsAcc (200 * (wA + wC)) aa :: [(st0.1.toBuckets16, st0.2)]))
              else scaleBucketsAcc (400 * wS) ab ::
                (if wA - wC == 0 then
                  (if wA + wC == 0 then [(st0.1.toBuckets16, st0.2)]
                   else scaleBucketsAcc (200 * (wA + wC)) aa :: [(st0.1.toBuckets16, st0.2)])
                 else scaleBucketsAcc (200 * (wA - wC)) bb ::
                  (if wA + wC == 0 then [(st0.1.toBuckets16, st0.2)]
                   else scaleBucketsAcc (200 * (wA + wC)) aa :: [(st0.1.toBuckets16, st0.2)]))).map
              (evalBucketsAcc (varVal D))).sum =
            evalAcc (varVal D) st0 + (200 * (wA + wC) : ℝ) * aaV +
              (200 * (wA - wC) : ℝ) * bbV + (400 * wS : ℝ) * abV := by
          have hstep : ∀ (c : Int) (b : BucketsAcc) (v : ℝ) (l : List BucketsAcc),
              evalBucketsAcc (varVal D) b = v →
              ((if c == 0 then l else scaleBucketsAcc c b :: l).map (evalBucketsAcc (varVal D))).sum =
                (c : ℝ) * v + (l.map (evalBucketsAcc (varVal D))).sum := by
            intro c b v l hbv; split_ifs with hc
            · have hc0 : c = 0 := beq_iff_eq.mp hc; simp [hc0]
            · simp [scaleBucketsAcc_eval, hbv]
          have h1 : ((if wA + wC == 0 then [(st0.1.toBuckets16, st0.2)]
              else scaleBucketsAcc (200 * (wA + wC)) aa :: [(st0.1.toBuckets16, st0.2)]).map
              (evalBucketsAcc (varVal D))).sum =
              (200 * (wA + wC) : ℝ) * aaV + evalAcc (varVal D) st0 := by
            split_ifs with h
            · have h0 : (wA : ℝ) + (wC : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
              simp [h0, hb0Eq]
            · simp [scaleBucketsAcc_eval, haaEq, hb0Eq]
          have h2 : ∀ l : List BucketsAcc,
              ((if wA - wC == 0 then l else scaleBucketsAcc (200 * (wA - wC)) bb :: l).map
                (evalBucketsAcc (varVal D))).sum =
              (200 * (wA - wC) : ℝ) * bbV + (l.map (evalBucketsAcc (varVal D))).sum := by
            intro l; split_ifs with h
            · have h0 : (wA : ℝ) - (wC : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
              simp [h0]
            · simp [scaleBucketsAcc_eval, hbbEq]
          have h3 : ∀ l : List BucketsAcc,
              ((if wS == 0 then l else scaleBucketsAcc (400 * wS) ab :: l).map
                (evalBucketsAcc (varVal D))).sum =
              (400 * wS : ℝ) * abV + (l.map (evalBucketsAcc (varVal D))).sum := by
            intro l; split_ifs with h
            · have h0 : (wS : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
              simp [h0]
            · simp [scaleBucketsAcc_eval, habEq]
          rw [h3, h2, h1]; ring
        rw [hsum_eq]; exact hfinal_nonneg
    | none =>
        dsimp only
        set stAA : Acc := if wA + wC == 0 then (.empty, 0) else emitProdMat false false (200 * (wA + wC)) den aList aList
        set stBB : Acc := if wA - wC == 0 then (.empty, 0) else emitProdMat true true (200 * (wA - wC)) den bList bList
        set stAB : Acc := if wS == 0 then (.empty, 0) else emitProdMat false true (400 * wS) den aList bList
        have hAA := emitProdMat_eval D false false (200 * (wA + wC)) den haKeys haKeys
        have hBB := emitProdMat_eval D true true (200 * (wA - wC)) den hbKeys hbKeys
        have hAB := emitProdMat_eval D false true (400 * wS) den haKeys hbKeys
        have hAA_wf : stAA.WF := by dsimp only [stAA]; split_ifs; exact hempty; exact hAA.1
        have hBB_wf : stBB.WF := by dsimp only [stBB]; split_ifs; exact hempty; exact hBB.1
        have hAB_wf : stAB.WF := by dsimp only [stAB]; split_ifs; exact hempty; exact hAB.1
        have hAA_ev : evalAcc (varVal D) stAA = (200 * (wA + wC) : ℝ) * aaV := by
          dsimp only [stAA]; split_ifs with h
          · have h0 : (wA : ℝ) + (wC : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
            simp [h0, evalAcc, evalTrieGo]
          · simpa [aaV] using hAA.2
        have hBB_ev : evalAcc (varVal D) stBB = (200 * (wA - wC) : ℝ) * bbV := by
          dsimp only [stBB]; split_ifs with h
          · have h0 : (wA : ℝ) - (wC : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
            simp [h0, evalAcc, evalTrieGo]
          · simpa [bbV] using hBB.2
        have hAB_ev : evalAcc (varVal D) stAB = (400 * wS : ℝ) * abV := by
          dsimp only [stAB]; split_ifs with h
          · have h0 : (wS : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
            simp [h0, evalAcc, evalTrieGo]
          · simpa [abV] using hAB.2
        obtain ⟨_, hmEq⟩ := mergeAccs_sound (varVal D) [st0, stAA, stBB, stAB] (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl <;> assumption)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          evalBucketsAcc, evalBuckets_toBuckets16]
        change 0 ≤ evalAcc (varVal D) (mergeAccs [st0, stAA, stBB, stAB])
        rw [hmEq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hAA_ev, hBB_ev, hAB_ev]
        linarith

lemma emitP2SamplingLoop_sound (D : NormDensity) {K : Nat} (hK1 : 15 ≤ K) (hK2 : K ≤ 21) :
    ∀ (rem : Nat), rem ≤ 10 → ∀ (ws : List Nat) (bs : List BucketsAcc)
      {ws1 : List Nat} {bOut : BucketsAcc},
      0 ≤ (bs.map (evalBucketsAcc (varVal D))).sum →
      emitP2SamplingLoop K rem ws bs = some (ws1, bOut) →
      0 ≤ evalBucketsAcc (varVal D) bOut
  | 0, _, ws, bs, _, _, hbs, h => by
      simp only [emitP2SamplingLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      rw [mergeBucketsLoop_eval]; exact hbs
  | rem + 1, hrem, ws, bs, ws1, bOut, hbs, h => by
      match ws with
      | wAp :: wAm :: wCp :: wCm :: wSp :: wSm :: rest =>
          simp only [emitP2SamplingLoop] at h
          refine emitP2SamplingLoop_sound D hK1 hK2 rem (by omega) rest _ ?_ h
          rw [List.map_append, List.sum_append]
          have h1 := emitP2SamplingOne_sound D hK1 hK2 (by omega : 9 - rem < 10) wAp wAm wCp wCm wSp wSm
          linarith
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
          simp [emitP2SamplingLoop] at h

/-! ## Section 3: Seam Window Soundness (`emitP2SeamGroup` + `emitP2SeamEvenAll`) -/

private lemma validP2F_mem {F : Nat} (hF : validP2F F = true) :
    F ∈ ({112, 120, 144, 176, 208} : Finset Nat) ∧ F ≤ 208 ∧ 0 ≤ seamAllowance F := by
  unfold validP2F at hF
  simp only [Bool.or_eq_true, beq_iff_eq] at hF
  rcases hF with (((rfl | rfl) | rfl) | rfl) | rfl <;> refine ⟨by decide, by decide, by decide⟩

noncomputable def seamOddVal (D : NormDensity) (is5 : Bool) (t j : Nat) : ℝ :=
  if is5 then
    (LSCALE : ℝ) * (10 * (fieldVal D t (2 * (j : Int) - 1) + fieldVal D t (2 * (j : Int) + 1)) +
      5 * (fieldVal D t (2 * (j : Int) - 3) + fieldVal D t (2 * (j : Int) + 3)) +
      (fieldVal D t (2 * (j : Int) - 5) + fieldVal D t (2 * (j : Int) + 5)))
  else
    (LSCALE : ℝ) * (3 * (fieldVal D t (2 * (j : Int) - 1) + fieldVal D t (2 * (j : Int) + 1)) +
      (fieldVal D t (2 * (j : Int) - 3) + fieldVal D t (2 * (j : Int) + 3)))

noncomputable def seamEvenVal (D : NormDensity) (kern : Nat → Int) (F t j : Nat) : ℝ :=
  2 * ∑ k ∈ Finset.Icc (-(F : Int)) (F : Int),
    (kern (k - (j : Int)).natAbs : ℝ) * fieldVal D t (2 * k)

noncomputable def evalEvenList (D : NormDensity) (is5 : Bool) (F t : Nat) (eList : List (Nat × Int)) : ℝ :=
  let kern := if is5 then seamKernel5 else seamKernel3
  (eList.map fun (j, wNet) => -200 * (wNet : ℝ) * seamEvenVal D kern F t j).sum

private lemma seam_trunc_bound (D : NormDensity) (is5 : Bool) {F j t : Nat}
    (hF : F ∈ ({112, 120, 144, 176, 208} : Finset Nat))
    (hj : j ≤ if is5 then 7 else 8) (ht : t < 3) :
    |seamOddVal D is5 t j - seamEvenVal D (if is5 then seamKernel5 else seamKernel3) F t j| ≤
      (seamAllowance F : ℝ) := by
  cases is5
  · have h := seamWindow3_trunc_bound D hF (by simpa using hj)
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa [seamOddVal, seamEvenVal, fieldVal] using h.1
    · simpa [seamOddVal, seamEvenVal, fieldVal] using h.2.1
    · simpa [seamOddVal, seamEvenVal, fieldVal] using h.2.2
  · have h := seamWindow5_trunc_bound D hF (by simpa using hj)
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simpa [seamOddVal, seamEvenVal, fieldVal] using h.1
    · simpa [seamOddVal, seamEvenVal, fieldVal] using h.2.1
    · simpa [seamOddVal, seamEvenVal, fieldVal] using h.2.2

private lemma emitP2SeamRow_sound (D : NormDensity) (is5 : Bool) {F j t : Nat}
    (hF : validP2F F = true) (hj : j ≤ if is5 then 7 else 8) (ht : t < 3)
    (wPos wNeg : Nat) {st : Acc} (hwf : st.WF) (evenW : List (Nat × Int))
    (heW : ∀ p ∈ evenW, p.1 ≤ if is5 then 7 else 8) :
    let res := emitP2SeamRow is5 F j t wPos wNeg st evenW
    res.1.WF ∧
    (∀ p ∈ res.2, p.1 ≤ if is5 then 7 else 8) ∧
    evalAcc (varVal D) st + evalEvenList D is5 F t evenW ≤
      evalAcc (varVal D) res.1 + evalEvenList D is5 F t res.2 := by
  obtain ⟨hFmem, _, hAllowNN⟩ := validP2F_mem hF
  unfold emitP2SeamRow
  set wSum : Int := (wPos : Int) + wNeg
  by_cases hsum0 : (wSum == 0) = true
  · simp only [hsum0, ↓reduceIte]; exact ⟨hwf, heW, le_rfl⟩
  · simp only [hsum0, Bool.false_eq_true, ↓reduceIte]
    set wNet : Int := (wPos : Int) - wNeg
    set st1 := addConst st (200 * wSum * seamAllowance F)
    have hwf1 : st1.WF := addConst_wf hwf _
    have he1 : evalAcc (varVal D) st1 =
        evalAcc (varVal D) st + 200 * (wSum : ℝ) * (seamAllowance F : ℝ) := by
      simp only [st1, evalAcc_addConst, Int.cast_mul, Int.cast_ofNat]
    by_cases hnet0 : (wNet == 0) = true
    · simp only [hnet0, ↓reduceIte]
      refine ⟨hwf1, heW, ?_⟩
      rw [he1]
      have hws0 : (0 : ℝ) ≤ (wSum : ℝ) := by dsimp only [wSum]; positivity
      have ha0 : (0 : ℝ) ≤ (seamAllowance F : ℝ) := by exact_mod_cast hAllowNN
      nlinarith
    · simp only [hnet0, Bool.false_eq_true, ↓reduceIte]
      have hbd := abs_le.mp (seam_trunc_bound D is5 hFmem hj ht)
      have heW' : ∀ p ∈ (j, wNet) :: evenW, p.1 ≤ if is5 then 7 else 8 := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact hj; exact heW p hp
      have ht4 : t < 4 := by omega
      have hEvalOdd :
          (if is5 = true then
              emitFieldUnit t ((2 * j : Int) + 5) (200 * wNet * LSCALE)
                (emitFieldUnit t ((2 * j : Int) - 5) (200 * wNet * LSCALE)
                  (emitFieldUnit t ((2 * j : Int) + 3) (5 * (200 * wNet * LSCALE))
                    (emitFieldUnit t ((2 * j : Int) - 3) (5 * (200 * wNet * LSCALE))
                      (emitFieldUnit t ((2 * j : Int) + 1) (10 * (200 * wNet * LSCALE))
                        (emitFieldUnit t ((2 * j : Int) - 1) (10 * (200 * wNet * LSCALE)) st1)))))
            else
              emitFieldUnit t ((2 * j : Int) + 3) (200 * wNet * LSCALE)
                (emitFieldUnit t ((2 * j : Int) - 3) (200 * wNet * LSCALE)
                  (emitFieldUnit t ((2 * j : Int) + 1) (3 * (200 * wNet * LSCALE))
                    (emitFieldUnit t ((2 * j : Int) - 1) (3 * (200 * wNet * LSCALE)) st1)))).WF ∧
          evalAcc (varVal D) (if is5 = true then
              emitFieldUnit t ((2 * j : Int) + 5) (200 * wNet * LSCALE)
                (emitFieldUnit t ((2 * j : Int) - 5) (200 * wNet * LSCALE)
                  (emitFieldUnit t ((2 * j : Int) + 3) (5 * (200 * wNet * LSCALE))
                    (emitFieldUnit t ((2 * j : Int) - 3) (5 * (200 * wNet * LSCALE))
                      (emitFieldUnit t ((2 * j : Int) + 1) (10 * (200 * wNet * LSCALE))
                        (emitFieldUnit t ((2 * j : Int) - 1) (10 * (200 * wNet * LSCALE)) st1)))))
            else
              emitFieldUnit t ((2 * j : Int) + 3) (200 * wNet * LSCALE)
                (emitFieldUnit t ((2 * j : Int) - 3) (200 * wNet * LSCALE)
                  (emitFieldUnit t ((2 * j : Int) + 1) (3 * (200 * wNet * LSCALE))
                    (emitFieldUnit t ((2 * j : Int) - 1) (3 * (200 * wNet * LSCALE)) st1)))) =
          evalAcc (varVal D) st1 + 200 * (wNet : ℝ) * seamOddVal D is5 t j := by
        cases is5
        · simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
          refine ⟨emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1))), ?_⟩
          rw [emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1))),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1)),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ hwf1),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ hwf1]
          simp only [seamOddVal, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte] at hj ⊢
          refine ⟨emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1))))), ?_⟩
          rw [emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1))))),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1)))),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1))),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1)),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ hwf1),
              emitFieldUnit_eval D ht4 (by omega) (fun _ => by omega) _ hwf1]
          simp only [seamOddVal, ↓reduceIte]; push_cast; ring
      refine ⟨hEvalOdd.1, heW', ?_⟩
      rw [hEvalOdd.2, he1]
      simp only [evalEvenList, List.map_cons, List.sum_cons]
      have hpos : (0 : ℝ) ≤ (wPos : ℝ) := Nat.cast_nonneg _
      have hneg : (0 : ℝ) ≤ (wNeg : ℝ) := Nat.cast_nonneg _
      have hident : 200 * (wSum : ℝ) * (seamAllowance F : ℝ) +
          200 * (wNet : ℝ) * seamOddVal D is5 t j +
          -200 * (wNet : ℝ) * seamEvenVal D (if is5 then seamKernel5 else seamKernel3) F t j =
          200 * ((wPos : ℝ) * ((seamAllowance F : ℝ) + (seamOddVal D is5 t j - seamEvenVal D (if is5 then seamKernel5 else seamKernel3) F t j)) +
                 (wNeg : ℝ) * ((seamAllowance F : ℝ) - (seamOddVal D is5 t j - seamEvenVal D (if is5 then seamKernel5 else seamKernel3) F t j))) := by
        dsimp only [wSum, wNet]; push_cast; ring
      nlinarith

private lemma emitP2SeamGroup_sound (D : NormDensity) (is5 : Bool) {F : Nat}
    (hF : validP2F F = true) :
    ∀ (rem : Nat), rem ≤ (if is5 then 8 else 9) →
      ∀ (ws : List Nat) (st : Acc) (eA eC eS : List (Nat × Int))
        {wsOut : List Nat} {stOut : Acc} {eAOut eCOut eSOut : List (Nat × Int)},
        st.WF →
        (∀ p ∈ eA, p.1 ≤ if is5 then 7 else 8) →
        (∀ p ∈ eC, p.1 ≤ if is5 then 7 else 8) →
        (∀ p ∈ eS, p.1 ≤ if is5 then 7 else 8) →
        emitP2SeamGroup is5 F rem ws st eA eC eS = some (wsOut, stOut, eAOut, eCOut, eSOut) →
        stOut.WF ∧
        (∀ p ∈ eAOut, p.1 ≤ if is5 then 7 else 8) ∧
        (∀ p ∈ eCOut, p.1 ≤ if is5 then 7 else 8) ∧
        (∀ p ∈ eSOut, p.1 ≤ if is5 then 7 else 8) ∧
        evalAcc (varVal D) st + evalEvenList D is5 F 0 eA + evalEvenList D is5 F 1 eC + evalEvenList D is5 F 2 eS ≤
          evalAcc (varVal D) stOut + evalEvenList D is5 F 0 eAOut + evalEvenList D is5 F 1 eCOut + evalEvenList D is5 F 2 eSOut
  | 0, _, ws, st, eA, eC, eS, _, _, _, _, _, hwf, hA, hC, hS, h => by
      simp only [emitP2SeamGroup, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
      exact ⟨hwf, hA, hC, hS, le_rfl⟩
  | rem + 1, hrem, ws, st, eA, eC, eS, wsOut, stOut, eAOut, eCOut, eSOut, hwf, hA, hC, hS, h => by
      simp only [emitP2SeamGroup] at h
      set j := (if is5 then 7 else 8) - rem
      have hj : j ≤ if is5 then 7 else 8 := by dsimp only [j]; split_ifs <;> omega
      by_cases hj0 : (j == 0) = true
      · simp only [hj0, ↓reduceIte] at h
        match ws with
        | wAp :: wAm :: wCp :: wCm :: rest =>
            dsimp only at h
            have hj0' : 0 ≤ if is5 then 7 else 8 := by split_ifs <;> omega
            set r0 := emitP2SeamRow is5 F 0 0 wAp wAm st eA
            set r1 := emitP2SeamRow is5 F 0 1 wCp wCm r0.1 eC
            have h0 := emitP2SeamRow_sound D is5 (t := 0) hF hj0' (by omega) wAp wAm hwf eA hA
            have h1 := emitP2SeamRow_sound D is5 (t := 1) hF hj0' (by omega) wCp wCm h0.1 eC hC
            have hih := emitP2SeamGroup_sound D is5 hF rem (by split_ifs at hrem ⊢ <;> omega) rest
              r1.1 r0.2 r1.2 eS h1.1 h0.2.1 h1.2.1 hS h
            exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by linarith [h0.2.2, h1.2.2, hih.2.2.2.2]⟩
        | [] | [_] | [_, _] | [_, _, _] => simp at h
      · simp only [hj0, Bool.false_eq_true, ↓reduceIte] at h
        match ws with
        | wAp :: wAm :: wCp :: wCm :: wSp :: wSm :: rest =>
            dsimp only at h
            set r0 := emitP2SeamRow is5 F j 0 wAp wAm st eA
            set r1 := emitP2SeamRow is5 F j 1 wCp wCm r0.1 eC
            set r2 := emitP2SeamRow is5 F j 2 wSp wSm r1.1 eS
            have h0 := emitP2SeamRow_sound D is5 (t := 0) hF hj (by omega) wAp wAm hwf eA hA
            have h1 := emitP2SeamRow_sound D is5 (t := 1) hF hj (by omega) wCp wCm h0.1 eC hC
            have h2 := emitP2SeamRow_sound D is5 (t := 2) hF hj (by omega) wSp wSm h1.1 eS hS
            have hih := emitP2SeamGroup_sound D is5 hF rem (by split_ifs at hrem ⊢ <;> omega) rest
              r2.1 r0.2 r1.2 r2.2 h2.1 h0.2.1 h1.2.1 h2.2.1 h
            exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by linarith [h0.2.2, h1.2.2, h2.2.2, hih.2.2.2.2]⟩
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => simp at h

private lemma sum_Icc_neg_eq (f : Int → ℝ) :
    ∀ F : Nat,
      ∑ k ∈ Finset.Icc (-(F : Int)) (F : Int), f k =
        f 0 + ∑ k ∈ Finset.range F, (f ((k + 1 : Nat) : Int) + f (-((k + 1 : Nat) : Int)))
  | 0 => by simp
  | F + 1 => by
      have hS : Finset.Icc (-((F + 1 : Nat) : Int)) ((F + 1 : Nat) : Int) =
          insert (-((F + 1 : Nat) : Int)) (insert ((F + 1 : Nat) : Int) (Finset.Icc (-(F : Int)) (F : Int))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hS, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
          sum_Icc_neg_eq f F, Finset.sum_range_succ]; ring

private def seamCoeffSingle (kern : Nat → Int) (t k j : Nat) : Int :=
  if k == 0 then
    if t == 2 then 0 else -2 * kern j
  else
    let d1 := if k ≥ j then k - j else j - k
    let d2 := k + j
    if t == 2 then -2 * (kern d1 - kern d2)
    else -2 * (kern d1 + kern d2)

private lemma sumSeamEvenCoeff_eq (kern : Nat → Int) (t k : Nat) :
    ∀ (eList : List (Nat × Int)) (acc : Int),
      (sumSeamEvenCoeff kern t k eList acc : ℝ) =
        (acc : ℝ) + (eList.map fun (j, wNet) => (wNet : ℝ) * (seamCoeffSingle kern t k j : ℝ)).sum
  | [], acc => by simp [sumSeamEvenCoeff]
  | (j, wNet) :: rest, acc => by
      simp only [sumSeamEvenCoeff, List.map_cons, List.sum_cons]
      rw [sumSeamEvenCoeff_eq kern t k rest]
      simp only [seamCoeffSingle, Int.cast_add, Int.cast_mul]; ring

private noncomputable def seamEvenTermAt (D : NormDensity) (kern : Nat → Int) (t k : Nat)
    (eList : List (Nat × Int)) : ℝ :=
  200 * (sumSeamEvenCoeff kern t k eList 0 : ℝ) * fieldVal D t (2 * (k : Int))

private lemma emitP2SeamEvenAll_eval (D : NormDensity) (eA3 eC3 eS3 eA5 eC5 eS5 : List (Nat × Int)) :
    ∀ (k : Nat), k ≤ 208 → ∀ (st : Acc), st.WF →
      (emitP2SeamEvenAll eA3 eC3 eS3 eA5 eC5 eS5 k st).WF ∧
      evalAcc (varVal D) (emitP2SeamEvenAll eA3 eC3 eS3 eA5 eC5 eS5 k st) =
        evalAcc (varVal D) st +
          ∑ m ∈ Finset.range (k + 1),
            (seamEvenTermAt D seamKernel3Fast 0 m eA3 +
             seamEvenTermAt D seamKernel3Fast 1 m eC3 +
             seamEvenTermAt D seamKernel3Fast 2 m eS3 +
             seamEvenTermAt D seamKernel5Fast 0 m eA5 +
             seamEvenTermAt D seamKernel5Fast 1 m eC5 +
             seamEvenTermAt D seamKernel5Fast 2 m eS5)
  | 0, _, st, hwf => by
      unfold emitP2SeamEvenAll; dsimp only
      set cA := sumSeamEvenCoeff seamKernel3Fast 0 0 eA3 0 + sumSeamEvenCoeff seamKernel5Fast 0 0 eA5 0
      set cC := sumSeamEvenCoeff seamKernel3Fast 1 0 eC3 0 + sumSeamEvenCoeff seamKernel5Fast 1 0 eC5 0
      set c0 := 200 * (cA + cC)
      refine ⟨by split_ifs; exact hwf; exact addConst_wf hwf _, ?_⟩
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, seamEvenTermAt, Nat.cast_zero, mul_zero, fieldVal_zero]
      simp only [show ((0 : Nat) == 2) = false by decide, show ((1 : Nat) == 2) = false by decide,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one]
      by_cases h0 : (c0 == 0) = true
      · simp only [h0, ↓reduceIte]
        have hc0 : (c0 : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
        dsimp only [c0, cA, cC] at hc0; push_cast at hc0
        linarith
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, evalAcc_addConst]
        dsimp only [c0, cA, cC]; push_cast; ring
  | k + 1, hk, st, hwf => by
      unfold emitP2SeamEvenAll
      set kk := k + 1
      set cA := sumSeamEvenCoeff seamKernel3Fast 0 kk eA3 0 + sumSeamEvenCoeff seamKernel5Fast 0 kk eA5 0
      set cC := sumSeamEvenCoeff seamKernel3Fast 1 kk eC3 0 + sumSeamEvenCoeff seamKernel5Fast 1 kk eC5 0
      set cS := sumSeamEvenCoeff seamKernel3Fast 2 kk eS3 0 + sumSeamEvenCoeff seamKernel5Fast 2 kk eS5 0
      set wa := 200 * (cA + cC)
      set wb := 200 * (cA - cC)
      set ws := 400 * cS
      set ak := fc false kk; set bk := fc true kk
      set st1 := if wa == 0 then st else addMono st 0 0 ak ak wa
      set st2 := if wb == 0 then st1 else addMono st1 0 0 bk bk wb
      set st3 := if ws == 0 then st2 else addMono st2 0 0 ak bk ws
      have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addMono_wf hwf _ _ _ _ _
      have hwf2 : st2.WF := by dsimp only [st2]; split_ifs; exact hwf1; exact addMono_wf hwf1 _ _ _ _ _
      have hwf3 : st3.WF := by dsimp only [st3]; split_ifs; exact hwf2; exact addMono_wf hwf2 _ _ _ _ _
      have hvm_aa : validMono4 0 0 ak ak := Or.inl ⟨rfl, rfl, validFac_fc_le false hk, validFac_fc_le false hk⟩
      have hvm_bb : validMono4 0 0 bk bk := Or.inl ⟨rfl, rfl, validFac_fc_le true hk, validFac_fc_le true hk⟩
      have hvm_ab : validMono4 0 0 ak bk := Or.inl ⟨rfl, rfl, validFac_fc_le false hk, validFac_fc_le true hk⟩
      have hfa : facVal D ak = aMom D.h kk := facVal_fc_a D (by omega) hk
      have hfb : facVal D bk = bMom D.h kk := facVal_fc_b D (by omega)
      have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st + (wa : ℝ) * (aMom D.h kk * aMom D.h kk) := by
        dsimp only [st1]; split_ifs with h
        · have h0 : (wa : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
          rw [h0, zero_mul, add_zero]
        · rw [evalAcc_addMono D hwf hvm_aa wa, facVal_zero, hfa]; ring
      have he2 : evalAcc (varVal D) st2 = evalAcc (varVal D) st1 + (wb : ℝ) * (bMom D.h kk * bMom D.h kk) := by
        dsimp only [st2]; split_ifs with h
        · have h0 : (wb : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
          rw [h0, zero_mul, add_zero]
        · rw [evalAcc_addMono D hwf1 hvm_bb wb, facVal_zero, hfb]; ring
      have he3 : evalAcc (varVal D) st3 = evalAcc (varVal D) st2 + (ws : ℝ) * (aMom D.h kk * bMom D.h kk) := by
        dsimp only [st3]; split_ifs with h
        · have h0 : (ws : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h
          rw [h0, zero_mul, add_zero]
        · rw [evalAcc_addMono D hwf2 hvm_ab ws, facVal_zero, hfa, hfb]; ring
      obtain ⟨hwfOut, heOut⟩ := emitP2SeamEvenAll_eval D eA3 eC3 eS3 eA5 eC5 eS5 k (by omega) st3 hwf3
      refine ⟨hwfOut, ?_⟩
      rw [heOut, he3, he2, he1]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [seamEvenTermAt, fieldVal, AHalf_two_mul, CHalf_two_mul, SHalf_two_mul]
      dsimp only [wa, wb, ws, cA, cC, cS, kk]; push_cast; ring

private lemma sum_seamEvenTermAt_eq (D : NormDensity) (kern : Nat → Int) (F t : Nat) (ht : t < 3)
    (eList : List (Nat × Int)) :
    ∑ m ∈ Finset.range (F + 1), seamEvenTermAt D kern t m eList =
      (eList.map fun (j, wNet) => -200 * (wNet : ℝ) * seamEvenVal D kern F t j).sum := by
  have hsingle : ∀ j : Nat,
      ∑ m ∈ Finset.range (F + 1), (seamCoeffSingle kern t m j : ℝ) * fieldVal D t (2 * (m : Int)) =
        -seamEvenVal D kern F t j := by
    intro j
    rw [Finset.sum_range_succ']
    unfold seamEvenVal
    rw [sum_Icc_neg_eq _ F, mul_add, Finset.mul_sum]
    have h0 : (seamCoeffSingle kern t 0 j : ℝ) * fieldVal D t (2 * ((0 : Nat) : Int)) =
        -(2 * ((kern ((0 : Int) - (j : Int)).natAbs : ℝ) * fieldVal D t (2 * 0))) := by
      simp only [seamCoeffSingle, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, mul_zero,
        zero_sub, Int.natAbs_neg, Int.natAbs_natCast, fieldVal_zero]
      by_cases ht2 : t = 2
      · subst ht2; simp
      · have ht2b : (t == 2) = false := beq_false_of_ne ht2
        simp [ht2b]
    rw [add_comm, h0]
    have hrest : ∑ k ∈ Finset.range F,
          (seamCoeffSingle kern t (k + 1) j : ℝ) * fieldVal D t (2 * ((k + 1 : Nat) : Int)) =
        -(∑ k ∈ Finset.range F, 2 *
          ((kern (((k + 1 : Nat) : Int) - (j : Int)).natAbs : ℝ) * fieldVal D t (2 * ((k + 1 : Nat) : Int)) +
           (kern (-((k + 1 : Nat) : Int) - (j : Int)).natAbs : ℝ) * fieldVal D t (2 * -((k + 1 : Nat) : Int)))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd1 : (((k + 1 : Nat) : Int) - (j : Int)).natAbs = if k + 1 ≥ j then (k + 1) - j else j - (k + 1) := by
        split_ifs <;> omega
      have hd2 : (-((k + 1 : Nat) : Int) - (j : Int)).natAbs = (k + 1) + j := by omega
      have hneg : fieldVal D t (2 * -((k + 1 : Nat) : Int)) =
          if t == 2 then -fieldVal D t (2 * ((k + 1 : Nat) : Int)) else fieldVal D t (2 * ((k + 1 : Nat) : Int)) := by
        rw [show 2 * -((k + 1 : Nat) : Int) = -(2 * ((k + 1 : Nat) : Int)) by ring, fieldVal_neg]
      rw [hd1, hd2, hneg]
      simp only [seamCoeffSingle, show ((k + 1 == 0) = false) by simp, Bool.false_eq_true, ↓reduceIte]
      by_cases ht2 : t = 2
      · subst ht2; simp; ring
      · have ht2b : (t == 2) = false := beq_false_of_ne ht2
        simp [ht2b]; ring
    rw [hrest]; ring
  induction eList with
  | nil => simp [seamEvenTermAt, sumSeamEvenCoeff]
  | cons hd tl ih =>
      rcases hd with ⟨j, wNet⟩
      simp only [List.map_cons, List.sum_cons, ← ih]
      have hsplit : ∀ m ∈ Finset.range (F + 1),
          seamEvenTermAt D kern t m ((j, wNet) :: tl) =
            200 * (wNet : ℝ) * ((seamCoeffSingle kern t m j : ℝ) * fieldVal D t (2 * (m : Int))) +
            seamEvenTermAt D kern t m tl := by
        intro m _
        simp only [seamEvenTermAt, sumSeamEvenCoeff_eq, List.map_cons, List.sum_cons, Int.cast_zero, zero_add]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsingle j]; ring

private lemma evalEvenList_eq_fast (D : NormDensity) (is5 : Bool) {F t : Nat}
    (hF : F ≤ 208) (eList : List (Nat × Int))
    (he : ∀ p ∈ eList, p.1 ≤ if is5 then 7 else 8) :
    (eList.map fun (j, wNet) =>
      -200 * (wNet : ℝ) * seamEvenVal D (if is5 then seamKernel5Fast else seamKernel3Fast) F t j).sum =
    evalEvenList D is5 F t eList := by
  unfold evalEvenList; dsimp only
  congr 1
  refine List.map_congr_left fun ⟨j, wNet⟩ hmem => ?_
  have hj := he (j, wNet) hmem; dsimp only at hj
  have hs : seamEvenVal D (if is5 then seamKernel5Fast else seamKernel3Fast) F t j =
      seamEvenVal D (if is5 then seamKernel5 else seamKernel3) F t j := by
    unfold seamEvenVal; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    cases is5
    · simp only [Bool.false_eq_true, ↓reduceIte] at hj ⊢
      rw [seamKernel3Fast_eq (by omega)]
    · simp only [↓reduceIte] at hj ⊢
      rw [seamKernel5Fast_eq (by omega)]
  dsimp only; rw [hs]

/-! ## Section 4: Half-Integer Bessel & 2x2 Gram Soundness -/

lemma emitP2Bessel_sound (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100) (wB : Nat) :
    (emitP2Bessel wB (.empty, 0)).WF ∧ 0 ≤ evalAcc (varVal D) (emitP2Bessel wB (.empty, 0)) := by
  have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
  unfold emitP2Bessel
  by_cases hw : (wB == 0) = true
  · simp only [hw, ↓reduceIte]; exact ⟨hempty, by simp [evalAcc, evalTrieGo]⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ (n : Nat), n ≤ 10 → ∀ (s : Acc), s.WF →
        (emitP2Bessel.go wB n s).WF ∧
        evalAcc (varVal D) (emitP2Bessel.go wB n s) =
          evalAcc (varVal D) s - 400 * (wB : ℝ) * (LSCALE : ℝ) *
            ∑ k ∈ Finset.range n, VHalf D (2 * (k : Int) + 1) := by
      intro n; induction n with
      | zero => intro _ s hs; exact ⟨hs, by simp [emitP2Bessel.go]⟩
      | succ n ih =>
          intro hn s hs
          simp only [emitP2Bessel.go]
          have hs' : (addHalf s 3 n (-400 * (wB : Int) * LSCALE)).WF := addHalf_wf hs _ _ _
          obtain ⟨hwfOut, heOut⟩ := ih (by omega) _ hs'
          refine ⟨hwfOut, ?_⟩
          rw [heOut, evalAcc_addHalf D hs (by omega) (by omega), halfVal_eq_fieldVal,
              Finset.sum_range_succ]
          simp only [fieldVal]; push_cast; ring
    have hst1_wf : (addConst (.empty, 0) (200 * (wB : Int) * (144 * 100000000000000))).WF :=
      addConst_wf hempty _
    obtain ⟨hwf, heval⟩ := hgo 10 (le_refl 10) _ hst1_wf
    refine ⟨hwf, ?_⟩
    rw [heval, evalAcc_addConst]
    simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add]
    have hbess := half_bessel_10_le_Omega D
    have hscale : ((200 * (wB : Int) * (144 * 100000000000000) : Int) : ℝ) =
        200 * (wB : ℝ) * (LSCALE : ℝ) * (144 / 100 : ℝ) := by
      push_cast; norm_num [LSCALE]; ring
    rw [hscale]
    have hcoeff : 0 ≤ 200 * (wB : ℝ) * (LSCALE : ℝ) := by
      have hL : (0 : ℝ) ≤ (LSCALE : ℝ) := by norm_num [LSCALE]
      positivity
    have hdiff : 0 ≤ (144 / 100 : ℝ) - 2 * ∑ k ∈ Finset.range 10, VHalf D (2 * (k : Int) + 1) := by
      linarith
    have hfact : 200 * (wB : ℝ) * (LSCALE : ℝ) * (144 / 100 : ℝ) -
        400 * (wB : ℝ) * (LSCALE : ℝ) * ∑ k ∈ Finset.range 10, VHalf D (2 * (k : Int) + 1) =
        (200 * (wB : ℝ) * (LSCALE : ℝ)) *
          ((144 / 100 : ℝ) - 2 * ∑ k ∈ Finset.range 10, VHalf D (2 * (k : Int) + 1)) := by ring
    rw [hfact]; exact mul_nonneg hcoeff hdiff

lemma emitP2Gram2Loop_sound (D : NormDensity) :
    ∀ (idx : Nat) (rows : List (List Int × List Int)) (st : Acc) {stOut : Acc},
      st.WF →
      emitP2Gram2Loop idx rows st = some stOut →
      stOut.WF ∧ evalAcc (varVal D) st ≤ evalAcc (varVal D) stOut
  | 10, [], st, stOut, hwf, h => by
      simp only [emitP2Gram2Loop, Option.some.injEq] at h; subst h; exact ⟨hwf, le_rfl⟩
  | idx, (r0, r1) :: rest, st, stOut, hwf, h => by
      simp only [emitP2Gram2Loop] at h
      by_cases hcond : (idx < 10 && r0.length == r1.length) = true
      · simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨hidx, hlen⟩ := hcond
        set g00 := dotList r0 r0
        set g01 := 2 * dotList r0 r1
        set g11 := dotList r1 r1
        set st1 := if g00 == 0 then st else addConst st (200 * LSCALE * g00)
        set st2 := if g01 == 0 then st1 else addHalf st1 0 idx (200 * LSCALE * g01)
        set st3 := if g11 == 0 then st2 else addHalf st2 3 idx (200 * LSCALE * g11)
        have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hwf; exact addConst_wf hwf _
        have hwf2 : st2.WF := by dsimp only [st2]; split_ifs; exact hwf1; exact addHalf_wf hwf1 _ _ _
        have hwf3 : st3.WF := by dsimp only [st3]; split_ifs; exact hwf2; exact addHalf_wf hwf2 _ _ _
        have he1 : evalAcc (varVal D) st1 = evalAcc (varVal D) st + 200 * (LSCALE : ℝ) * (g00 : ℝ) := by
          dsimp only [st1]; split_ifs with h0
          · have hg : (g00 : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            rw [hg, mul_zero, add_zero]
          · rw [evalAcc_addConst]; push_cast; ring
        have he2 : evalAcc (varVal D) st2 =
            evalAcc (varVal D) st1 + 200 * (LSCALE : ℝ) * (g01 : ℝ) * AHalf D (2 * (idx : Int) + 1) := by
          dsimp only [st2]; split_ifs with h0
          · have hg : (g01 : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            rw [hg, mul_zero, zero_mul, add_zero]
          · rw [evalAcc_addHalf D hwf1 (by omega) hidx, halfVal_eq_fieldVal]
            simp only [fieldVal]; push_cast; ring
        have he3 : evalAcc (varVal D) st3 =
            evalAcc (varVal D) st2 + 200 * (LSCALE : ℝ) * (g11 : ℝ) * VHalf D (2 * (idx : Int) + 1) := by
          dsimp only [st3]; split_ifs with h0
          · have hg : (g11 : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            rw [hg, mul_zero, zero_mul, add_zero]
          · rw [evalAcc_addHalf D hwf2 (by omega) hidx, halfVal_eq_fieldVal]
            simp only [fieldVal]; push_cast; ring
        have hstep_ge : evalAcc (varVal D) st ≤ evalAcc (varVal D) st3 := by
          rw [he3, he2, he1]
          have hd00 : (g00 : ℝ) = ∑ c ∈ Finset.range r0.length, (r0.getD c 0 : ℝ) ^ 2 := by
            dsimp only [g00]; rw [dotList_eq_sum_int r0 r0 rfl rfl]; push_cast
            refine Finset.sum_congr rfl fun c _ => by ring
          have hd01 : (g01 : ℝ) = 2 * ∑ c ∈ Finset.range r0.length, (r0.getD c 0 : ℝ) * (r1.getD c 0 : ℝ) := by
            dsimp only [g01]; rw [dotList_eq_sum_int r0 r1 rfl hlen.symm]; push_cast; rfl
          have hd11 : (g11 : ℝ) = ∑ c ∈ Finset.range r0.length, (r1.getD c 0 : ℝ) ^ 2 := by
            dsimp only [g11]; rw [dotList_eq_sum_int r1 r1 hlen.symm hlen.symm]; push_cast
            refine Finset.sum_congr rfl fun c _ => by ring
          have hsum_nn : 0 ≤ (g00 : ℝ) + (g01 : ℝ) * AHalf D (2 * (idx : Int) + 1) +
              (g11 : ℝ) * VHalf D (2 * (idx : Int) + 1) := by
            rw [hd00, hd01, hd11, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
                ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_nonneg fun c _ => ?_
            have ho := outer2_AHalf_VHalf_nonneg D (2 * (idx : Int) + 1) (r0.getD c 0 : ℝ) (r1.getD c 0 : ℝ)
            linarith
          have hL : (0 : ℝ) ≤ 200 * (LSCALE : ℝ) := by norm_num [LSCALE]
          nlinarith
        obtain ⟨hwfOut, heOut⟩ := emitP2Gram2Loop_sound D (idx + 1) rest st3 hwf3 h
        exact ⟨hwfOut, le_trans hstep_ge heOut⟩
      · simp [hcond] at h
  | 0, [], _, _, _, h | 1, [], _, _, _, h | 2, [], _, _, _, h | 3, [], _, _, _, h | 4, [], _, _, _, h
  | 5, [], _, _, _, h | 6, [], _, _, _, h | 7, [], _, _, _, h | 8, [], _, _, _, h | 9, [], _, _, _, h
  | _ + 11, [], _, _, _, h => by simp [emitP2Gram2Loop] at h

/-! ## Section 5: Paired Toeplitz PSD Blocks (`emitP2ToepBlock`) -/

noncomputable def toepFunc (D : NormDensity) (kind : Nat) (m : Int) (im : Bool) : ℝ :=
  match kind with
  | 0 => evalR_round D m im
  | 1 => evalCosine_round D m im
  | _ => evalAuto_round D m im

private lemma sincRat_neg (m : Int) : sincRat (-m) = sincRat m := by
  unfold sincRat
  by_cases hm : m = 0
  · subst hm; simp
  · have h1 : ((-m == 0) = false) := beq_false_of_ne (by omega)
    have h2 : ((m == 0) = false) := beq_false_of_ne hm
    simp [h1, h2]

private lemma sincM_neg (m : Int) : sincM (-m) = sincM m := by
  unfold sincM; rw [sincRat_neg]

private lemma sincMSq_neg (m : Int) : sincMSq (-m) = sincMSq m := by
  unfold sincMSq; rw [sincRat_neg]

private lemma sincM2Neg_neg (m : Int) : sincM2Neg (-m) = sincM2Neg m := by
  unfold sincM2Neg; rw [sincRat_neg]

private lemma toepFunc_neg (D : NormDensity) (kind : Nat) (m : Int) :
    toepFunc D kind (-m) false = toepFunc D kind m false ∧
    toepFunc D kind (-m) true = -toepFunc D kind m true := by
  cases kind with
  | zero =>
      simp only [toepFunc, evalR_round, Bool.false_eq_true, ↓reduceIte, sincM_neg, CHalf_neg, SHalf_neg]
      exact ⟨trivial, by ring⟩
  | succ k1 =>
    cases k1 with
    | zero =>
        simp only [toepFunc, evalCosine_round, evalR_round, Bool.false_eq_true, ↓reduceIte]
        have h1 : -m + 1 = -(m - 1) := by ring
        have h2 : -m - 1 = -(m + 1) := by ring
        rw [h1, h2, sincM_neg, sincM_neg, CHalf_neg, CHalf_neg, SHalf_neg, SHalf_neg]
        exact ⟨by ring, by ring⟩
    | succ _ =>
        simp only [toepFunc, evalAuto_round, Bool.false_eq_true, ↓reduceIte,
          VHalf_neg, sincMSq_neg, sincM2Neg_neg, CHalf_neg]
        exact ⟨trivial, by ring⟩

private lemma emitP2ToepLag_eval (D : NormDensity) (kind : Nat) {m : Int}
    (hm : m.natAbs ≤ if kind = 1 then 18 else 19) (wRe wIm : Int) {st : Acc} (hwf : st.WF) :
    (emitP2ToepLag kind m wRe wIm st).WF ∧
    evalAcc (varVal D) (emitP2ToepLag kind m wRe wIm st) =
      evalAcc (varVal D) st +
        200 * ((wRe : ℝ) * toepFunc D kind m false + (wIm : ℝ) * toepFunc D kind m true) := by
  unfold emitP2ToepLag
  by_cases hboth : (wRe == 0 && wIm == 0) = true
  · simp only [hboth, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at hboth
    rcases hboth with ⟨rfl, rfl⟩
    exact ⟨hwf, by simp⟩
  · simp only [hboth, Bool.false_eq_true, ↓reduceIte]
    cases kind with
    | zero =>
        simp only [show (0 : Nat) ≠ 1 by omega, ↓reduceIte] at hm
        simp only [beq_self_eq_true, ↓reduceIte]
        set st1 := if wRe == 0 then st else
          emitFieldUnit 1 m (-200 * wRe * LSCALE) (addConst st (200 * wRe * sincMFast m))
        have hwf1 : st1.WF := by
          dsimp only [st1]; split_ifs; exact hwf; exact emitFieldUnit_wf _ _ _ (addConst_wf hwf _)
        have hwf2 : (if wIm == 0 then st1 else emitFieldUnit 2 m (-200 * wIm * LSCALE) st1).WF := by
          split_ifs; exact hwf1; exact emitFieldUnit_wf _ _ _ hwf1
        refine ⟨hwf2, ?_⟩
        have he1 : evalAcc (varVal D) st1 =
            evalAcc (varVal D) st + 200 * (wRe : ℝ) * ((sincM m : ℝ) - (LSCALE : ℝ) * CHalf D m) := by
          dsimp only [st1]; split_ifs with h0
          · have h : wRe = 0 := beq_iff_eq.mp h0; subst h; simp
          · rw [emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ (addConst_wf hwf _),
                evalAcc_addConst, sincMFast_eq (by omega)]
            simp only [fieldVal]; push_cast; ring
        split_ifs with h0
        · have h : wIm = 0 := beq_iff_eq.mp h0; subst h
          rw [he1]; simp [toepFunc, evalR_round]; ring
        · rw [emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ hwf1, he1]
          simp only [toepFunc, evalR_round, Bool.false_eq_true, ↓reduceIte, fieldVal]; push_cast; ring
    | succ k1 =>
      cases k1 with
      | zero =>
          simp only [↓reduceIte] at hm
          simp only [show ((1 : Nat) == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          set st1 := if wRe == 0 then st else
            emitFieldUnit 1 (m - 1) (-200 * wRe * LSCALE)
              (emitFieldUnit 1 (m + 1) (-200 * wRe * LSCALE)
                (addConst st (200 * wRe * (sincMFast (m + 1) + sincMFast (m - 1)))))
          have hwf1 : st1.WF := by
            dsimp only [st1]; split_ifs; exact hwf
            exact emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (addConst_wf hwf _))
          have hwf2 : (if wIm == 0 then st1 else
              emitFieldUnit 2 (m - 1) (-200 * wIm * LSCALE)
                (emitFieldUnit 2 (m + 1) (-200 * wIm * LSCALE) st1)).WF := by
            split_ifs; exact hwf1; exact emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ hwf1)
          refine ⟨hwf2, ?_⟩
          have he1 : evalAcc (varVal D) st1 =
              evalAcc (varVal D) st + 200 * (wRe : ℝ) * evalCosine_round D m false := by
            dsimp only [st1]; split_ifs with h0
            · have h : wRe = 0 := beq_iff_eq.mp h0; subst h; simp
            · rw [emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (addConst_wf hwf _)),
                  emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ (addConst_wf hwf _),
                  evalAcc_addConst, sincMFast_eq (by omega), sincMFast_eq (by omega)]
              simp only [evalCosine_round, evalR_round, Bool.false_eq_true, ↓reduceIte, fieldVal]
              push_cast; ring
          split_ifs with h0
          · have h : wIm = 0 := beq_iff_eq.mp h0; subst h
            rw [he1]; simp [toepFunc]; ring
          · rw [emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ hwf1),
                emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ hwf1, he1]
            simp only [toepFunc, evalCosine_round, evalR_round, ↓reduceIte, fieldVal]; push_cast; ring
      | succ k2 =>
          simp only [show k2 + 2 ≠ 1 by omega, ↓reduceIte] at hm
          have hne0 : ((k2 + 2 == 0) = false) := beq_false_of_ne (by omega)
          have hne1 : ((k2 + 2 == 1) = false) := beq_false_of_ne (by omega)
          simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h0
          · have h : wRe = 0 := beq_iff_eq.mp h0; subst h
            exact ⟨hwf, by simp [toepFunc, evalAuto_round]⟩
          · refine ⟨emitFieldUnit_wf _ _ _ (emitFieldUnit_wf _ _ _ (addConst_wf hwf _)), ?_⟩
            rw [emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ (emitFieldUnit_wf _ _ _ (addConst_wf hwf _)),
                emitFieldUnit_eval D (by omega) (by omega) (fun _ => by omega) _ (addConst_wf hwf _),
                evalAcc_addConst, sincMSqFast_eq (by omega), sincM2NegFast_eq (by omega)]
            simp only [toepFunc, evalAuto_round, Bool.false_eq_true, ↓reduceIte, fieldVal]
            push_cast; ring

noncomputable def evalLagList (func : Int → Bool → ℝ) (lags : List (Int × Int × Int)) : ℝ :=
  (lags.map fun (d, wRe, wIm) => (wRe : ℝ) * func d false + (wIm : ℝ) * func d true).sum

private lemma foldl_emitP2ToepLag_eval (D : NormDensity) (kind : Nat) :
    ∀ (lags : List (Int × Int × Int)) (st : Acc),
      st.WF →
      (∀ x ∈ lags, x.1.natAbs ≤ if kind = 1 then 18 else 19) →
      (lags.foldl (fun s (d, wRe, wIm) => emitP2ToepLag kind d wRe wIm s) st).WF ∧
      evalAcc (varVal D) (lags.foldl (fun s (d, wRe, wIm) => emitP2ToepLag kind d wRe wIm s) st) =
        evalAcc (varVal D) st + 200 * evalLagList (toepFunc D kind) lags
  | [], st, hwf, _ => ⟨hwf, by simp [evalLagList]⟩
  | (d, wRe, wIm) :: rest, st, hwf, hbd => by
      have hd := hbd (d, wRe, wIm) (by simp); dsimp only at hd
      obtain ⟨hwf1, he1⟩ := emitP2ToepLag_eval D kind hd wRe wIm hwf
      obtain ⟨hwf2, he2⟩ := foldl_emitP2ToepLag_eval D kind rest _ hwf1 (fun x hx => hbd x (by simp [hx]))
      refine ⟨hwf2, ?_⟩
      simp only [List.foldl_cons]
      rw [he2, he1]; simp only [evalLagList, List.map_cons, List.sum_cons]; ring

private lemma addLagAssoc_eval (func : Int → Bool → ℝ) (lim : Nat) (d r i : Int) (hd : d.natAbs ≤ lim) :
    ∀ (acc : List (Int × Int × Int)),
      (∀ x ∈ acc, x.1.natAbs ≤ lim) →
      (∀ x ∈ addLagAssoc d r i acc, x.1.natAbs ≤ lim) ∧
      evalLagList func (addLagAssoc d r i acc) =
        (r : ℝ) * func d false + (i : ℝ) * func d true + evalLagList func acc
  | [], _ => ⟨fun x hx => by simp only [addLagAssoc, List.mem_singleton] at hx; subst hx; exact hd,
              by simp [addLagAssoc, evalLagList]⟩
  | (d', r', i') :: rest, hacc => by
      have hd' := hacc (d', r', i') (by simp); dsimp only at hd'
      have hrest : ∀ x ∈ rest, x.1.natAbs ≤ lim := fun x hx => hacc x (by simp [hx])
      unfold addLagAssoc
      by_cases h : (d == d') = true
      · simp only [h, ↓reduceIte]
        have hdd : d = d' := beq_iff_eq.mp h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact hd'; exact hrest x hx
        · subst hdd; simp only [evalLagList, List.map_cons, List.sum_cons, Int.cast_add]; ring
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hbdR, heR⟩ := addLagAssoc_eval func lim d r i hd rest hrest
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx; exact hd'; exact hbdR x hx
        · simp only [evalLagList, List.map_cons, List.sum_cons] at heR ⊢; linarith

private lemma collapseLags_eval (func : Int → Bool → ℝ) (lim : Nat) :
    ∀ (raw acc : List (Int × Int × Int)),
      (∀ x ∈ raw, x.1.natAbs ≤ lim) →
      (∀ x ∈ acc, x.1.natAbs ≤ lim) →
      (∀ x ∈ collapseLags raw acc, x.1.natAbs ≤ lim) ∧
      evalLagList func (collapseLags raw acc) = evalLagList func raw + evalLagList func acc
  | [], acc, _, hacc => ⟨hacc, by simp [collapseLags, evalLagList]⟩
  | (d, r, i) :: rest, acc, hraw, hacc => by
      have hd := hraw (d, r, i) (by simp); dsimp only at hd
      obtain ⟨hbd1, he1⟩ := addLagAssoc_eval func lim d r i hd acc hacc
      obtain ⟨hbd2, he2⟩ := collapseLags_eval func lim rest _ (fun x hx => hraw x (by simp [hx])) hbd1
      refine ⟨hbd2, ?_⟩
      simp only [collapseLags]
      rw [he2, he1]; simp only [evalLagList, List.map_cons, List.sum_cons]; ring

private lemma pair_mem_le {i m : Nat} (hi : i ≤ m) :
    ∀ x ∈ pair i m, x.1 ≤ m := by
  unfold pair; dsimp only
  split_ifs <;> intro x hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl; exact hi
  · rcases hx with rfl | rfl; exact hi; omega
  · rcases hx with rfl | rfl; exact hi; omega

private lemma accumPairLags_inner_eval (func : Int → Bool → ℝ) (g : Int) (lim r : Nat) (x y : Int)
    (hr : r ≤ lim) :
    ∀ (l2 : List (Nat × Int × Int)) (acc : List (Int × Int × Int)),
      (∀ z ∈ l2, z.1 ≤ lim) → (∀ z ∈ acc, z.1.natAbs ≤ lim) →
      (∀ z ∈ l2.foldl (fun acc (s, a, b) =>
        let d : Int := (s : Int) - (r : Int)
        let cRe := g * (x * a + y * b)
        let cIm := g * (x * b - y * a)
        if cRe == 0 && cIm == 0 then acc else (d, cRe, cIm) :: acc) acc, z.1.natAbs ≤ lim) ∧
      evalLagList func (l2.foldl (fun acc (s, a, b) =>
        let d : Int := (s : Int) - (r : Int)
        let cRe := g * (x * a + y * b)
        let cIm := g * (x * b - y * a)
        if cRe == 0 && cIm == 0 then acc else (d, cRe, cIm) :: acc) acc) =
        evalLagList func acc + (g : ℝ) *
          (l2.map fun (s, a, b) =>
            ((x * a + y * b : Int) : ℝ) * func ((s : Int) - (r : Int)) false +
            ((x * b - y * a : Int) : ℝ) * func ((s : Int) - (r : Int)) true).sum
  | [], acc, _, hacc => ⟨hacc, by simp⟩
  | (s, a, b) :: rest, acc, hl2, hacc => by
      have hs := hl2 (s, a, b) (by simp); dsimp only at hs
      have hrest : ∀ z ∈ rest, z.1 ≤ lim := fun z hz => hl2 z (by simp [hz])
      set d : Int := (s : Int) - (r : Int)
      set cRe : Int := g * (x * a + y * b)
      set cIm : Int := g * (x * b - y * a)
      set acc' := if cRe == 0 && cIm == 0 then acc else (d, cRe, cIm) :: acc
      have hacc' : ∀ z ∈ acc', z.1.natAbs ≤ lim := by
        dsimp only [acc']; split_ifs
        · exact hacc
        · intro z hz; rcases List.mem_cons.mp hz with rfl | hz
          · dsimp only [d]; omega
          · exact hacc z hz
      have heacc' : evalLagList func acc' =
          evalLagList func acc + (g : ℝ) * (((x * a + y * b : Int) : ℝ) * func d false +
            ((x * b - y * a : Int) : ℝ) * func d true) := by
        dsimp only [acc']; split_ifs with h0
        · simp only [Bool.and_eq_true, beq_iff_eq] at h0
          have h1 : (cRe : ℝ) = 0 := by exact_mod_cast h0.1
          have h2 : (cIm : ℝ) = 0 := by exact_mod_cast h0.2
          dsimp only [cRe, cIm] at h1 h2; push_cast at h1 h2 ⊢
          linear_combination -h1 * func d false - h2 * func d true
        · simp only [evalLagList, List.map_cons, List.sum_cons, cRe, cIm, Int.cast_mul]; ring
      obtain ⟨hbdR, heR⟩ := accumPairLags_inner_eval func g lim r x y hr rest acc' hrest hacc'
      refine ⟨hbdR, ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [heR, heacc']; ring

private lemma accumPairLags_eval (func : Int → Bool → ℝ) (g : Int) {n i j : Nat}
    (hi : i < n) (hj : j < n) (lags : List (Int × Int × Int))
    (hlags : ∀ z ∈ lags, z.1.natAbs ≤ n - 1) :
    (∀ z ∈ accumPairLags g n i j lags, z.1.natAbs ≤ n - 1) ∧
    evalLagList func (accumPairLags g n i j lags) =
      evalLagList func lags + (g : ℝ) * evalPairedRaw func n i j := by
  have houter : ∀ (l1 l2 : List (Nat × Int × Int)) (acc : List (Int × Int × Int)),
      (∀ z ∈ l1, z.1 ≤ n - 1) → (∀ z ∈ l2, z.1 ≤ n - 1) → (∀ z ∈ acc, z.1.natAbs ≤ n - 1) →
      (∀ z ∈ l1.foldl (fun acc (r, x, y) =>
        l2.foldl (fun acc (s, a, b) =>
          let d : Int := (s : Int) - (r : Int)
          let cRe := g * (x * a + y * b)
          let cIm := g * (x * b - y * a)
          if cRe == 0 && cIm == 0 then acc else (d, cRe, cIm) :: acc) acc) acc, z.1.natAbs ≤ n - 1) ∧
      evalLagList func (l1.foldl (fun acc (r, x, y) =>
        l2.foldl (fun acc (s, a, b) =>
          let d : Int := (s : Int) - (r : Int)
          let cRe := g * (x * a + y * b)
          let cIm := g * (x * b - y * a)
          if cRe == 0 && cIm == 0 then acc else (d, cRe, cIm) :: acc) acc) acc) =
        evalLagList func acc + (g : ℝ) * evalPairedLoop func l1 l2 := by
    intro l1; induction l1 with
    | nil => intro l2 acc _ _ hacc; exact ⟨hacc, by simp [evalPairedLoop]⟩
    | cons hd tl ih =>
        rcases hd with ⟨r, x, y⟩
        intro l2 acc hl1 hl2 hacc
        have hr := hl1 (r, x, y) (by simp); dsimp only at hr
        obtain ⟨hbd1, he1⟩ := accumPairLags_inner_eval func g (n - 1) r x y hr l2 acc hl2 hacc
        obtain ⟨hbd2, he2⟩ := ih l2 _ (fun z hz => hl1 z (by simp [hz])) hl2 hbd1
        refine ⟨hbd2, ?_⟩
        simp only [List.foldl_cons, evalPairedLoop, List.map_cons, List.sum_cons] at he2 ⊢
        rw [he2, he1]; ring
  exact houter (pair i (n - 1)) (pair j (n - 1)) lags
    (pair_mem_le (by omega)) (pair_mem_le (by omega)) hlags

private lemma evalPairedLoop_symm (func : Int → Bool → ℝ)
    (heven : ∀ m : Int, func (-m) false = func m false)
    (hodd : ∀ m : Int, func (-m) true = -func m true) :
    ∀ (l1 l2 : List (Nat × Int × Int)),
      evalPairedLoop func l2 l1 = evalPairedLoop func l1 l2 := by
  intro l1; induction l1 with
  | nil => intro l2; simp [evalPairedLoop]
  | cons hd tl ih =>
      rcases hd with ⟨r, x, y⟩
      intro l2
      have hmap : ∀ l : List (Nat × Int × Int),
          (l.map fun (s, a, b) =>
            (((a * x + b * y : Int) : ℝ) * func ((r : Int) - (s : Int)) false +
             ((a * y - b * x : Int) : ℝ) * func ((r : Int) - (s : Int)) true) +
            (tl.map fun (r', x', y') =>
              ((a * x' + b * y' : Int) : ℝ) * func ((r' : Int) - (s : Int)) false +
              ((a * y' - b * x' : Int) : ℝ) * func ((r' : Int) - (s : Int)) true).sum).sum =
          (l.map fun (s, a, b) =>
            ((x * a + y * b : Int) : ℝ) * func ((s : Int) - (r : Int)) false +
            ((x * b - y * a : Int) : ℝ) * func ((s : Int) - (r : Int)) true).sum +
          evalPairedLoop func l tl := by
        intro l; induction l with
        | nil => simp [evalPairedLoop]
        | cons h2 t2 ih2 =>
            rcases h2 with ⟨s, a, b⟩
            simp only [List.map_cons, List.sum_cons, evalPairedLoop] at ih2 ⊢
            rw [ih2]
            have hneg : (r : Int) - (s : Int) = -((s : Int) - (r : Int)) := by ring
            rw [hneg, heven, hodd]
            push_cast; ring
      simp only [evalPairedLoop, List.map_cons, List.sum_cons]
      rw [hmap l2, ih l2]; rfl

private lemma evalPairedRaw_symm (D : NormDensity) (kind n i j : Nat) :
    evalPairedRaw (toepFunc D kind) n j i = evalPairedRaw (toepFunc D kind) n i j :=
  evalPairedLoop_symm (toepFunc D kind) (fun m => (toepFunc_neg D kind m).1)
    (fun m => (toepFunc_neg D kind m).2) (pair i (n - 1)) (pair j (n - 1))

private lemma emitP2ToepBlock_inner_eval (D : NormDensity) (kind n rk i : Nat) (hi : i < n)
    (ri : List Int) (hri : ri.length = rk) :
    ∀ (j : Nat) (rs : List (List Int)) (ls : List (Int × Int × Int)),
      j + rs.length = n → (∀ r ∈ rs, r.length = rk) → (∀ z ∈ ls, z.1.natAbs ≤ n - 1) →
      (∀ z ∈ emitP2ToepBlock.outer.inner n i ri j rs ls, z.1.natAbs ≤ n - 1) ∧
      evalLagList (toepFunc D kind) (emitP2ToepBlock.outer.inner n i ri j rs ls) =
        evalLagList (toepFunc D kind) ls +
          2 * ∑ c ∈ Finset.range rk, ∑ k ∈ Finset.range rs.length,
            (ri.getD c 0 : ℝ) * ((rs.getD k []).getD c 0 : ℝ) *
              evalPairedRaw (toepFunc D kind) n i (j + k)
  | _, [], ls, _, _, hls => ⟨hls, by simp [emitP2ToepBlock.outer.inner]⟩
  | j, rj :: rs, ls, hlen, hrs, hls => by
      simp only [List.length_cons] at hlen
      have hrj : rj.length = rk := hrs rj (by simp)
      have hrs' : ∀ r ∈ rs, r.length = rk := fun r hr => hrs r (by simp [hr])
      set gij := 2 * dotList ri rj
      set ls' := if gij == 0 then ls else accumPairLags gij n i j ls
      have hacc := accumPairLags_eval (toepFunc D kind) gij hi (by omega : j < n) ls hls
      have hls' : ∀ z ∈ ls', z.1.natAbs ≤ n - 1 := by
        dsimp only [ls']; split_ifs; exact hls; exact hacc.1
      have hels' : evalLagList (toepFunc D kind) ls' =
          evalLagList (toepFunc D kind) ls + (gij : ℝ) * evalPairedRaw (toepFunc D kind) n i j := by
        dsimp only [ls']; split_ifs with h0
        · have hg : (gij : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
          rw [hg, zero_mul, add_zero]
        · exact hacc.2
      obtain ⟨hbdR, heR⟩ := emitP2ToepBlock_inner_eval D kind n rk i hi ri hri (j + 1) rs ls' (by omega) hrs' hls'
      refine ⟨hbdR, ?_⟩
      simp only [emitP2ToepBlock.outer.inner, List.length_cons]
      rw [heR, hels']
      have hdot : (gij : ℝ) = 2 * ∑ c ∈ Finset.range rk, (ri.getD c 0 : ℝ) * (rj.getD c 0 : ℝ) := by
        dsimp only [gij]; rw [dotList_eq_sum_int ri rj hri hrj]; push_cast; rfl
      rw [hdot]
      have hstep : ∀ c ∈ Finset.range rk,
          ∑ k ∈ Finset.range (rs.length + 1),
            (ri.getD c 0 : ℝ) * (((rj :: rs).getD k []).getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (j + k) =
          (ri.getD c 0 : ℝ) * (rj.getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i j +
          ∑ k ∈ Finset.range rs.length,
            (ri.getD c 0 : ℝ) * ((rs.getD k []).getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (j + 1 + k) := by
        intro c _
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun k _ => by congr 1; congr 1; omega
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

private lemma emitP2ToepBlock_outer_eval (D : NormDensity) (kind n rk : Nat) :
    ∀ (i : Nat) (rows : List (List Int)) (diagSum : Int) (lags : List (Int × Int × Int)),
      i + rows.length = n → (∀ r ∈ rows, r.length = rk) → (∀ z ∈ lags, z.1.natAbs ≤ n - 1) →
      let res := emitP2ToepBlock.outer n i rows diagSum lags
      (∀ z ∈ res.2, z.1.natAbs ≤ n - 1) ∧
      (res.1 : ℝ) = (diagSum : ℝ) + ∑ c ∈ Finset.range rk, ∑ k ∈ Finset.range rows.length,
        ((rows.getD k []).getD c 0 : ℝ) ^ 2 ∧
      evalLagList (toepFunc D kind) res.2 = evalLagList (toepFunc D kind) lags +
        ∑ c ∈ Finset.range rk, ∑ k1 ∈ Finset.range rows.length, ∑ k2 ∈ Finset.range rows.length,
          ((rows.getD k1 []).getD c 0 : ℝ) * ((rows.getD k2 []).getD c 0 : ℝ) *
            evalPairedRaw (toepFunc D kind) n (i + k1) (i + k2)
  | _, [], diagSum, lags, _, _, hlags => ⟨hlags, by simp [emitP2ToepBlock.outer], by simp [emitP2ToepBlock.outer]⟩
  | i, ri :: rest, diagSum, lags, hlen, hrows, hlags => by
      simp only [List.length_cons] at hlen
      have hri : ri.length = rk := hrows ri (by simp)
      have hrest : ∀ r ∈ rest, r.length = rk := fun r hr => hrows r (by simp [hr])
      set gii := dotList ri ri
      set diagSum' := diagSum + gii
      set lags' := if gii == 0 then lags else accumPairLags gii n i i lags
      have hacc := accumPairLags_eval (toepFunc D kind) gii (by omega : i < n) (by omega : i < n) lags hlags
      have hlags' : ∀ z ∈ lags', z.1.natAbs ≤ n - 1 := by
        dsimp only [lags']; split_ifs; exact hlags; exact hacc.1
      have helags' : evalLagList (toepFunc D kind) lags' =
          evalLagList (toepFunc D kind) lags + (gii : ℝ) * evalPairedRaw (toepFunc D kind) n i i := by
        dsimp only [lags']; split_ifs with h0
        · have hg : (gii : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
          rw [hg, zero_mul, add_zero]
        · exact hacc.2
      obtain ⟨hbdIn, heIn⟩ := emitP2ToepBlock_inner_eval D kind n rk i (by omega) ri hri (i + 1) rest lags' (by omega) hrest hlags'
      obtain ⟨hbdOut, hdiagOut, heOut⟩ := emitP2ToepBlock_outer_eval D kind n rk (i + 1) rest diagSum'
        (emitP2ToepBlock.outer.inner n i ri (i + 1) rest lags') (by omega) hrest hbdIn
      refine ⟨hbdOut, ?_, ?_⟩
      · simp only [emitP2ToepBlock.outer, List.length_cons] at hdiagOut ⊢
        rw [hdiagOut]
        have hdot : (gii : ℝ) = ∑ c ∈ Finset.range rk, (ri.getD c 0 : ℝ) ^ 2 := by
          dsimp only [gii]; rw [dotList_eq_sum_int ri ri hri hri]; push_cast
          refine Finset.sum_congr rfl fun c _ => by ring
        have hstep : ∀ c ∈ Finset.range rk,
            ∑ k ∈ Finset.range (rest.length + 1), (((ri :: rest).getD k []).getD c 0 : ℝ) ^ 2 =
            (ri.getD c 0 : ℝ) ^ 2 + ∑ k ∈ Finset.range rest.length, ((rest.getD k []).getD c 0 : ℝ) ^ 2 := by
          intro c _; rw [Finset.sum_range_succ']; simp only [List.getD_cons_zero, List.getD_cons_succ]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        dsimp only [diagSum']; rw [Int.cast_add, hdot]; ring
      · simp only [emitP2ToepBlock.outer, List.length_cons] at heOut ⊢
        rw [heOut, heIn, helags']
        have hdot : (gii : ℝ) = ∑ c ∈ Finset.range rk, (ri.getD c 0 : ℝ) * (ri.getD c 0 : ℝ) := by
          dsimp only [gii]; rw [dotList_eq_sum_int ri ri hri hri]; push_cast; rfl
        rw [hdot, Finset.sum_mul]
        have hsplit : ∀ c ∈ Finset.range rk,
            ∑ k1 ∈ Finset.range (rest.length + 1), ∑ k2 ∈ Finset.range (rest.length + 1),
              (((ri :: rest).getD k1 []).getD c 0 : ℝ) * (((ri :: rest).getD k2 []).getD c 0 : ℝ) *
                evalPairedRaw (toepFunc D kind) n (i + k1) (i + k2) =
            (ri.getD c 0 : ℝ) * (ri.getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i i +
            2 * ∑ k ∈ Finset.range rest.length,
              (ri.getD c 0 : ℝ) * ((rest.getD k []).getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (i + 1 + k) +
            ∑ k1 ∈ Finset.range rest.length, ∑ k2 ∈ Finset.range rest.length,
              ((rest.getD k1 []).getD c 0 : ℝ) * ((rest.getD k2 []).getD c 0 : ℝ) *
                evalPairedRaw (toepFunc D kind) n (i + 1 + k1) (i + 1 + k2) := by
          intro c _
          rw [Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
          rw [Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
          have hinner1 : ∀ k1 ∈ Finset.range rest.length,
              ∑ k2 ∈ Finset.range (rest.length + 1),
                ((rest.getD k1 []).getD c 0 : ℝ) * (((ri :: rest).getD k2 []).getD c 0 : ℝ) *
                  evalPairedRaw (toepFunc D kind) n (i + (k1 + 1)) (i + k2) =
              ((rest.getD k1 []).getD c 0 : ℝ) * (ri.getD c 0 : ℝ) *
                  evalPairedRaw (toepFunc D kind) n i (i + 1 + k1) +
              ∑ k2 ∈ Finset.range rest.length,
                ((rest.getD k1 []).getD c 0 : ℝ) * ((rest.getD k2 []).getD c 0 : ℝ) *
                  evalPairedRaw (toepFunc D kind) n (i + 1 + k1) (i + 1 + k2) := by
            intro k1 _
            rw [Finset.sum_range_succ']
            simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
            rw [evalPairedRaw_symm D kind n i (i + (k1 + 1)),
                show i + (k1 + 1) = i + 1 + k1 by omega, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun k2 _ => by rw [show i + (k2 + 1) = i + 1 + k2 by omega]
          rw [Finset.sum_congr rfl hinner1, Finset.sum_add_distrib]
          have hrow0 : ∑ k ∈ Finset.range rest.length,
                (ri.getD c 0 : ℝ) * ((rest.getD k []).getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (i + (k + 1)) =
              ∑ k ∈ Finset.range rest.length,
                (ri.getD c 0 : ℝ) * ((rest.getD k []).getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (i + 1 + k) :=
            Finset.sum_congr rfl fun k _ => by rw [show i + (k + 1) = i + 1 + k by omega]
          have hcol0 : ∑ k ∈ Finset.range rest.length,
                ((rest.getD k []).getD c 0 : ℝ) * (ri.getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (i + 1 + k) =
              ∑ k ∈ Finset.range rest.length,
                (ri.getD c 0 : ℝ) * ((rest.getD k []).getD c 0 : ℝ) * evalPairedRaw (toepFunc D kind) n i (i + 1 + k) :=
            Finset.sum_congr rfl fun k _ => by ring
          rw [hrow0, hcol0]; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

lemma emitP2ToepBlock_sound (D : NormDensity) (hΩ : D.Ω ≤ 144 / 100)
    {kind n : Nat} (hkn : (kind = 0 ∧ n = 20) ∨ (kind = 1 ∧ n = 19) ∨ (kind = 2 ∧ n = 20))
    {rows : List (List Int)} {stOut : Acc}
    (h : emitP2ToepBlock kind n rows (.empty, 0) = some stOut) :
    stOut.WF ∧ 0 ≤ evalAcc (varVal D) stOut := by
  have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
  unfold emitP2ToepBlock at h
  by_cases hlen : (rows.length != n) = true
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    have hlenEq : rows.length = n := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen; exact hlen
    cases rows with
    | nil => cases h
    | cons r0 rs =>
        dsimp only at h
        set rk := r0.length
        by_cases hall : (r0 :: rs).all (fun r => r.length == rk) = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          have hallEq : ∀ r ∈ r0 :: rs, r.length = rk := by
            simp only [List.all_eq_true, beq_iff_eq] at hall; exact hall
          by_cases hrk0 : (rk == 0) = true
          · simp only [hrk0, ↓reduceIte, Option.some.injEq] at h
            subst h; exact ⟨hempty, by simp [evalAcc, evalTrieGo]⟩
          · simp only [hrk0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            have hlim : n - 1 = if kind = 1 then 18 else 19 := by rcases hkn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
            obtain ⟨hbdRaw, hdiag, heRaw⟩ := emitP2ToepBlock_outer_eval D kind n rk 0 (r0 :: rs) 0 []
              (by omega) hallEq (fun _ hx => by cases hx)
            obtain ⟨hbdCol, heCol⟩ := collapseLags_eval (toepFunc D kind) (n - 1)
              (emitP2ToepBlock.outer n 0 (r0 :: rs) 0 []).2 [] hbdRaw (fun _ hx => by cases hx)
            set diagSum := (emitP2ToepBlock.outer n 0 (r0 :: rs) 0 []).1
            set st1 : Acc := if diagSum == 0 then (.empty, 0) else addConst (.empty, 0) (200 * diagSum * 1000000)
            have hwf1 : st1.WF := by dsimp only [st1]; split_ifs; exact hempty; exact addConst_wf hempty _
            have he1 : evalAcc (varVal D) st1 = 200 * (diagSum : ℝ) * 1000000 := by
              dsimp only [st1]; split_ifs with h0
              · have hd : (diagSum : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
                simp [hd, evalAcc, evalTrieGo]
              · rw [evalAcc_addConst]; simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add]; push_cast; ring
            obtain ⟨hwfOut, heOut⟩ := foldl_emitP2ToepLag_eval D kind
              (collapseLags (emitP2ToepBlock.outer n 0 (r0 :: rs) 0 []).2 []) st1 hwf1
              (fun x hx => hlim ▸ hbdCol x hx)
            refine ⟨hwfOut, ?_⟩
            rw [heOut, he1, heCol, heRaw, hdiag]
            simp only [evalLagList, List.map_nil, List.sum_nil, add_zero, zero_add, Int.cast_zero, hlenEq]
            have hfact : 200 * (∑ c ∈ Finset.range rk, ∑ k ∈ Finset.range n,
                  (((r0 :: rs).getD k []).getD c 0 : ℝ) ^ 2) * 1000000 +
                200 * ∑ c ∈ Finset.range rk, ∑ k1 ∈ Finset.range n, ∑ k2 ∈ Finset.range n,
                  (((r0 :: rs).getD k1 []).getD c 0 : ℝ) * (((r0 :: rs).getD k2 []).getD c 0 : ℝ) *
                    evalPairedRaw (toepFunc D kind) n k1 k2 =
                200 * ∑ c ∈ Finset.range rk,
                  (∑ k ∈ Finset.range n, (((r0 :: rs).getD k []).getD c 0 : ℝ) ^ 2 * 1000000 +
                   ∑ k1 ∈ Finset.range n, ∑ k2 ∈ Finset.range n,
                     (((r0 :: rs).getD k1 []).getD c 0 : ℝ) * (((r0 :: rs).getD k2 []).getD c 0 : ℝ) *
                       evalPairedRaw (toepFunc D kind) n k1 k2) := by
              rw [Finset.sum_add_distrib, mul_add]
              congr 1
              rw [mul_assoc, Finset.sum_mul]
              congr 1; refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
            rw [hfact]
            refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => ?_)
            let u : Nat → ℝ := fun k => (((r0 :: rs).getD k []).getD c 0 : ℝ)
            rcases hkn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [← sum_evalPairedEntry]; exact pairedEntry_R_nonneg D hΩ u
            · rw [← sum_evalPairedEntry]; exact pairedEntry_Cos_nonneg D hΩ u
            · rw [← sum_evalPairedEntry]; exact pairedEntry_Auto_nonneg D hΩ u
        · simp [hall] at h

/-! ## Section 6: Top-Level `runP2Buckets_sound` and `checkP2EqB_sound` -/

theorem runP2Buckets_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {p : P2Cert} {b : BucketsAcc} (h : runP2Buckets p = some b) :
    0 ≤ evalBucketsAcc (varVal D) b := by
  unfold runP2Buckets at h
  by_cases hcond : (15 ≤ p.K && p.K ≤ 21 && validP2F p.F && p.nnWeights.length == 159) = true
  · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨hK1, hK2⟩, hF⟩, _⟩ := hcond
    change Option.bind _ _ = some b at h
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ws1, bSamp⟩, hSamp, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ws2, stSeam3Odd, eA3, eC3, eS3⟩, hS3, h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨⟨ws3, stSeam5Odd, eA5, eC5, eS5⟩, hS5, h⟩
    dsimp only at h
    cases ws3 with
    | nil => simp [bind, Option.bind] at h
    | cons wB restB =>
      cases restB with
      | cons _ _ => simp [bind, Option.bind] at h
      | nil =>
        dsimp only [bind, Option.bind] at h
        rcases Option.bind_eq_some_iff.mp h with ⟨stG2, hG2, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨stR, hR, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨stCos, hCos, h⟩
        rcases Option.bind_eq_some_iff.mp h with ⟨stAuto, hAuto, hFin⟩
        simp only [Option.some.injEq] at hFin; subst hFin
        have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
        have hbSampNN : 0 ≤ evalBucketsAcc (varVal D) bSamp :=
          emitP2SamplingLoop_sound D hK1 hK2 10 (le_refl 10) p.nnWeights [] (by simp) hSamp
        obtain ⟨hwS3, heA3, heC3, heS3, hgeS3⟩ := emitP2SeamGroup_sound D false hF 9 (by simp) ws1 (.empty, 0)
          [] [] [] hempty (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) hS3
        obtain ⟨hwS5, heA5, heC5, heS5, hgeS5⟩ := emitP2SeamGroup_sound D true hF 8 (by simp) ws2 (.empty, 0)
          [] [] [] hempty (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) hS5
        have hF208 : p.F ≤ 208 := (validP2F_mem hF).2.1
        set stSeamEven := emitP2SeamEvenAll eA3 eC3 eS3 eA5 eC5 eS5 p.F (.empty, 0)
        obtain ⟨hwEven, heEven⟩ := emitP2SeamEvenAll_eval D eA3 eC3 eS3 eA5 eC5 eS5 p.F hF208 (.empty, 0) hempty
        have hSeamNN : 0 ≤ evalAcc (varVal D) stSeam3Odd + evalAcc (varVal D) stSeam5Odd + evalAcc (varVal D) stSeamEven := by
          have hNil : ∀ is5 t, evalEvenList D is5 p.F t [] = 0 := fun _ _ => by simp [evalEvenList]
          have hEmp : evalAcc (varVal D) (.empty, 0) = 0 := by simp [evalAcc, evalTrieGo]
          rw [heEven, hEmp, zero_add]
          rw [hEmp, hNil, hNil, hNil, zero_add, add_zero, add_zero] at hgeS3 hgeS5
          simp only [Finset.sum_add_distrib,
            sum_seamEvenTermAt_eq D seamKernel3Fast p.F 0 (by omega),
            sum_seamEvenTermAt_eq D seamKernel3Fast p.F 1 (by omega),
            sum_seamEvenTermAt_eq D seamKernel3Fast p.F 2 (by omega),
            sum_seamEvenTermAt_eq D seamKernel5Fast p.F 0 (by omega),
            sum_seamEvenTermAt_eq D seamKernel5Fast p.F 1 (by omega),
            sum_seamEvenTermAt_eq D seamKernel5Fast p.F 2 (by omega)]
          have hA3 := evalEvenList_eq_fast D false (t := 0) hF208 eA3 heA3
          have hC3 := evalEvenList_eq_fast D false (t := 1) hF208 eC3 heC3
          have hS3' := evalEvenList_eq_fast D false (t := 2) hF208 eS3 heS3
          have hA5 := evalEvenList_eq_fast D true (t := 0) hF208 eA5 heA5
          have hC5 := evalEvenList_eq_fast D true (t := 1) hF208 eC5 heC5
          have hS5' := evalEvenList_eq_fast D true (t := 2) hF208 eS5 heS5
          simp only [Bool.false_eq_true, ↓reduceIte] at hA3 hC3 hS3' hA5 hC5 hS5'
          rw [hA3, hC3, hS3', hA5, hC5, hS5']
          linarith
        set stBessel := emitP2Bessel wB (.empty, 0)
        obtain ⟨hwBess, hBessNN⟩ := emitP2Bessel_sound D hΩ wB
        obtain ⟨hwG2, hG2Ge⟩ := emitP2Gram2Loop_sound D 0 p.gram2 (.empty, 0) hempty hG2
        have hG2NN : 0 ≤ evalAcc (varVal D) stG2 := by simpa [evalAcc, evalTrieGo] using hG2Ge
        obtain ⟨hwR, hRNN⟩ := emitP2ToepBlock_sound D hΩ (Or.inl ⟨rfl, rfl⟩) hR
        obtain ⟨hwCos, hCosNN⟩ := emitP2ToepBlock_sound D hΩ (Or.inr (Or.inl ⟨rfl, rfl⟩)) hCos
        obtain ⟨hwAuto, hAutoNN⟩ := emitP2ToepBlock_sound D hΩ (Or.inr (Or.inr ⟨rfl, rfl⟩)) hAuto
        set stRest := mergeAccs [stSeam3Odd, stSeam5Odd, stSeamEven, stBessel, stG2, stR, stCos, stAuto]
        obtain ⟨_, hmRest⟩ := mergeAccs_sound (varVal D)
          [stSeam3Odd, stSeam5Odd, stSeamEven, stBessel, stG2, stR, stCos, stAuto] (by
            intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        rw [mergeBucketsAcc_eval]
        have hstRestEq : evalBucketsAcc (varVal D) (stRest.1.toBuckets16, stRest.2) =
            evalAcc (varVal D) stRest := by
          simp [evalBucketsAcc, evalBuckets_toBuckets16, evalAcc]
        rw [hstRestEq, hmRest]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
  · simp [hcond] at h

theorem checkP2EqB_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {p : P2Cert} {negB : BucketsAcc} (h : checkP2EqB p negB = true) :
    evalBucketsAcc (varVal D) negB ≤ 0 := by
  unfold checkP2EqB at h
  cases hrun : runP2Buckets p with
  | none => rw [hrun] at h; cases h
  | some b =>
      rw [hrun] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hge := runP2Buckets_sound hΩ hrun
      have hb := eqNegBuckets_sound (varVal D) b.1 negB.1 h.1
      have hc : (b.2 : ℝ) + (negB.2 : ℝ) = 0 := by exact_mod_cast h.2
      unfold evalBucketsAcc at hge ⊢; linarith

end C1aLower.A1.M345

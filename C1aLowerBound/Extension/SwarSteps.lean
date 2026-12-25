/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345SwarSound.lean at 484d092. Modified for loss propagation.
-/
module
public import C1aLowerBound.Extension.SwarBase

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath

noncomputable section
def vecCost (blk n : Nat) (v : List Int × List Int) : ℝ :=
  charge blk * ∑ j ∈ range n, ((v.1.getD j 0 : ℝ)^2 + (v.2.getD j 0 : ℝ)^2)

lemma sumNN {α : Type} (l : List α) (a b : α → ℝ)
    (h : ∀ v ∈ l, 0 ≤ a v + b v) : 0 ≤ (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith only [h x (by simp), ih (fun v hv => h v (by simp [hv]))]

def matCost (D : NormDensity) (blk n : Nat) (z : List (Nat × List (List Int × List Int))) (t : Nat) :=
  charge blk * ∑ j ∈ range n, (coeff D false j (sliceMode t z)^2 + coeff D true j (sliceMode t z)^2)
lemma wToepSWAR_sound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000) {blk n : Nat} (hblk : blk ≤ 2)
    {wTerms : List (Nat × Nat × Int)} {mult : Int} (hwNN : 0 ≤ (mult : ℝ) * evalWTerms D wTerms)
    (hbd : if blk == 1 then n ≤ 208 else n ≤ 209)
    (hwValid : (∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
      ((if blk == 1 then n ≤ 21 else n ≤ 22) ∧ ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true))
    {vecs : List (List Int × List Int)} (hlenV : vecs.length ≤ 50)
    (hvecs : ∀ v ∈ vecs, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) :
    let st := emitToepWeighted (.empty, 0) blk (sumAutocorrSWAR n vecs) wTerms mult
    st.WF ∧ 0 ≤ evalAcc (varVal D) st + (mult : ℝ) * evalWTerms D wTerms * (vecs.map (vecCost blk n)).sum := by
  have hlen : (sumAutocorrSWAR n vecs).length = n := sumAutocorrSWAR_length n vecs
  unfold emitToepWeighted
  obtain ⟨hwf, he⟩ := emitToepWeightedLoop_eval D hblk wTerms mult 0 (sumAutocorrSWAR n vecs) (.empty, 0) empty_acc_wf
    (by rw [Nat.zero_add, hlen]; exact hbd) (by rw [Nat.zero_add, hlen]; exact hwValid)
  refine ⟨hwf, ?_⟩
  rw [he, hlen]; simp only [Nat.zero_add, evalAcc, evalTrieGo, Int.cast_zero, add_zero, zero_add]
  have hn250 : n ≤ 250 := by split_ifs at hbd <;> omega
  have hsum_eq : ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
      ((((sumAutocorrSWAR n vecs).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
       (((sumAutocorrSWAR n vecs).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) =
      (vecs.map fun v => ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
        ((((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
         (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum := by
    have hpt : ∀ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
        ((((sumAutocorrSWAR n vecs).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
         (((sumAutocorrSWAR n vecs).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) =
        (vecs.map fun v => (if d == 0 then (1 : ℝ) else 2) *
          ((((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
           (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum := by
      intro d hd
      obtain ⟨hr, hi⟩ := sumAutocorrSWAR_getD_real hn250 (by omega) hvecs (mem_range.mp hd)
      rw [hr, hi]
      have hlin : ∀ (l : List (List Int × List Int)),
          (if d == 0 then (1 : ℝ) else 2) *
            ((l.map fun v => (((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ)).sum * blkMomRe D blk (d : Int) +
             (l.map fun v => (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ)).sum * blkMomIm D blk (d : Int)) =
          (l.map fun v => (if d == 0 then (1 : ℝ) else 2) *
            ((((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
             (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum := by
        intro l; induction l with
        | nil => simp
        | cons v vs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      exact hlin vecs
    rw [sum_congr rfl hpt]
    have hsw : ∀ (l : List (List Int × List Int)),
        (∑ d ∈ range n, (l.map fun v => (if d == 0 then (1 : ℝ) else 2) *
          ((((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
           (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum) =
        (l.map fun v => ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
          ((((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
           (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum := by
      intro l; induction l with
      | nil => simp
      | cons v vs ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    exact hsw vecs
  rw [hsum_eq]

  rw [← mul_add]
  refine mul_nonneg hwNN (sumNN _ _ _ fun v hvmem => ?_)
  have hv := hvecs v hvmem
  rw [autocorr_sum_eq_integral D blk hv.1 hv.2.1]
  have hi := integral_loss hΩ blk (f := fun x => poly1DRe v.1 v.2 n x ^ 2 + poly1DIm v.1 v.2 n x ^ 2)
    (by unfold poly1DRe poly1DIm; fun_prop) (fun x => by positivity)
  rw [vector_energy] at hi
  unfold vecCost
  linarith only [hi]
lemma emitMatToepFastLoop_sound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000) {blk n K : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (hK : K ≤ 100) {mult : Int} (hmult : 0 ≤ mult)
    {z : List (Nat × List (List Int × List Int))}
    (hz : ∀ t ∈ z, smallFac t.1 = true ∧ t.2.length = K ∧
      ∀ v ∈ t.2, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) :
    let st := emitMatToepFastLoop blk n mult z (.empty, 0)
    st.WF ∧ 0 ≤ evalAcc (varVal D) st + (mult : ℝ) * ∑ t ∈ range K, matCost D blk n z t := by
  obtain ⟨hwf, he⟩ := emitMatToepFastLoop_eval_sum D hblk hn hK mult z (.empty, 0) empty_acc_wf hz
  refine ⟨hwf, ?_⟩
  have hz0 : evalAcc (varVal D) (.empty, 0) = 0 := by simp [evalAcc, evalTrieGo]
  rw [he, hz0, zero_add]
  rw [← mul_add, ← sum_add_distrib]
  refine mul_nonneg (by exact_mod_cast hmult) (sum_nonneg fun t ht => ?_)
  have hlt : t < K := mem_range.mp ht
  have hslice : ∀ x ∈ sliceMode t z, smallFac x.1 = true ∧ x.2.1.length = n ∧ x.2.2.length = n := by
    intro x hx; simp only [sliceMode, List.mem_map] at hx
    rcases hx with ⟨⟨b, v⟩, hbv, rfl⟩
    have h := hz (b, v) hbv; dsimp only at h
    have hm := h.2.2 _ (getD_mem_of_lt (xs := v) (by rw [h.2.1]; exact hlt) ([], []))
    exact ⟨h.1, hm.1, hm.2.1⟩
  obtain ⟨_, he1⟩ := emitMatToepOne_eval D hblk hn 1 (sliceMode t z) (.empty, 0) empty_acc_wf hslice
  rw [he1, hz0, zero_add, Int.cast_one, one_mul]

  have hi := emitMatToepOne_finite hΩ hblk hn (by decide : (0 : Int) ≤ 1) hslice empty_acc_wf
  rw [he1, hz0, zero_add, Int.cast_one, one_mul] at hi
  unfold matCost
  simpa using hi.2
lemma runCertFast_st0_sound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    (c : M345Cert) {st0 st1 st2 st3 st4 : Acc}
    (h0 : foldOpt (fun st (k, y) =>
      if 1 ≤ k && k ≤ 21 then
        let ak := fc false k; let bk := fc true k; let s := M200S2 * y
        some (addMono (addMono (addMono (addVMono st k 0 0 s)
          ak ak ak ak (-s)) ak ak bk bk (-2 * s)) bk bk bk bk (-s))
      else none) c.zeroParseval (.empty, 0) = some st0)
    (h1 : foldOpt stepScalar c.scalars st0 = some st1)
    (h2 : foldOpt (fun st (k, al, be, ga) =>
      if 1 ≤ k && k ≤ 208 && 0 ≤ al && be * be + ga * ga ≤ al * al then
        let ak := fc false k; let bk := fc true k
        let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
        some (addMono (addMono (addVMono (addConst st (sal + sbe)) k 0 0 (sal - sbe))
          0 0 ak ak (2 * sga)) 0 0 bk bk (2 * sga))
      else none) c.soc3 st1 = some st2)
    (h3 : foldOpt (fun st (r, k, al, be, ga) =>
      if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 && 0 ≤ al && be * be + ga * ga ≤ al * al then
        let br := fc true r; let ak := fc false k; let bk := fc true k
        let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
        some (addMono (addMono (addMono (addVMono st k br br (sal + sbe))
          0 0 br br (sal - sbe)) br br ak ak (2 * sga)) br br bk bk (2 * sga))
      else none) c.soc3Z st2 = some st3)
    (h4 : foldOpt (fun st (r, k, al, be, ga) =>
      if 1 ≤ r && r ≤ 21 && 1 ≤ k && k ≤ 21 && 0 ≤ al && be * be + ga * ga ≤ al * al then
        let ar := fc false r; let ak := fc false k; let bk := fc true k
        let sal := M200S2 * al; let sbe := M200S2 * be; let sga := M200S2 * ga
        some (addMono (addMono (addMono (addVMono st k ar ar (sal + sbe))
          0 0 ar ar (sal - sbe)) ar ar ak ak (2 * sga)) ar ar bk bk (2 * sga))
      else none) c.soc3U st3 = some st4) :
    st4.WF ∧ 0 ≤ evalAcc (varVal D) st4 + (c.scalars.map (scalarLoss D)).sum := by
  have hM200 : (0 : ℝ) ≤ (M200S2 : ℝ) := by norm_num [M200S2, BSCALE2]
  have hz0 : evalAcc (varVal D) (.empty, 0) = 0 := by simp [evalAcc, evalTrieGo]
  obtain ⟨hw0, he0⟩ := foldOpt_sound (varVal D) _ c.zeroParseval (.empty, 0) st0 empty_acc_wf (by
    intro s ⟨k, y⟩ s' hs _ hstep
    dsimp only at hstep; split_ifs at hstep with hk
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [Option.some.injEq] at hstep; subst hstep
      have hak := smallFac_fc_a hk.1 hk.2; have hbk := smallFac_fc_b hk.1 hk.2
      have hw1 := addVMono_wf hs k 0 0 (M200S2 * y)
      have hw2 := addMono_wf hw1 (fc false k) (fc false k) (fc false k) (fc false k) (-(M200S2 * y))
      have hw3 := addMono_wf hw2 (fc false k) (fc false k) (fc true k) (fc true k) (-2 * (M200S2 * y))
      refine ⟨addMono_wf hw3 _ _ _ _ _, ?_⟩
      rw [evalAcc_addMono D hw3 (Or.inr (Or.inr ⟨hbk, hbk, hbk, hbk⟩)),
          evalAcc_addMono D hw2 (Or.inr (Or.inr ⟨hak, hak, hbk, hbk⟩)),
          evalAcc_addMono D hw1 (Or.inr (Or.inr ⟨hak, hak, hak, hak⟩)),
          evalAcc_addVMono D hs (Or.inl ⟨rfl, rfl, by omega⟩),
          facVal_zero, facVal_fc_a D hk.1 (by omega), facVal_fc_b D hk.1]
      push_cast; linarith) h0
  obtain ⟨hw1, he1⟩ := foldScalar_loss hΩ c.scalars hw0 h1
  obtain ⟨hw2, he2⟩ := foldOpt_sound (varVal D) _ c.soc3 st1 st2 hw1 (by
    intro s ⟨k, al, be, ga⟩ s' hs _ hstep
    dsimp only at hstep; split_ifs at hstep with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hk1, hk144⟩, hal⟩, hcone⟩
      simp only [Option.some.injEq] at hstep; subst hstep
      have hak := validFac_fc_a hk1 hk144; have hbk := validFac_fc_b hk1 hk144
      have hwc := addConst_wf hs (M200S2 * al + M200S2 * be)
      have hwv := addVMono_wf hwc k 0 0 (M200S2 * al - M200S2 * be)
      have hwa := addMono_wf hwv 0 0 (fc false k) (fc false k) (2 * (M200S2 * ga))
      refine ⟨addMono_wf hwa _ _ _ _ _, ?_⟩
      rw [evalAcc_addMono D hwa (Or.inl ⟨rfl, rfl, hbk, hbk⟩),
          evalAcc_addMono D hwv (Or.inl ⟨rfl, rfl, hak, hak⟩),
          evalAcc_addVMono D hwc (Or.inl ⟨rfl, rfl, hk144⟩), evalAcc_addConst,
          facVal_zero, facVal_fc_a D hk1 hk144, facVal_fc_b D hk1]
      have hal' : (0 : ℝ) ≤ (al : ℝ) := by exact_mod_cast hal
      have hcone' : (be : ℝ) ^ 2 + (ga : ℝ) ^ 2 ≤ (al : ℝ) ^ 2 := by
        have h' : ((be * be + ga * ga : Int) : ℝ) ≤ ((al * al : Int) : ℝ) := by exact_mod_cast hcone
        push_cast at h'; linarith
      have hq := mul_nonneg hM200 (soc3_quad_nonneg (r2 := aMom D.h k ^ 2 + bMom D.h k ^ 2) hal' hcone')
      push_cast; linarith) h2
  obtain ⟨hw3, he3⟩ := foldOpt_sound (varVal D) _ c.soc3Z st2 st3 hw2 (by
    intro s ⟨r, k, al, be, ga⟩ s' hs _ hstep
    dsimp only at hstep; split_ifs at hstep with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hr1, hr15⟩, hk1⟩, hk15⟩, hal⟩, hcone⟩
      simp only [Option.some.injEq] at hstep; subst hstep
      have hbr := smallFac_fc_b hr1 hr15; have hak := smallFac_fc_a hk1 hk15; have hbk := smallFac_fc_b hk1 hk15
      have hwv := addVMono_wf hs k (fc true r) (fc true r) (M200S2 * al + M200S2 * be)
      have hwc := addMono_wf hwv 0 0 (fc true r) (fc true r) (M200S2 * al - M200S2 * be)
      have hwa := addMono_wf hwc (fc true r) (fc true r) (fc false k) (fc false k) (2 * (M200S2 * ga))
      refine ⟨addMono_wf hwa _ _ _ _ _, ?_⟩
      rw [evalAcc_addMono D hwa (Or.inr (Or.inr ⟨hbr, hbr, hbk, hbk⟩)),
          evalAcc_addMono D hwc (Or.inr (Or.inr ⟨hbr, hbr, hak, hak⟩)),
          evalAcc_addMono D hwv (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, hbr, hbr⟩)),
          evalAcc_addVMono D hs (Or.inr ⟨hk15, hbr, hbr⟩),
          facVal_zero, facVal_fc_a D hk1 (by omega), facVal_fc_b D hk1, facVal_fc_b D hr1]
      have hal' : (0 : ℝ) ≤ (al : ℝ) := by exact_mod_cast hal
      have hcone' : (-(be : ℝ)) ^ 2 + (ga : ℝ) ^ 2 ≤ (al : ℝ) ^ 2 := by
        have h' : ((be * be + ga * ga : Int) : ℝ) ≤ ((al * al : Int) : ℝ) := by exact_mod_cast hcone
        push_cast at h'; linarith
      have hq := mul_nonneg hM200 (mul_nonneg (sq_nonneg (bMom D.h r))
        (soc3_quad_nonneg (r2 := aMom D.h k ^ 2 + bMom D.h k ^ 2) hal' hcone'))
      push_cast; nlinarith) h3
  obtain ⟨hw4, he4⟩ := foldOpt_sound (varVal D) _ c.soc3U st3 st4 hw3 (by
    intro s ⟨r, k, al, be, ga⟩ s' hs _ hstep
    dsimp only at hstep; split_ifs at hstep with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hr1, hr15⟩, hk1⟩, hk15⟩, hal⟩, hcone⟩
      simp only [Option.some.injEq] at hstep; subst hstep
      have har := smallFac_fc_a hr1 hr15; have hak := smallFac_fc_a hk1 hk15; have hbk := smallFac_fc_b hk1 hk15
      have hwv := addVMono_wf hs k (fc false r) (fc false r) (M200S2 * al + M200S2 * be)
      have hwc := addMono_wf hwv 0 0 (fc false r) (fc false r) (M200S2 * al - M200S2 * be)
      have hwa := addMono_wf hwc (fc false r) (fc false r) (fc false k) (fc false k) (2 * (M200S2 * ga))
      refine ⟨addMono_wf hwa _ _ _ _ _, ?_⟩
      rw [evalAcc_addMono D hwa (Or.inr (Or.inr ⟨har, har, hbk, hbk⟩)),
          evalAcc_addMono D hwc (Or.inr (Or.inr ⟨har, har, hak, hak⟩)),
          evalAcc_addMono D hwv (Or.inr (Or.inr ⟨smallFac_zero, smallFac_zero, har, har⟩)),
          evalAcc_addVMono D hs (Or.inr ⟨hk15, har, har⟩),
          facVal_zero, facVal_fc_a D hk1 (by omega), facVal_fc_b D hk1, facVal_fc_a D hr1 (by omega)]
      have hal' : (0 : ℝ) ≤ (al : ℝ) := by exact_mod_cast hal
      have hcone' : (-(be : ℝ)) ^ 2 + (ga : ℝ) ^ 2 ≤ (al : ℝ) ^ 2 := by
        have h' : ((be * be + ga * ga : Int) : ℝ) ≤ ((al * al : Int) : ℝ) := by exact_mod_cast hcone
        push_cast at h'; linarith
      have hq := mul_nonneg hM200 (mul_nonneg (sq_nonneg (aMom D.h r))
        (soc3_quad_nonneg (r2 := aMom D.h k ^ 2 + bMom D.h k ^ 2) hal' hcone'))
      push_cast; nlinarith) h4
  exact ⟨hw4, by linarith⟩

end

end C1aLower.A1.M345.Loss

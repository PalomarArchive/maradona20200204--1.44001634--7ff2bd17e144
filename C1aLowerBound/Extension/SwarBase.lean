/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345SwarSound.lean at 484d092. Modified for loss propagation.
-/
module
public import C1aLowerBound.A1.M345SwarSound
public import C1aLowerBound.Extension.Energy
public import C1aLowerBound.Extension.ScalarLoss

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
lemma unpackSwarPairsGo_length :
    ∀ (k pr nr pi ni : Nat) (acc : List (Int × Int)),
      (unpackSwarPairsGo k pr nr pi ni acc).length = k + acc.length
  | 0, _, _, _, _, _ => by simp [unpackSwarPairsGo]
  | k + 1, pr, nr, pi, ni, acc => by
      simp only [unpackSwarPairsGo]; rw [unpackSwarPairsGo_length k]; simp; omega

lemma list_map_sum_eq_finset {α : Type*} (xs : List α) (f : α → ℝ) (dflt : α) :
    (xs.map f).sum = ∑ t ∈ range xs.length, f (xs.getD t dflt) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

lemma zipPairLists_spec :
    ∀ (vp vq : List (List Int × List Int)), vp.length = vq.length →
      (zipPairLists vp vq).length = vp.length ∧
      (∀ t < vp.length, (zipPairLists vp vq).getD t ([], [], [], []) =
        ((vp.getD t ([], [])).1, (vp.getD t ([], [])).2, (vq.getD t ([], [])).1, (vq.getD t ([], [])).2)) ∧
      (∀ x ∈ zipPairLists vp vq, (x.1, x.2.1) ∈ vp ∧ (x.2.2.1, x.2.2.2) ∈ vq)
  | [], [], _ => by simp [zipPairLists]
  | (r1, i1) :: xs, (r2, i2) :: ys, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      obtain ⟨hlen, hget, hmem⟩ := zipPairLists_spec xs ys h
      refine ⟨by simp [zipPairLists, hlen], fun t ht => ?_, fun x hx => ?_⟩
      · cases t with
        | zero => simp [zipPairLists]
        | succ t' => simp only [zipPairLists, List.getD_cons_succ]; exact hget t' (by simp at ht; omega)
      · simp only [zipPairLists, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨by simp, by simp⟩
        · obtain ⟨h1, h2⟩ := hmem x hx; exact ⟨by simp [h1], by simp [h2]⟩

lemma transposeModeCons_spec (K n : Nat) :
    ∀ (fac : List (List Int × List Int)) (cols : List (List (List Int × List Int))),
      fac.length = cols.length →
      (∀ v ∈ fac, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) →
      (∀ c ∈ cols, c.length = K ∧ ∀ v ∈ c, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) →
      (transposeModeCons fac cols).length = cols.length ∧
      ∀ c ∈ transposeModeCons fac cols, c.length = K + 1 ∧
        ∀ v ∈ c, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true
  | [], [], _, _, _ => by simp [transposeModeCons]
  | x :: xs, c :: cs, hlen, hfac, hcols => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hl', hc'⟩ := transposeModeCons_spec K n xs cs hlen
        (fun v hv => hfac v (by simp [hv])) (fun d hd => hcols d (by simp [hd]))
      refine ⟨by simp [transposeModeCons, hl'], fun d hd => ?_⟩
      simp only [transposeModeCons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have hc := hcols c (by simp)
        refine ⟨by simp [hc.1], fun v hv => ?_⟩
        simp only [List.mem_cons] at hv; rcases hv with rfl | hv
        · exact hfac v (by simp)
        · exact hc.2 v hv
      · exact hc' d hd

lemma transposeModes_spec (m n : Nat) :
    ∀ (facs : List (List (List Int × List Int))),
      (∀ fac ∈ facs, fac.length = m ∧ ∀ v ∈ fac, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) →
      (transposeModes m facs).length = m ∧
      ∀ c ∈ transposeModes m facs, c.length = facs.length ∧
        ∀ v ∈ c, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true
  | [], _ => by
      refine ⟨by simp [transposeModes], fun c hc => ?_⟩
      simp only [transposeModes, List.mem_replicate] at hc; rw [hc.2]; simp
  | fac :: rest, h => by
      have hf := h fac (by simp)
      obtain ⟨hl, hc⟩ := transposeModes_spec m n rest (fun f hf' => h f (by simp [hf']))
      have htc := transposeModeCons_spec rest.length n fac (transposeModes m rest) (by omega) hf.2 hc
      simpa [transposeModes, hl] using htc


def sliceMode (t : Nat) (z : List (Nat × List (List Int × List Int))) :
    List (Nat × List Int × List Int) :=
  z.map fun (bp, vp) => let v := vp.getD t ([], []); (bp, v.1, v.2)

lemma emitMatToepInner_eval_sum (D : NormDensity) {blk n bp : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (hbp : smallFac bp = true)
    (rp ip : List Int) (hrp : rp.length = n) (hip : ip.length = n) (mult : Int) :
    ∀ (rest : List (Nat × List Int × List Int)) (st : Acc), st.WF →
      (∀ t ∈ rest, smallFac t.1 = true ∧ t.2.1.length = n ∧ t.2.2.length = n) →
      (emitMatToepInner blk bp rp ip mult rest st).WF ∧
      evalAcc (varVal D) (emitMatToepInner blk bp rp ip mult rest st) =
        evalAcc (varVal D) st + (mult : ℝ) *
          (rest.map fun (bq, rq, iq) =>
            (facVal D bp * facVal D bq) * ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
              ((((crosscorr rp ip rq iq).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
               (((crosscorr rp ip rq iq).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum
  | [], st, hwf, _ => by simp [emitMatToepInner, hwf]
  | (bq, rq, iq) :: rest, st, hwf, hrest => by
      have hh := hrest (bq, rq, iq) (by simp); dsimp only at hh
      have hlen : (crosscorr rp ip rq iq).length = n := by
        rw [← hrp]; exact crosscorrLoop_length rp ip rq iq rp ip rq iq (by omega) (by omega) (by omega)
      have hw : (∀ w ∈ [(bp, bq, (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + (crosscorr rp ip rq iq).length ≤ 21 else 0 + (crosscorr rp ip rq iq).length ≤ 22) ∧
           ∀ w ∈ [(bp, bq, (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true) :=
        Or.inr ⟨by simpa [hlen] using hn, fun w hw => by simp at hw; rw [hw]; exact ⟨hbp, hh.1⟩⟩
      obtain ⟨hw1, he1⟩ := emitToepWeightedLoop_eval D hblk [(bp, bq, 1)] mult 0 (crosscorr rp ip rq iq) st hwf
        (by rw [Nat.zero_add, hlen]; split_ifs at hn ⊢ <;> omega) hw
      obtain ⟨hw2, he2⟩ := emitMatToepInner_eval_sum D hblk hn hbp rp ip hrp hip mult rest _ hw1
        (fun t ht => hrest t (by simp [ht]))
      refine ⟨hw2, ?_⟩
      change evalAcc (varVal D) (emitMatToepInner blk bp rp ip mult rest
        (emitToepWeightedLoop blk [(bp, bq, 1)] mult 0 (crosscorr rp ip rq iq) st)) = _
      rw [he2, he1, hlen]; simp only [Nat.zero_add, evalWTerms, Int.cast_one, one_mul, add_zero, List.map_cons, List.sum_cons]; ring

lemma emitMatToepOne_eval_sum (D : NormDensity) {blk n : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) :
    ∀ (z : List (Nat × List Int × List Int)) (st : Acc), st.WF →
      (∀ t ∈ z, smallFac t.1 = true ∧ t.2.1.length = n ∧ t.2.2.length = n) →
      (emitMatToepOne blk 1 z st).WF ∧
      evalAcc (varVal D) (emitMatToepOne blk 1 z st) = evalAcc (varVal D) st +
        match z with
        | [] => 0
        | (bp, rp, ip) :: rest =>
            (facVal D bp * facVal D bp) * ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
              ((((autocorr rp ip).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
               (((autocorr rp ip).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) +
            (rest.map fun (bq, rq, iq) =>
              (facVal D bp * facVal D bq) * ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
                ((((crosscorr rp ip rq iq).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
                 (((crosscorr rp ip rq iq).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum +
            evalAcc (varVal D) (emitMatToepOne blk 1 rest (.empty, 0))
  | [], st, hwf, _ => by simp [emitMatToepOne, hwf]
  | (bp, rp, ip) :: rest, st, hwf, hz => by
      have hh := hz (bp, rp, ip) (by simp); dsimp only at hh
      have htl : ∀ t ∈ rest, smallFac t.1 = true ∧ t.2.1.length = n ∧ t.2.2.length = n := fun t ht => hz t (by simp [ht])
      have hlen : (autocorr rp ip).length = n := by rw [← hh.2.1]; exact autocorrLoop_length rp ip rp ip (by omega)
      have hw : (∀ w ∈ [(bp, bp, (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + (autocorr rp ip).length ≤ 21 else 0 + (autocorr rp ip).length ≤ 22) ∧
           ∀ w ∈ [(bp, bp, (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true) :=
        Or.inr ⟨by simpa [hlen] using hn, fun w hw => by simp at hw; rw [hw]; exact ⟨hh.1, hh.1⟩⟩
      obtain ⟨hw1, he1⟩ := emitToepWeightedLoop_eval D hblk [(bp, bp, 1)] 1 0 (autocorr rp ip) st hwf
        (by rw [Nat.zero_add, hlen]; split_ifs at hn ⊢ <;> omega) hw
      obtain ⟨hw2, he2⟩ := emitMatToepInner_eval_sum D hblk hn hh.1 rp ip hh.2.1 hh.2.2 1 rest _ hw1 htl
      obtain ⟨hw3, he3⟩ := emitMatToepOne_eval D hblk hn 1 rest _ hw2 htl
      obtain ⟨_, he3e⟩ := emitMatToepOne_eval D hblk hn 1 rest (.empty, 0) empty_acc_wf htl
      refine ⟨hw3, ?_⟩
      change evalAcc (varVal D) (emitMatToepOne blk 1 rest
        (emitMatToepInner blk bp rp ip 1 rest (emitToepWeightedLoop blk [(bp, bp, 1)] 1 0 (autocorr rp ip) st))) = _
      dsimp only
      rw [he3, he2, he1, he3e, hlen]
      simp only [Nat.zero_add, evalWTerms, Int.cast_one, one_mul, add_zero, evalAcc, evalTrieGo, Int.cast_zero, zero_add]; ring


lemma emitMatToepFastInner_eval_sum (D : NormDensity) {blk n K bp : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (hK : K ≤ 100) (hbp : smallFac bp = true)
    (vp : List (List Int × List Int)) (hvpLen : vp.length = K)
    (hvp : ∀ v ∈ vp, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true)
    (mult : Int) :
    ∀ (rest : List (Nat × List (List Int × List Int))) (st : Acc), st.WF →
      (∀ t ∈ rest, smallFac t.1 = true ∧ t.2.length = K ∧
        ∀ v ∈ t.2, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) →
      (emitMatToepFastInner blk n bp vp mult rest st).WF ∧
      evalAcc (varVal D) (emitMatToepFastInner blk n bp vp mult rest st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ t ∈ range K,
          ((sliceMode t rest).map fun (bq, rq, iq) =>
            (facVal D bp * facVal D bq) * ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
              ((((crosscorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2 rq iq).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
               (((crosscorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2 rq iq).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum
  | [], st, hwf, _ => by simp [emitMatToepFastInner, sliceMode, hwf]
  | (bq, vq) :: rest, st, hwf, hrest => by
      have hh := hrest (bq, vq) (by simp); dsimp only at hh
      have htl : ∀ t ∈ rest, smallFac t.1 = true ∧ t.2.length = K ∧
          ∀ v ∈ t.2, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true :=
        fun t ht => hrest t (by simp [ht])
      obtain ⟨hzLen, hzGet, hzMem⟩ := zipPairLists_spec vp vq (by omega)
      have hn22 : n ≤ 22 := by split_ifs at hn <;> omega
      have hqsLen : (sumCrosscorrSWAR n (zipPairLists vp vq)).length = n := sumCrosscorrSWAR_length n _
      have hw : (∀ w ∈ [(bp, bq, (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + (sumCrosscorrSWAR n (zipPairLists vp vq)).length ≤ 21
            else 0 + (sumCrosscorrSWAR n (zipPairLists vp vq)).length ≤ 22) ∧
           ∀ w ∈ [(bp, bq, (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true) :=
        Or.inr ⟨by simpa [hqsLen] using hn, fun w hw => by simp at hw; rw [hw]; exact ⟨hbp, hh.1⟩⟩
      obtain ⟨hw1, he1⟩ := emitToepWeightedLoop_eval D hblk [(bp, bq, 1)] mult 0
        (sumCrosscorrSWAR n (zipPairLists vp vq)) st hwf (by rw [Nat.zero_add, hqsLen]; split_ifs at hn ⊢ <;> omega) hw
      obtain ⟨hw2, he2⟩ := emitMatToepFastInner_eval_sum D hblk hn hK hbp vp hvpLen hvp mult rest _ hw1 htl
      refine ⟨hw2, ?_⟩
      change evalAcc (varVal D) (emitMatToepFastInner blk n bp vp mult rest
        (emitToepWeightedLoop blk [(bp, bq, 1)] mult 0 (sumCrosscorrSWAR n (zipPairLists vp vq)) st)) = _
      rw [he2, he1, hqsLen]; simp only [Nat.zero_add, evalWTerms, Int.cast_one, one_mul, add_zero]
      have hpairs : ∀ x ∈ zipPairLists vp vq, x.1.length = n ∧ x.2.1.length = n ∧ x.2.2.1.length = n ∧ x.2.2.2.length = n ∧
          vecBounded x.1 = true ∧ vecBounded x.2.1 = true ∧ vecBounded x.2.2.1 = true ∧ vecBounded x.2.2.2 = true := by
        intro x hx; obtain ⟨h1, h2⟩ := hzMem x hx
        have hp := hvp _ h1; have hq := hh.2.2 _ h2
        exact ⟨hp.1, hp.2.1, hq.1, hq.2.1, hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2⟩
      have hsw : ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
          ((((sumCrosscorrSWAR n (zipPairLists vp vq)).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
           (((sumCrosscorrSWAR n (zipPairLists vp vq)).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) =
          ∑ t ∈ range K, ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
            ((((crosscorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2 (vq.getD t ([], [])).1 (vq.getD t ([], [])).2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
             (((crosscorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2 (vq.getD t ([], [])).1 (vq.getD t ([], [])).2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) := by
        rw [sum_comm]; refine sum_congr rfl fun d hd => ?_
        obtain ⟨hr, hi⟩ := sumCrosscorrSWAR_getD_real hn22 (by omega) hpairs (mem_range.mp hd)
        rw [hr, hi, list_map_sum_eq_finset _ _ ([], [], [], []), list_map_sum_eq_finset _ _ ([], [], [], []), hzLen, hvpLen]
        rw [sum_mul, sum_mul, ← sum_add_distrib, mul_sum]; refine sum_congr rfl fun t ht => ?_
        rw [hzGet t (by rw [hvpLen]; exact mem_range.mp ht)]
      rw [hsw, mul_assoc (mult : ℝ), mul_sum, add_assoc, ← mul_add, ← sum_add_distrib]
      rfl


lemma getD_mem_of_lt {α : Type*} {xs : List α} {t : Nat} (ht : t < xs.length) (dflt : α) :
    xs.getD t dflt ∈ xs := by
  have : xs.getD t dflt = xs[t] := by simp [List.getD, List.getElem?_eq_getElem ht]
  rw [this]; exact List.getElem_mem ht

lemma emitMatToepFastLoop_eval_sum (D : NormDensity) {blk n K : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (hK : K ≤ 100) (mult : Int) :
    ∀ (z : List (Nat × List (List Int × List Int))) (st : Acc), st.WF →
      (∀ t ∈ z, smallFac t.1 = true ∧ t.2.length = K ∧
        ∀ v ∈ t.2, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) →
      (emitMatToepFastLoop blk n mult z st).WF ∧
      evalAcc (varVal D) (emitMatToepFastLoop blk n mult z st) =
        evalAcc (varVal D) st + (mult : ℝ) * ∑ t ∈ range K,
          evalAcc (varVal D) (emitMatToepOne blk 1 (sliceMode t z) (.empty, 0))
  | [], st, hwf, _ => by simp [emitMatToepFastLoop, sliceMode, emitMatToepOne, evalAcc, evalTrieGo, hwf]
  | (bp, vp) :: rest, st, hwf, hz => by
      have hh := hz (bp, vp) (by simp); dsimp only at hh
      have htl : ∀ t ∈ rest, smallFac t.1 = true ∧ t.2.length = K ∧
          ∀ v ∈ t.2, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true :=
        fun t ht => hz t (by simp [ht])
      have hn250 : n ≤ 250 := by split_ifs at hn <;> omega
      have hqsLen : (sumAutocorrSWAR n vp).length = n := sumAutocorrSWAR_length n vp
      have hw : (∀ w ∈ [(bp, bp, (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + (sumAutocorrSWAR n vp).length ≤ 21
            else 0 + (sumAutocorrSWAR n vp).length ≤ 22) ∧
           ∀ w ∈ [(bp, bp, (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true) :=
        Or.inr ⟨by simpa [hqsLen] using hn, fun w hw => by simp at hw; rw [hw]; exact ⟨hh.1, hh.1⟩⟩
      obtain ⟨hw1, he1⟩ := emitToepWeightedLoop_eval D hblk [(bp, bp, 1)] mult 0
        (sumAutocorrSWAR n vp) st hwf (by rw [Nat.zero_add, hqsLen]; split_ifs at hn ⊢ <;> omega) hw
      obtain ⟨hw2, he2⟩ := emitMatToepFastInner_eval_sum D hblk hn hK hh.1 vp hh.2.1 hh.2.2 mult rest _ hw1 htl
      obtain ⟨hw3, he3⟩ := emitMatToepFastLoop_eval_sum D hblk hn hK mult rest _ hw2 htl
      refine ⟨hw3, ?_⟩
      change evalAcc (varVal D) (emitMatToepFastLoop blk n mult rest
        (emitMatToepFastInner blk n bp vp mult rest
          (emitToepWeightedLoop blk [(bp, bp, 1)] mult 0 (sumAutocorrSWAR n vp) st))) = _
      rw [he3, he2, he1, hqsLen]; simp only [Nat.zero_add, evalWTerms, Int.cast_one, one_mul, add_zero]
      have hsw : ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
          ((((sumAutocorrSWAR n vp).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
           (((sumAutocorrSWAR n vp).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) =
          ∑ t ∈ range K, ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
            ((((autocorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
             (((autocorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int)) := by
        rw [sum_comm]; refine sum_congr rfl fun d hd => ?_
        obtain ⟨hr, hi⟩ := sumAutocorrSWAR_getD_real hn250 (by omega) hh.2.2 (mem_range.mp hd)
        rw [hr, hi, list_map_sum_eq_finset _ _ ([], []), list_map_sum_eq_finset _ _ ([], []), hh.2.1]
        rw [sum_mul, sum_mul, ← sum_add_distrib, mul_sum]
      rw [hsw, mul_assoc (mult : ℝ), mul_sum]
      have hstep : ∀ t ∈ range K, evalAcc (varVal D) (emitMatToepOne blk 1 (sliceMode t ((bp, vp) :: rest)) (.empty, 0)) =
          (facVal D bp * facVal D bp) * (∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
            ((((autocorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
             (((autocorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))) +
          ((sliceMode t rest).map fun (bq, rq, iq) =>
            (facVal D bp * facVal D bq) * ∑ d ∈ range n, (if d == 0 then (1 : ℝ) else 2) *
              ((((crosscorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2 rq iq).getD d (0, 0)).1 : ℝ) * blkMomRe D blk (d : Int) +
               (((crosscorr (vp.getD t ([], [])).1 (vp.getD t ([], [])).2 rq iq).getD d (0, 0)).2 : ℝ) * blkMomIm D blk (d : Int))).sum +
          evalAcc (varVal D) (emitMatToepOne blk 1 (sliceMode t rest) (.empty, 0)) := by
        intro t ht
        have hlt : t < K := mem_range.mp ht
        have hslice : ∀ x ∈ sliceMode t ((bp, vp) :: rest), smallFac x.1 = true ∧ x.2.1.length = n ∧ x.2.2.length = n := by
          intro x hx; simp only [sliceMode, List.mem_map] at hx
          rcases hx with ⟨⟨b, v⟩, hbv, rfl⟩
          have h := hz (b, v) hbv; dsimp only at h
          have hm := h.2.2 _ (getD_mem_of_lt (xs := v) (by rw [h.2.1]; exact hlt) ([], []))
          exact ⟨h.1, hm.1, hm.2.1⟩
        obtain ⟨_, he⟩ := emitMatToepOne_eval_sum D hblk hn (sliceMode t ((bp, vp) :: rest)) (.empty, 0) empty_acc_wf hslice
        simpa only [sliceMode, List.map_cons, evalAcc, evalTrieGo, Int.cast_zero, zero_add] using he
      rw [sum_congr rfl hstep, sum_add_distrib, sum_add_distrib]; ring

lemma allColsSameLen_spec (rk : Nat) (cols : List (Nat × Nat × List Int))
    (h : allColsSameLen rk cols = true) : ∀ c ∈ cols, c.2.2.length = rk := by
  unfold allColsSameLen at h; rw [List.all_eq_true] at h
  exact fun c hc => beq_iff_eq.mp (h c hc)

lemma bscale2_nonneg : (0 : Int) ≤ BSCALE2 := by decide
lemma blkMult_nonneg (blk : Nat) : (0 : Int) ≤ blkMult blk := by
  cases blk with
  | zero => simp [blkMult]
  | succ b => cases b <;> simp [blkMult]
lemma m200s2_nonneg : (0 : Int) ≤ M200S2 := by decide
lemma m100s2_nonneg : (0 : Int) ≤ M100S2 := by decide
lemma m2s2_nonneg : (0 : Int) ≤ M2S2 := by decide
lemma m200_nonneg : (0 : Int) ≤ M200 := by decide

lemma sumAutocorrPacked_eq (n : Nat) (vp : List (List Int × List Int)) :
    sumAutocorrPacked n (vp.map fun (r, i) => (splitSignPack r, splitSignPack i)) = sumAutocorrSWAR n vp := by
  unfold sumAutocorrPacked sumAutocorrSWAR
  congr 1; rw [List.foldl_map]

lemma sumCrosscorrPacked_go_eq :
    ∀ (vp vq : List (List Int × List Int)) (c1 c2 c3 c4 : Nat),
      sumCrosscorrPacked.go
        (vp.map fun (r, i) => (splitSignPack r, splitSignPack i))
        (vq.map fun (r, i) => (splitSignPack r, splitSignPack i)) c1 c2 c3 c4 =
      (zipPairLists vp vq).foldl (fun (c1, c2, c3, c4) (pR, pI, qR, qI) =>
        let (prp, prn, prpr, prnr) := splitSignPack pR
        let (pip, pin, pipr, pinr) := splitSignPack pI
        let (qrp, qrn, qrpr, qrnr) := splitSignPack qR
        let (qip, qin, qipr, qinr) := splitSignPack qI
        (c1 + prp * qrpr + prn * qrnr + qrp * prpr + qrn * prnr + pip * qipr + pin * qinr + qip * pipr + qin * pinr,
         c2 + prp * qrnr + prn * qrpr + qrp * prnr + qrn * prpr + pip * qinr + pin * qipr + qip * pinr + qin * pipr,
         c3 + prp * qipr + prn * qinr + qrp * pipr + qrn * pinr + pip * qrnr + pin * qrpr + qip * prnr + qin * prpr,
         c4 + prp * qinr + prn * qipr + qrp * pinr + qrn * pipr + pip * qrpr + pin * qrnr + qip * prpr + qin * prnr))
        (c1, c2, c3, c4)
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | (r1, i1) :: xs, (r2, i2) :: ys, c1, c2, c3, c4 => by
      simp only [List.map_cons, zipPairLists, List.foldl_cons, sumCrosscorrPacked.go]
      exact sumCrosscorrPacked_go_eq xs ys _ _ _ _

lemma sumCrosscorrPacked_eq (n : Nat) (vp vq : List (List Int × List Int)) :
    sumCrosscorrPacked n
      (vp.map fun (r, i) => (splitSignPack r, splitSignPack i))
      (vq.map fun (r, i) => (splitSignPack r, splitSignPack i)) =
    sumCrosscorrSWAR n (zipPairLists vp vq) := by
  unfold sumCrosscorrPacked sumCrosscorrSWAR
  rw [sumCrosscorrPacked_go_eq]

lemma accumMatInnerP_eq_eval (D : NormDensity) {blk n bp : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (hbp : smallFac bp = true)
    (vp : List (List Int × List Int)) (mult : Int) :
    ∀ (rest : List (Nat × List (List Int × List Int))) (q : QTrie2) (st : Acc),
      QTrie2.WF q → st.WF → (∀ t ∈ rest, smallFac t.1 = true) →
      QTrie2.WF (accumMatInnerP blk n bp (vp.map fun (r, i) => (splitSignPack r, splitSignPack i)) mult
        (rest.map fun (b, v) => (b, v.map fun (r, i) => (splitSignPack r, splitSignPack i))) q) ∧
      (emitMatToepFastInner blk n bp vp mult rest st).WF ∧
      evalQTrie2 D (accumMatInnerP blk n bp (vp.map fun (r, i) => (splitSignPack r, splitSignPack i)) mult
        (rest.map fun (b, v) => (b, v.map fun (r, i) => (splitSignPack r, splitSignPack i))) q) - evalQTrie2 D q =
        evalAcc (varVal D) (emitMatToepFastInner blk n bp vp mult rest st) - evalAcc (varVal D) st
  | [], q, st, hq, hst, _ => by simp [accumMatInnerP, emitMatToepFastInner, hq, hst]
  | (bq, vq) :: rest, q, st, hq, hst, hsm => by
      have hbq : smallFac bq = true := hsm (bq, vq) (by simp)
      have hrest : ∀ t ∈ rest, smallFac t.1 = true := fun t ht => hsm t (by simp [ht])
      set qs := sumCrosscorrSWAR n (zipPairLists vp vq)
      have hlen : qs.length = n := by dsimp only [qs]; unfold sumCrosscorrSWAR unpackSwarPairs; simp [unpackSwarPairsGo_length]
      have hbd : if blk == 1 then qs.length ≤ 208 else qs.length ≤ 209 := by rw [hlen]; split_ifs at hn ⊢ <;> omega
      have hco : if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22 := by rw [hlen]; exact hn
      obtain ⟨hq1, heq1⟩ := addQTrieBlk_sound D hblk hbp hbq mult qs hq hbd (Or.inr hco)
      have hwVal : ((∀ w ∈ [(bp, bq, (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + qs.length ≤ 21 else 0 + qs.length ≤ 22) ∧
           ∀ w ∈ [(bp, bq, (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true)) :=
        Or.inr ⟨by simpa using hco, fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ⟨hbp, hbq⟩⟩
      obtain ⟨hst1, hes1⟩ := emitToepWeightedLoop_eval D hblk [(bp, bq, 1)] mult 0 qs st hst (by simpa using hbd) hwVal
      obtain ⟨hq2, hst2, he2⟩ := accumMatInnerP_eq_eval D hblk hn hbp vp mult rest _ _ hq1 hst1 hrest
      refine ⟨?_, hst2, ?_⟩
      · simpa only [List.map_cons, accumMatInnerP, sumCrosscorrPacked_eq] using hq2
      · simp only [List.map_cons, accumMatInnerP, sumCrosscorrPacked_eq, emitMatToepFastInner, emitToepWeighted]
        rw [← evalCorrListFrom_eq_sum] at hes1
        simp only [evalWTerms, Int.cast_one, one_mul, add_zero] at hes1
        linarith

lemma accumMatLoopP_eq_eval (D : NormDensity) {blk n : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (mult : Int) :
    ∀ (cols : List (Nat × List (List Int × List Int))) (q : QTrie2) (st : Acc),
      QTrie2.WF q → st.WF → (∀ t ∈ cols, smallFac t.1 = true) →
      QTrie2.WF (accumMatLoopP blk n mult (cols.map fun (b, v) => (b, v.map fun (r, i) => (splitSignPack r, splitSignPack i))) q) ∧
      (emitMatToepFastLoop blk n mult cols st).WF ∧
      evalQTrie2 D (accumMatLoopP blk n mult (cols.map fun (b, v) => (b, v.map fun (r, i) => (splitSignPack r, splitSignPack i))) q) - evalQTrie2 D q =
        evalAcc (varVal D) (emitMatToepFastLoop blk n mult cols st) - evalAcc (varVal D) st
  | [], q, st, hq, hst, _ => by simp [accumMatLoopP, emitMatToepFastLoop, hq, hst]
  | (bp, vp) :: rest, q, st, hq, hst, hsm => by
      have hbp : smallFac bp = true := hsm (bp, vp) (by simp)
      have hrest : ∀ t ∈ rest, smallFac t.1 = true := fun t ht => hsm t (by simp [ht])
      set qs := sumAutocorrSWAR n vp
      have hlen : qs.length = n := by dsimp only [qs]; unfold sumAutocorrSWAR unpackSwarPairs; simp [unpackSwarPairsGo_length]
      have hbd : if blk == 1 then qs.length ≤ 208 else qs.length ≤ 209 := by rw [hlen]; split_ifs at hn ⊢ <;> omega
      have hco : if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22 := by rw [hlen]; exact hn
      obtain ⟨hq1, heq1⟩ := addQTrieBlk_sound D hblk hbp hbp mult qs hq hbd (Or.inr hco)
      have hwVal : ((∀ w ∈ [(bp, bp, (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + qs.length ≤ 21 else 0 + qs.length ≤ 22) ∧
           ∀ w ∈ [(bp, bp, (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true)) :=
        Or.inr ⟨by simpa using hco, fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact ⟨hbp, hbp⟩⟩
      obtain ⟨hst1, hes1⟩ := emitToepWeightedLoop_eval D hblk [(bp, bp, 1)] mult 0 qs st hst (by simpa using hbd) hwVal
      obtain ⟨hq2, hst2, he2⟩ := accumMatInnerP_eq_eval D hblk hn hbp vp mult rest _ _ hq1 hst1 hrest
      obtain ⟨hq3, hst3, he3⟩ := accumMatLoopP_eq_eval D hblk hn mult rest _ _ hq2 hst2 hrest
      refine ⟨?_, hst3, ?_⟩
      · simpa only [List.map_cons, accumMatLoopP, sumAutocorrPacked_eq] using hq3
      · simp only [List.map_cons, accumMatLoopP, sumAutocorrPacked_eq, emitMatToepFastLoop, emitToepWeighted]
        rw [← evalCorrListFrom_eq_sum] at hes1
        simp only [evalWTerms, Int.cast_one, one_mul, add_zero] at hes1
        linarith

lemma accumMatLoop_eq_eval (D : NormDensity) {blk n : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (mult : Int)
    (cols : List (Nat × List (List Int × List Int))) (q : QTrie2) (st : Acc)
    (hq : QTrie2.WF q) (hst : st.WF) (hsm : ∀ t ∈ cols, smallFac t.1 = true) :
    QTrie2.WF (accumMatLoop blk n mult cols q) ∧
    (emitMatToepFastLoop blk n mult cols st).WF ∧
    evalQTrie2 D (accumMatLoop blk n mult cols q) - evalQTrie2 D q =
      evalAcc (varVal D) (emitMatToepFastLoop blk n mult cols st) - evalAcc (varVal D) st :=
  accumMatLoopP_eq_eval D hblk hn mult cols q st hq hst hsm

lemma foldChunkGo_sound {α : Type} (val : Nat → ℝ) (f : Acc → α → Option Acc)
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val st ≤ evalAcc val a) :
    ∀ (xs : List α) (rem : Nat) (cur : Acc) (accs : List Acc) (res : Acc),
      cur.WF → 0 ≤ evalAcc val cur → (∀ a ∈ accs, a.WF ∧ 0 ≤ evalAcc val a) →
      foldChunkGo f xs rem cur accs = some res → res.WF ∧ 0 ≤ evalAcc val res
  | [], _, cur, accs, res, hwCur, heCur, haccs, h => by
      simp only [foldChunkGo, Option.some.injEq] at h; subst h
      obtain ⟨hw, he⟩ := mergeAccs_sound val (cur :: accs) (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hwCur
        · exact (haccs a hmem).1)
      refine ⟨hw, ?_⟩; rw [he]; simp only [List.map_cons, List.sum_cons]
      have hs : 0 ≤ (accs.map (evalAcc val)).sum :=
        List.sum_nonneg (fun y hy => by
          rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩; exact (haccs a ha).2)
      linarith
  | x :: xs, 0, cur, accs, res, hwCur, heCur, haccs, h => by
      simp only [foldChunkGo] at h
      cases hfx : f (.empty, 0) x with
      | none => rw [hfx] at h; cases h
      | some cur' =>
          rw [hfx] at h
          obtain ⟨hw', he'⟩ := hf x (.empty, 0) cur' empty_acc_wf hfx
          have he'0 : 0 ≤ evalAcc val cur' := by simpa [evalAcc, evalTrieGo] using he'
          exact foldChunkGo_sound val f hf xs 15 cur' (cur :: accs) res hw' he'0
            (fun a ha => by
              rcases List.mem_cons.mp ha with rfl | hmem
              · exact ⟨hwCur, heCur⟩
              · exact haccs a hmem) h
  | x :: xs, rem + 1, cur, accs, res, hwCur, heCur, haccs, h => by
      simp only [foldChunkGo] at h
      cases hfx : f cur x with
      | none => rw [hfx] at h; cases h
      | some cur' =>
          rw [hfx] at h
          obtain ⟨hw', he'⟩ := hf x cur cur' hwCur hfx
          exact foldChunkGo_sound val f hf xs rem cur' accs res hw' (le_trans heCur he') haccs h

lemma mapMergeChunk_sound {α : Type} (val : Nat → ℝ) (f : Acc → α → Option Acc) (xs : List α)
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val st ≤ evalAcc val a)
    {res : Acc} (h : mapMergeChunk f xs = some res) : res.WF ∧ 0 ≤ evalAcc val res :=
  foldChunkGo_sound val f hf xs 16 (.empty, 0) [] res empty_acc_wf
    (by simp [evalAcc, evalTrieGo]) (fun _ ha => by cases ha) h

lemma foldChunkGramGo_sound (val : Nat → ℝ) (f : Acc → List (Nat × Nat × List Int) → Option Acc)
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val st ≤ evalAcc val a) :
    ∀ (xs : List (List (Nat × Nat × List Int))) (rem : Nat) (cur : Acc) (accs : List Acc) (res : Acc),
      cur.WF → 0 ≤ evalAcc val cur → (∀ a ∈ accs, a.WF ∧ 0 ≤ evalAcc val a) →
      foldChunkGramGo f xs rem cur accs = some res → res.WF ∧ 0 ≤ evalAcc val res
  | [], _, cur, accs, res, hwCur, heCur, haccs, h => by
      simp only [foldChunkGramGo, Option.some.injEq] at h; subst h
      obtain ⟨hw, he⟩ := mergeAccs_sound val (cur :: accs) (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact hwCur
        · exact (haccs a hmem).1)
      refine ⟨hw, ?_⟩; rw [he]; simp only [List.map_cons, List.sum_cons]
      have hs : 0 ≤ (accs.map (evalAcc val)).sum :=
        List.sum_nonneg (fun y hy => by
          rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩; exact (haccs a ha).2)
      linarith
  | x :: xs, rem, cur, accs, res, hwCur, heCur, haccs, h => by
      unfold foldChunkGramGo at h
      split_ifs at h with hbig
      · cases hfx : f (.empty, 0) x with
        | none => rw [hfx] at h; cases h
        | some big =>
            rw [hfx] at h
            obtain ⟨hwB, heB⟩ := hf x (.empty, 0) big empty_acc_wf hfx
            have heB0 : 0 ≤ evalAcc val big := by simpa [evalAcc, evalTrieGo] using heB
            exact foldChunkGramGo_sound val f hf xs rem cur (big :: accs) res hwCur heCur
              (fun a ha => by
                rcases List.mem_cons.mp ha with rfl | hmem
                · exact ⟨hwB, heB0⟩
                · exact haccs a hmem) h
      · cases rem with
        | zero =>
            cases hfx : f (.empty, 0) x with
            | none => rw [hfx] at h; cases h
            | some cur' =>
                rw [hfx] at h
                obtain ⟨hw', he'⟩ := hf x (.empty, 0) cur' empty_acc_wf hfx
                have he'0 : 0 ≤ evalAcc val cur' := by simpa [evalAcc, evalTrieGo] using he'
                exact foldChunkGramGo_sound val f hf xs 15 cur' (cur :: accs) res hw' he'0
                  (fun a ha => by
                    rcases List.mem_cons.mp ha with rfl | hmem
                    · exact ⟨hwCur, heCur⟩
                    · exact haccs a hmem) h
        | succ r =>
            cases hfx : f cur x with
            | none => rw [hfx] at h; cases h
            | some cur' =>
                rw [hfx] at h
                obtain ⟨hw', he'⟩ := hf x cur cur' hwCur hfx
                exact foldChunkGramGo_sound val f hf xs r cur' accs res hw' (le_trans heCur he') haccs h

lemma mapMergeGram_sound (val : Nat → ℝ) (f : Acc → List (Nat × Nat × List Int) → Option Acc)
    (xs : List (List (Nat × Nat × List Int)))
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val st ≤ evalAcc val a)
    {res : Acc} (h : mapMergeGram f xs = some res) : res.WF ∧ 0 ≤ evalAcc val res :=
  foldChunkGramGo_sound val f hf xs 16 (.empty, 0) [] res empty_acc_wf
    (by simp [evalAcc, evalTrieGo]) (fun _ ha => by cases ha) h

lemma emitGramColsSWARRows_eval (D : NormDensity) {rk : Nat} (hrk : rk ≤ 1000) (mult : Int) :
    ∀ (cols : List (Nat × Nat × List Int)) (accs : List Acc),
      ((∀ c ∈ cols, c.1 = 0 ∧ validFac c.2.1 = true) ∨
       (∀ c ∈ cols, smallFac c.1 = true ∧ smallFac c.2.1 = true)) →
      (∀ c ∈ cols, c.2.2.length = rk ∧ vecBounded c.2.2 = true) →
      (∀ a ∈ accs, a.WF) →
      (∀ a ∈ emitGramColsSWARRows (B96 ^ (rk - 1)) mult
          (cols.map (fun (f1, f2, v) => (f1, f2, splitSignPack v))) accs, a.WF) ∧
      ((emitGramColsSWARRows (B96 ^ (rk - 1)) mult
          (cols.map (fun (f1, f2, v) => (f1, f2, splitSignPack v))) accs).map (evalAcc (varVal D))).sum =
        (accs.map (evalAcc (varVal D))).sum +
          (mult : ℝ) * ∑ r ∈ Finset.range rk, gramRowSum D r cols ^ 2
  | [], accs, _, _, haccs => ⟨haccs, by simp [emitGramColsSWARRows, gramRowSum]⟩
  | (fi1, fi2, ci) :: rest, accs, htyp, hcols, haccs => by
      have hh := hcols (fi1, fi2, ci) (by simp)
      have htl : ∀ c ∈ rest, c.2.2.length = rk ∧ vecBounded c.2.2 = true := fun c h => hcols c (by simp [h])
      have htyp_tl : (∀ c ∈ rest, c.1 = 0 ∧ validFac c.2.1 = true) ∨
          (∀ c ∈ rest, smallFac c.1 = true ∧ smallFac c.2.1 = true) :=
        htyp.imp (fun h c hc => h c (by simp [hc])) (fun h c hc => h c (by simp [hc]))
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
      have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
      set g := dotList ci ci
      set row0 : Acc := if g == 0 then (.empty, 0) else addMono (.empty, 0) fi1 fi2 fi1 fi2 (mult * g)
      have hwf0 : row0.WF := by dsimp only [row0]; split_ifs; exact hempty; exact addMono_wf hempty _ _ _ _ _
      have heval0 : evalAcc (varVal D) row0 =
          (mult : ℝ) * (g : ℝ) * (facVal D fi1 * facVal D fi2 * facVal D fi1 * facVal D fi2) := by
        dsimp only [row0]; split_ifs with hg
        · have hg0 : g = 0 := beq_iff_eq.mp hg; simp [hg0, evalAcc, evalTrieGo]
        · rw [evalAcc_addMono D hempty (hpair fi1 fi2 (Or.inl rfl))]; simp [evalAcc, evalTrieGo]
      obtain ⟨hwfRow, hevalRow⟩ := emitGramInner_eval D fi1 fi2 ci mult rk hh.1 rest row0 hwf0
        (fun c hc => ⟨hpair c.1 c.2.1 (Or.inr ⟨c.2.2, hc⟩), (htl c hc).1⟩)
      have hrow_eq : emitGramInnerSWAR (B96 ^ (rk - 1)) fi1 fi2 (splitSignPack ci) mult
          (rest.map (fun (f1, f2, v) => (f1, f2, splitSignPack v)))
          (if dotSWAR (B96 ^ (rk - 1)) (splitSignPack ci) (splitSignPack ci) == 0 then (.empty, 0)
           else addMono (.empty, 0) fi1 fi2 fi1 fi2 (mult * dotSWAR (B96 ^ (rk - 1)) (splitSignPack ci) (splitSignPack ci))) =
          emitGramInner fi1 fi2 ci mult rest row0 := by
        rw [dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2 hh.2]
        exact emitGramInnerSWAR_eq hrk fi1 fi2 hh.1 hh.2 mult rest row0 htl
      simp only [List.map_cons, emitGramColsSWARRows, hrow_eq]
      obtain ⟨hwfAll, hevalAll⟩ := emitGramColsSWARRows_eval D hrk mult rest
        (emitGramInner fi1 fi2 ci mult rest row0 :: accs) htyp_tl htl (by
          intro a ha; rcases List.mem_cons.mp ha with rfl | ha; exact hwfRow; exact haccs a ha)
      refine ⟨hwfAll, ?_⟩
      rw [hevalAll]; simp only [List.map_cons, List.sum_cons, hevalRow, heval0]
      have hdot := dotList_eq_sum ci ci hh.1 hh.1
      have hsq : ∑ r ∈ Finset.range rk, gramRowSum D r ((fi1, fi2, ci) :: rest) ^ 2 =
          (∑ r ∈ Finset.range rk, (ci.getD r 0 : ℝ) * (ci.getD r 0 : ℝ)) *
            (facVal D fi1 * facVal D fi2 * facVal D fi1 * facVal D fi2) +
          2 * ∑ r ∈ Finset.range rk, ((ci.getD r 0 : ℝ) * (facVal D fi1 * facVal D fi2)) * gramRowSum D r rest +
          ∑ r ∈ Finset.range rk, gramRowSum D r rest ^ 2 := by
        have hstep : ∀ r ∈ Finset.range rk,
            gramRowSum D r ((fi1, fi2, ci) :: rest) ^ 2 =
            ((ci.getD r 0 : ℝ) * (ci.getD r 0 : ℝ)) * (facVal D fi1 * facVal D fi2 * facVal D fi1 * facVal D fi2) +
            2 * (((ci.getD r 0 : ℝ) * (facVal D fi1 * facVal D fi2)) * gramRowSum D r rest) +
            gramRowSum D r rest ^ 2 := fun r _ => by simp only [gramRowSum]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsq, ← hdot]; ring

lemma runCertFast_gram_step {D : NormDensity} {cols : List (Nat × Nat × List Int)} {st a : Acc}
    (hst : st.WF)
    (h : (match cols with
      | [] => some st
      | (_, _, v0) :: _ =>
          let rk := v0.length
          let allDeg1 := cols.all (fun (f1, f2, _) => f1 == 0 && validFac f2)
          let allSmall := cols.all (fun (f1, f2, _) => smallFac f1 && smallFac f2)
          if rk ≤ 1000 && allColsSameLen rk cols && cols.all (fun (_, _, v) => vecBounded v) && (allDeg1 || allSmall) then
            some (emitGramColsSWAR rk M200S2 cols st)
          else none) = some a) : a.WF ∧ evalAcc (varVal D) st ≤ evalAcc (varVal D) a := by
  cases cols with
  | nil => simp only [Option.some.injEq] at h; subst h; exact ⟨hst, le_rfl⟩
  | cons hd tl =>
      rcases hd with ⟨f1, f2, v0⟩
      dsimp only at h; split_ifs at h with hcond
      · simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        rcases hcond with ⟨⟨⟨hrk, hlen⟩, hbdd⟩, hkind⟩
        have hlen' := allColsSameLen_spec v0.length _ hlen
        have hcols : ∀ c ∈ (f1, f2, v0) :: tl, c.2.2.length = v0.length ∧ vecBounded c.2.2 = true :=
          fun c hc => ⟨hlen' c hc, hbdd c hc⟩
        have hvalid : (∀ c ∈ (f1, f2, v0) :: tl, c.1 = 0 ∧ validFac c.2.1 = true) ∨
            (∀ c ∈ (f1, f2, v0) :: tl, smallFac c.1 = true ∧ smallFac c.2.1 = true) := by
          rcases hkind with h1 | h2
          · left; intro ⟨a1, a2, v⟩ hm; have := h1 (a1, a2, v) hm
            simp only [beq_iff_eq] at this; exact this
          · right; intro ⟨a1, a2, v⟩ hm; exact h2 (a1, a2, v) hm
        unfold emitGramColsSWAR
        split_ifs
        · obtain ⟨hwfRows, heRows⟩ := emitGramColsSWARRows_eval D hrk M200S2 ((f1, f2, v0) :: tl) [] hvalid hcols (fun _ h => by cases h)
          obtain ⟨hwfM, heM⟩ := mergeAccs_sound (varVal D) _ hwfRows
          refine ⟨mergeAcc_wf hst hwfM, ?_⟩
          rw [evalAcc_mergeAcc (varVal D) hst hwfM, heM, heRows]
          simp only [List.map_nil, List.sum_nil, zero_add]
          exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast m200s2_nonneg) (sum_nonneg fun _ _ => sq_nonneg _))
        · rw [emitGramColsSWARLoop_eq hrk M200S2 _ _ hcols]
          obtain ⟨hwf, he⟩ := emitGramCols_eval D M200S2 v0.length _ st hst hvalid hlen'
          refine ⟨hwf, ?_⟩
          rw [he]
          exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast m200s2_nonneg) (sum_nonneg fun _ _ => sq_nonneg _))

lemma runCertFast_wGram_step {D : NormDensity} {bb : Box15} (hbb : bb.holdsB D)
    {wp : WPoly} {cols : List (Nat × List Int)} {st a : Acc} (hst : st.WF)
    (h : (do
      let (wTerms, multW, _) ← wPolyDecode bb wp
      match cols with
      | [] => some st
      | (_, v0) :: _ =>
          let rk := v0.length
          if rk ≤ 1000 && cols.all (fun (f, v) => smallFac f && v.length == rk && vecBounded v) then
            some (emitWGramColsSWAR rk wTerms (M200 * multW) cols st)
          else none) = some a) : a.WF ∧ evalAcc (varVal D) st ≤ evalAcc (varVal D) a := by
  simp only [bind, Option.bind] at h
  cases hdec : wPolyDecode bb wp with
  | none => rw [hdec] at h; cases h
  | some wt =>
      rcases wt with ⟨wTerms, multW, isFine⟩
      rw [hdec] at h; dsimp only at h
      obtain ⟨hwNN, _, hSmall⟩ := wPolyDecode_sound hbb hdec
      cases cols with
      | nil => simp only [Option.some.injEq] at h; subst h; exact ⟨hst, le_rfl⟩
      | cons hd tl =>
          rcases hd with ⟨f0, v0⟩
          dsimp only at h; split_ifs at h with hcond
          · simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
            have hcols : ∀ c ∈ (f0, v0) :: tl, smallFac c.1 = true ∧ c.2.length = v0.length ∧ vecBounded c.2 = true := by
              intro ⟨f, v⟩ hm; have := hcond.2 (f, v) hm
              simp only [Bool.and_eq_true, beq_iff_eq] at this; exact ⟨this.1.1, this.1.2, this.2⟩
            rw [emitWGramColsSWAR_eq hcond.1 wTerms (M200 * multW) _ _
              (fun c hc => ⟨(hcols c hc).2.1, (hcols c hc).2.2⟩)]
            obtain ⟨hwf, he⟩ := emitWGramCols_eval D wTerms hSmall (M200 * multW) v0.length _ st hst
              (fun c hc => ⟨(hcols c hc).1, (hcols c hc).2.1⟩)
            refine ⟨hwf, ?_⟩
            rw [he]
            have hmw : 0 ≤ ((M200 * multW : Int) : ℝ) * evalWTerms D wTerms := by
              have h200 : (0 : ℝ) ≤ (M200 : ℝ) := by exact_mod_cast m200_nonneg
              push_cast; rw [mul_assoc]; exact mul_nonneg h200 hwNN
            exact le_add_of_nonneg_right (mul_nonneg hmw (sum_nonneg fun _ _ => sq_nonneg _))

lemma runCertFast_ps_step {D : NormDensity} {k : Nat} {cols : List (Nat × List Int × List Int)} {a : Acc}
    (h : (if 1 ≤ k && k ≤ 21 then
      match cols with
      | [] => some (Trie.empty, (0 : Int))
      | (_, c0, _) :: _ =>
          let rk := c0.length
          if rk ≤ 1000 && cols.all (fun (fp, cp, dp) => smallFac fp && cp.length == rk && dp.length == rk &&
              vecBounded cp && vecBounded dp) then
            some (emitMatPSchurColsSWAR rk k M200S2 cols (Trie.empty, 0))
          else none
    else none) = some a) : a.WF ∧ 0 ≤ evalAcc (varVal D) a := by
  split_ifs at h with hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    cases cols with
    | nil => simp only [Option.some.injEq] at h; subst h; simp [empty_acc_wf, evalAcc, evalTrieGo]
    | cons hd tl =>
        rcases hd with ⟨fp0, c0, d0⟩
        dsimp only at h; split_ifs at h with hcond
        · simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
          have hcols : ∀ c ∈ (fp0, c0, d0) :: tl, smallFac c.1 = true ∧ c.2.1.length = c0.length ∧
              c.2.2.length = c0.length ∧ vecBounded c.2.1 = true ∧ vecBounded c.2.2 = true := by
            intro ⟨fp, cp, dp⟩ hm; have := hcond.2 (fp, cp, dp) hm
            simp only [Bool.and_eq_true, beq_iff_eq] at this
            exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
          rw [emitMatPSchurColsSWAR_eq hcond.1 k M200S2 (fun c hc =>
            let h := hcols c hc; ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)]
          obtain ⟨hwf, he⟩ := emitMatPSchurCols_eval D hk.1 hk.2 M200S2 c0.length _ (.empty, 0) empty_acc_wf
            (fun c hc => let h := hcols c hc; ⟨h.1, h.2.1, h.2.2.1⟩)
          refine ⟨hwf, ?_⟩
          rw [he]; simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add]
          exact mul_nonneg (by exact_mod_cast m200s2_nonneg) (sum_nonneg fun _ _ => sq_nonneg _)


end C1aLower.A1.M345.Loss

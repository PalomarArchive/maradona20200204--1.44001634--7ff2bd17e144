/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345SwarSound.lean at 484d092. Modified for loss propagation.
-/
module
public import C1aLowerBound.Extension.SwarSteps

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath

noncomputable section
def wLoss (D : NormDensity) (bb : Box15) (x : Nat × WPoly × List (List Int × List Int)) : ℝ :=
  match wPolyDecode bb x.2.1, x.2.2 with
  | some (ws,m,_), (r,i)::vs =>
    ((blkMult x.1 * m : Int) : ℝ) * evalWTerms D ws *
      (((r,i)::vs).map (vecCost x.1 r.length)).sum
  | _, _ => 0

def mLoss (D : NormDensity) (x : Nat × List Nat × List (List (List Int × List Int))) : ℝ :=
  match x.2.2 with
  | ((r,i)::fs)::vs =>
    ((blkMult x.1 * BSCALE2 : Int) : ℝ) *
      ∑ t ∈ range x.2.2.length, matCost D x.1 r.length (x.2.1.zip (transposeModes x.2.1.length x.2.2)) t
  | _ => 0

lemma foldLoss {α : Type} (D : NormDensity) (f : QTrie2 → α → Option QTrie2) (cost : α → ℝ)
    (step : ∀ x q q', QTrie2.WF q → f q x = some q' →
      QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q' + cost x)
    (xs : List α) (q q' : QTrie2) (hq : QTrie2.WF q) (h : foldOptQTrie f xs q = some q') :
    QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q' + (xs.map cost).sum := by
  induction xs generalizing q with
  | nil => simp only [foldOptQTrie, Option.some.injEq] at h; subst q'; simpa using hq
  | cons x xs ih =>
    cases hx : f q x with
    | none => simp [foldOptQTrie,hx] at h
    | some m =>
      simp only [foldOptQTrie,hx] at h
      obtain ⟨hm,a⟩ := step x q m hq hx
      obtain ⟨ht,b⟩ := ih m hm h
      refine ⟨ht,?_⟩
      rw [List.map_cons,List.sum_cons]
      linarith only [a,b]
lemma runCertFast_wToep_qstep {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hbb : bb.holdsB D)
    {blk : Nat} {wp : WPoly} {vecs : List (List Int × List Int)} {q q' : QTrie2}
    (hq : QTrie2.WF q)
    (h : (do
      if blk > 2 then none
      let (wTerms, multW, isFine) ← wPolyDecode bb wp
      let mult := blkMult blk * multW
      let maxLen := if isFine then (if blk == 1 then 208 else 209) else (if blk == 1 then 21 else 22)
      match vecs with
      | [] => some q
      | (r0, _) :: _ =>
          let n := r0.length
          if 1 ≤ n && n ≤ maxLen && vecs.length ≤ 50 &&
             vecs.all (fun (r, i) => r.length == n && i.length == n && vecBounded r && vecBounded i) then
            some (addWTermsToQTrie blk (sumAutocorrSWAR n vecs) mult wTerms q)
          else none) = some q') : QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q' + wLoss D bb (blk,wp,vecs) := by
  by_cases hblk : blk > 2
  · simp [hblk] at h
  · simp only [hblk, ↓reduceIte, bind, Option.bind] at h
    cases hdec : wPolyDecode bb wp with
    | none => rw [hdec] at h; cases h
    | some wt =>
        rcases wt with ⟨wTerms, multW, isFine⟩
        rw [hdec] at h; dsimp only at h
        obtain ⟨hwNN, hFine, hSmall⟩ := wPolyDecode_sound hbb hdec
        have hwNN' : 0 ≤ ((blkMult blk * multW : Int) : ℝ) * evalWTerms D wTerms := by
          have hb : (0 : ℝ) ≤ (blkMult blk : ℝ) := by exact_mod_cast blkMult_nonneg blk
          push_cast; rw [mul_assoc]; exact mul_nonneg hb hwNN
        cases vecs with
        | nil => simp only [Option.some.injEq] at h; subst h; simpa [wLoss,hdec] using hq
        | cons v0 rest =>
            rcases v0 with ⟨r0, i0⟩
            set maxLen := if isFine then (if blk == 1 then 208 else 209) else (if blk == 1 then 21 else 22)
            dsimp only at h; split_ifs at h with hcond
            · simp only [Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨_, hmax⟩, hlenV⟩, hall⟩
              have hvecs : ∀ v ∈ (r0, i0) :: rest, v.1.length = r0.length ∧ v.2.length = r0.length ∧
                  vecBounded v.1 = true ∧ vecBounded v.2 = true := by
                intro ⟨r, i⟩ hm; have := hall (r, i) hm
                simp only [Bool.and_eq_true, beq_iff_eq] at this; exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
              have hbd : if blk == 1 then r0.length ≤ 208 else r0.length ≤ 209 := by
                dsimp only [maxLen] at hmax
                cases isFine <;> simp only [↓reduceIte, Bool.false_eq_true] at hmax <;> split_ifs at hmax ⊢ <;> omega
              have hwVal : (∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
                  ((if blk == 1 then r0.length ≤ 21 else r0.length ≤ 22) ∧
                   ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true) := by
                cases isFine
                · dsimp only [maxLen] at hmax; simp only [Bool.false_eq_true, ↓reduceIte] at hmax
                  exact Or.inr ⟨by split_ifs at hmax ⊢ <;> omega, hSmall⟩
                · exact Or.inl (hFine rfl)
              have hswar_len : (sumAutocorrSWAR r0.length ((r0, i0) :: rest)).length = r0.length := by
                unfold sumAutocorrSWAR unpackSwarPairs; simp [unpackSwarPairsGo_length]
              have hbd' : if blk == 1 then (sumAutocorrSWAR r0.length ((r0, i0) :: rest)).length ≤ 208
                          else (sumAutocorrSWAR r0.length ((r0, i0) :: rest)).length ≤ 209 := by
                rw [hswar_len]; exact hbd
              have hwVal' : (∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
                  ((if blk == 1 then (sumAutocorrSWAR r0.length ((r0, i0) :: rest)).length ≤ 21
                    else (sumAutocorrSWAR r0.length ((r0, i0) :: rest)).length ≤ 22) ∧
                   ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true) := by
                rw [hswar_len]; exact hwVal
              obtain ⟨hq', he'⟩ := addWTermsToQTrie_sound D (by omega) _ (blkMult blk * multW) hbd' wTerms q hq hwVal'
              have hge := (wToepSWAR_sound hΩ (by omega) hwNN' hbd hwVal hlenV hvecs).2
              have hev := (emitToepWeightedLoop_eval D (blk := blk) (by omega) wTerms (blkMult blk * multW) 0
                (sumAutocorrSWAR r0.length ((r0, i0) :: rest)) (.empty, 0) empty_acc_wf
                (by simpa using hbd') (by simpa using hwVal')).2
              unfold emitToepWeighted at hge
              rw [← evalCorrListFrom_eq_sum] at hev
              rw [hev] at hge
              simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add] at hge
              refine ⟨hq', ?_⟩
              simp only [wLoss,hdec]
              linarith only [he',hge]

lemma runCertFast_matToep_qstep {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {blk : Nat} {basis : List Nat} {facs : List (List (List Int × List Int))} {q q' : QTrie2}
    (hq : QTrie2.WF q)
    (h : (if blk ≤ 2 && basis.all smallFac then
      let maxLen := if blk == 1 then 21 else 22
      let mult := blkMult blk * BSCALE2
      let m := basis.length
      match facs with
      | [] => some q
      | f0 :: _ =>
          match f0 with
          | [] => some q
          | (r0, _) :: _ =>
              let n := r0.length
              if 1 ≤ n && n ≤ maxLen && facs.length ≤ 100 &&
                 facs.all (fun fac => fac.length == m &&
                   fac.all (fun (r, i) => r.length == n && i.length == n && vecBounded r && vecBounded i)) then
                let cols := transposeModes m facs
                some (accumMatLoop blk n mult (basis.zip cols) q)
              else none
    else none) = some q') : QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q' + mLoss D (blk,basis,facs) := by
  by_cases htop : (blk ≤ 2 && basis.all smallFac) = true
  · simp only [htop, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htop
    cases facs with
    | nil => simp only [Option.some.injEq] at h; subst h; simpa [mLoss] using hq
    | cons f0 rest =>
        cases f0 with
        | nil => simp only [Option.some.injEq] at h; subst h; simpa [mLoss] using hq
        | cons v0 frest =>
            rcases v0 with ⟨r0, i0⟩
            by_cases hcond : (1 ≤ r0.length && r0.length ≤ (if blk == 1 then 21 else 22) && (((r0, i0) :: frest) :: rest).length ≤ 100 &&
              (((r0, i0) :: frest) :: rest).all (fun fac => fac.length == basis.length &&
                fac.all (fun (r, i) => r.length == r0.length && i.length == r0.length && vecBounded r && vecBounded i))) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
              rcases hcond with ⟨⟨⟨_, hmax⟩, hlenF⟩, hall⟩
              have hfacs : ∀ fac ∈ ((r0, i0) :: frest) :: rest, fac.length = basis.length ∧
                  ∀ v ∈ fac, v.1.length = r0.length ∧ v.2.length = r0.length ∧
                    vecBounded v.1 = true ∧ vecBounded v.2 = true := by
                intro fac hf; have := hall fac hf
                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
                refine ⟨this.1, fun ⟨r, i⟩ hv => ?_⟩
                have hvi := this.2 (r, i) hv
                simp only [Bool.and_eq_true, beq_iff_eq] at hvi
                exact ⟨hvi.1.1.1, hvi.1.1.2, hvi.1.2, hvi.2⟩
              obtain ⟨_, hcols⟩ := transposeModes_spec basis.length r0.length _ hfacs
              have hz : ∀ t ∈ basis.zip (transposeModes basis.length (((r0, i0) :: frest) :: rest)),
                  smallFac t.1 = true ∧ t.2.length = (((r0, i0) :: frest) :: rest).length ∧
                  ∀ v ∈ t.2, v.1.length = r0.length ∧ v.2.length = r0.length ∧
                    vecBounded v.1 = true ∧ vecBounded v.2 = true := by
                intro t ht
                exact ⟨htop.2 t.1 (List.of_mem_zip ht).1, hcols t.2 (List.of_mem_zip ht).2⟩
              have hn : if blk == 1 then r0.length ≤ 21 else r0.length ≤ 22 := by
                split_ifs at hmax ⊢ <;> omega
              have hmult_nn : (0 : Int) ≤ blkMult blk * BSCALE2 :=
                Int.mul_nonneg (blkMult_nonneg blk) bscale2_nonneg
              obtain ⟨hq', _, heq⟩ := accumMatLoop_eq_eval D htop.1 hn (blkMult blk * BSCALE2) _ q (.empty, 0) hq empty_acc_wf (fun t ht => (hz t ht).1)
              have hge := (emitMatToepFastLoop_sound hΩ htop.1 hn hlenF hmult_nn hz).2
              have he0 : evalAcc (varVal D) (.empty, 0) = 0 := by simp [evalAcc, evalTrieGo]
              rw [he0, sub_zero] at heq
              refine ⟨hq', ?_⟩
              simp only [mLoss]
              linarith only [heq,hge]
            · simp only [hcond, ↓reduceIte] at h; cases h
  · simp only [htop, ↓reduceIte] at h; cases h

end

end C1aLower.A1.M345.Loss

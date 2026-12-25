/- Adapted from Pavel Akhtyamov, M345SwarSound (484d092), Apache-2.0.
Exact Gram contribution retained across all batching paths. -/
module
public import C1aLowerBound.Extension.M345SwarSound

@[expose] public section

namespace C1aLower.A1.M345.Loss
open Finset C1aLower.A1.SineSDPMath
noncomputable section
abbrev GCols := List (Nat × Nat × List Int)
def gramValue (D : NormDensity) (x : GCols) : ℝ :=
  (M200S2 : ℝ) * ∑ r ∈ range (x.headD (0,0,[])).2.2.length, gramRowSum D r x ^ 2

lemma gramFold (val : Nat → ℝ) (f : Acc → GCols → Option Acc) (g : GCols → ℝ)
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val a = evalAcc val st + g x)
    (xs : List GCols) (rem : Nat) (cur : Acc) (accs : List Acc) (res : Acc)
    (hc : cur.WF) (ha : ∀ a ∈ accs, a.WF)
    (h : foldChunkGramGo f xs rem cur accs = some res) :
    res.WF ∧ evalAcc val res = evalAcc val cur + (accs.map (evalAcc val)).sum + (xs.map g).sum := by
  have hz : evalAcc val (.empty,0) = 0 := by simp [evalAcc,evalTrieGo]
  induction xs generalizing rem cur accs with
  | nil =>
    simp only [foldChunkGramGo, Option.some.injEq] at h
    subst res
    obtain ⟨hw,he⟩ := mergeAccs_sound val (cur::accs) (by
      intro a hmem
      rcases List.mem_cons.mp hmem with rfl|hh
      · exact hc
      · exact ha a hh)
    exact ⟨hw,by simp [he]⟩
  | cons x xs ih =>
    unfold foldChunkGramGo at h
    split_ifs at h
    · cases hx : f (.empty,0) x with
      | none => rw [hx] at h; cases h
      | some b =>
        rw [hx] at h
        obtain ⟨hb,eb⟩ := hf x _ _ empty_acc_wf hx
        obtain ⟨hw,he⟩ := ih rem cur (b::accs) hc (by intro a hmem; rcases List.mem_cons.mp hmem with rfl|hm; exact hb; exact ha a hm) h
        exact ⟨hw,by rw [he]; simp only [List.map_cons,List.sum_cons,eb,hz]; ring⟩
    · cases rem with
      | zero =>
        cases hx : f (.empty,0) x with
        | none => rw [hx] at h; cases h
        | some b =>
          rw [hx] at h
          obtain ⟨hb,eb⟩ := hf x _ _ empty_acc_wf hx
          obtain ⟨hw,he⟩ := ih 15 b (cur::accs) hb (by intro a hmem; rcases List.mem_cons.mp hmem with rfl|hm; exact hc; exact ha a hm) h
          exact ⟨hw,by rw [he]; simp only [List.map_cons,List.sum_cons,eb,hz]; ring⟩
      | succ r =>
        cases hx : f cur x with
        | none => rw [hx] at h; cases h
        | some b =>
          rw [hx] at h
          obtain ⟨hb,eb⟩ := hf x _ _ hc hx
          obtain ⟨hw,he⟩ := ih r b accs hb ha h
          exact ⟨hw,by rw [he]; simp only [List.map_cons,List.sum_cons,eb]; ring⟩

lemma gramExact {D : NormDensity} {cols : List (Nat × Nat × List Int)} {st a : Acc}
    (hst : st.WF)
    (h : (match cols with
      | [] => some st
      | (_, _, v0) :: _ =>
          let rk := v0.length
          let allDeg1 := cols.all (fun (f1, f2, _) => f1 == 0 && validFac f2)
          let allSmall := cols.all (fun (f1, f2, _) => smallFac f1 && smallFac f2)
          if rk ≤ 1000 && allColsSameLen rk cols && cols.all (fun (_, _, v) => vecBounded v) && (allDeg1 || allSmall) then
            some (emitGramColsSWAR rk M200S2 cols st)
          else none) = some a) : a.WF ∧ evalAcc (varVal D) a = evalAcc (varVal D) st + gramValue D cols := by
  cases cols with
  | nil => simp only [Option.some.injEq] at h; subst h; exact ⟨hst, by simp [gramValue]⟩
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
          rfl
        · rw [emitGramColsSWARLoop_eq hrk M200S2 _ _ hcols]
          obtain ⟨hwf, he⟩ := emitGramCols_eval D M200S2 v0.length _ st hst hvalid hlen'
          refine ⟨hwf, ?_⟩
          rw [he]
          rfl

lemma runCertFast_gram {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {st : Acc} (hrun : runCertFast bb c = some st) :
    st.WF ∧ (c.gramCols.map (gramValue D)).sum ≤ evalAcc (varVal D) st + regularLoss D bb c := by
  unfold runCertFast at hrun
  change Option.bind _ _ = some st at hrun
  rcases Option.bind_eq_some_iff.mp hrun with ⟨s0, h0, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨s1, h1, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨s2, h2, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨s3, h3, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨s4, h4, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨qW, hW, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨⟨q0, q2⟩, hM, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨stG, hG, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨stWG, hWG, hrun⟩
  obtain ⟨hw0, he0⟩ := runCertFast_st0_sound hΩ c h0 h1 h2 h3 h4
  obtain ⟨hwqW, heqW⟩ := foldLoss D _ (wLoss D bb) (fun ⟨blk, wp, vecs⟩ q q' hq ha =>
    runCertFast_wToep_qstep hΩ hbb hq ha) c.wToep (.empty, .empty) qW qTrie2_empty_wf hW
  obtain ⟨hwqM, heqM⟩ := foldLoss D _ (mLoss D) (fun ⟨blk, basis, facs⟩ q q' hq ha =>
    runCertFast_matToep_qstep hΩ hq ha) c.matToep qW (q0, q2) hwqW hM
  obtain ⟨hwQ0, heQ0⟩ := emitQTrieGo_sound D (by omega : 0 ≤ 2) 4 0 1 q0 hwqM.1
  obtain ⟨hwQ2, heQ2⟩ := emitQTrieGo_sound D (by omega : 2 ≤ 2) 4 0 1 q2 hwqM.2
  set stWM := mergeAcc (emitQTrieGo 0 0 1 q0) (emitQTrieGo 2 0 1 q2)
  have hwWM : stWM.WF := mergeAcc_wf hwQ0 hwQ2
  have heWM : 0 ≤ evalAcc (varVal D) stWM + ((c.wToep.map (wLoss D bb)).sum + (c.matToep.map (mLoss D)).sum) := by
    dsimp only [stWM]; rw [evalAcc_mergeAcc (varVal D) hwQ0 hwQ2, heQ0, heQ2]
    have h00 := evalQTrie2_empty D
    unfold evalQTrie2 at heqW heqM h00; linarith
  obtain ⟨hwG, heG⟩ := gramFold (varVal D) _ (gramValue D) (fun cols st a hst ha => gramExact hst ha) c.gramCols 16 (.empty,0) [] stG empty_acc_wf (by simp) hG
  rw [show evalAcc (varVal D) (.empty,0) = 0 by simp [evalAcc,evalTrieGo]] at heG
  simp only [List.map_nil,List.sum_nil,zero_add] at heG
  obtain ⟨hwWG, heWG⟩ := mapMergeChunk_sound (varVal D) _ c.wGramCols (fun ⟨wp, cols⟩ st a hst ha =>
    runCertFast_wGram_step hbb hst ha) hWG
  have hC : ∃ stC : Acc, stC.WF ∧ 0 ≤ evalAcc (varVal D) stC ∧
      (do
        let stPS ← mapMerge (fun (k, cols) =>
          if 1 ≤ k && k ≤ 21 then
            match cols with
            | [] => some (Trie.empty, 0)
            | (_, c0, _) :: _ =>
                let rk := c0.length
                if rk ≤ 1000 && cols.all (fun (fp, cp, dp) => smallFac fp && cp.length == rk && dp.length == rk &&
                    vecBounded cp && vecBounded dp) then
                  some (emitMatPSchurColsSWAR rk k M200S2 cols (Trie.empty, 0))
                else none
          else none) c.matPSchur
        let stPB : Acc ← match c.matPBound with
          | none => some (Trie.empty, 0)
          | some (K, cols) =>
              if K ≤ 21 then
                match cols with
                | [] => some (Trie.empty, 0)
                | (_, c0) :: _ =>
                    let rk := c0.length
                    if rk ≤ 1000 && cols.all (fun (fp, cp) => smallFac fp && cp.length == rk && vecBounded cp) then
                      some (emitMatPBoundColsSWAR rk K M2S2 cols (Trie.empty, 0))
                    else none
              else none
        some (mergeAccs [s4, stWM, stG, stWG, stC, stPS, stPB])) = some st := by
    cases hcab : c.cabCols with
    | none =>
        rw [hcab] at hrun; dsimp only [bind, Option.bind] at hrun
        exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo,pbLoss], hrun⟩
    | some p =>
        rcases p with ⟨colsA, colsB⟩; rw [hcab] at hrun; dsimp only at hrun
        split_ifs at hrun with hkc
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkc
          cases colsA with
          | nil =>
              dsimp only [bind, Option.bind] at hrun
              exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo,pbLoss], hrun⟩
          | cons v0 rest =>
              dsimp only at hrun; split_ifs at hrun with hcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hcond
                have hA : ∀ v ∈ v0 :: rest, v.length = v0.length ∧ vecBounded v = true := fun v hv => hcond.1.2 v hv
                have hB : ∀ v ∈ colsB, v.length = v0.length ∧ vecBounded v = true := fun v hv => hcond.2 v hv
                dsimp only [bind, Option.bind] at hrun
                refine ⟨emitCabColsSWAR v0.length M100S2 (v0 :: rest) colsB (Trie.empty, 0), ?_, ?_, hrun⟩
                · rw [emitCabColsSWAR_eq hcond.1.1 M100S2 hA hB]
                  exact (emitCabCols_sound D m100s2_nonneg hkc.1.1 hkc.1.2 hkc.2
                    (fun v hv => (hA v hv).1) (fun v hv => (hB v hv).1) empty_acc_wf).1
                · rw [emitCabColsSWAR_eq hcond.1.1 M100S2 hA hB]
                  have he := (emitCabCols_sound D m100s2_nonneg hkc.1.1 hkc.1.2 hkc.2
                    (fun v hv => (hA v hv).1) (fun v hv => (hB v hv).1) empty_acc_wf).2
                  simpa [evalAcc, evalTrieGo] using he
              · simp [bind, Option.bind] at hrun
        · simp [bind, Option.bind] at hrun
  rcases hC with ⟨stC, hwC, heC, hrun⟩
  rcases Option.bind_eq_some_iff.mp hrun with ⟨stPS, hPS, hrun⟩
  obtain ⟨hwPS, hePS⟩ := mapMerge_sound (varVal D) _ c.matPSchur (fun ⟨k, cols⟩ _ a ha =>
    runCertFast_ps_step ha) hPS
  have hPB : ∃ stPB : Acc, stPB.WF ∧ 0 ≤ evalAcc (varVal D) stPB + pbLoss D c.matPBound ∧
      some (mergeAccs [s4, stWM, stG, stWG, stC, stPS, stPB]) = some st := by
    cases hpb : c.matPBound with
    | none =>
        rw [hpb] at hrun; dsimp only [bind, Option.bind] at hrun
        exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo,pbLoss], hrun⟩
    | some p =>
        rcases p with ⟨K, cols⟩; rw [hpb] at hrun; dsimp only at hrun
        split_ifs at hrun with hK
        · cases cols with
          | nil =>
              dsimp only [bind, Option.bind] at hrun
              exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo,pbLoss], hrun⟩
          | cons hd tl =>
              rcases hd with ⟨fp0, c0⟩; dsimp only at hrun; split_ifs at hrun with hcond
              · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
                have hcols : ∀ x ∈ (fp0, c0) :: tl, smallFac x.1 = true ∧ x.2.length = c0.length ∧ vecBounded x.2 = true := by
                  intro ⟨fp, cp⟩ hm; have := hcond.2 (fp, cp) hm
                  simp only [Bool.and_eq_true, beq_iff_eq] at this; exact ⟨this.1.1, this.1.2, this.2⟩
                dsimp only [bind, Option.bind] at hrun
                refine ⟨emitMatPBoundColsSWAR c0.length K M2S2 ((fp0, c0) :: tl) (Trie.empty, 0), ?_, ?_, hrun⟩
                · rw [emitMatPBoundColsSWAR_eq hcond.1 K M2S2 (fun x hx => ⟨(hcols x hx).2.1, (hcols x hx).2.2⟩)]
                  exact (emitMatPBoundCols_eval D hK M2S2 c0.length _ (.empty, 0) empty_acc_wf
                    (fun x hx => ⟨(hcols x hx).1, (hcols x hx).2.1⟩)).1
                · rw [emitMatPBoundColsSWAR_eq hcond.1 K M2S2 (fun x hx => ⟨(hcols x hx).2.1, (hcols x hx).2.2⟩)]
                  have he := (emitMatPBoundCols_eval D hK M2S2 c0.length _ (.empty, 0) empty_acc_wf
                    (fun x hx => ⟨(hcols x hx).1, (hcols x hx).2.1⟩)).2
                  rw [he]; simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add]

                  unfold pbLoss
                  have h := C1aLower.A1.Perturb.parseval_loss D hΩ K
                  have hm : (0 : ℝ) ≤ (M2S2 : ℝ) := by exact_mod_cast m2s2_nonneg
                  have he2 := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr h))
                    (sum_nonneg (s := range c0.length) fun r _ =>
                      sq_nonneg (pbRowSum D r ((fp0,c0)::tl)))
                  linarith only [he2]
              · simp [bind, Option.bind] at hrun
        · simp [bind, Option.bind] at hrun
  rcases hPB with ⟨stPB, hwPB, hePB, hfin⟩
  simp only [Option.some.injEq] at hfin; subst hfin
  obtain ⟨hwf, he⟩ := mergeAccs_sound (varVal D) [s4, stWM, stG, stWG, stC, stPS, stPB] (by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨hwf, ?_⟩; rw [he]; unfold regularLoss; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith

lemma checkPartEqB_gram {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {negB : BucketsAcc}
    (hchk : checkPartEqB bb c negB = true) : evalBucketsAcc (varVal D) negB + (c.gramCols.map (gramValue D)).sum ≤ regularLoss D bb c := by
  unfold checkPartEqB at hchk
  cases hrun : runCertFast bb c with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      rw [hrun] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨_, hge⟩ := runCertFast_gram hΩ hbb hrun
      have hb := eqNegBuckets_sound (varVal D) st.1.toBuckets16 negB.1 hchk.1
      rw [evalBuckets_toBuckets16] at hb
      have hc : (st.2 : ℝ) + (negB.2 : ℝ) = 0 := by exact_mod_cast hchk.2
      unfold evalAcc at hge; unfold evalBucketsAcc; linarith

#check @runCertFast_gram
#print axioms runCertFast_gram
#check @checkPartEqB_gram
#print axioms checkPartEqB_gram
end

end C1aLower.A1.M345.Loss

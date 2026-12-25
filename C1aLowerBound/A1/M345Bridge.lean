/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.NormBound
public import C1aLowerBound.A1.M345Pack
public import C1aLowerBound.A1.M345SwarSound
public import C1aLowerBound.A1.M345Period2Sound

/-!
# End-to-End Bridge for `M345 V4`: Split-Cert Closing, `Box15` Partition, and `C1a ≥ 144/100` (`M345Bridge`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Real C1aLower C1aLower.A1.SineSDPMath

lemma unpackChunk160_wf : ∀ (k x : Nat) (t : Trie), t.WF 10 → (unpackChunk160 k x t).WF 10
  | 0, _, _, h => h
  | k + 1, x, t, h => by
      unfold unpackChunk160
      apply unpackChunk160_wf
      split_ifs
      · exact h
      · exact Trie.add_wf 10 _ _ t h (Nat.mod_lt _ (by omega))

lemma unpackAcc160List_wf : ∀ (xs : List Nat) (n : Nat) (acc : List Trie),
    (∀ t ∈ acc, t.WF 10) → ∀ t ∈ unpackAcc160List xs n acc, t.WF 10
  | [], _, _, h => h
  | x :: xs, n, acc, h => by
      unfold unpackAcc160List
      split_ifs
      · exact h
      · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
        · exact unpackChunk160_wf _ _ _ (by simp [Trie.WF])
        · exact h t ht
      · exact unpackAcc160List_wf xs _ _ fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · exact unpackChunk160_wf _ _ _ (by simp [Trie.WF])
          · exact h t ht

lemma mergeTriePair_wf : ∀ (ts : List Trie), (∀ t ∈ ts, t.WF 10) → ∀ t ∈ mergeTriePair ts, t.WF 10
  | [], _ => fun _ ht => by cases ht
  | [a], h => h
  | a :: b :: rest, h => fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Trie.merge_wf 10 _ _ (h a (by simp)) (h b (by simp))
      · exact mergeTriePair_wf rest (fun x hx => h x (by simp [hx])) t ht

lemma mergeTrieAll_wf : ∀ (fuel : Nat) (ts : List Trie), (∀ t ∈ ts, t.WF 10) → (mergeTrieAll fuel ts).WF 10
  | 0, [], _ => by simp [mergeTrieAll, Trie.WF]
  | _ + 1, [], _ => by simp [mergeTrieAll, Trie.WF]
  | 0, [a], h => by simp [mergeTrieAll]; exact h a (by simp)
  | _ + 1, [a], h => by simp [mergeTrieAll]; exact h a (by simp)
  | 0, a :: b :: rest, h => by
      have hfold : ∀ (l : List Trie) (acc : Trie), acc.WF 10 → (∀ t ∈ l, t.WF 10) → (l.foldl (Trie.merge 10) acc).WF 10 := by
        intro l; induction l with
        | nil => intro acc ha _; exact ha
        | cons x xs ih => intro acc ha hl; exact ih _ (Trie.merge_wf 10 _ _ ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))
      simpa [mergeTrieAll] using hfold (b :: rest) a (h a (by simp)) (fun y hy => h y (by simp [hy]))
  | f + 1, a :: b :: rest, h => by
      simpa [mergeTrieAll] using mergeTrieAll_wf f _ (mergeTriePair_wf _ h)

lemma unpackAcc160_wf (chunks : List Nat) : (unpackAcc160 chunks).WF := by
  cases chunks with
  | nil => simp [unpackAcc160, Acc.WF, Trie.WF]
  | cons hdr body =>
      exact mergeTrieAll_wf 12 _ (unpackAcc160List_wf body _ [] (fun _ h => by cases h))

private lemma list_sum_nonpos : ∀ (l : List ℝ), (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.sum_cons]
      linarith [h x (by simp), list_sum_nonpos xs (fun y hy => h y (by simp [hy]))]

inductive NegList (D : NormDensity) : List Acc → Prop
  | nil : NegList D []
  | cons {a : Acc} {as : List Acc} : a.WF → evalAcc (varVal D) a ≤ 0 → NegList D as → NegList D (a :: as)

lemma NegList.to_forall {D : NormDensity} :
    ∀ {as : List Acc}, NegList D as → ∀ a ∈ as, a.WF ∧ evalAcc (varVal D) a ≤ 0
  | _, .nil, _, h => by simp at h
  | _, .cons hwf hle rest, a, ha => by
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨hwf, hle⟩
      · exact rest.to_forall a ha

lemma NegList.step160 {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) (raw neg : List Nat)
    (h : checkPartEq bb (unpackCert raw) (unpackAcc160 neg) = true)
    {as : List Acc} (rest : NegList D as) : NegList D (unpackAcc160 neg :: as) :=
  .cons (unpackAcc160_wf neg) (checkPartEq_sound hΩ hbb (unpackAcc160_wf neg) h) rest

lemma NegList.closePartL1 {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) {raw : List Nat} {eps : List (Nat × Nat)} {as : List Acc}
    (h : NegList D as) (hchk : checkPartCloseL1 bb (unpackCert raw) eps as = true) : False := by
  unfold checkPartCloseL1 at hchk
  cases hrun : runCertFast bb (unpackCert raw) with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      cases hep : runEndpoints eps with
      | none => rw [hrun, hep] at hchk; cases hchk
      | some stEp =>
          rw [hrun, hep] at hchk
          obtain ⟨hstWF, hstGe⟩ := runCertFast_sound hΩ hbb hrun
          obtain ⟨hmWF, hmEq⟩ := mergeAccs_sound (varVal D) as (fun a ha => (h.to_forall a ha).1)
          have hle0 : evalAcc (varVal D) (mergeAccs as) ≤ 0 := by
            rw [hmEq]; exact list_sum_nonpos _ fun r hr => by
              simp only [List.mem_map] at hr; rcases hr with ⟨a, ha, rfl⟩; exact (h.to_forall a ha).2
          have hnegWF : (negAcc (mergeAccs as)).WF := negAcc_wf hmWF
          have hnegGe : 0 ≤ evalAcc (varVal D) (negAcc (mergeAccs as)) := by rw [evalAcc_negAcc]; linarith
          have hregWF : (mergeAcc st (negAcc (mergeAccs as))).WF := mergeAcc_wf hstWF hnegWF
          have hregGe : 0 ≤ evalAcc (varVal D) (mergeAcc st (negAcc (mergeAccs as))) := by
            rw [evalAcc_mergeAcc (varVal D) hstWF hnegWF]; linarith
          obtain ⟨hwEp, hgeEp⟩ := runEndpoints_sound hΩ hep
          have hscWF : (scaleAcc BSCALE2 (mergeAcc st (negAcc (mergeAccs as)))).WF := scaleAcc_wf BSCALE2 hregWF
          have hscGe : 0 ≤ evalAcc (varVal D) (scaleAcc BSCALE2 (mergeAcc st (negAcc (mergeAccs as)))) := by
            rw [evalAcc_scaleAcc (varVal D) BSCALE2]
            exact mul_nonneg (by norm_num [BSCALE2]) hregGe
          have htot := evalAcc_mergeAcc (varVal D) hscWF hwEp
          have hlt := checkNegSumL1_sound (varVal D) _ (abs_varVal_le_one D) hchk
          linarith

inductive NegListP (D : NormDensity) : List PairsAcc → Prop
  | nil : NegListP D []
  | cons {p : PairsAcc} {ps : List PairsAcc} : evalPairsAcc (varVal D) p ≤ 0 → NegListP D ps → NegListP D (p :: ps)

lemma NegListP.to_forall {D : NormDensity} :
    ∀ {ps : List PairsAcc}, NegListP D ps → ∀ p ∈ ps, evalPairsAcc (varVal D) p ≤ 0
  | _, .nil, _, h => by simp at h
  | _, .cons hle rest, p, hp => by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hle
      · exact rest.to_forall p hp

lemma NegListP.step160 {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) (raw neg : List Nat)
    (h : checkPartEqP bb (unpackCert raw) (unpackPairs160 neg) = true)
    {ps : List PairsAcc} (rest : NegListP D ps) : NegListP D (unpackPairs160 neg :: ps) :=
  .cons (checkPartEqP_sound hΩ hbb h) rest

lemma NegListP.closePartL1 {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) {raw : List Nat} {eps : List (Nat × Nat)} {ps : List PairsAcc}
    (h : NegListP D ps) (hchk : checkPartCloseL1P bb (unpackCert raw) eps ps = true) : False := by
  unfold checkPartCloseL1P at hchk
  cases hrun : runCertFast bb (unpackCert raw) with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      cases hep : runEndpoints eps with
      | none => rw [hrun, hep] at hchk; cases hchk
      | some stEp =>
          cases hneg : mergePairsLoop 10 ps with
          | none => rw [hrun, hep, hneg] at hchk; cases hchk
          | some negTot =>
              rw [hrun, hep, hneg] at hchk
              dsimp only at hchk
              cases hreg : mergePairsAcc (st.1.toPairs, st.2) (negPairsGo negTot.1 [], -negTot.2) with
              | none => rw [hreg] at hchk; cases hchk
              | some reg =>
                  rw [hreg] at hchk; dsimp only at hchk
                  cases htot : mergePairsAcc (scalePairsGo BSCALE2 reg.1 [], BSCALE2 * reg.2) (stEp.1.toPairs, stEp.2) with
                  | none => rw [htot] at hchk; cases hchk
                  | some tot =>
                      rw [htot] at hchk
                      simp only [decide_eq_true_eq] at hchk
                      obtain ⟨_, hstGe⟩ := runCertFast_sound hΩ hbb hrun
                      obtain ⟨_, hgeEp⟩ := runEndpoints_sound hΩ hep
                      have hnegLe : evalPairsAcc (varVal D) negTot ≤ 0 := by
                        rw [mergePairsLoop_eval (varVal D) 10 ps negTot hneg]
                        exact list_sum_nonpos _ fun r hr => by
                          simp only [List.mem_map] at hr; rcases hr with ⟨p, hp, rfl⟩; exact h.to_forall p hp
                      have hregEq := mergePairsAcc_eval (varVal D) hreg
                      have hregGe : 0 ≤ evalPairsAcc (varVal D) reg := by
                        rw [hregEq]
                        simp only [evalPairsAcc, evalPairs_toPairs, negPairsGo_eval, evalPairs, zero_sub, Int.cast_neg] at *
                        unfold evalAcc at hstGe; linarith
                      have htotEq := mergePairsAcc_eval (varVal D) htot
                      have htotGe : 0 ≤ evalPairsAcc (varVal D) tot := by
                        rw [htotEq]
                        simp only [evalPairsAcc, evalPairs_toPairs, scalePairsGo_eval, evalPairs, zero_add, Int.cast_mul] at *
                        have hsc : 0 ≤ (BSCALE2 : ℝ) * ((reg.2 : ℝ) + evalPairs (varVal D) reg.1) :=
                          mul_nonneg (by norm_num [BSCALE2]) hregGe
                        unfold evalAcc at hgeEp; linarith
                      have habs := evalPairs_le_absSumPairsGo (varVal D) (abs_varVal_le_one D) tot.1 0
                      simp only [Int.cast_zero, add_zero] at habs
                      have hlt : ((tot.2 + absSumPairsGo tot.1 0 : Int) : ℝ) < 0 := by exact_mod_cast hchk
                      push_cast at hlt
                      unfold evalPairsAcc at htotGe; linarith

inductive NegListB (D : NormDensity) : List BucketsAcc → Prop
  | nil : NegListB D []
  | cons {p : BucketsAcc} {ps : List BucketsAcc} : evalBucketsAcc (varVal D) p ≤ 0 → NegListB D ps → NegListB D (p :: ps)

lemma NegListB.to_forall {D : NormDensity} :
    ∀ {ps : List BucketsAcc}, NegListB D ps → ∀ p ∈ ps, evalBucketsAcc (varVal D) p ≤ 0
  | _, .nil, _, h => by simp at h
  | _, .cons hle rest, p, hp => by
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hle
      · exact rest.to_forall p hp

lemma NegListB.step160 {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) (raw : List Nat) (neg : Int × List (Nat × List Nat))
    (h : checkPartEqB bb (unpackCert raw) (unpackBuckets160 neg) = true)
    {ps : List BucketsAcc} (rest : NegListB D ps) : NegListB D (unpackBuckets160 neg :: ps) :=
  .cons (checkPartEqB_sound hΩ hbb h) rest

lemma NegListB.closePartL1 {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) {raw : List Nat} {eps : List (Nat × Nat)} {ps : List BucketsAcc}
    (h : NegListB D ps) (hchk : checkPartCloseL1B bb (unpackCert raw) eps ps = true) : False := by
  unfold checkPartCloseL1B at hchk
  cases hrun : runCertFast bb (unpackCert raw) with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      cases hep : runEndpoints eps with
      | none => rw [hrun, hep] at hchk; cases hchk
      | some stEp =>
          rw [hrun, hep] at hchk
          dsimp only at hchk
          simp only [decide_eq_true_eq] at hchk
          obtain ⟨_, hstGe⟩ := runCertFast_sound hΩ hbb hrun
          obtain ⟨_, hgeEp⟩ := runEndpoints_sound hΩ hep
          set negTot := mergeBucketsLoop 10 ps
          have hnegLe : evalBucketsAcc (varVal D) negTot ≤ 0 := by
            rw [mergeBucketsLoop_eval (varVal D) 10 ps]
            exact list_sum_nonpos _ fun r hr => by
              simp only [List.mem_map] at hr; rcases hr with ⟨p, hp, rfl⟩; exact h.to_forall p hp
          set reg := mergeBucketsAcc (st.1.toBuckets16, st.2) (negTot.1.map negPairs, -negTot.2)
          have hregGe : 0 ≤ evalBucketsAcc (varVal D) reg := by
            show 0 ≤ evalBucketsAcc (varVal D) (mergeBucketsAcc _ _)
            rw [mergeBucketsAcc_eval]
            simp only [evalBucketsAcc, evalBuckets_toBuckets16, evalBuckets_map_neg, Int.cast_neg] at hnegLe ⊢
            unfold evalAcc at hstGe; linarith
          set tot := mergeBucketsAcc (reg.1.map (scalePairs BSCALE2), BSCALE2 * reg.2) (stEp.1.toBuckets16, stEp.2)
          have htotGe : 0 ≤ evalBucketsAcc (varVal D) tot := by
            show 0 ≤ evalBucketsAcc (varVal D) (mergeBucketsAcc _ _)
            rw [mergeBucketsAcc_eval]
            simp only [evalBucketsAcc, evalBuckets_toBuckets16, evalBuckets_map_scale, Int.cast_mul] at hregGe ⊢
            have hsc : 0 ≤ (BSCALE2 : ℝ) * ((reg.2 : ℝ) + evalBuckets (varVal D) reg.1) :=
              mul_nonneg (by norm_num [BSCALE2]) hregGe
            unfold evalAcc at hgeEp; linarith
          have habs := evalBuckets_le_absSumBuckets (varVal D) (abs_varVal_le_one D) tot.1
          have hlt : ((tot.2 + absSumBuckets tot.1 : Int) : ℝ) < 0 := by exact_mod_cast hchk
          push_cast at hlt
          unfold evalBucketsAcc at htotGe; linarith

private lemma NegListB.closePartL1P2Aux {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) {raw : List Nat} {eps : List (Nat × Nat)} {ps : List BucketsAcc}
    {p2Neg : Option BucketsAcc}
    (h : NegListB D ps)
    (hp2 : ∀ b, p2Neg = some b → evalBucketsAcc (varVal D) b ≤ 0)
    (hchk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps p2Neg ps = true) : False := by
  unfold checkPartCloseL1BP2Neg at hchk
  cases hrun : runCertFast bb (unpackCert raw) with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      cases hep : runEndpoints eps with
      | none => rw [hrun, hep] at hchk; cases hchk
      | some stEp =>
          rw [hrun, hep] at hchk
          dsimp only at hchk
          simp only [decide_eq_true_eq] at hchk
          obtain ⟨_, hstGe⟩ := runCertFast_sound hΩ hbb hrun
          obtain ⟨_, hgeEp⟩ := runEndpoints_sound hΩ hep
          set negTot := mergeBucketsLoop 10 ps
          have hnegLe : evalBucketsAcc (varVal D) negTot ≤ 0 := by
            rw [mergeBucketsLoop_eval (varVal D) 10 ps]
            exact list_sum_nonpos _ fun r hr => by
              simp only [List.mem_map] at hr; rcases hr with ⟨p, hp, rfl⟩; exact h.to_forall p hp
          set scSt : BucketsAcc := ((st.1.toBuckets16).map (scalePairs BSCALE2), BSCALE2 * st.2)
          set scNeg : BucketsAcc := (negTot.1.map (scalePairs (-BSCALE2)), (-BSCALE2) * negTot.2)
          set scReg := mergeBucketsAcc scSt scNeg
          have hscRegGe : 0 ≤ evalBucketsAcc (varVal D) scReg := by
            show 0 ≤ evalBucketsAcc (varVal D) (mergeBucketsAcc _ _)
            rw [mergeBucketsAcc_eval]
            simp only [scSt, scNeg, evalBucketsAcc, evalBuckets_map_scale, evalBuckets_toBuckets16,
              Int.cast_mul, Int.cast_neg] at hnegLe ⊢
            have h1 : 0 ≤ (BSCALE2 : ℝ) * ((st.2 : ℝ) + evalTrieGo (varVal D) 0 1 st.1) :=
              mul_nonneg (by norm_num [BSCALE2]) hstGe
            have h2 : 0 ≤ -(BSCALE2 : ℝ) * ((negTot.2 : ℝ) + evalBuckets (varVal D) negTot.1) := by
              nlinarith [show (0 : ℝ) ≤ (BSCALE2 : ℝ) by norm_num [BSCALE2]]
            linarith
          set tot0 := mergeBucketsAcc scReg (stEp.1.toBuckets16, stEp.2)
          have htot0Ge : 0 ≤ evalBucketsAcc (varVal D) tot0 := by
            show 0 ≤ evalBucketsAcc (varVal D) (mergeBucketsAcc _ _)
            rw [mergeBucketsAcc_eval]
            simp only [evalBucketsAcc, evalBuckets_toBuckets16] at hscRegGe ⊢
            unfold evalAcc at hgeEp; linarith
          set tot := match p2Neg with
            | none => tot0
            | some p2N => mergeBucketsAcc tot0 (p2N.1.map negPairs, -p2N.2)
          have htotGe : 0 ≤ evalBucketsAcc (varVal D) tot := by
            cases hp : p2Neg with
            | none => simpa [tot, hp] using htot0Ge
            | some p2N =>
                have hp2Le := hp2 p2N hp
                simp only [tot, hp]
                rw [mergeBucketsAcc_eval]
                simp only [evalBucketsAcc, evalBuckets_map_neg, Int.cast_neg] at hp2Le htot0Ge ⊢
                linarith
          have habs := evalBuckets_le_absSumBuckets (varVal D) (abs_varVal_le_one D) tot.1
          have hlt : ((tot.2 + absSumBuckets tot.1 : Int) : ℝ) < 0 := by exact_mod_cast hchk
          push_cast at hlt
          unfold evalBucketsAcc at htotGe; linarith

lemma NegListB.closePartL1P2None {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) {raw : List Nat} {eps : List (Nat × Nat)} {ps : List BucketsAcc}
    (h : NegListB D ps)
    (hchk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps none ps = true) : False :=
  NegListB.closePartL1P2Aux hΩ hbb h (fun _ hb => by cases hb) hchk

lemma NegListB.closePartL1P2Some {D : NormDensity} {bb : Box15} (hΩ : D.Ω ≤ 144 / 100)
    (hbb : bb.holdsB D) {raw : List Nat} {eps : List (Nat × Nat)} {ps : List BucketsAcc}
    {p2 : P2Cert} {p2Neg : BucketsAcc}
    (h : NegListB D ps)
    (hp2 : checkP2EqB p2 p2Neg = true)
    (hchk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some p2Neg) ps = true) : False :=
  NegListB.closePartL1P2Aux hΩ hbb h (fun _ hb => by
    simp only [Option.some.injEq] at hb; subst hb; exact checkP2EqB_sound hΩ hp2) hchk

lemma splitBoxB {D : NormDensity} {bb bL bR : Box15} (hbb : bb.holdsB D) (r : Nat) (mid : Int)
    (hL : bb.tightHi r mid = bL) (hR : bb.tightLo r mid = bR)
    (fL : bL.holdsB D → False) (fR : bR.holdsB D → False) : False := by
  rcases le_total (10000 * bMom D.h r) (mid : ℝ) with h | h
  · exact fL (hL ▸ Box15.tightHi_holdsB hbb h)
  · exact fR (hR ▸ Box15.tightLo_holdsB hbb h)

theorem C1a_ge_144_of_refutation (hD : ∀ D : NormDensity, D.Ω ≤ 144 / 100 → False) :
    (144 / 100 : ℝ) ≤ Constant1a.C1a :=
  C1a_ge_of_normalized_bound (by norm_num) fun h hm h0 hsupp hl2 hint h1 Ω hΩ =>
    normDensity_of_normalized (by norm_num) (fun D => by
      by_contra hlt; push Not at hlt
      exact hD D (by linarith : D.Ω ≤ 144 / 100)) hm h0 hsupp hl2 hint h1 hΩ

end C1aLower.A1.M345

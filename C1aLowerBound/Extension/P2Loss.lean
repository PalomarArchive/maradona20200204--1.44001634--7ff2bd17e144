/- Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345Period2Math and M345Period2Sound (484d092).
Exact change of cap, retaining the original rounding errors. -/
module
public import C1aLowerBound.Extension.P2Shift
public import C1aLowerBound.A1.M345Period2Sound
import all C1aLowerBound.A1.M345Period2Sound
@[expose] public section

namespace C1aLower.A1.M345.Perturbed
open MeasureTheory Set Real Complex Finset
open C1aLower.A1 C1aLower.A1.SineSDPMath
noncomputable section

def bCost (w : Nat) : ℝ := 200 * (w : ℝ) * (LSCALE : ℝ) * (817 / 50000000)
def shifted (D : NormDensity) (kind : Nat) : ℤ → Bool → ℝ :=
  match kind with
  | 0 => newR D
  | 1 => newCosine D
  | _ => newAuto D

def form (f : ℤ → Bool → ℝ) (n : Nat) (u : Nat → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, u i * u j * evalPairedEntry f n i j

def changeQ (D : NormDensity) (k n : Nat) (rows : List (List Int)) :=
  200 * ∑ c ∈ range (rows.headD []).length,
    let u := fun i => ((rows.getD i []).getD c 0 : ℝ)
    form (shifted D k) n u - form (toepFunc D k) n u

def lastWeight (p : P2Cert) : Nat :=
  ((do
      let (ws1, _) ← emitP2SamplingLoop p.K 10 p.nnWeights []
      let (ws2, _, _, _, _) ← emitP2SeamGroup false p.F 9 ws1 (.empty, 0) [] [] []
      let (ws3, _, _, _, _) ← emitP2SeamGroup true p.F 8 ws2 (.empty, 0) [] [] []
      pure (ws3.headD 0)) : Option Nat).getD 0

def p2Loss (D : NormDensity) (p : P2Cert) :=
  bCost (lastWeight p) + changeQ D 0 20 p.gramR + changeQ D 1 19 p.gramCos + changeQ D 2 20 p.gramAuto
lemma emitP2Bessel_sound (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) (wB : Nat) :
    (emitP2Bessel wB (.empty, 0)).WF ∧ -bCost wB ≤ evalAcc (varVal D) (emitP2Bessel wB (.empty, 0)) := by
  have hempty : Acc.WF (.empty, 0) := by simp [Acc.WF, Trie.WF]
  unfold emitP2Bessel
  by_cases hw : (wB == 0) = true
  · simp only [hw, ↓reduceIte]; exact ⟨hempty, by simp [evalAcc, evalTrieGo,bCost,beq_iff_eq.mp hw]⟩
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
    have hdiff : -(817 / 50000000 : ℝ) ≤ (144 / 100 : ℝ) - 2 * ∑ k ∈ Finset.range 10, VHalf D (2 * (k : Int) + 1) := by
      linarith
    have hfact : 200 * (wB : ℝ) * (LSCALE : ℝ) * (144 / 100 : ℝ) -
        400 * (wB : ℝ) * (LSCALE : ℝ) * ∑ k ∈ Finset.range 10, VHalf D (2 * (k : Int) + 1) =
        (200 * (wB : ℝ) * (LSCALE : ℝ)) *
          ((144 / 100 : ℝ) - 2 * ∑ k ∈ Finset.range 10, VHalf D (2 * (k : Int) + 1)) := by ring
    rw [hfact]; unfold bCost; linarith only [mul_le_mul_of_nonneg_left hdiff hcoeff]

lemma emitP2ToepBlock_sound (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000)
    {kind n : Nat} (hkn : (kind = 0 ∧ n = 20) ∨ (kind = 1 ∧ n = 19) ∨ (kind = 2 ∧ n = 20))
    {rows : List (List Int)} {stOut : Acc}
    (h : emitP2ToepBlock kind n rows (.empty, 0) = some stOut) :
    stOut.WF ∧ -changeQ D kind n rows ≤ evalAcc (varVal D) stOut := by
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
            subst h; exact ⟨hempty, by simp [evalAcc, evalTrieGo, changeQ, show r0.length = 0 from beq_iff_eq.mp hrk0]⟩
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
            unfold changeQ
            simp only [List.headD_cons]
            change -(200 * ∑ c ∈ range rk, _) ≤ _
            rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun c _ => ?_
            let u : Nat → ℝ := fun k => (((r0 :: rs).getD k []).getD c 0 : ℝ)
            have hn : 0 ≤ form (shifted D kind) n u := by
              rcases hkn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact pairedEntry_R_nonneg D hΩ u
              · exact pairedEntry_Cos_nonneg D hΩ u
              · exact pairedEntry_Auto_nonneg D hΩ u
            rw [← sum_evalPairedEntry]
            change -200 * (form (shifted D kind) n u - form (toepFunc D kind) n u) ≤ 200 * form (toepFunc D kind) n u
            linarith only [hn]
        · simp [hall] at h

theorem runP2Buckets_sound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {p : P2Cert} {b : BucketsAcc} (h : runP2Buckets p = some b) :
    -p2Loss D p ≤ evalBucketsAcc (varVal D) b := by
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
        have hb : lastWeight p = wB := by
          simp only [lastWeight,bind,Option.bind,hSamp,hS3,hS5,pure,List.headD_cons,Option.getD_some]
        unfold p2Loss
        rw [hb]
        linarith
  · simp [hcond] at h

theorem checkP2EqB_sound {D : NormDensity} (hΩ : D.Ω ≤ 72000817 / 50000000)
    {p : P2Cert} {negB : BucketsAcc} (h : checkP2EqB p negB = true) :
    evalBucketsAcc (varVal D) negB ≤ p2Loss D p := by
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

#check @checkP2EqB_sound
#print axioms checkP2EqB_sound

end
end C1aLower.A1.M345.Perturbed

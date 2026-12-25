/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Fast
public import C1aLowerBound.A1.TwoGridCov

/-!
# Soundness of 7-Level Octal `Trie`, `Acc`, `boundPen`, and `checkNegSum` (`M345SoundTrie`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Real

/-- Well-formedness of a path-compressed 4-way quad `Trie` at depth `d`: every `.leaf rem _` has `rem < 4^d`. -/
def Trie.WF : Trie → Nat → Prop
  | .empty, _ => True
  | .leaf rem _, d => rem < 4 ^ d
  | .node _ _ _ _, 0 => False
  | .node c0 c1 c2 c3, d + 1 => c0.WF d ∧ c1.WF d ∧ c2.WF d ∧ c3.WF d

def Acc.WF (st : Acc) : Prop := st.1.WF 10

lemma empty_acc_wf : Acc.WF (Trie.empty, 0) := trivial

lemma Trie.setChild_wf {d : Nat} (digit : Nat) {child t : Trie}
    (hc : child.WF d) (ht : t.WF (d + 1)) : (Trie.setChild digit child t).WF (d + 1) := by
  cases t with
  | node c0 c1 c2 c3 =>
      rcases ht with ⟨h0, h1, h2, h3⟩
      unfold Trie.setChild
      match digit with
      | 0 => exact ⟨hc, h1, h2, h3⟩
      | 1 => exact ⟨h0, hc, h2, h3⟩
      | 2 => exact ⟨h0, h1, hc, h3⟩
      | _ + 3 => exact ⟨h0, h1, h2, hc⟩
  | empty | leaf _ _ =>
      unfold Trie.setChild
      match digit with
      | 0 => exact ⟨hc, trivial, trivial, trivial⟩
      | 1 => exact ⟨trivial, hc, trivial, trivial⟩
      | 2 => exact ⟨trivial, trivial, hc, trivial⟩
      | _ + 3 => exact ⟨trivial, trivial, trivial, hc⟩

lemma Trie.add_wf : ∀ (d idx : Nat) (v : Int) (t : Trie), t.WF d → idx < 4 ^ d → (Trie.add d idx v t).WF d
  | _, idx, _, .empty, _, hlt => by simp [Trie.add, Trie.WF, hlt]
  | 0, idx, _, .leaf _ _, _, hlt => by simp [Trie.add, Trie.WF]; omega
  | d + 1, idx, v, .leaf r u, hr, hlt => by
      dsimp only [Trie.WF] at hr
      simp only [Trie.add]
      split_ifs
      · exact hr
      · have hq1 : r / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hr; exact Nat.div_lt_of_lt_mul hr
        have hq2 : idx / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt
        exact Trie.setChild_wf _ (Trie.add_wf d _ v (.leaf (r / 4) u) hq1 hq2) trivial
      · have hq1 : r / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hr; exact Nat.div_lt_of_lt_mul hr
        have hq2 : idx / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt
        exact Trie.setChild_wf _ hq2 (Trie.setChild_wf _ hq1 trivial)
  | 0, _, _, .node _ _ _ _, h, _ => h
  | d + 1, idx, v, .node c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩, hlt => by
      have hq : idx / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt
      simp only [Trie.add]
      match idx % 4 with
      | 0 => exact ⟨add_wf d _ v c0 h0 hq, h1, h2, h3⟩
      | 1 => exact ⟨h0, add_wf d _ v c1 h1 hq, h2, h3⟩
      | 2 => exact ⟨h0, h1, add_wf d _ v c2 h2 hq, h3⟩
      | _ + 3 => exact ⟨h0, h1, h2, add_wf d _ v c3 h3 hq⟩

lemma addKey_wf {st : Acc} (h : st.WF) (key : Nat) (v : Int) : (addKey st key v).WF := by
  unfold addKey; split_ifs
  · exact h
  · exact Trie.add_wf 10 (key % 1048576) v st.1 h (Nat.mod_lt key (by omega))

lemma addConst_wf {st : Acc} (h : st.WF) (v : Int) : (addConst st v).WF := h

lemma Trie.merge_wf : ∀ (d : Nat) (t1 t2 : Trie), t1.WF d → t2.WF d → (Trie.merge d t1 t2).WF d
  | _, .empty, _, _, h2 => by simpa [Trie.merge] using h2
  | _, .leaf _ _, .empty, h1, _ => by simpa [Trie.merge] using h1
  | _, .node _ _ _ _, .empty, h1, _ => by simpa [Trie.merge] using h1
  | d, .leaf r u, .leaf r2 u2, h1, h2 => by simpa [Trie.merge] using Trie.add_wf d r u (.leaf r2 u2) h2 h1
  | d, .leaf r u, .node c0 c1 c2 c3, h1, h2 => by simpa [Trie.merge] using Trie.add_wf d r u (.node c0 c1 c2 c3) h2 h1
  | d, .node c0 c1 c2 c3, .leaf r u, h1, h2 => by simpa [Trie.merge] using Trie.add_wf d r u (.node c0 c1 c2 c3) h1 h2
  | 0, .node _ _ _ _, .node _ _ _ _, h1, _ => False.elim h1
  | d + 1, .node a0 a1 a2 a3, .node b0 b1 b2 b3, ⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩ =>
      ⟨merge_wf d _ _ ha0 hb0, merge_wf d _ _ ha1 hb1, merge_wf d _ _ ha2 hb2, merge_wf d _ _ ha3 hb3⟩

lemma mergeAcc_wf {a b : Acc} (ha : a.WF) (hb : b.WF) : (mergeAcc a b).WF :=
  Trie.merge_wf 10 a.1 b.1 ha hb

lemma Trie.neg_wf : ∀ (d : Nat) (t : Trie), t.WF d → t.neg.WF d
  | _, .empty, _ => by simp [Trie.neg, Trie.WF]
  | _, .leaf _ _, h => h
  | 0, .node _ _ _ _, h => False.elim h
  | d + 1, .node c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩ =>
      ⟨neg_wf d _ h0, neg_wf d _ h1, neg_wf d _ h2, neg_wf d _ h3⟩

lemma negAcc_wf {a : Acc} (ha : a.WF) : (negAcc a).WF := Trie.neg_wf 10 a.1 ha

lemma Trie.scale_wf (s : Int) : ∀ (d : Nat) (t : Trie), t.WF d → (t.scale s).WF d
  | _, .empty, _ => by simp [Trie.scale, Trie.WF]
  | _, .leaf _ _, h => h
  | 0, .node _ _ _ _, h => False.elim h
  | d + 1, .node c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩ =>
      ⟨scale_wf s d _ h0, scale_wf s d _ h1, scale_wf s d _ h2, scale_wf s d _ h3⟩

lemma scaleAcc_wf (s : Int) {a : Acc} (ha : a.WF) : (scaleAcc s a).WF := Trie.scale_wf s 10 a.1 ha

noncomputable def evalTrieGo (val : Nat → ℝ) : Nat → Nat → Trie → ℝ
  | _, _, .empty => 0
  | acc, sh, .leaf rem v => (v : ℝ) * val (acc + rem * sh)
  | acc, sh, .node c0 c1 c2 c3 =>
      let sh4 := sh * 4
      evalTrieGo val acc sh4 c0 +
      evalTrieGo val (acc + sh) sh4 c1 +
      evalTrieGo val (acc + 2 * sh) sh4 c2 +
      evalTrieGo val (acc + 3 * sh) sh4 c3

noncomputable def evalAcc (val : Nat → ℝ) (st : Acc) : ℝ :=
  (st.2 : ℝ) + evalTrieGo val 0 1 st.1

private lemma evalTrieGo_setChild_empty (val : Nat → ℝ) (acc sh : Nat) {b : Nat} (hb : b < 4) (child : Trie) :
    evalTrieGo val acc sh (Trie.setChild b child .empty) = evalTrieGo val (acc + b * sh) (sh * 4) child := by
  have hc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> simp [Trie.setChild, evalTrieGo]

private lemma evalTrieGo_setChild_two (val : Nat → ℝ) (acc sh : Nat) {b1 b2 : Nat}
    (hb1 : b1 < 4) (hb2 : b2 < 4) (hne : b1 ≠ b2) (c1 c2 : Trie) :
    evalTrieGo val acc sh (Trie.setChild b2 c2 (Trie.setChild b1 c1 .empty)) =
      evalTrieGo val (acc + b1 * sh) (sh * 4) c1 + evalTrieGo val (acc + b2 * sh) (sh * 4) c2 := by
  have hc1 : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 := by omega
  have hc2 : b2 = 0 ∨ b2 = 1 ∨ b2 = 2 ∨ b2 = 3 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | (simp [Trie.setChild, evalTrieGo]; try ring)

lemma evalTrieGo_add (val : Nat → ℝ) :
    ∀ (d idx acc sh : Nat) (v : Int) (t : Trie), t.WF d → idx < 4 ^ d →
      evalTrieGo val acc sh (Trie.add d idx v t) = evalTrieGo val acc sh t + (v : ℝ) * val (acc + idx * sh)
  | _, idx, acc, sh, v, .empty, _, _ => by
      simp [Trie.add, evalTrieGo]
  | 0, idx, acc, sh, v, .leaf r u, hr, hlt => by
      dsimp only [Trie.WF] at hr
      have h0 : idx = 0 := by simpa using hlt
      have hr0 : r = 0 := by simpa using hr
      subst h0; subst hr0; simp [Trie.add, evalTrieGo]; ring
  | 0, _, _, _, _, .node _ _ _ _, hwf, _ => False.elim hwf
  | d + 1, idx, acc, sh, v, .leaf r u, hr, hlt => by
      dsimp only [Trie.WF] at hr
      simp only [Trie.add]
      split_ifs with heq hbe
      · have hEq : idx = r := beq_iff_eq.mp heq
        subst hEq; simp [evalTrieGo]; ring
      · have hbEq : r % 4 = idx % 4 := beq_iff_eq.mp hbe
        have hq1 : r / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hr; exact Nat.div_lt_of_lt_mul hr
        have hq2 : idx / 4 < 4 ^ d := by rw [Nat.pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt
        have hm1 : r % 4 < 4 := Nat.mod_lt _ (by omega)
        rw [evalTrieGo_setChild_empty val acc sh hm1]
        rw [evalTrieGo_add val d (idx / 4) (acc + (r % 4) * sh) (sh * 4) v (.leaf (r / 4) u) hq1 hq2]
        simp only [evalTrieGo]
        have hd1 : acc + (r % 4) * sh + (r / 4) * (sh * 4) = acc + r * sh := by
          have := Nat.div_add_mod r 4; nlinarith
        have hd2 : acc + (r % 4) * sh + (idx / 4) * (sh * 4) = acc + idx * sh := by
          rw [hbEq]; have := Nat.div_add_mod idx 4; nlinarith
        rw [hd1, hd2]
      · have hne : r % 4 ≠ idx % 4 := by intro h; exact hbe (beq_iff_eq.mpr h)
        have hm1 : r % 4 < 4 := Nat.mod_lt _ (by omega)
        have hm2 : idx % 4 < 4 := Nat.mod_lt _ (by omega)
        rw [evalTrieGo_setChild_two val acc sh hm1 hm2 hne]
        simp only [evalTrieGo]
        have hd1 : acc + (r % 4) * sh + (r / 4) * (sh * 4) = acc + r * sh := by
          have := Nat.div_add_mod r 4; nlinarith
        have hd2 : acc + (idx % 4) * sh + (idx / 4) * (sh * 4) = acc + idx * sh := by
          have := Nat.div_add_mod idx 4; nlinarith
        rw [hd1, hd2]
  | d + 1, idx, acc, sh, v, .node c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩, hlt => by
      have hq : idx / 4 < 4 ^ d := by
        rw [Nat.pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt
      have hm : idx % 4 < 4 := Nat.mod_lt _ (by omega)
      have hdecomp : acc + idx * sh = (acc + (idx % 4) * sh) + (idx / 4) * (sh * 4) := by
        have := Nat.div_add_mod idx 4; nlinarith
      unfold Trie.add
      have hcases : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
      rcases hcases with hm0 | hm1 | hm2 | hm3
      · simp only [hm0, evalTrieGo]; rw [evalTrieGo_add val d _ _ _ v c0 h0 hq]; rw [hdecomp, hm0]; simp; ring
      · simp only [hm1, evalTrieGo]; rw [evalTrieGo_add val d _ _ _ v c1 h1 hq]; rw [hdecomp, hm1]; simp; ring
      · simp only [hm2, evalTrieGo]; rw [evalTrieGo_add val d _ _ _ v c2 h2 hq]; rw [hdecomp, hm2]; ring
      · simp only [hm3, evalTrieGo]; rw [evalTrieGo_add val d _ _ _ v c3 h3 hq]; rw [hdecomp, hm3]; ring

lemma evalAcc_addKey (val : Nat → ℝ) {st : Acc} (hwf : st.WF) {key : Nat} (hk : key < 1048576) (v : Int) :
    evalAcc val (addKey st key v) = evalAcc val st + (v : ℝ) * val key := by
  unfold addKey
  split_ifs with hv
  · simp only [beq_iff_eq] at hv; subst hv; simp
  · unfold evalAcc
    rw [Nat.mod_eq_of_lt hk, evalTrieGo_add val 10 key 0 1 v st.1 hwf (by omega)]
    simp; ring

lemma evalAcc_addConst (val : Nat → ℝ) (st : Acc) (v : Int) :
    evalAcc val (addConst st v) = evalAcc val st + (v : ℝ) := by
  unfold evalAcc addConst; push_cast; ring

lemma evalTrieGo_merge (val : Nat → ℝ) :
    ∀ (d acc sh : Nat) (t1 t2 : Trie), t1.WF d → t2.WF d →
      evalTrieGo val acc sh (Trie.merge d t1 t2) = evalTrieGo val acc sh t1 + evalTrieGo val acc sh t2
  | _, _, _, .empty, _, _, _ => by simp [Trie.merge, evalTrieGo]
  | _, _, _, t1, .empty, _, _ => by cases t1 <;> simp [Trie.merge, evalTrieGo]
  | d, acc, sh, .leaf r u, .leaf r2 u2, h1, h2 => by
      simp only [Trie.merge]
      rw [evalTrieGo_add val d r acc sh u (.leaf r2 u2) h2 h1]; simp [evalTrieGo]; ring
  | d, acc, sh, .leaf r u, .node c0 c1 c2 c3, h1, h2 => by
      simp only [Trie.merge]
      rw [evalTrieGo_add val d r acc sh u (.node c0 c1 c2 c3) h2 h1]; simp [evalTrieGo]; ring
  | d, acc, sh, .node c0 c1 c2 c3, .leaf r u, h1, h2 => by
      simp only [Trie.merge]
      rw [evalTrieGo_add val d r acc sh u (.node c0 c1 c2 c3) h1 h2]; simp [evalTrieGo]
  | 0, _, _, .node _ _ _ _, .node _ _ _ _, h1, _ => False.elim h1
  | d + 1, acc, sh, .node a0 a1 a2 a3, .node b0 b1 b2 b3, ⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1, hb2, hb3⟩ => by
      simp only [Trie.merge, evalTrieGo,
        evalTrieGo_merge val d _ _ a0 b0 ha0 hb0, evalTrieGo_merge val d _ _ a1 b1 ha1 hb1,
        evalTrieGo_merge val d _ _ a2 b2 ha2 hb2, evalTrieGo_merge val d _ _ a3 b3 ha3 hb3]
      ring

lemma evalAcc_mergeAcc (val : Nat → ℝ) {a b : Acc} (ha : a.WF) (hb : b.WF) :
    evalAcc val (mergeAcc a b) = evalAcc val a + evalAcc val b := by
  unfold evalAcc mergeAcc; rw [evalTrieGo_merge val 10 0 1 a.1 b.1 ha hb]; push_cast; ring

lemma evalTrieGo_neg (val : Nat → ℝ) :
    ∀ (acc sh : Nat) (t : Trie), evalTrieGo val acc sh t.neg = -evalTrieGo val acc sh t
  | _, _, .empty => by simp [Trie.neg, evalTrieGo]
  | _, _, .leaf _ _ => by simp [Trie.neg, evalTrieGo]
  | acc, sh, .node c0 c1 c2 c3 => by
      simp only [Trie.neg, evalTrieGo,
        evalTrieGo_neg val _ _ c0, evalTrieGo_neg val _ _ c1,
        evalTrieGo_neg val _ _ c2, evalTrieGo_neg val _ _ c3]
      ring

lemma evalAcc_negAcc (val : Nat → ℝ) (a : Acc) :
    evalAcc val (negAcc a) = -evalAcc val a := by
  unfold evalAcc negAcc; rw [evalTrieGo_neg]; push_cast; ring

lemma evalTrieGo_scale (val : Nat → ℝ) (s : Int) :
    ∀ (acc sh : Nat) (t : Trie), evalTrieGo val acc sh (t.scale s) = (s : ℝ) * evalTrieGo val acc sh t
  | _, _, .empty => by simp [Trie.scale, evalTrieGo]
  | _, _, .leaf _ _ => by simp [Trie.scale, evalTrieGo]; ring
  | acc, sh, .node c0 c1 c2 c3 => by
      simp only [Trie.scale, evalTrieGo,
        evalTrieGo_scale val s _ _ c0, evalTrieGo_scale val s _ _ c1,
        evalTrieGo_scale val s _ _ c2, evalTrieGo_scale val s _ _ c3]
      ring

lemma evalAcc_scaleAcc (val : Nat → ℝ) (s : Int) (a : Acc) :
    evalAcc val (scaleAcc s a) = (s : ℝ) * evalAcc val a := by
  unfold evalAcc scaleAcc; rw [evalTrieGo_scale]; push_cast; ring

lemma evalTrieGo_isZero (val : Nat → ℝ) :
    ∀ (acc sh : Nat) (t : Trie), t.isZero = true → evalTrieGo val acc sh t = 0
  | _, _, .empty, _ => rfl
  | _, _, .leaf _ v, h => by simp [Trie.isZero] at h; subst h; simp [evalTrieGo]
  | acc, sh, .node c0 c1 c2 c3, h => by
      simp only [Trie.isZero, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
      simp [evalTrieGo, evalTrieGo_isZero val _ _ c0 h0, evalTrieGo_isZero val _ _ c1 h1,
        evalTrieGo_isZero val _ _ c2 h2, evalTrieGo_isZero val _ _ c3 h3]

lemma evalTrieGo_le_absSum (val : Nat → ℝ) (h1 : ∀ key, |val key| ≤ 1) :
    ∀ (acc sh : Nat) (t : Trie), evalTrieGo val acc sh t ≤ (t.absSum : ℝ)
  | _, _, .empty => by simp [evalTrieGo, Trie.absSum]
  | acc, sh, .leaf rem v => by
      simp only [evalTrieGo, Trie.absSum]
      have h1a := h1 (acc + rem * sh)
      have hle : (v : ℝ) * val (acc + rem * sh) ≤ |(v : ℝ) * val (acc + rem * sh)| := le_abs_self _
      rw [abs_mul] at hle
      have habs : |(v : ℝ)| = ((v.natAbs : Int) : ℝ) := by
        cases v with
        | ofNat n => simp
        | negSucc n =>
            simp only [Int.cast_negSucc, Int.natAbs_negSucc, abs_neg]
            rw [abs_of_nonneg (Nat.cast_nonneg _)]; simp
      nlinarith [abs_nonneg (v : ℝ), abs_nonneg (val (acc + rem * sh))]
  | acc, sh, .node c0 c1 c2 c3 => by
      simp only [evalTrieGo, Trie.absSum]; push_cast
      linarith [evalTrieGo_le_absSum val h1 acc (sh * 4) c0,
        evalTrieGo_le_absSum val h1 (acc + sh) (sh * 4) c1,
        evalTrieGo_le_absSum val h1 (acc + 2 * sh) (sh * 4) c2,
        evalTrieGo_le_absSum val h1 (acc + 3 * sh) (sh * 4) c3]

lemma checkNegSumL1_sound (val : Nat → ℝ) (st : Acc)
    (h1 : ∀ key, |val key| ≤ 1) (hchk : checkNegSumL1 st = true) : evalAcc val st < 0 := by
  unfold checkNegSumL1 at hchk; simp only [decide_eq_true_eq] at hchk
  have hlt : ((st.2 + st.1.absSum : Int) : ℝ) < 0 := by exact_mod_cast hchk
  have := evalTrieGo_le_absSum val h1 0 1 st.1
  unfold evalAcc; push_cast at hlt; linarith

/-! ### Soundness of DFS-Ordered `PairsAcc` (`Trie.toPairs`, `eqNegPairs`, `mergePairsAcc`, `absSumPairsGo`) -/

noncomputable def evalPairs (val : Nat → ℝ) : List (Nat × Nat × Int) → ℝ
  | [] => 0
  | (_, k, v) :: rest => (v : ℝ) * val k + evalPairs val rest

noncomputable def evalPairsAcc (val : Nat → ℝ) (p : PairsAcc) : ℝ :=
  (p.2 : ℝ) + evalPairs val p.1

lemma evalPairs_append (val : Nat → ℝ) : ∀ (xs ys : List (Nat × Nat × Int)),
    evalPairs val (xs ++ ys) = evalPairs val xs + evalPairs val ys
  | [], _ => by simp [evalPairs]
  | (_, k, v) :: xs, ys => by simp only [List.cons_append, evalPairs, evalPairs_append val xs ys]; ring

lemma evalPairs_reverseAux (val : Nat → ℝ) : ∀ (xs ys : List (Nat × Nat × Int)),
    evalPairs val (xs.reverseAux ys) = evalPairs val xs + evalPairs val ys
  | [], ys => by simp [List.reverseAux, evalPairs]
  | (_, k, v) :: xs, ys => by
      simp only [List.reverseAux, evalPairs_reverseAux val xs, evalPairs]; ring

lemma evalPairs_reverse (val : Nat → ℝ) (xs : List (Nat × Nat × Int)) :
    evalPairs val xs.reverse = evalPairs val xs := by
  have h : xs.reverse = xs.reverseAux [] := rfl
  rw [h, evalPairs_reverseAux]; simp [evalPairs]

lemma evalPairs_toPairsGo (val : Nat → ℝ) :
    ∀ (t : Trie) (d dfs key sh : Nat) (acc : List (Nat × Nat × Int)),
      evalPairs val (Trie.toPairsGo d dfs key sh t acc) = evalTrieGo val key sh t + evalPairs val acc
  | .empty, _, _, _, _, acc => by simp [Trie.toPairsGo, evalTrieGo]
  | .leaf rem v, d, dfs, key, sh, acc => by
      unfold Trie.toPairsGo
      split_ifs with hv
      · simp only [beq_iff_eq] at hv; subst hv; simp [evalTrieGo]
      · simp [evalTrieGo, evalPairs]
  | .node c0 c1 c2 c3, d, dfs, key, sh, acc => by
      simp only [Trie.toPairsGo, evalTrieGo]
      rw [evalPairs_toPairsGo val c0, evalPairs_toPairsGo val c1,
          evalPairs_toPairsGo val c2, evalPairs_toPairsGo val c3]
      ring

lemma evalPairs_toPairs (val : Nat → ℝ) (t : Trie) :
    evalPairs val t.toPairs = evalTrieGo val 0 1 t := by
  simpa [Trie.toPairs, evalPairs] using evalPairs_toPairsGo val t 10 0 0 1 []

lemma eqNegPairs_sound (val : Nat → ℝ) :
    ∀ (xs ys : List (Nat × Nat × Int)), eqNegPairs xs ys = true →
      evalPairs val xs + evalPairs val ys = 0
  | [], [], _ => by simp [evalPairs]
  | [], _ :: _, h => by simp [eqNegPairs] at h
  | _ :: _, [], h => by simp [eqNegPairs] at h
  | (_, k1, v1) :: xs, (_, k2, v2) :: ys, h => by
      unfold eqNegPairs at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hv⟩ := hc
      have hrest := eqNegPairs_sound val xs ys h
      have hvR : (v1 : ℝ) + (v2 : ℝ) = 0 := by exact_mod_cast hv
      simp only [evalPairs]
      have : (v1 : ℝ) * val k1 + (v2 : ℝ) * val k1 = ((v1 : ℝ) + (v2 : ℝ)) * val k1 := by ring
      rw [hvR, zero_mul] at this
      linarith

lemma negPairsGo_eval (val : Nat → ℝ) :
    ∀ (xs acc : List (Nat × Nat × Int)),
      evalPairs val (negPairsGo xs acc) = evalPairs val acc - evalPairs val xs
  | [], acc => by simp [negPairsGo, evalPairs_reverse, evalPairs]
  | (d, k, v) :: xs, acc => by
      simp only [negPairsGo, negPairsGo_eval val xs, evalPairs, Int.cast_neg]; ring

lemma scalePairsGo_eval (val : Nat → ℝ) (s : Int) :
    ∀ (xs acc : List (Nat × Nat × Int)),
      evalPairs val (scalePairsGo s xs acc) = evalPairs val acc + (s : ℝ) * evalPairs val xs
  | [], acc => by simp [scalePairsGo, evalPairs_reverse, evalPairs]
  | (d, k, v) :: xs, acc => by
      simp only [scalePairsGo, scalePairsGo_eval val s xs, evalPairs, Int.cast_mul]; ring

lemma mergePairsGo_eval (val : Nat → ℝ) :
    ∀ (f : Nat) (xs ys acc res : List (Nat × Nat × Int)),
      mergePairsGo f xs ys acc = some res →
      evalPairs val res = evalPairs val acc + evalPairs val xs + evalPairs val ys
  | 0, [], [], acc, res, h => by
      simp only [mergePairsGo, Option.some.injEq] at h; subst h
      simp [evalPairs_reverse, evalPairs]
  | 0, _ :: _, _, _, _, h => by simp [mergePairsGo] at h
  | 0, [], _ :: _, _, _, h => by simp [mergePairsGo] at h
  | _ + 1, [], ys, acc, res, h => by
      simp only [mergePairsGo, Option.some.injEq] at h; subst h
      rw [evalPairs_reverseAux]; simp [evalPairs]
  | _ + 1, xs, [], acc, res, h => by
      cases xs with
      | nil => simp only [mergePairsGo, Option.some.injEq] at h; subst h; rw [evalPairs_reverseAux]; simp [evalPairs]
      | cons hd tl => simp only [mergePairsGo, Option.some.injEq] at h; subst h; rw [evalPairs_reverseAux]; simp [evalPairs]
  | f + 1, (d1, k1, v1) :: xs, (d2, k2, v2) :: ys, acc, res, h => by
      unfold mergePairsGo at h
      split_ifs at h with hlt1 hlt2 hk
      · have ih := mergePairsGo_eval val f xs ((d2, k2, v2) :: ys) ((d1, k1, v1) :: acc) res h
        simp only [evalPairs] at ih ⊢; linarith
      · have ih := mergePairsGo_eval val f ((d1, k1, v1) :: xs) ys ((d2, k2, v2) :: acc) res h
        simp only [evalPairs] at ih ⊢; linarith
      · simp only [beq_iff_eq] at hk; subst hk
        dsimp only at h
        split_ifs at h with hs
        · simp only [beq_iff_eq] at hs
          have ih := mergePairsGo_eval val f xs ys acc res h
          have hsR : (v1 : ℝ) + (v2 : ℝ) = 0 := by exact_mod_cast hs
          simp only [evalPairs] at ih ⊢
          have : (v1 : ℝ) * val k1 + (v2 : ℝ) * val k1 = ((v1 : ℝ) + (v2 : ℝ)) * val k1 := by ring
          rw [hsR, zero_mul] at this; linarith
        · have ih := mergePairsGo_eval val f xs ys ((d1, k1, v1 + v2) :: acc) res h
          simp only [evalPairs, Int.cast_add] at ih ⊢; linarith

lemma mergePairsAcc_eval (val : Nat → ℝ) {a b res : PairsAcc}
    (h : mergePairsAcc a b = some res) :
    evalPairsAcc val res = evalPairsAcc val a + evalPairsAcc val b := by
  unfold mergePairsAcc at h
  cases hm : mergePairsGo (a.1.length + b.1.length + 1) a.1 b.1 [] with
  | none => rw [hm] at h; cases h
  | some ps =>
      rw [hm] at h; simp only [Option.some.injEq] at h; subst h
      have he := mergePairsGo_eval val _ _ _ _ _ hm
      simp only [evalPairsAcc, evalPairs, zero_add, Int.cast_add] at he ⊢; linarith

lemma mergePairsPair_eval (val : Nat → ℝ) :
    ∀ (xs ys : List PairsAcc), mergePairsPair xs = some ys →
      (ys.map (evalPairsAcc val)).sum = (xs.map (evalPairsAcc val)).sum
  | [], ys, h => by simp only [mergePairsPair, Option.some.injEq] at h; subst h; rfl
  | [a], ys, h => by simp only [mergePairsPair, Option.some.injEq] at h; subst h; rfl
  | a :: b :: rest, ys, h => by
      unfold mergePairsPair at h
      cases hab : mergePairsAcc a b with
      | none => rw [hab] at h; cases h
      | some ab =>
          cases hrs : mergePairsPair rest with
          | none => rw [hab, hrs] at h; cases h
          | some rs =>
              rw [hab, hrs] at h; simp only [Option.some.injEq] at h; subst h
              simp only [List.map_cons, List.sum_cons, mergePairsAcc_eval val hab,
                mergePairsPair_eval val rest rs hrs]
              ring

lemma mergePairsLoop_eval (val : Nat → ℝ) :
    ∀ (f : Nat) (xs : List PairsAcc) (res : PairsAcc),
      mergePairsLoop f xs = some res →
      evalPairsAcc val res = (xs.map (evalPairsAcc val)).sum
  | _, [], res, h => by
      simp only [mergePairsLoop, Option.some.injEq] at h; subst h; simp [evalPairsAcc, evalPairs]
  | _, [a], res, h => by
      simp only [mergePairsLoop, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _ :: _, _, h => by simp [mergePairsLoop] at h
  | f + 1, a :: b :: rest, res, h => by
      unfold mergePairsLoop at h
      cases hp : mergePairsPair (a :: b :: rest) with
      | none => rw [hp] at h; cases h
      | some xs' =>
          rw [hp] at h
          rw [mergePairsLoop_eval val f xs' res h, mergePairsPair_eval val _ xs' hp]

lemma evalPairs_le_absSumPairsGo (val : Nat → ℝ) (h1 : ∀ key, |val key| ≤ 1) :
    ∀ (xs : List (Nat × Nat × Int)) (acc : Int),
      evalPairs val xs + (acc : ℝ) ≤ (absSumPairsGo xs acc : ℝ)
  | [], acc => by simp [evalPairs, absSumPairsGo]
  | (_, k, v) :: rest, acc => by
      unfold absSumPairsGo evalPairs
      have ih := evalPairs_le_absSumPairsGo val h1 rest (acc + (v.natAbs : Int))
      have h1k := h1 k
      have hle : (v : ℝ) * val k ≤ |(v : ℝ) * val k| := le_abs_self _
      rw [abs_mul] at hle
      have habs : |(v : ℝ)| = ((v.natAbs : Int) : ℝ) := by
        cases v with
        | ofNat n => simp
        | negSucc n => simp only [Int.cast_negSucc, Int.natAbs_negSucc, abs_neg]; rw [abs_of_nonneg (Nat.cast_nonneg _)]; simp
      simp only [Int.cast_add] at ih
      nlinarith [abs_nonneg (v : ℝ), abs_nonneg (val k)]

/-! ### Soundness of 16-Bucket `BucketsAcc` (`Trie.toBuckets16`, `eqNegBuckets`, `mergeBucketsLoop`, `absSumBucketsGo`) -/

noncomputable def evalBuckets (val : Nat → ℝ) : List (List (Nat × Nat × Int)) → ℝ
  | [] => 0
  | b :: bs => evalPairs val b + evalBuckets val bs

noncomputable def evalBucketsAcc (val : Nat → ℝ) (p : BucketsAcc) : ℝ :=
  (p.2 : ℝ) + evalBuckets val p.1

lemma evalBuckets_append (val : Nat → ℝ) : ∀ (xs ys : List (List (Nat × Nat × Int))),
    evalBuckets val (xs ++ ys) = evalBuckets val xs + evalBuckets val ys
  | [], _ => by simp [evalBuckets]
  | b :: xs, ys => by simp only [List.cons_append, evalBuckets, evalBuckets_append val xs ys]; ring

lemma evalBuckets_toBuckets4 (val : Nat → ℝ) (d dfs key sh : Nat) (t : Trie) :
    evalBuckets val (Trie.toBuckets4 d dfs key sh t) = evalTrieGo val key sh t := by
  cases t with
  | empty => simp [Trie.toBuckets4, evalBuckets, evalPairs, evalTrieGo]
  | leaf rem v =>
      simp only [Trie.toBuckets4]
      split_ifs with hv
      · simp only [beq_iff_eq] at hv; subst hv; simp [evalBuckets, evalPairs, evalTrieGo]
      · have hm : rem % 4 = 0 ∨ rem % 4 = 1 ∨ rem % 4 = 2 ∨ rem % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> simp [h, evalBuckets, evalPairs, evalTrieGo]
  | node c0 c1 c2 c3 =>
      simp only [Trie.toBuckets4, evalBuckets, evalPairs_toPairsGo, evalPairs, evalTrieGo, add_zero]
      ring

lemma evalBuckets_toBuckets16 (val : Nat → ℝ) (t : Trie) :
    evalBuckets val t.toBuckets16 = evalTrieGo val 0 1 t := by
  cases t with
  | empty => simp [Trie.toBuckets16, evalBuckets, evalPairs, evalTrieGo]
  | leaf rem v =>
      simp only [Trie.toBuckets16]
      have hm : rem % 4 = 0 ∨ rem % 4 = 1 ∨ rem % 4 = 2 ∨ rem % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have hd : 0 + rem / 4 * 4 = rem := by omega
        simp only [h, evalBuckets_append, evalBuckets_toBuckets4, evalBuckets, evalPairs, evalTrieGo,
          zero_add, add_zero, mul_one, hd]
      · have hd : 1 + rem / 4 * 4 = rem := by omega
        simp only [h, evalBuckets_append, evalBuckets_toBuckets4, evalBuckets, evalPairs, evalTrieGo,
          zero_add, add_zero, mul_one, hd]
      · have hd : 2 + rem / 4 * 4 = rem := by omega
        simp only [h, evalBuckets_append, evalBuckets_toBuckets4, evalBuckets, evalPairs, evalTrieGo,
          zero_add, add_zero, mul_one, hd]
      · have hd : 3 + rem / 4 * 4 = rem := by omega
        simp only [h, evalBuckets_append, evalBuckets_toBuckets4, evalBuckets, evalPairs, evalTrieGo,
          zero_add, add_zero, mul_one, hd]
  | node c0 c1 c2 c3 =>
      simp only [Trie.toBuckets16, evalBuckets_append, evalBuckets_toBuckets4, evalTrieGo,
        Nat.zero_add, Nat.one_mul, Nat.mul_one]

lemma eqNegBuckets_sound (val : Nat → ℝ) :
    ∀ (xs ys : List (List (Nat × Nat × Int))), eqNegBuckets xs ys = true →
      evalBuckets val xs + evalBuckets val ys = 0
  | [], [], _ => by simp [evalBuckets]
  | [], _ :: _, h => by simp [eqNegBuckets] at h
  | _ :: _, [], h => by simp [eqNegBuckets] at h
  | b1 :: xs, b2 :: ys, h => by
      unfold eqNegBuckets at h
      split_ifs at h with hb
      have h1 := eqNegPairs_sound val b1 b2 hb
      have h2 := eqNegBuckets_sound val xs ys h
      simp only [evalBuckets]; linarith

lemma evalPairs_negPairs (val : Nat → ℝ) : ∀ (xs : List (Nat × Nat × Int)),
    evalPairs val (negPairs xs) = -evalPairs val xs
  | [] => by simp [negPairs, evalPairs]
  | (_, k, v) :: rest => by simp only [negPairs, evalPairs, Int.cast_neg, evalPairs_negPairs val rest]; ring

lemma evalPairs_scalePairs (val : Nat → ℝ) (s : Int) : ∀ (xs : List (Nat × Nat × Int)),
    evalPairs val (scalePairs s xs) = (s : ℝ) * evalPairs val xs
  | [] => by simp [scalePairs, evalPairs]
  | (_, k, v) :: rest => by simp only [scalePairs, evalPairs, Int.cast_mul, evalPairs_scalePairs val s rest]; ring

lemma evalPairs_mergePairsFuel (val : Nat → ℝ) :
    ∀ (f : Nat) (xs ys : List (Nat × Nat × Int)),
      evalPairs val (mergePairsFuel f xs ys) = evalPairs val xs + evalPairs val ys
  | 0, xs, ys => by simp [mergePairsFuel, evalPairs_append]
  | _ + 1, [], ys => by simp [mergePairsFuel, evalPairs]
  | _ + 1, x :: xs, [] => by simp [mergePairsFuel, evalPairs]
  | f + 1, (d1, k1, v1) :: xs, (d2, k2, v2) :: ys => by
      unfold mergePairsFuel
      split_ifs with h1 h2 h3
      · simp only [evalPairs, evalPairs_mergePairsFuel val f xs _]; ring
      · simp only [evalPairs, evalPairs_mergePairsFuel val f _ ys]; ring
      · simp only [beq_iff_eq] at h3; subst h3
        dsimp only; split_ifs with h4
        · simp only [beq_iff_eq] at h4
          have hv : (v1 : ℝ) + (v2 : ℝ) = 0 := by exact_mod_cast h4
          simp only [evalPairs, evalPairs_mergePairsFuel val f xs ys]
          have : (v1 : ℝ) * val k1 + (v2 : ℝ) * val k1 = ((v1 : ℝ) + (v2 : ℝ)) * val k1 := by ring
          rw [hv, zero_mul] at this; linarith
        · simp only [evalPairs, evalPairs_mergePairsFuel val f xs ys, Int.cast_add]; ring
      · simp only [evalPairs, evalPairs_mergePairsFuel val f xs _]; ring

lemma evalPairs_mergePairs (val : Nat → ℝ) (xs ys : List (Nat × Nat × Int)) :
    evalPairs val (mergePairs xs ys) = evalPairs val xs + evalPairs val ys :=
  evalPairs_mergePairsFuel val 4096 xs ys

lemma evalBuckets_map_neg (val : Nat → ℝ) : ∀ (bs : List (List (Nat × Nat × Int))),
    evalBuckets val (bs.map negPairs) = -evalBuckets val bs
  | [] => by simp [evalBuckets]
  | b :: bs => by
      simp only [List.map_cons, evalBuckets, evalPairs_negPairs, evalBuckets_map_neg val bs]; ring

lemma evalBuckets_map_scale (val : Nat → ℝ) (s : Int) : ∀ (bs : List (List (Nat × Nat × Int))),
    evalBuckets val (bs.map (scalePairs s)) = (s : ℝ) * evalBuckets val bs
  | [] => by simp [evalBuckets]
  | b :: bs => by
      simp only [List.map_cons, evalBuckets, evalPairs_scalePairs, evalBuckets_map_scale val s bs]; ring

lemma mergeBucketsList_eval (val : Nat → ℝ) :
    ∀ (xs ys : List (List (Nat × Nat × Int))),
      evalBuckets val (mergeBucketsList xs ys) = evalBuckets val xs + evalBuckets val ys
  | [], ys => by simp [mergeBucketsList, evalBuckets]
  | b1 :: xs, [] => by simp [mergeBucketsList, evalBuckets]
  | b1 :: xs, b2 :: ys => by
      simp only [mergeBucketsList, evalBuckets, evalPairs_mergePairs, mergeBucketsList_eval val xs ys]; ring

lemma mergeBucketsAcc_eval (val : Nat → ℝ) (a b : BucketsAcc) :
    evalBucketsAcc val (mergeBucketsAcc a b) = evalBucketsAcc val a + evalBucketsAcc val b := by
  simp only [mergeBucketsAcc, evalBucketsAcc, mergeBucketsList_eval, Int.cast_add]; ring

lemma mergeBucketsPair_eval (val : Nat → ℝ) :
    ∀ (xs : List BucketsAcc),
      ((mergeBucketsPair xs).map (evalBucketsAcc val)).sum = (xs.map (evalBucketsAcc val)).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      simp only [mergeBucketsPair, List.map_cons, List.sum_cons, mergeBucketsAcc_eval,
        mergeBucketsPair_eval val rest]; ring

lemma foldl_mergeBucketsAcc_eval (val : Nat → ℝ) :
    ∀ (xs : List BucketsAcc) (init : BucketsAcc),
      evalBucketsAcc val (xs.foldl mergeBucketsAcc init) =
        evalBucketsAcc val init + (xs.map (evalBucketsAcc val)).sum
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons,
        foldl_mergeBucketsAcc_eval val xs, mergeBucketsAcc_eval]; ring

lemma mergeBucketsLoop_eval (val : Nat → ℝ) :
    ∀ (f : Nat) (xs : List BucketsAcc),
      evalBucketsAcc val (mergeBucketsLoop f xs) = (xs.map (evalBucketsAcc val)).sum
  | _, [] => by simp [mergeBucketsLoop, evalBucketsAcc, evalBuckets, evalPairs]
  | _, [_] => by simp [mergeBucketsLoop]
  | 0, a :: b :: rest => by
      simp only [mergeBucketsLoop, foldl_mergeBucketsAcc_eval, List.map_cons, List.sum_cons]
  | f + 1, a :: b :: rest => by
      simp only [mergeBucketsLoop]
      rw [mergeBucketsLoop_eval val f _, mergeBucketsPair_eval val _]

lemma evalBuckets_le_absSumBuckets (val : Nat → ℝ) (h1 : ∀ key, |val key| ≤ 1) :
    ∀ (bs : List (List (Nat × Nat × Int))),
      evalBuckets val bs ≤ (absSumBuckets bs : ℝ)
  | [] => by simp [evalBuckets, absSumBuckets]
  | b :: bs => by
      unfold absSumBuckets evalBuckets
      have h1' := evalPairs_le_absSumPairsGo val h1 b 0
      simp only [Int.cast_zero, add_zero] at h1'
      have h2' := evalBuckets_le_absSumBuckets val h1 bs
      push_cast; linarith

end C1aLower.A1.M345

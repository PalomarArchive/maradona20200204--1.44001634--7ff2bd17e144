/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345SoundToep
public import C1aLowerBound.A1.M345Fast

/-!
# Soundness of Depth-3 Octal `QTrie` Coalescing for `wToep` + `matToep` (`M345QTrieSound`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Finset C1aLower.A1.SineSDPMath

noncomputable def evalCorrListFrom (D : NormDensity) (blk d0 : Nat) : List (Int × Int) → ℝ
  | [] => 0
  | (qr, qi) :: rest =>
      (if d0 == 0 then (1 : ℝ) else 2) *
        ((qr : ℝ) * blkMomRe D blk (d0 : Int) + (qi : ℝ) * blkMomIm D blk (d0 : Int)) +
      evalCorrListFrom D blk (d0 + 1) rest

lemma evalCorrListFrom_eq_sum (D : NormDensity) (blk : Nat) :
    ∀ (d0 : Nat) (qs : List (Int × Int)),
      evalCorrListFrom D blk d0 qs =
        ∑ j ∈ Finset.range qs.length,
          (if d0 + j == 0 then (1 : ℝ) else 2) *
          (((qs.getD j (0, 0)).1 : ℝ) * blkMomRe D blk ((d0 + j : Nat) : Int) +
           ((qs.getD j (0, 0)).2 : ℝ) * blkMomIm D blk ((d0 + j : Nat) : Int))
  | _, [] => by simp [evalCorrListFrom]
  | d0, (qr, qi) :: rest => by
      simp only [evalCorrListFrom, List.length_cons, Finset.sum_range_succ']
      rw [evalCorrListFrom_eq_sum D blk (d0 + 1) rest]
      simp only [List.getD_cons_zero, Nat.add_zero]
      have hcongr : ∑ k ∈ Finset.range rest.length,
          (if d0 + (k + 1) == 0 then (1 : ℝ) else 2) *
          ((((qr, qi) :: rest).getD (k + 1) (0, 0)).1 * blkMomRe D blk ((d0 + (k + 1) : Nat) : Int) +
           (((qr, qi) :: rest).getD (k + 1) (0, 0)).2 * blkMomIm D blk ((d0 + (k + 1) : Nat) : Int)) =
          ∑ k ∈ Finset.range rest.length,
          (if d0 + 1 + k == 0 then (1 : ℝ) else 2) *
          (((rest.getD k (0, 0)).1 : ℝ) * blkMomRe D blk ((d0 + 1 + k : Nat) : Int) +
           ((rest.getD k (0, 0)).2 : ℝ) * blkMomIm D blk ((d0 + 1 + k : Nat) : Int)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [List.getD_cons_succ, show d0 + (k + 1) = d0 + 1 + k by omega]
      rw [hcongr]; ring

lemma addScaledCorr_length (s : Int) : ∀ (qs old : List (Int × Int)),
    (addScaledCorr s qs old).length = max qs.length old.length
  | [], ys => by simp [addScaledCorr]
  | _ :: xs, [] => by simp [addScaledCorr, addScaledCorr_length s xs []]
  | _ :: xs, _ :: ys => by simp [addScaledCorr, addScaledCorr_length s xs ys]

lemma evalCorrListFrom_addScaledCorr (D : NormDensity) (blk : Nat) (s : Int) :
    ∀ (d0 : Nat) (qs old : List (Int × Int)),
      evalCorrListFrom D blk d0 (addScaledCorr s qs old) =
        (s : ℝ) * evalCorrListFrom D blk d0 qs + evalCorrListFrom D blk d0 old
  | _, [], ys => by simp [addScaledCorr, evalCorrListFrom]
  | d0, (a, b) :: xs, [] => by
      simp only [addScaledCorr, evalCorrListFrom]
      rw [evalCorrListFrom_addScaledCorr D blk s (d0 + 1) xs []]
      simp only [evalCorrListFrom, Int.cast_mul]; ring
  | d0, (a, b) :: xs, (c, d) :: ys => by
      simp only [addScaledCorr, evalCorrListFrom]
      rw [evalCorrListFrom_addScaledCorr D blk s (d0 + 1) xs ys]
      simp only [Int.cast_add, Int.cast_mul]; ring

lemma addCorrLists_length : ∀ (xs ys : List (Int × Int)),
    (addCorrLists xs ys).length = max xs.length ys.length
  | [], ys => by cases ys <;> simp [addCorrLists]
  | _ :: xs, [] => by simp [addCorrLists]
  | _ :: xs, _ :: ys => by simp [addCorrLists, addCorrLists_length xs ys]

lemma evalCorrListFrom_addCorrLists (D : NormDensity) (blk : Nat) :
    ∀ (d0 : Nat) (xs ys : List (Int × Int)),
      evalCorrListFrom D blk d0 (addCorrLists xs ys) =
        evalCorrListFrom D blk d0 xs + evalCorrListFrom D blk d0 ys
  | _, [], ys => by cases ys <;> simp [addCorrLists, evalCorrListFrom]
  | _, _ :: _, [] => by simp [addCorrLists, evalCorrListFrom]
  | d0, (a, b) :: xs, (c, d) :: ys => by
      simp only [addCorrLists, evalCorrListFrom, evalCorrListFrom_addCorrLists D blk (d0 + 1) xs ys]
      simp only [Int.cast_add]; ring

private lemma blkMomRe_blk1 (D : NormDensity) (d : Int) :
    blkMomRe D 1 d = blkMomRe D 0 (d - 1) + blkMomRe D 0 (d + 1) := by
  unfold blkMomRe blkWeight
  simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hint1 := blkWeight_mul_cont_intervalIntegrable D 0 (φ := fun x => Real.cos (2 * Real.pi * ((d - 1 : Int) : ℝ) * x))
    (by fun_prop) ⟨1, fun x => Real.abs_cos_le_one _⟩
  have hint2 := blkWeight_mul_cont_intervalIntegrable D 0 (φ := fun x => Real.cos (2 * Real.pi * ((d + 1 : Int) : ℝ) * x))
    (by fun_prop) ⟨1, fun x => Real.abs_cos_le_one _⟩
  simp only [blkWeight, beq_self_eq_true, ↓reduceIte] at hint1 hint2
  rw [← intervalIntegral.integral_add hint1 hint2]
  congr 1; ext x; push_cast
  have hc1 := Real.cos_sub (2 * Real.pi * (d : ℝ) * x) (2 * Real.pi * x)
  have hc2 := Real.cos_add (2 * Real.pi * (d : ℝ) * x) (2 * Real.pi * x)
  have ha1 : 2 * Real.pi * ((d : ℝ) - 1) * x = 2 * Real.pi * (d : ℝ) * x - 2 * Real.pi * x := by ring
  have ha2 : 2 * Real.pi * ((d : ℝ) + 1) * x = 2 * Real.pi * (d : ℝ) * x + 2 * Real.pi * x := by ring
  rw [ha1, ha2, hc1, hc2]; ring

private lemma blkMomIm_blk1 (D : NormDensity) (d : Int) :
    blkMomIm D 1 d = blkMomIm D 0 (d - 1) + blkMomIm D 0 (d + 1) := by
  unfold blkMomIm blkWeight
  simp only [show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hint1 := blkWeight_mul_cont_intervalIntegrable D 0 (φ := fun x => -Real.sin (2 * Real.pi * ((d - 1 : Int) : ℝ) * x))
    (by fun_prop) ⟨1, fun x => by rw [abs_neg]; exact Real.abs_sin_le_one _⟩
  have hint2 := blkWeight_mul_cont_intervalIntegrable D 0 (φ := fun x => -Real.sin (2 * Real.pi * ((d + 1 : Int) : ℝ) * x))
    (by fun_prop) ⟨1, fun x => by rw [abs_neg]; exact Real.abs_sin_le_one _⟩
  simp only [blkWeight, beq_self_eq_true, ↓reduceIte] at hint1 hint2
  rw [← intervalIntegral.integral_add hint1 hint2]
  congr 1; ext x; push_cast
  have hs1 := Real.sin_sub (2 * Real.pi * (d : ℝ) * x) (2 * Real.pi * x)
  have hs2 := Real.sin_add (2 * Real.pi * (d : ℝ) * x) (2 * Real.pi * x)
  have ha1 : 2 * Real.pi * ((d : ℝ) - 1) * x = 2 * Real.pi * (d : ℝ) * x - 2 * Real.pi * x := by ring
  have ha2 : 2 * Real.pi * ((d : ℝ) + 1) * x = 2 * Real.pi * (d : ℝ) * x + 2 * Real.pi * x := by ring
  rw [ha1, ha2, hs1, hs2]; ring

lemma shiftNuToF_length (qs : List (Int × Int)) : (shiftNuToF qs).length ≤ qs.length + 1 := by
  cases qs with
  | nil => simp [shiftNuToF]
  | cons p0 rest =>
      cases rest with
      | nil => simp [shiftNuToF, addCorrLists_length]
      | cons p1 rest2 => simp [shiftNuToF, addCorrLists_length]

private lemma evalCorrListFrom_blk1_ge2 (D : NormDensity) :
    ∀ (d0 : Nat) (xs : List (Int × Int)), 2 ≤ d0 →
      evalCorrListFrom D 1 d0 xs =
        evalCorrListFrom D 0 (d0 - 1) xs + evalCorrListFrom D 0 (d0 + 1) xs
  | _, [], _ => by simp [evalCorrListFrom]
  | d0, (qr, qi) :: xs, hd => by
      simp only [evalCorrListFrom]
      have h0 : (d0 == 0) = false := beq_false_of_ne (by omega)
      have hm : (d0 - 1 == 0) = false := beq_false_of_ne (by omega)
      have hp : (d0 + 1 == 0) = false := beq_false_of_ne (by omega)
      have ih := evalCorrListFrom_blk1_ge2 D (d0 + 1) xs (by omega)
      have hsub : d0 - 1 + 1 = d0 := by omega
      have hsub2 : d0 + 1 - 1 = d0 := by omega
      have hsubI : ((d0 - 1 : Nat) : Int) = (d0 : Int) - 1 := by omega
      have haddI : ((d0 + 1 : Nat) : Int) = (d0 : Int) + 1 := by omega
      simp only [h0, hm, hp, Bool.false_eq_true, ↓reduceIte, hsub, hsub2, hsubI, haddI] at ih ⊢
      rw [blkMomRe_blk1 D d0, blkMomIm_blk1 D d0, ih]; ring

lemma evalCorrListFrom_shiftNuToF (D : NormDensity) (qs : List (Int × Int)) :
    evalCorrListFrom D 0 0 (shiftNuToF qs) = evalCorrListFrom D 1 0 qs := by
  cases qs with
  | nil => simp [shiftNuToF, evalCorrListFrom]
  | cons p0 rest =>
      rcases p0 with ⟨r0, i0⟩
      cases rest with
      | nil =>
          simp only [shiftNuToF, evalCorrListFrom_addCorrLists, evalCorrListFrom,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by decide, Bool.false_eq_true,
            Int.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_zero, Nat.cast_one]
          rw [blkMomRe_blk1 D 0, blkMomIm_zero D 1]
          have h0m : ((0 : Int) - 1) = -1 := by norm_num
          have h0p : ((0 : Int) + 1) = 1 := by norm_num
          rw [h0m, h0p, blkMomRe_neg D 0 1]; ring
      | cons p1 rest2 =>
          rcases p1 with ⟨r1, i1⟩
          simp only [shiftNuToF, evalCorrListFrom_addCorrLists, evalCorrListFrom,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by decide, show (2 == 0) = false by decide,
            Bool.false_eq_true, Int.cast_zero, Int.cast_mul, Int.cast_ofNat, zero_mul, add_zero, zero_add,
            show (1 + 1 : Nat) = 2 by decide, show (2 + 1 : Nat) = 3 by decide,
            Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
          have h2 := evalCorrListFrom_blk1_ge2 D 2 rest2 (le_refl 2)
          simp only [show 2 - 1 = 1 by decide, show 2 + 1 = 3 by decide] at h2
          rw [h2, blkMomRe_blk1 D 0, blkMomIm_zero D 1, blkMomRe_blk1 D 1, blkMomIm_blk1 D 1]
          have h10 : ((1 : Int) - 1) = 0 := by norm_num
          have h01 : ((0 : Int) + 1) = 1 := by norm_num
          have h11 : ((1 : Int) + 1) = 2 := by norm_num
          have h0m : ((0 : Int) - 1) = -1 := by norm_num
          rw [h10, h01, h11, h0m, blkMomRe_neg D 0 1, blkMomIm_zero D 0]; ring

def QTrie.WF (blk : Nat) : Nat → Nat → Nat → QTrie → Prop
  | _, _, _, .empty => True
  | 0, accKey, _, .leaf qs =>
      accKey < 1849 ∧
      (if blk == 1 then qs.length ≤ 208 else qs.length ≤ 209) ∧
      (accKey = 0 ∨ (if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22))
  | _ + 1, _, _, .leaf _ => False
  | 0, _, _, .node _ _ _ _ _ _ _ _ => False
  | d + 1, accKey, sh, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      QTrie.WF blk d accKey (sh * 8) c0 ∧
      QTrie.WF blk d (accKey + sh) (sh * 8) c1 ∧
      QTrie.WF blk d (accKey + 2 * sh) (sh * 8) c2 ∧
      QTrie.WF blk d (accKey + 3 * sh) (sh * 8) c3 ∧
      QTrie.WF blk d (accKey + 4 * sh) (sh * 8) c4 ∧
      QTrie.WF blk d (accKey + 5 * sh) (sh * 8) c5 ∧
      QTrie.WF blk d (accKey + 6 * sh) (sh * 8) c6 ∧
      QTrie.WF blk d (accKey + 7 * sh) (sh * 8) c7

noncomputable def evalQTrieGo (D : NormDensity) (blk : Nat) : Nat → Nat → QTrie → ℝ
  | _, _, .empty => 0
  | accKey, _, .leaf qs =>
      facVal D (unsc (accKey / 43)) * facVal D (unsc (accKey % 43)) * evalCorrListFrom D blk 0 qs
  | accKey, sh, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      let sh8 := sh * 8
      evalQTrieGo D blk accKey sh8 c0 +
      evalQTrieGo D blk (accKey + sh) sh8 c1 +
      evalQTrieGo D blk (accKey + 2 * sh) sh8 c2 +
      evalQTrieGo D blk (accKey + 3 * sh) sh8 c3 +
      evalQTrieGo D blk (accKey + 4 * sh) sh8 c4 +
      evalQTrieGo D blk (accKey + 5 * sh) sh8 c5 +
      evalQTrieGo D blk (accKey + 6 * sh) sh8 c6 +
      evalQTrieGo D blk (accKey + 7 * sh) sh8 c7

lemma qTrie_add_sound (D : NormDensity) (blk : Nat) (s : Int) (qs : List (Int × Int)) :
    ∀ (d accKey sh idx : Nat) (t : QTrie),
      QTrie.WF blk d accKey sh t →
      idx < 8 ^ d →
      accKey + idx * sh < 1849 →
      (if blk == 1 then qs.length ≤ 208 else qs.length ≤ 209) →
      (accKey + idx * sh = 0 ∨ (if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22)) →
      QTrie.WF blk d accKey sh (QTrie.add d idx s qs t) ∧
      evalQTrieGo D blk accKey sh (QTrie.add d idx s qs t) =
        evalQTrieGo D blk accKey sh t +
          (s : ℝ) * facVal D (unsc ((accKey + idx * sh) / 43)) *
            facVal D (unsc ((accKey + idx * sh) % 43)) * evalCorrListFrom D blk 0 qs
  | 0, accKey, sh, idx, t, hwf, hlt, hk, hbd, hco => by
      have hi0 : idx = 0 := by simp at hlt; omega
      subst hi0; simp only [Nat.zero_mul, Nat.add_zero] at hk hco ⊢
      cases t with
      | empty =>
          refine ⟨⟨hk, ?_, ?_⟩, ?_⟩
          · rw [addScaledCorr_length]; simp only [List.length_nil]; split_ifs at hbd ⊢ <;> omega
          · rcases hco with rfl | h10
            · exact Or.inl rfl
            · exact Or.inr (by rw [addScaledCorr_length]; simp only [List.length_nil]; split_ifs at h10 ⊢ <;> omega)
          · simp only [QTrie.add, evalQTrieGo, evalCorrListFrom_addScaledCorr, evalCorrListFrom, add_zero, zero_add]; ring
      | leaf old =>
          obtain ⟨_, hbd0, hco0⟩ := hwf
          refine ⟨⟨hk, ?_, ?_⟩, ?_⟩
          · rw [addScaledCorr_length]; split_ifs at hbd hbd0 ⊢ <;> omega
          · rcases hco with rfl | h10
            · exact Or.inl rfl
            · rcases hco0 with h0 | h10'
              · exact Or.inl h0
              · exact Or.inr (by rw [addScaledCorr_length]; split_ifs at h10 h10' ⊢ <;> omega)
          · simp only [QTrie.add, evalQTrieGo, evalCorrListFrom_addScaledCorr]; ring
      | node _ _ _ _ _ _ _ _ => exact False.elim hwf
  | d + 1, accKey, sh, idx, t, hwf, hlt, hk, hbd, hco => by
      have hq : idx / 8 < 8 ^ d := by
        have : 8 ^ (d + 1) = 8 ^ d * 8 := by ring
        omega
      have hr : idx % 8 < 8 := Nat.mod_lt idx (by omega)
      have hkeyEq : ∀ r, idx % 8 = r → accKey + r * sh + (idx / 8) * (sh * 8) = accKey + idx * sh := by
        intro r hrr; have : idx = 8 * (idx / 8) + r := by omega
        calc accKey + r * sh + (idx / 8) * (sh * 8)
            = accKey + (8 * (idx / 8) + r) * sh := by ring
          _ = accKey + idx * sh := by rw [← this]
      have hstep : ∀ (r : Nat) (c : QTrie), idx % 8 = r → QTrie.WF blk d (accKey + r * sh) (sh * 8) c →
          QTrie.WF blk d (accKey + r * sh) (sh * 8) (QTrie.add d (idx / 8) s qs c) ∧
          evalQTrieGo D blk (accKey + r * sh) (sh * 8) (QTrie.add d (idx / 8) s qs c) =
            evalQTrieGo D blk (accKey + r * sh) (sh * 8) c +
              (s : ℝ) * facVal D (unsc ((accKey + idx * sh) / 43)) *
                facVal D (unsc ((accKey + idx * sh) % 43)) * evalCorrListFrom D blk 0 qs := by
        intro r c hrr hwfc
        have heq := hkeyEq r hrr
        have ih := qTrie_add_sound D blk s qs d (accKey + r * sh) (sh * 8) (idx / 8) c hwfc hq
          (by rw [heq]; exact hk) hbd (by rw [heq]; exact hco)
        simpa only [heq] using ih
      cases t with
      | empty =>
          have hsub := hstep (idx % 8) .empty rfl (by simp [QTrie.WF])
          simp only [evalQTrieGo] at hsub
          have hm : idx % 8 = 0 ∨ idx % 8 = 1 ∨ idx % 8 = 2 ∨ idx % 8 = 3 ∨
                    idx % 8 = 4 ∨ idx % 8 = 5 ∨ idx % 8 = 6 ∨ idx % 8 = 7 := by omega
          rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
          · simp only [QTrie.add, h0, QTrie.WF, evalQTrieGo]
            simp only [h0, Nat.zero_mul, Nat.add_zero] at hsub
            exact ⟨⟨hsub.1, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h1, QTrie.WF, evalQTrieGo]
            simp only [h1, Nat.one_mul] at hsub
            exact ⟨⟨trivial, hsub.1, trivial, trivial, trivial, trivial, trivial, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h2, QTrie.WF, evalQTrieGo]; rw [h2] at hsub
            exact ⟨⟨trivial, trivial, hsub.1, trivial, trivial, trivial, trivial, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h3, QTrie.WF, evalQTrieGo]; rw [h3] at hsub
            exact ⟨⟨trivial, trivial, trivial, hsub.1, trivial, trivial, trivial, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h4, QTrie.WF, evalQTrieGo]; rw [h4] at hsub
            exact ⟨⟨trivial, trivial, trivial, trivial, hsub.1, trivial, trivial, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h5, QTrie.WF, evalQTrieGo]; rw [h5] at hsub
            exact ⟨⟨trivial, trivial, trivial, trivial, trivial, hsub.1, trivial, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h6, QTrie.WF, evalQTrieGo]; rw [h6] at hsub
            exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, hsub.1, trivial⟩, by linarith [hsub.2]⟩
          · simp only [QTrie.add, h7, QTrie.WF, evalQTrieGo]; rw [h7] at hsub
            exact ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hsub.1⟩, by linarith [hsub.2]⟩
      | leaf _ => exact False.elim hwf
      | node c0 c1 c2 c3 c4 c5 c6 c7 =>
          obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hwf
          have hm : idx % 8 = 0 ∨ idx % 8 = 1 ∨ idx % 8 = 2 ∨ idx % 8 = 3 ∨
                    idx % 8 = 4 ∨ idx % 8 = 5 ∨ idx % 8 = 6 ∨ idx % 8 = 7 := by omega
          rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
          · have hs := hstep 0 c0 h0 (by simpa using w0); simp only [Nat.zero_mul, Nat.add_zero] at hs
            simp only [QTrie.add, h0, QTrie.WF, evalQTrieGo]
            exact ⟨⟨hs.1, w1, w2, w3, w4, w5, w6, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 1 c1 h1 (by simpa using w1); simp only [Nat.one_mul] at hs
            simp only [QTrie.add, h1, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, hs.1, w2, w3, w4, w5, w6, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 2 c2 h2 w2; simp only [QTrie.add, h2, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, w1, hs.1, w3, w4, w5, w6, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 3 c3 h3 w3; simp only [QTrie.add, h3, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, w1, w2, hs.1, w4, w5, w6, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 4 c4 h4 w4; simp only [QTrie.add, h4, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, w1, w2, w3, hs.1, w5, w6, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 5 c5 h5 w5; simp only [QTrie.add, h5, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, w1, w2, w3, w4, hs.1, w6, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 6 c6 h6 w6; simp only [QTrie.add, h6, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, w1, w2, w3, w4, w5, hs.1, w7⟩, by linarith [hs.2]⟩
          · have hs := hstep 7 c7 h7 w7; simp only [QTrie.add, h7, QTrie.WF, evalQTrieGo]
            exact ⟨⟨w0, w1, w2, w3, w4, w5, w6, hs.1⟩, by linarith [hs.2]⟩

lemma smallFac_unsc_lt43 {x : Nat} (hx : x < 43) : smallFac (unsc x) = true := by
  unfold smallFac unsc
  by_cases h10 : x ≤ 21
  · simp [h10]; omega
  · simp [h10]; omega

lemma unsc_sc_of_small {f : Nat} (hf : smallFac f = true) : unsc (sc f) = f ∧ sc f < 43 := by
  unfold smallFac at hf; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  unfold unsc sc
  rcases hf with (rfl | ⟨h1, h2⟩) | ⟨h2, h3⟩
  · simp
  · simp only [h2, ↓reduceIte]; exact ⟨trivial, by omega⟩
  · have hnot : ¬ f ≤ 21 := by omega
    have hle : ¬ f - 187 ≤ 21 := by omega
    simp only [hnot, ↓reduceIte, hle]; exact ⟨by omega, by omega⟩

lemma pairKey_props (D : NormDensity) {f1 f2 : Nat}
    (h1 : smallFac f1 = true) (h2 : smallFac f2 = true) :
    pairKey f1 f2 < 1849 ∧
    facVal D (unsc (pairKey f1 f2 / 43)) * facVal D (unsc (pairKey f1 f2 % 43)) =
      facVal D f1 * facVal D f2 := by
  obtain ⟨hu1, hs1⟩ := unsc_sc_of_small h1
  obtain ⟨hu2, hs2⟩ := unsc_sc_of_small h2
  unfold pairKey sort2
  split_ifs with hle <;> dsimp only
  · refine ⟨by omega, ?_⟩
    have hd : (sc f1 * 43 + sc f2) / 43 = sc f1 := by omega
    have hm : (sc f1 * 43 + sc f2) % 43 = sc f2 := by omega
    rw [hd, hm, hu1, hu2]
  · refine ⟨by omega, ?_⟩
    have hd : (sc f2 * 43 + sc f1) / 43 = sc f2 := by omega
    have hm : (sc f2 * 43 + sc f1) % 43 = sc f1 := by omega
    rw [hd, hm, hu1, hu2, mul_comm]

lemma emitQTrieFlat_sound (D : NormDensity) {blk : Nat} (hblk : blk ≤ 2) :
    ∀ (d accKey sh : Nat) (t : QTrie) (st : Acc),
      QTrie.WF blk d accKey sh t → st.WF →
      (emitQTrieFlat blk accKey sh t st).WF ∧
      evalAcc (varVal D) (emitQTrieFlat blk accKey sh t st) =
        evalAcc (varVal D) st + evalQTrieGo D blk accKey sh t
  | _, _, _, .empty, st, _, hst => by simp [emitQTrieFlat, evalQTrieGo, hst]
  | 0, accKey, _, .leaf qs, st, hwf, hst => by
      obtain ⟨hk, hbd, hco⟩ := hwf
      have hbd0 : if blk == 1 then 0 + qs.length ≤ 208 else 0 + qs.length ≤ 209 := by simpa using hbd
      have hwVal : (∀ w ∈ [(unsc (accKey / 43), unsc (accKey % 43), (1 : Int))], w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then 0 + qs.length ≤ 21 else 0 + qs.length ≤ 22) ∧
           ∀ w ∈ [(unsc (accKey / 43), unsc (accKey % 43), (1 : Int))], smallFac w.1 = true ∧ smallFac w.2.1 = true) := by
        rcases hco with rfl | h10
        · left; intro w hw; simp only [List.mem_singleton] at hw; subst hw; simp [unsc]
        · right; refine ⟨by simpa using h10, fun w hw => ?_⟩
          simp only [List.mem_singleton] at hw; subst hw
          exact ⟨smallFac_unsc_lt43 (by omega), smallFac_unsc_lt43 (by omega)⟩
      unfold emitQTrieFlat emitToepWeighted
      obtain ⟨hwf', he'⟩ := emitToepWeightedLoop_eval D hblk [(unsc (accKey / 43), unsc (accKey % 43), 1)] 1 0 qs st hst hbd0 hwVal
      refine ⟨hwf', ?_⟩
      rw [he', evalQTrieGo, evalCorrListFrom_eq_sum]
      simp only [evalWTerms, Int.cast_one, one_mul, add_zero, Nat.zero_add]
  | _ + 1, _, _, .leaf _, _, hwf, _ => False.elim hwf
  | 0, _, _, .node _ _ _ _ _ _ _ _, _, hwf, _ => False.elim hwf
  | d + 1, accKey, sh, .node c0 c1 c2 c3 c4 c5 c6 c7, st, hwf, hst => by
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hwf
      unfold emitQTrieFlat evalQTrieGo
      obtain ⟨hs0, he0⟩ := emitQTrieFlat_sound D hblk d accKey (sh * 8) c0 st w0 hst
      obtain ⟨hs1, he1⟩ := emitQTrieFlat_sound D hblk d (accKey + sh) (sh * 8) c1 _ w1 hs0
      obtain ⟨hs2, he2⟩ := emitQTrieFlat_sound D hblk d (accKey + 2 * sh) (sh * 8) c2 _ w2 hs1
      obtain ⟨hs3, he3⟩ := emitQTrieFlat_sound D hblk d (accKey + 3 * sh) (sh * 8) c3 _ w3 hs2
      obtain ⟨hs4, he4⟩ := emitQTrieFlat_sound D hblk d (accKey + 4 * sh) (sh * 8) c4 _ w4 hs3
      obtain ⟨hs5, he5⟩ := emitQTrieFlat_sound D hblk d (accKey + 5 * sh) (sh * 8) c5 _ w5 hs4
      obtain ⟨hs6, he6⟩ := emitQTrieFlat_sound D hblk d (accKey + 6 * sh) (sh * 8) c6 _ w6 hs5
      obtain ⟨hs7, he7⟩ := emitQTrieFlat_sound D hblk d (accKey + 7 * sh) (sh * 8) c7 _ w7 hs6
      refine ⟨hs7, ?_⟩
      linarith

lemma emitQTrieGo_sound (D : NormDensity) {blk : Nat} (hblk : blk ≤ 2) :
    ∀ (d accKey sh : Nat) (t : QTrie),
      QTrie.WF blk d accKey sh t →
      (emitQTrieGo blk accKey sh t).WF ∧
      evalAcc (varVal D) (emitQTrieGo blk accKey sh t) = evalQTrieGo D blk accKey sh t
  | _, _, _, .empty, _ => by simp [emitQTrieGo, evalQTrieGo, empty_acc_wf, evalAcc, evalTrieGo]
  | 0, accKey, sh, .leaf qs, hwf => by
      obtain ⟨hs, he⟩ := emitQTrieFlat_sound D hblk 0 accKey sh (.leaf qs) (.empty, 0) hwf empty_acc_wf
      exact ⟨hs, by simpa [emitQTrieGo, emitQTrieFlat, evalAcc, evalTrieGo] using he⟩
  | _ + 1, _, _, .leaf _, hwf => False.elim hwf
  | 0, _, _, .node _ _ _ _ _ _ _ _, hwf => False.elim hwf
  | d + 1, accKey, sh, .node c0 c1 c2 c3 c4 c5 c6 c7, hwf => by
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hwf
      unfold emitQTrieGo evalQTrieGo
      obtain ⟨hs0, he0⟩ := emitQTrieFlat_sound D hblk d accKey (sh * 8) c0 (.empty, 0) w0 empty_acc_wf
      obtain ⟨hs1, he1⟩ := emitQTrieFlat_sound D hblk d (accKey + sh) (sh * 8) c1 (.empty, 0) w1 empty_acc_wf
      obtain ⟨hs2, he2⟩ := emitQTrieFlat_sound D hblk d (accKey + 2 * sh) (sh * 8) c2 (.empty, 0) w2 empty_acc_wf
      obtain ⟨hs3, he3⟩ := emitQTrieFlat_sound D hblk d (accKey + 3 * sh) (sh * 8) c3 (.empty, 0) w3 empty_acc_wf
      obtain ⟨hs4, he4⟩ := emitQTrieFlat_sound D hblk d (accKey + 4 * sh) (sh * 8) c4 (.empty, 0) w4 empty_acc_wf
      obtain ⟨hs5, he5⟩ := emitQTrieFlat_sound D hblk d (accKey + 5 * sh) (sh * 8) c5 (.empty, 0) w5 empty_acc_wf
      obtain ⟨hs6, he6⟩ := emitQTrieFlat_sound D hblk d (accKey + 6 * sh) (sh * 8) c6 (.empty, 0) w6 empty_acc_wf
      obtain ⟨hs7, he7⟩ := emitQTrieFlat_sound D hblk d (accKey + 7 * sh) (sh * 8) c7 (.empty, 0) w7 empty_acc_wf
      have h01 := mergeAcc_wf hs0 hs1; have h23 := mergeAcc_wf hs2 hs3
      have h45 := mergeAcc_wf hs4 hs5; have h67 := mergeAcc_wf hs6 hs7
      have h03 := mergeAcc_wf h01 h23; have h47 := mergeAcc_wf h45 h67
      refine ⟨mergeAcc_wf h03 h47, ?_⟩
      rw [evalAcc_mergeAcc (varVal D) h03 h47, evalAcc_mergeAcc (varVal D) h01 h23,
          evalAcc_mergeAcc (varVal D) h45 h67, evalAcc_mergeAcc (varVal D) hs0 hs1,
          evalAcc_mergeAcc (varVal D) hs2 hs3, evalAcc_mergeAcc (varVal D) hs4 hs5,
          evalAcc_mergeAcc (varVal D) hs6 hs7, he0, he1, he2, he3, he4, he5, he6, he7]
      simp only [evalAcc, evalTrieGo, Int.cast_zero, zero_add]; ring

def QTrie2.WF (q : QTrie2) : Prop :=
  QTrie.WF 0 4 0 1 q.1 ∧ QTrie.WF 2 4 0 1 q.2

noncomputable def evalQTrie2 (D : NormDensity) (q : QTrie2) : ℝ :=
  evalQTrieGo D 0 0 1 q.1 + evalQTrieGo D 2 0 1 q.2

lemma qTrie2_empty_wf : QTrie2.WF (.empty, .empty) := ⟨trivial, trivial⟩

lemma evalQTrie2_empty (D : NormDensity) : evalQTrie2 D (.empty, .empty) = 0 := by
  simp [evalQTrie2, evalQTrieGo]

lemma addQTrieBlk_sound (D : NormDensity) {blk wf1 wf2 : Nat} (hblk : blk ≤ 2)
    (h1 : smallFac wf1 = true) (h2 : smallFac wf2 = true)
    (s : Int) (qs : List (Int × Int)) {q : QTrie2} (hq : QTrie2.WF q)
    (hbd : if blk == 1 then qs.length ≤ 208 else qs.length ≤ 209)
    (hco : (wf1 = 0 ∧ wf2 = 0) ∨ (if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22)) :
    QTrie2.WF (addQTrieBlk blk (pairKey wf1 wf2) s qs q) ∧
    evalQTrie2 D (addQTrieBlk blk (pairKey wf1 wf2) s qs q) =
      evalQTrie2 D q + (s : ℝ) * (facVal D wf1 * facVal D wf2) * evalCorrListFrom D blk 0 qs := by
  rcases q with ⟨q0, q2⟩; obtain ⟨w0, w2⟩ := hq
  obtain ⟨hpk, hfv⟩ := pairKey_props D h1 h2
  have hb : blk = 0 ∨ blk = 1 ∨ blk = 2 := by omega
  rcases hb with rfl | rfl | rfl
  · have hco' : 0 + pairKey wf1 wf2 * 1 = 0 ∨ (if (0 : Nat) == 1 then qs.length ≤ 21 else qs.length ≤ 22) := by
      rcases hco with ⟨rfl, rfl⟩ | h10
      · left; simp [pairKey, sort2, sc]
      · exact Or.inr h10
    obtain ⟨hw, he⟩ := qTrie_add_sound D 0 s qs 4 0 1 (pairKey wf1 wf2) q0 w0 (by omega) (by omega) hbd hco'
    simp only [Nat.zero_add, Nat.mul_one] at he
    refine ⟨⟨hw, w2⟩, ?_⟩
    simp only [addQTrieBlk, evalQTrie2, beq_self_eq_true, ↓reduceIte]; rw [he, ← hfv]; ring
  · have hlen := shiftNuToF_length qs
    simp only [beq_self_eq_true, ↓reduceIte] at hbd hco
    have hbd0 : if (0 : Nat) == 1 then (shiftNuToF qs).length ≤ 208 else (shiftNuToF qs).length ≤ 209 := by
      simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
    have hco0 : 0 + pairKey wf1 wf2 * 1 = 0 ∨
        (if (0 : Nat) == 1 then (shiftNuToF qs).length ≤ 21 else (shiftNuToF qs).length ≤ 22) := by
      rcases hco with ⟨rfl, rfl⟩ | h10
      · left; simp [pairKey, sort2, sc]
      · right; simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
    obtain ⟨hw, he⟩ := qTrie_add_sound D 0 s (shiftNuToF qs) 4 0 1 (pairKey wf1 wf2) q0 w0 (by omega) (by omega) hbd0 hco0
    simp only [Nat.zero_add, Nat.mul_one] at he
    refine ⟨⟨hw, w2⟩, ?_⟩
    simp only [addQTrieBlk, evalQTrie2, show (1 == 0) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rw [he, ← hfv, evalCorrListFrom_shiftNuToF]; ring
  · have hco' : 0 + pairKey wf1 wf2 * 1 = 0 ∨ (if (2 : Nat) == 1 then qs.length ≤ 21 else qs.length ≤ 22) := by
      rcases hco with ⟨rfl, rfl⟩ | h10
      · left; simp [pairKey, sort2, sc]
      · exact Or.inr h10
    obtain ⟨hw, he⟩ := qTrie_add_sound D 2 s qs 4 0 1 (pairKey wf1 wf2) q2 w2 (by omega) (by omega) hbd hco'
    simp only [Nat.zero_add, Nat.mul_one] at he
    refine ⟨⟨w0, hw⟩, ?_⟩
    simp only [addQTrieBlk, evalQTrie2, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [he, ← hfv]; ring

lemma addWTermsToQTrie_sound (D : NormDensity) {blk : Nat} (hblk : blk ≤ 2)
    (qs : List (Int × Int)) (mult : Int)
    (hbd : if blk == 1 then qs.length ≤ 208 else qs.length ≤ 209) :
    ∀ (wTerms : List (Nat × Nat × Int)) (q : QTrie2), QTrie2.WF q →
      ((∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
       ((if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22) ∧
        ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true)) →
      QTrie2.WF (addWTermsToQTrie blk qs mult wTerms q) ∧
      evalQTrie2 D (addWTermsToQTrie blk qs mult wTerms q) =
        evalQTrie2 D q + (mult : ℝ) * evalWTerms D wTerms * evalCorrListFrom D blk 0 qs
  | [], q, hq, _ => by simp [addWTermsToQTrie, evalWTerms, hq]
  | (wf1, wf2, wc) :: rest, q, hq, hw => by
      have hw0 : (wf1 = 0 ∧ wf2 = 0) ∨
          ((if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22) ∧ smallFac wf1 = true ∧ smallFac wf2 = true) :=
        hw.imp (fun h => h (wf1, wf2, wc) (by simp)) (fun ⟨h10, hsm⟩ => ⟨h10, hsm (wf1, wf2, wc) (by simp)⟩)
      have hrest : (∀ w ∈ rest, w.1 = 0 ∧ w.2.1 = 0) ∨
          ((if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22) ∧
           ∀ w ∈ rest, smallFac w.1 = true ∧ smallFac w.2.1 = true) :=
        hw.imp (fun h w hm => h w (by simp [hm])) (fun ⟨h10, hsm⟩ => ⟨h10, fun w hm => hsm w (by simp [hm])⟩)
      have hsm1 : smallFac wf1 = true ∧ smallFac wf2 = true := by
        rcases hw0 with ⟨rfl, rfl⟩ | ⟨_, hs1, hs2⟩
        · simp [smallFac]
        · exact ⟨hs1, hs2⟩
      have hco : (wf1 = 0 ∧ wf2 = 0) ∨ (if blk == 1 then qs.length ≤ 21 else qs.length ≤ 22) :=
        hw0.imp id (fun h => h.1)
      unfold addWTermsToQTrie
      by_cases hwc : wc = 0
      · subst hwc; simp only [beq_self_eq_true, ↓reduceIte]
        obtain ⟨hwf', he'⟩ := addWTermsToQTrie_sound D hblk qs mult hbd rest q hq hrest
        exact ⟨hwf', by rw [he']; simp [evalWTerms]⟩
      · have hne : (wc == 0) = false := beq_false_of_ne hwc
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hq1, he1⟩ := addQTrieBlk_sound D hblk hsm1.1 hsm1.2 (mult * wc) qs hq hbd hco
        obtain ⟨hq2, he2⟩ := addWTermsToQTrie_sound D hblk qs mult hbd rest _ hq1 hrest
        refine ⟨hq2, ?_⟩
        rw [he2, he1]; simp only [evalWTerms, Int.cast_mul]; ring

lemma foldOptQTrie_sound {α : Type} (D : NormDensity) (f : QTrie2 → α → Option QTrie2)
    (hstep : ∀ x q q', QTrie2.WF q → f q x = some q' →
      QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q') :
    ∀ (xs : List α) (q q' : QTrie2), QTrie2.WF q → foldOptQTrie f xs q = some q' →
      QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q'
  | [], q, q', hq, h => by simp only [foldOptQTrie, Option.some.injEq] at h; subst h; exact ⟨hq, le_refl _⟩
  | x :: xs, q, q', hq, h => by
      simp only [foldOptQTrie] at h
      cases hfx : f q x with
      | none => rw [hfx] at h; cases h
      | some q1 =>
          rw [hfx] at h
          obtain ⟨hq1, he1⟩ := hstep x q q1 hq hfx
          obtain ⟨hq2, he2⟩ := foldOptQTrie_sound D f hstep xs q1 q' hq1 h
          exact ⟨hq2, le_trans he1 he2⟩

end C1aLower.A1.M345

/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345SoundTrie

/-!
# Canonical 20-Bit `varVal` Semantics (`K ≤ 21, F ≤ 208, P2`), `addMono`/`addVMono`/`addHalf`, and `Box15` (`M345VarVal`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Real C1aLower.A1.SineSDPMath

noncomputable def facVal (D : NormDensity) (c : Nat) : ℝ :=
  if c == 0 then 1
  else if c ≤ 208 then aMom D.h c
  else bMom D.h (c - 208)

lemma facVal_zero (D : NormDensity) : facVal D 0 = 1 := by simp [facVal]

lemma facVal_fc_a (D : NormDensity) {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 208) :
    facVal D (fc false k) = aMom D.h k := by
  have hk0 : k ≠ 0 := by omega
  simp [fc, facVal, hk0, hk2]

lemma facVal_fc_b (D : NormDensity) {k : Nat} (hk1 : 1 ≤ k) :
    facVal D (fc true k) = bMom D.h k := by
  have hk0 : k ≠ 0 := by omega
  have h208 : ¬ (208 + k ≤ 208) := by omega
  simp [fc, facVal, hk0, h208]

lemma abs_facVal_le_one (D : NormDensity) (c : Nat) : |facVal D c| ≤ 1 := by
  unfold facVal; split_ifs
  · simp
  · exact D.abs_aMom_le_one _
  · exact D.abs_bMom_le_one _

lemma unsc_sc {c : Nat} (h : smallFac c = true) : unsc (sc c) = c := by
  unfold smallFac at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold sc unsc; split_ifs <;> omega

lemma sc_lt_43 {c : Nat} (h : smallFac c = true) : sc c < 43 := by
  unfold smallFac at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  unfold sc; split_ifs <;> omega

lemma sc_mono {a b : Nat} (ha : smallFac a = true) (hb : smallFac b = true) (hab : a ≤ b) :
    sc a ≤ sc b := by
  unfold smallFac at ha hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha hb
  unfold sc; split_ifs <;> omega

def unTri (n : Nat) : Nat × Nat :=
  let b := (Nat.sqrt (8 * n + 1) - 1) / 2
  (n - b * (b + 1) / 2, b)

lemma unTri_tri {a b : Nat} (hab : a ≤ b) : unTri (tri a b) = (a, b) := by
  unfold unTri tri
  have h2 : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
  rcases h2 with ⟨t, ht⟩
  have hdiv : b * (b + 1) / 2 = t := by omega
  have h8 : 8 * (t + a) + 1 = (2 * b + 1) ^ 2 + 8 * a := by
    have : 4 * (2 * t) = 4 * (b * (b + 1)) := by rw [ht]
    nlinarith
  have hlo : 2 * b + 1 ≤ Nat.sqrt (8 * (t + a) + 1) := by
    rw [Nat.le_sqrt]; nlinarith
  have hhi : Nat.sqrt (8 * (t + a) + 1) < 2 * b + 3 := by
    rw [Nat.sqrt_lt']; nlinarith
  have hb_eq : (Nat.sqrt (8 * (t + a) + 1) - 1) / 2 = b := by omega
  rw [hdiv, hb_eq]; dsimp only; rw [hdiv]
  ext <;> dsimp only <;> omega

lemma tri_le_of_le {a b M : Nat} (hab : a ≤ b) (hb : b ≤ M) : tri a b ≤ M * (M + 1) / 2 + M := by
  unfold tri
  have : b * (b + 1) ≤ M * (M + 1) := Nat.mul_le_mul hb (by omega)
  have : b * (b + 1) / 2 ≤ M * (M + 1) / 2 := Nat.div_le_div_right this
  omega

noncomputable def aHalfV (D : NormDensity) (idx : Nat) : ℝ :=
  ∫ x, D.h x * Real.cos (Real.pi * ((2 * idx + 1 : Nat) : ℝ) * x)

noncomputable def bHalfV (D : NormDensity) (idx : Nat) : ℝ :=
  ∫ x, D.h x * Real.sin (Real.pi * ((2 * idx + 1 : Nat) : ℝ) * x)

noncomputable def halfVal (D : NormDensity) (t idx : Nat) : ℝ :=
  let a := aHalfV D idx; let b := bHalfV D idx
  match t with
  | 0 => a ^ 2 + b ^ 2
  | 1 => a ^ 2 - b ^ 2
  | 2 => 2 * a * b
  | _ => (a ^ 2 + b ^ 2) ^ 2

private lemma half_sq_add_sq_le_one (D : NormDensity) (idx : Nat) :
    aHalfV D idx ^ 2 + bHalfV D idx ^ 2 ≤ 1 := by
  let θ : ℝ := Real.pi * ((2 * idx + 1 : Nat) : ℝ)
  have hc_int : MeasureTheory.Integrable (fun x => D.h x * Real.cos (θ * x)) := by
    refine D.hh_int.mono' (D.hh_meas.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.hh0 x)]
    nlinarith [Real.abs_cos_le_one (θ * x), D.hh0 x]
  have hs_int : MeasureTheory.Integrable (fun x => D.h x * Real.sin (θ * x)) := by
    refine D.hh_int.mono' (D.hh_meas.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.hh0 x)]
    nlinarith [Real.abs_sin_le_one (θ * x), D.hh0 x]
  set a := aHalfV D idx; set b := bHalfV D idx
  have hlin : a ^ 2 + b ^ 2 = ∫ x, D.h x * (a * Real.cos (θ * x) + b * Real.sin (θ * x)) := by
    have hpt : (fun x => D.h x * (a * Real.cos (θ * x) + b * Real.sin (θ * x))) =
        fun x => a * (D.h x * Real.cos (θ * x)) + b * (D.h x * Real.sin (θ * x)) := by ext x; ring
    rw [hpt, MeasureTheory.integral_add (hc_int.const_mul a) (hs_int.const_mul b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    show a ^ 2 + b ^ 2 = a * a + b * b; ring
  have hle : ∫ x, D.h x * (a * Real.cos (θ * x) + b * Real.sin (θ * x)) ≤
      ∫ x, D.h x * Real.sqrt (a ^ 2 + b ^ 2) := by
    apply MeasureTheory.integral_mono
    · have hpt : (fun x => D.h x * (a * Real.cos (θ * x) + b * Real.sin (θ * x))) =
          fun x => a * (D.h x * Real.cos (θ * x)) + b * (D.h x * Real.sin (θ * x)) := by ext x; ring
      rw [hpt]; exact (hc_int.const_mul a).add (hs_int.const_mul b)
    · exact D.hh_int.mul_const _
    · intro x
      refine mul_le_mul_of_nonneg_left ?_ (D.hh0 x)
      have hcs : (a * Real.cos (θ * x) + b * Real.sin (θ * x)) ^ 2 ≤ a ^ 2 + b ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq (θ * x)
        nlinarith [sq_nonneg (a * Real.sin (θ * x) - b * Real.cos (θ * x))]
      exact Real.le_sqrt_of_sq_le hcs
  rw [MeasureTheory.integral_mul_const, D.hh_one, one_mul] at hle
  have hsq : a ^ 2 + b ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) := by linarith
  have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  nlinarith [Real.sq_sqrt hnn, sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - 1)]

private lemma abs_halfVal_le_one (D : NormDensity) (t idx : Nat) : |halfVal D t idx| ≤ 1 := by
  have h1 := half_sq_add_sq_le_one D idx
  have ha0 : 0 ≤ aHalfV D idx ^ 2 := sq_nonneg _
  have hb0 : 0 ≤ bHalfV D idx ^ 2 := sq_nonneg _
  match t with
  | 0 => simp only [halfVal]; rw [abs_of_nonneg (by linarith)]; exact h1
  | 1 => simp only [halfVal]; rw [abs_le]; constructor <;> linarith
  | 2 =>
      simp only [halfVal]; rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (aHalfV D idx - bHalfV D idx), sq_nonneg (aHalfV D idx + bHalfV D idx)]
  | _ + 3 =>
      simp only [halfVal]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith

noncomputable def varVal (D : NormDensity) (key : Nat) : ℝ :=
  if key < 88000 then
    let p := unTri key
    facVal D p.1 * facVal D p.2
  else if key < 89000 then
    let k := key - 88000
    (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2
  else if key < 90000 then
    let r := key - 89000
    halfVal D (r / 10) (r % 10)
  else if key < 140000 then
    let r := key - 90000
    let k := r / 1849; let f1 := unsc ((r / 43) % 43); let f2 := unsc (r % 43)
    (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * facVal D f1 * facVal D f2
  else
    let r := key - 140000
    let p1 := unTri (r / 946)
    let p2 := unTri (r % 946)
    facVal D (unsc p1.1) * facVal D (unsc p1.2) *
    facVal D (unsc p2.1) * facVal D (unsc p2.2)

private lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]

private lemma abs_r4_le_one (D : NormDensity) (k : Nat) :
    |(aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2| ≤ 1 := by
  have h0 : 0 ≤ aMom D.h k ^ 2 + bMom D.h k ^ 2 := by positivity
  have h1 := D.sq_add_sq_le_one k
  rw [abs_of_nonneg (sq_nonneg _)]; nlinarith

lemma abs_varVal_le_one (D : NormDensity) (key : Nat) : |varVal D key| ≤ 1 := by
  unfold varVal; split_ifs
  · exact abs_mul_le_one (abs_facVal_le_one D _) (abs_facVal_le_one D _)
  · exact abs_r4_le_one D _
  · exact abs_halfVal_le_one D _ _
  · exact abs_mul_le_one (abs_mul_le_one (abs_r4_le_one D _) (abs_facVal_le_one D _)) (abs_facVal_le_one D _)
  · exact abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (abs_facVal_le_one D _)
      (abs_facVal_le_one D _)) (abs_facVal_le_one D _)) (abs_facVal_le_one D _)

private lemma sort2_mul (D : NormDensity) (a b : Nat) :
    facVal D (sort2 a b).1 * facVal D (sort2 a b).2 = facVal D a * facVal D b := by
  unfold sort2; split_ifs <;> ring

private lemma sort2_prop {P : Nat → Prop} {a b : Nat} (ha : P a) (hb : P b) :
    P (sort2 a b).1 ∧ P (sort2 a b).2 := by
  unfold sort2; split_ifs; exact ⟨ha, hb⟩; exact ⟨hb, ha⟩

private lemma sort4_mul (D : NormDensity) (a b c d : Nat) :
    let (x, y, z, w) := sort4 a b c d
    facVal D x * facVal D y * facVal D z * facVal D w =
      facVal D a * facVal D b * facVal D c * facVal D d := by
  unfold sort4; dsimp only
  have h1 := sort2_mul D a b
  have h2 := sort2_mul D c d
  have h3 := sort2_mul D (sort2 a b).1 (sort2 c d).1
  have h4 := sort2_mul D (sort2 a b).2 (sort2 c d).2
  have h5 := sort2_mul D (sort2 (sort2 a b).2 (sort2 c d).2).1 (sort2 (sort2 a b).1 (sort2 c d).1).2
  linear_combination
    (facVal D (sort2 (sort2 a b).1 (sort2 c d).1).1 * facVal D (sort2 (sort2 a b).2 (sort2 c d).2).2) * h5 +
    (facVal D (sort2 (sort2 a b).2 (sort2 c d).2).1 * facVal D (sort2 (sort2 a b).2 (sort2 c d).2).2) * h3 +
    (facVal D (sort2 a b).1 * facVal D (sort2 c d).1) * h4 +
    (facVal D c * facVal D d) * h1 + (facVal D (sort2 a b).1 * facVal D (sort2 a b).2) * h2

private lemma sort4_prop {P : Nat → Prop} {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    let (x, y, z, w) := sort4 a b c d
    P x ∧ P y ∧ P z ∧ P w := by
  unfold sort4; dsimp only
  obtain ⟨h1a, h1b⟩ := sort2_prop ha hb
  obtain ⟨h2c, h2d⟩ := sort2_prop hc hd
  obtain ⟨h3a, h3c⟩ := sort2_prop h1a h2c
  obtain ⟨h4b, h4d⟩ := sort2_prop h1b h2d
  obtain ⟨h5b, h5c⟩ := sort2_prop h4b h3c
  exact ⟨h3a, h5b, h5c, h4d⟩

private lemma sort2_zero_iff (a b : Nat) : (sort2 a b).2 = 0 ↔ a = 0 ∧ b = 0 := by
  unfold sort2; split_ifs <;> omega

private lemma sort4_d_zero {a b c d : Nat} (h : (sort4 a b c d).2.2.2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  unfold sort4 at h; dsimp only at h
  have h4 := (sort2_zero_iff _ _).mp h
  have h1 := (sort2_zero_iff _ _).mp h4.1
  have h2 := (sort2_zero_iff _ _).mp h4.2
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

lemma addMono_wf {st : Acc} (h : st.WF) (f1 f2 f3 f4 : Nat) (v : Int) :
    (addMono st f1 f2 f3 f4 v).WF := by
  unfold addMono; split_ifs
  · exact h
  · rcases sort4 f1 f2 f3 f4 with ⟨a, b, c, d⟩; dsimp only
    split_ifs
    · exact addConst_wf h _
    · exact addKey_wf h _ _
    · exact addKey_wf h _ _

lemma addVMono_wf {st : Acc} (h : st.WF) (k f1 f2 : Nat) (v : Int) :
    (addVMono st k f1 f2 v).WF := by
  unfold addVMono; split_ifs
  · exact h
  · rcases sort2 f1 f2 with ⟨a, b⟩; dsimp only
    split_ifs <;> exact addKey_wf h _ _

def validMono4 (f1 f2 f3 f4 : Nat) : Prop :=
  (f1 = 0 ∧ f2 = 0 ∧ validFac f3 = true ∧ validFac f4 = true) ∨
  (f1 = 0 ∧ f3 = 0 ∧ validFac f2 = true ∧ validFac f4 = true) ∨
  (smallFac f1 = true ∧ smallFac f2 = true ∧ smallFac f3 = true ∧ smallFac f4 = true)

private lemma validFac_le_416 {c : Nat} (h : validFac c = true) : c ≤ 416 := by
  unfold validFac at h; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

private lemma smallFac_valid {c : Nat} (h : smallFac c = true) : validFac c = true := by
  unfold smallFac at h; unfold validFac
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢; omega

private lemma sort2_le (a b : Nat) : (sort2 a b).1 ≤ (sort2 a b).2 := by
  unfold sort2; split_ifs <;> omega

private lemma sort4_le (a b c d : Nat) :
    let (x, y, z, w) := sort4 a b c d
    x ≤ y ∧ y ≤ z ∧ z ≤ w := by
  unfold sort4 sort2; dsimp only
  split_ifs <;> omega

lemma addHalf_wf {st : Acc} (h : st.WF) (t idx : Nat) (v : Int) :
    (addHalf st t idx v).WF := addKey_wf h _ _

lemma evalAcc_addHalf (D : NormDensity) {st : Acc} (hwf : st.WF) {t idx : Nat}
    (ht : t < 4) (hidx : idx < 10) (w : Int) :
    evalAcc (varVal D) (addHalf st t idx w) =
      evalAcc (varVal D) st + (w : ℝ) * halfVal D t idx := by
  unfold addHalf halfKey
  rw [evalAcc_addKey (varVal D) hwf (by omega)]
  have hv_eq : varVal D (89000 + 10 * t + idx) = halfVal D t idx := by
    unfold varVal
    have hn1 : ¬(89000 + 10 * t + idx < 88000) := by omega
    have hn2 : ¬(89000 + 10 * t + idx < 89000) := by omega
    have hlt : 89000 + 10 * t + idx < 90000 := by omega
    simp only [hn1, hn2, hlt, ↓reduceIte]
    have h1 : (89000 + 10 * t + idx - 89000) / 10 = t := by omega
    have h2 : (89000 + 10 * t + idx - 89000) % 10 = idx := by omega
    rw [h1, h2]
  rw [hv_eq]

lemma evalAcc_addMono (D : NormDensity) {st : Acc} (hwf : st.WF) {f1 f2 f3 f4 : Nat}
    (hv : validMono4 f1 f2 f3 f4) (w : Int) :
    evalAcc (varVal D) (addMono st f1 f2 f3 f4 w) =
      evalAcc (varVal D) st + (w : ℝ) * (facVal D f1 * facVal D f2 * facVal D f3 * facVal D f4) := by
  unfold addMono
  by_cases hw : w == 0
  · simp only [hw, ↓reduceIte]; simp only [beq_iff_eq] at hw; subst hw; simp
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    have hmul := sort4_mul D f1 f2 f3 f4
    have hle := sort4_le f1 f2 f3 f4
    rcases hs : sort4 f1 f2 f3 f4 with ⟨a, b, c, d⟩
    rw [hs] at hmul hle; dsimp only at hmul hle
    by_cases hd0 : d == 0
    · simp only [hd0, ↓reduceIte, evalAcc_addConst]
      have hd : (sort4 f1 f2 f3 f4).2.2.2 = 0 := by rw [hs]; exact beq_iff_eq.mp hd0
      obtain ⟨rfl, rfl, rfl, rfl⟩ := sort4_d_zero hd
      simp [facVal_zero]
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      have hvalid4 : validFac a = true ∧ validFac b = true ∧ validFac c = true ∧ validFac d = true := by
        rcases hv with ⟨rfl, rfl, h3, h4⟩ | ⟨rfl, rfl, h2, h4⟩ | ⟨h1, h2, h3, h4⟩
        · have hv0 : validFac 0 = true := by decide
          have := sort4_prop (P := fun x => validFac x = true) hv0 hv0 h3 h4; rw [hs] at this; exact this
        · have hv0 : validFac 0 = true := by decide
          have := sort4_prop (P := fun x => validFac x = true) hv0 h2 hv0 h4; rw [hs] at this; exact this
        · have := sort4_prop (P := fun x => validFac x = true)
            (smallFac_valid h1) (smallFac_valid h2) (smallFac_valid h3) (smallFac_valid h4)
          rw [hs] at this; exact this
      by_cases hab : (a == 0 && b == 0) = true
      · simp only [hab, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        obtain ⟨ha0, hb0⟩ := hab
        have hd416 := validFac_le_416 hvalid4.2.2.2
        have htri_le := tri_le_of_le hle.2.2 hd416
        have hkey_lt : tri c d < 88000 := by omega
        rw [evalAcc_addKey (varVal D) hwf (by omega)]
        have hv_eq : varVal D (tri c d) = facVal D c * facVal D d := by
          unfold varVal; simp only [hkey_lt, ↓reduceIte, unTri_tri hle.2.2]
        rw [hv_eq, ← hmul, ha0, hb0, facVal_zero]; ring
      · simp only [hab, Bool.false_eq_true, ↓reduceIte]
        have hsmall : smallFac a = true ∧ smallFac b = true ∧ smallFac c = true ∧ smallFac d = true := by
          rcases hv with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨h1, h2, h3, h4⟩
          · exfalso; apply hab
            have h0 : sort4 0 0 f3 f4 = (a, b, c, d) := hs
            simp only [sort4, sort2, Nat.zero_le, ↓reduceIte] at h0
            split_ifs at h0 <;> simp only [Prod.mk.injEq] at h0 <;>
              (simp only [Bool.and_eq_true, beq_iff_eq]; omega)
          · exfalso; apply hab
            have h0 : sort4 0 f2 0 f4 = (a, b, c, d) := hs
            simp only [sort4, sort2, Nat.zero_le, ↓reduceIte] at h0
            split_ifs at h0 <;> simp only [Prod.mk.injEq] at h0 <;>
              (simp only [Bool.and_eq_true, beq_iff_eq]; omega)
          · have := sort4_prop (P := fun x => smallFac x = true) h1 h2 h3 h4
            rw [hs] at this; exact this
        have ha43 := sc_lt_43 hsmall.1; have hb43 := sc_lt_43 hsmall.2.1
        have hc43 := sc_lt_43 hsmall.2.2.1; have hd43 := sc_lt_43 hsmall.2.2.2
        have hle_ab : sc a ≤ sc b := sc_mono hsmall.1 hsmall.2.1 hle.1
        have hle_cd : sc c ≤ sc d := sc_mono hsmall.2.2.1 hsmall.2.2.2 hle.2.2
        have ht1 := tri_le_of_le hle_ab (by omega : sc b ≤ 42)
        have ht2 := tri_le_of_le hle_cd (by omega : sc d ≤ 42)
        set key := 140000 + 946 * tri (sc a) (sc b) + tri (sc c) (sc d)
        rw [evalAcc_addKey (varVal D) hwf (by omega)]
        have hv_eq : varVal D key = facVal D a * facVal D b * facVal D c * facVal D d := by
          unfold varVal
          have hn1 : ¬(key < 88000) := by omega
          have hn2 : ¬(key < 89000) := by omega
          have hn3 : ¬(key < 90000) := by omega
          have hn4 : ¬(key < 140000) := by omega
          simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
          have hsub : key - 140000 = 946 * tri (sc a) (sc b) + tri (sc c) (sc d) := by omega
          rw [hsub]
          have hdiv : (946 * tri (sc a) (sc b) + tri (sc c) (sc d)) / 946 = tri (sc a) (sc b) := by omega
          have hmod : (946 * tri (sc a) (sc b) + tri (sc c) (sc d)) % 946 = tri (sc c) (sc d) := by omega
          rw [hdiv, hmod, unTri_tri hle_ab, unTri_tri hle_cd]
          dsimp only
          rw [unsc_sc hsmall.1, unsc_sc hsmall.2.1, unsc_sc hsmall.2.2.1, unsc_sc hsmall.2.2.2]
        rw [hv_eq, hmul]

lemma evalAcc_addVMono (D : NormDensity) {st : Acc} (hwf : st.WF) {k f1 f2 : Nat}
    (hk : (f1 = 0 ∧ f2 = 0 ∧ k ≤ 208) ∨ (k ≤ 21 ∧ smallFac f1 = true ∧ smallFac f2 = true)) (w : Int) :
    evalAcc (varVal D) (addVMono st k f1 f2 w) =
      evalAcc (varVal D) st + (w : ℝ) * ((aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * facVal D f1 * facVal D f2) := by
  unfold addVMono
  by_cases hw : w == 0
  · simp only [hw, ↓reduceIte]; simp only [beq_iff_eq] at hw; subst hw; simp
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    have hmul := sort2_mul D f1 f2
    rcases hs : sort2 f1 f2 with ⟨a, b⟩
    rw [hs] at hmul; dsimp only at hmul
    by_cases hab : (a == 0 && b == 0) = true
    · simp only [hab, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      have hk208 : k ≤ 208 := by
        rcases hk with ⟨_, _, h⟩ | ⟨h, _, _⟩ <;> omega
      set key := 88000 + k
      rw [evalAcc_addKey (varVal D) hwf (by omega)]
      have hv_eq : varVal D key = (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 := by
        unfold varVal
        have hn1 : ¬(key < 88000) := by omega
        have hlt2 : key < 89000 := by omega
        simp only [hn1, hlt2, ↓reduceIte, show key - 88000 = k by omega]
      rw [hv_eq]; rw [facVal_zero, mul_one] at hmul
      linear_combination (w : ℝ) * (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * hmul
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      have ⟨hk21, h1, h2⟩ : k ≤ 21 ∧ smallFac f1 = true ∧ smallFac f2 = true := by
        rcases hk with ⟨rfl, rfl, _⟩ | h
        · exfalso; apply hab; simp [sort2] at hs; rcases hs with ⟨rfl, rfl⟩; simp
        · exact h
      have hsm := sort2_prop (P := fun x => smallFac x = true) h1 h2
      rw [hs] at hsm; dsimp only at hsm
      have ha43 := sc_lt_43 hsm.1; have hb43 := sc_lt_43 hsm.2
      set key := 90000 + (k * 43 + sc a) * 43 + sc b
      rw [evalAcc_addKey (varVal D) hwf (by omega)]
      have hv_eq : varVal D key = (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * facVal D a * facVal D b := by
        unfold varVal
        have hn1 : ¬(key < 88000) := by omega
        have hn2 : ¬(key < 89000) := by omega
        have hn3 : ¬(key < 90000) := by omega
        have hlt4 : key < 140000 := by omega
        simp only [hn1, hn2, hn3, hlt4, ↓reduceIte]
        have hsub : key - 90000 = (k * 43 + sc a) * 43 + sc b := by omega
        rw [hsub]
        have h1' : ((k * 43 + sc a) * 43 + sc b) / 1849 = k := by omega
        have h2' : (((k * 43 + sc a) * 43 + sc b) / 43) % 43 = sc a := by omega
        have h3' : ((k * 43 + sc a) * 43 + sc b) % 43 = sc b := by omega
        rw [h1', h2', h3', unsc_sc hsm.1, unsc_sc hsm.2]
      rw [hv_eq]; linear_combination (w : ℝ) * (aMom D.h k ^ 2 + bMom D.h k ^ 2) ^ 2 * hmul

def Box15.holdsB (D : NormDensity) (b : Box15) : Prop :=
  ∀ r : Nat, 1 ≤ r → r ≤ 15 →
    ((b.get r).1 : ℝ) ≤ 10000 * bMom D.h r ∧ 10000 * bMom D.h r ≤ ((b.get r).2 : ℝ)

lemma Box15.get_holdsB {D : NormDensity} {bb : Box15} (hbb : bb.holdsB D) (k : Nat) :
    ((bb.get k).1 : ℝ) ≤ 10000 * bMom D.h k ∧ 10000 * bMom D.h k ≤ ((bb.get k).2 : ℝ) := by
  by_cases h1 : 1 ≤ k ∧ k ≤ 15
  · exact hbb k h1.1 h1.2
  · have hdef : bb.get k = (-10000, 10000) := by
      unfold Box15.get; match k with
      | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => omega
      | 0 | _ + 16 => rfl
    rw [hdef]; have hb := abs_le.mp (D.abs_bMom_le_one k); constructor <;> push_cast <;> linarith

lemma Box15.holdsB_rootB {D : NormDensity} (hb1 : 0 ≤ bMom D.h 1) : Box15.rootB.holdsB D := by
  intro r hr1 hr15
  have hb := abs_le.mp (D.abs_bMom_le_one r)
  match r with
  | 1 => simp only [Box15.rootB, Box15.get]; push_cast; exact ⟨by linarith, by linarith⟩
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp only [Box15.rootB, Box15.get]; push_cast; exact ⟨by linarith, by linarith⟩
  | 0 | _ + 16 => omega

lemma Box15.tightHi_holdsB {D : NormDensity} {b : Box15} (hb : b.holdsB D) {r : Nat} {c : Int}
    (h : 10000 * bMom D.h r ≤ (c : ℝ)) : (b.tightHi r c).holdsB D := by
  intro k hk1 hk15
  have hbk := hb k hk1 hk15
  by_cases hkr : k = r
  · subst hkr
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Box15.tightHi, Box15.get] at hbk ⊢; push_cast; exact ⟨hbk.1, le_min hbk.2 h⟩)
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold Box15.tightHi; split <;> first | exact absurd rfl hkr | exact hbk)

lemma Box15.tightLo_holdsB {D : NormDensity} {b : Box15} (hb : b.holdsB D) {r : Nat} {c : Int}
    (h : (c : ℝ) ≤ 10000 * bMom D.h r) : (b.tightLo r c).holdsB D := by
  intro k hk1 hk15
  have hbk := hb k hk1 hk15
  by_cases hkr : k = r
  · subst hkr
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Box15.tightLo, Box15.get] at hbk ⊢; push_cast; exact ⟨max_le hbk.1 h, hbk.2⟩)
  · rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (unfold Box15.tightLo; split <;> first | exact absurd rfl hkr | exact hbk)

end C1aLower.A1.M345

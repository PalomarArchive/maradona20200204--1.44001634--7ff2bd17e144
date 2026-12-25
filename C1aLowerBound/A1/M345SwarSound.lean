/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345QTrieSound
public import C1aLowerBound.A1.M345Endpoint

/-!
# Soundness of SWAR `sumAutocorrSWAR`, `sumCrosscorrSWAR`, `dotSWAR`, `emitToep2DSWAR`, and `runCertFast` (`M345SwarSound`)
-/

@[expose] public section

namespace C1aLower.A1.M345

open Finset C1aLower.A1.SineSDPMath

def posNat : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def negNat : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc m => m + 1

lemma posNat_sub_negNat (x : Int) : (posNat x : Int) - (negNat x : Int) = x := by
  cases x <;> simp [posNat, negNat] <;> omega

lemma posNat_le_natAbs (x : Int) : posNat x ≤ x.natAbs := by
  cases x <;> simp [posNat]

lemma negNat_le_natAbs (x : Int) : negNat x ≤ x.natAbs := by
  cases x <;> simp [negNat]

lemma B96_pos : 0 < B96 := by decide
lemma B96_eq : B96 = 2 ^ 96 := by decide
lemma B40_eq : B40 = 2 ^ 40 := by decide

def polyFwd (f : Int → Nat) (xs : List Int) : Nat :=
  ∑ j ∈ Finset.range xs.length, f (xs.getD j 0) * B96 ^ j

def polyRev (f : Int → Nat) (xs : List Int) : Nat :=
  ∑ j ∈ Finset.range xs.length, f (xs.getD (xs.length - 1 - j) 0) * B96 ^ j

private lemma polyFwd_cons (f : Int → Nat) (x : Int) (xs : List Int) :
    polyFwd f (x :: xs) = f x + B96 * polyFwd f xs := by
  unfold polyFwd
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
  rw [add_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring

private lemma polyRev_cons (f : Int → Nat) (x : Int) (xs : List Int) :
    polyRev f (x :: xs) = polyRev f xs + f x * B96 ^ xs.length := by
  unfold polyRev
  rw [List.length_cons, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
  congr 1; refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hsub : xs.length - j = (xs.length - 1 - j) + 1 := by omega
  rw [hsub, List.getD_cons_succ]

private lemma splitSignPackGo_eq :
    ∀ (xs : List Int) (sh pf nf pr nr : Nat),
      splitSignPackGo xs sh pf nf pr nr =
        (pf + sh * polyFwd posNat xs,
         nf + sh * polyFwd negNat xs,
         pr * B96 ^ xs.length + polyRev posNat xs,
         nr * B96 ^ xs.length + polyRev negNat xs)
  | [], _, _, _, _, _ => by simp [splitSignPackGo, polyFwd, polyRev]
  | x :: xs, sh, pf, nf, pr, nr => by
      cases x with
      | ofNat n =>
          simp only [splitSignPackGo]; rw [splitSignPackGo_eq xs]
          simp only [polyFwd_cons, polyRev_cons, posNat, negNat, List.length_cons, Prod.mk.injEq]
          exact ⟨by ring, by ring, by rw [pow_succ']; ring, by rw [pow_succ']; ring⟩
      | negSucc m =>
          simp only [splitSignPackGo]; rw [splitSignPackGo_eq xs]
          simp only [polyFwd_cons, polyRev_cons, posNat, negNat, List.length_cons, Prod.mk.injEq]
          exact ⟨by ring, by ring, by rw [pow_succ']; ring, by rw [pow_succ']; ring⟩

lemma splitSignPack_eq (xs : List Int) :
    splitSignPack xs = (polyFwd posNat xs, polyFwd negNat xs, polyRev posNat xs, polyRev negNat xs) := by
  unfold splitSignPack; rw [splitSignPackGo_eq]; simp

private lemma sum_lanes_lt (c : Nat → Nat) :
    ∀ t : Nat, (∀ k < t, c k < B96) → (∑ k ∈ range t, c k * B96 ^ k) < B96 ^ t
  | 0, _ => by simp
  | t + 1, hc => by
      rw [sum_range_succ, pow_succ]
      have h1 := sum_lanes_lt c t (fun k hk => hc k (by omega))
      have h2 : c t + 1 ≤ B96 := hc t (by omega)
      have h3 : c t * B96 ^ t + B96 ^ t ≤ B96 * B96 ^ t := by
        calc c t * B96 ^ t + B96 ^ t = (c t + 1) * B96 ^ t := by ring
          _ ≤ B96 * B96 ^ t := Nat.mul_le_mul_right _ h2
      linarith

lemma sum_lanes_div_mod (c : Nat → Nat) {L t : Nat} (ht : t < L) (hc : ∀ k < L, c k < B96) :
    (∑ k ∈ range L, c k * B96 ^ k) / B96 ^ t % B96 = c t := by
  have hBpos : 0 < B96 ^ t := pow_pos B96_pos t
  have hsplit : ∑ k ∈ range L, c k * B96 ^ k =
      (∑ k ∈ range t, c k * B96 ^ k) + c t * B96 ^ t +
      (∑ j ∈ range (L - (t + 1)), c (t + 1 + j) * B96 ^ j) * B96 * B96 ^ t := by
    have h1 : L = t + 1 + (L - (t + 1)) := by omega
    conv_lhs => rw [h1, sum_range_add, sum_range_succ]
    congr 1; rw [sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => by rw [pow_add, pow_add, pow_one]; ring
  rw [hsplit]
  have hlow := sum_lanes_lt c t (fun k hk => hc k (by omega))
  have hrew : (∑ k ∈ range t, c k * B96 ^ k) + c t * B96 ^ t +
      (∑ j ∈ range (L - (t + 1)), c (t + 1 + j) * B96 ^ j) * B96 * B96 ^ t =
      (∑ k ∈ range t, c k * B96 ^ k) +
      (c t + (∑ j ∈ range (L - (t + 1)), c (t + 1 + j) * B96 ^ j) * B96) * B96 ^ t := by ring
  rw [hrew, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc t ht)]

def laneProd (n : Nat) (fa fb : Int → Nat) (a b : List Int) (k : Nat) : Nat :=
  ∑ j ∈ range n, if j ≤ k ∧ k - j < n then fa (a.getD j 0) * fb (b.getD (n - 1 - (k - j)) 0) else 0

lemma polyFwd_mul_polyRev (n : Nat) (fa fb : Int → Nat) {a b : List Int}
    (ha : a.length = n) (hb : b.length = n) :
    polyFwd fa a * polyRev fb b = ∑ k ∈ range (2 * n), laneProd n fa fb a b k * B96 ^ k := by
  unfold polyFwd polyRev laneProd
  rw [ha, hb, sum_mul]; simp_rw [mul_sum, sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hsub : ∀ i ∈ range n, fa (a.getD j 0) * B96 ^ j * (fb (b.getD (n - 1 - i) 0) * B96 ^ i) =
      fa (a.getD j 0) * fb (b.getD (n - 1 - i) 0) * B96 ^ (j + i) := fun i _ => by rw [pow_add]; ring
  rw [sum_congr rfl hsub]; symm
  trans (∑ k ∈ range (2 * n), if j ≤ k ∧ k - j < n then
      fa (a.getD j 0) * fb (b.getD (n - 1 - (k - j)) 0) * B96 ^ k else 0)
  · refine sum_congr rfl fun k _ => by split_ifs <;> simp
  · rw [← sum_filter]
    refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [mem_filter, mem_range] at hk1 hk2; omega
    · intro i hi; rw [mem_range] at hi; exact ⟨j + i, by simp only [mem_filter, mem_range]; omega, by omega⟩
    · intro k hk; simp only [mem_filter, mem_range] at hk; rw [show j + (k - j) = k by omega]

lemma laneProd_le (n : Nat) (fa fb : Int → Nat) {a b : List Int}
    (hfa : ∀ j < n, fa (a.getD j 0) < B40) (hfb : ∀ j < n, fb (b.getD j 0) < B40) (k : Nat) :
    laneProd n fa fb a b k ≤ n * (B40 * B40) := by
  unfold laneProd
  calc ∑ j ∈ range n, (if j ≤ k ∧ k - j < n then fa (a.getD j 0) * fb (b.getD (n - 1 - (k - j)) 0) else 0)
      ≤ ∑ _j ∈ range n, (B40 * B40) := by
        refine sum_le_sum fun j hj => ?_; rw [mem_range] at hj
        split_ifs with h
        · exact le_of_lt (Nat.mul_lt_mul'' (hfa j hj) (hfb (n - 1 - (k - j)) (by omega)))
        · exact Nat.zero_le _
    _ = n * (B40 * B40) := by simp

lemma vecBounded_getD {xs : List Int} (hb : vecBounded xs = true) (j : Nat) :
    (xs.getD j 0).natAbs < B40 := by
  unfold vecBounded at hb
  rw [List.all_eq_true] at hb
  by_cases hj : j < xs.length
  · have hmem : xs[j] ∈ xs := List.getElem_mem hj
    have h := hb _ hmem
    simp only [decide_eq_true_eq] at h
    simpa [List.getD, List.getElem?_eq_getElem hj] using h
  · simp [List.getD, List.getElem?_eq_none (by omega : xs.length ≤ j), B40]

lemma dotList_eq_sum_int : ∀ {n : Nat} (u v : List Int), u.length = n → v.length = n →
    dotList u v = ∑ r ∈ range n, u.getD r 0 * v.getD r 0
  | 0, [], [], _, _ => by simp [dotList]
  | n + 1, a :: as, b :: bs, hu, hv => by
      simp only [List.length_cons, Nat.succ.injEq] at hu hv
      simp only [dotList, Finset.sum_range_succ']
      rw [dotList_eq_sum_int as bs hu hv]; simp [List.getD]; ring

lemma dotSWAR_eq_dotList {rk : Nat} {xs ys : List Int} (hx : xs.length = rk) (hy : ys.length = rk)
    (hrk : rk ≤ 1000) (hbx : vecBounded xs = true) (hby : vecBounded ys = true) :
    dotSWAR (B96 ^ (rk - 1)) (splitSignPack xs) (splitSignPack ys) = dotList xs ys := by
  cases rk with
  | zero =>
      cases xs; cases ys; simp [dotSWAR, splitSignPack, splitSignPackGo, dotList]
      simp at hy; simp at hx
  | succ m =>
      unfold dotSWAR
      rw [splitSignPack_eq xs, splitSignPack_eq ys]
      dsimp only
      rw [polyFwd_mul_polyRev (m + 1) posNat posNat hx hy,
          polyFwd_mul_polyRev (m + 1) negNat negNat hx hy,
          polyFwd_mul_polyRev (m + 1) posNat negNat hx hy,
          polyFwd_mul_polyRev (m + 1) negNat posNat hx hy]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hcomb : ∀ (f g : Nat → Nat),
          ∑ k ∈ range (2 * (m + 1)), (f k * B96 ^ k + g k * B96 ^ k) =
          ∑ k ∈ range (2 * (m + 1)), (f k + g k) * B96 ^ k :=
        fun f g => sum_congr rfl fun k _ => by ring
      rw [hcomb, hcomb]
      have hbd_f : ∀ (fa fb : Int → Nat) (u v : List Int),
          (∀ x, fa x ≤ x.natAbs) → (∀ x, fb x ≤ x.natAbs) →
          vecBounded u = true → vecBounded v = true → ∀ k,
          laneProd (m + 1) fa fb u v k ≤ (m + 1) * (B40 * B40) := by
        intro fa fb u v hfa hfb hbu hbv k
        exact laneProd_le (m + 1) fa fb
          (fun j _ => lt_of_le_of_lt (hfa _) (vecBounded_getD hbu j))
          (fun j _ => lt_of_le_of_lt (hfb _) (vecBounded_getD hbv j)) k
      have hlt_lane : 2 * ((m + 1) * (B40 * B40)) < B96 := by
        rw [B96_eq, B40_eq]; omega
      have hpos : (∑ k ∈ range (2 * (m + 1)),
            (laneProd (m + 1) posNat posNat xs ys k + laneProd (m + 1) negNat negNat xs ys k) * B96 ^ k) /
            B96 ^ m % B96 =
            laneProd (m + 1) posNat posNat xs ys m + laneProd (m + 1) negNat negNat xs ys m := by
        refine sum_lanes_div_mod _ (by omega) fun k _ => ?_
        have h1 := hbd_f posNat posNat xs ys posNat_le_natAbs posNat_le_natAbs hbx hby k
        have h2 := hbd_f negNat negNat xs ys negNat_le_natAbs negNat_le_natAbs hbx hby k
        omega
      have hneg : (∑ k ∈ range (2 * (m + 1)),
            (laneProd (m + 1) posNat negNat xs ys k + laneProd (m + 1) negNat posNat xs ys k) * B96 ^ k) /
            B96 ^ m % B96 =
            laneProd (m + 1) posNat negNat xs ys m + laneProd (m + 1) negNat posNat xs ys m := by
        refine sum_lanes_div_mod _ (by omega) fun k _ => ?_
        have h1 := hbd_f posNat negNat xs ys posNat_le_natAbs negNat_le_natAbs hbx hby k
        have h2 := hbd_f negNat posNat xs ys negNat_le_natAbs posNat_le_natAbs hbx hby k
        omega
      simp only [Nat.add_sub_cancel, hpos, hneg]
      rw [dotList_eq_sum_int xs ys hx hy]
      unfold laneProd
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have hcond : j ≤ m ∧ m - j < m + 1 := by omega
      have hidx : m + 1 - 1 - (m - j) = j := by omega
      simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]
      rw [show m - (m - j) = j by omega]
      have hx' := posNat_sub_negNat (xs.getD j 0)
      have hy' := posNat_sub_negNat (ys.getD j 0)
      nlinarith

lemma emitGramInnerSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (fi1 fi2 : Nat) {ci : List Int}
    (hci : ci.length = rk) (hbci : vecBounded ci = true) (mult : Int) :
    ∀ (cols : List (Nat × Nat × List Int)) (st : Acc),
      (∀ c ∈ cols, c.2.2.length = rk ∧ vecBounded c.2.2 = true) →
      emitGramInnerSWAR (B96 ^ (rk - 1)) fi1 fi2 (splitSignPack ci) mult
        (cols.map (fun (f1, f2, v) => (f1, f2, splitSignPack v))) st =
      emitGramInner fi1 fi2 ci mult cols st
  | [], _, _ => rfl
  | (fj1, fj2, cj) :: rest, st, hcols => by
      have hh := hcols (fj1, fj2, cj) (by simp)
      simp only [List.map_cons, emitGramInnerSWAR, emitGramInner,
        dotSWAR_eq_dotList hci hh.1 hrk hbci hh.2]
      exact emitGramInnerSWAR_eq hrk fi1 fi2 hci hbci mult rest _ (fun c h => hcols c (by simp [h]))

lemma emitGramColsSWARLoop_eq {rk : Nat} (hrk : rk ≤ 1000) (mult : Int) :
    ∀ (cols : List (Nat × Nat × List Int)) (st : Acc),
      (∀ c ∈ cols, c.2.2.length = rk ∧ vecBounded c.2.2 = true) →
      emitGramColsSWARLoop (B96 ^ (rk - 1)) mult
        (cols.map (fun (f1, f2, v) => (f1, f2, splitSignPack v))) st =
      emitGramCols mult cols st := by
  intro cols st hcols
  induction cols generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨fi1, fi2, ci⟩
      have hh := hcols (fi1, fi2, ci) (by simp)
      have htl : ∀ c ∈ tl, c.2.2.length = rk ∧ vecBounded c.2.2 = true := fun c h => hcols c (by simp [h])
      simp only [List.map_cons, emitGramColsSWARLoop, emitGramCols,
        dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2 hh.2,
        emitGramInnerSWAR_eq hrk fi1 fi2 hh.1 hh.2 mult tl _ htl]
      exact ih _ htl

lemma emitWGramInnerSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (wTerms : List (Nat × Nat × Int)) (fi : Nat) {ci : List Int}
    (hci : ci.length = rk) (hbci : vecBounded ci = true) (mult : Int) :
    ∀ (cols : List (Nat × List Int)) (st : Acc),
      (∀ c ∈ cols, c.2.length = rk ∧ vecBounded c.2 = true) →
      emitWGramInnerSWAR (B96 ^ (rk - 1)) wTerms fi (splitSignPack ci) mult
        (cols.map (fun (f, v) => (f, splitSignPack v))) st =
      emitWGramInner wTerms fi ci mult cols st
  | [], _, _ => rfl
  | (fj, cj) :: rest, st, hcols => by
      have hh := hcols (fj, cj) (by simp)
      simp only [List.map_cons, emitWGramInnerSWAR, emitWGramInner,
        dotSWAR_eq_dotList hci hh.1 hrk hbci hh.2]
      exact emitWGramInnerSWAR_eq hrk wTerms fi hci hbci mult rest _ (fun c h => hcols c (by simp [h]))

lemma emitWGramColsSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (wTerms : List (Nat × Nat × Int)) (mult : Int) :
    ∀ (cols : List (Nat × List Int)) (st : Acc),
      (∀ c ∈ cols, c.2.length = rk ∧ vecBounded c.2 = true) →
      emitWGramColsSWAR rk wTerms mult cols st = emitWGramCols wTerms mult cols st := by
  intro cols st hcols
  unfold emitWGramColsSWAR
  induction cols generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨fi, ci⟩
      have hh := hcols (fi, ci) (by simp)
      have htl : ∀ c ∈ tl, c.2.length = rk ∧ vecBounded c.2 = true := fun c h => hcols c (by simp [h])
      simp only [List.map_cons, emitWGramColsSWARLoop, emitWGramCols,
        dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2 hh.2,
        emitWGramInnerSWAR_eq hrk wTerms fi hh.1 hh.2 mult tl _ htl]
      exact ih _ htl

lemma emitCabCCSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (m : Nat) {cm : List Int}
    (hcm : cm.length = rk) (hbcm : vecBounded cm = true) (mult : Int) :
    ∀ (n0 : Nat) (cols : List (List Int)) (st : Acc),
      (∀ c ∈ cols, c.length = rk ∧ vecBounded c = true) →
      emitCabCCSWAR (B96 ^ (rk - 1)) m (splitSignPack cm) mult n0 (cols.map splitSignPack) st =
      emitCabCC m cm mult n0 cols st
  | _, [], _, _ => rfl
  | n0, cn :: rest, st, hcols => by
      have hh := hcols cn (by simp)
      simp only [List.map_cons, emitCabCCSWAR, emitCabCC, dotSWAR_eq_dotList hcm hh.1 hrk hbcm hh.2]
      exact emitCabCCSWAR_eq hrk m hcm hbcm mult (n0 + 1) rest _ (fun c h => hcols c (by simp [h]))

lemma emitCabSSSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (m : Nat) {cm : List Int}
    (hcm : cm.length = rk) (hbcm : vecBounded cm = true) (mult : Int) :
    ∀ (n0 : Nat) (cols : List (List Int)) (st : Acc),
      (∀ c ∈ cols, c.length = rk ∧ vecBounded c = true) →
      emitCabSSSWAR (B96 ^ (rk - 1)) m (splitSignPack cm) mult n0 (cols.map splitSignPack) st =
      emitCabSS m cm mult n0 cols st
  | _, [], _, _ => rfl
  | n0, cn :: rest, st, hcols => by
      have hh := hcols cn (by simp)
      simp only [List.map_cons, emitCabSSSWAR, emitCabSS, dotSWAR_eq_dotList hcm hh.1 hrk hbcm hh.2]
      exact emitCabSSSWAR_eq hrk m hcm hbcm mult (n0 + 1) rest _ (fun c h => hcols c (by simp [h]))

lemma emitCabCSSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (m : Nat) {cm : List Int}
    (hcm : cm.length = rk) (hbcm : vecBounded cm = true) (mult : Int) :
    ∀ (n0 : Nat) (cols : List (List Int)) (st : Acc),
      (∀ c ∈ cols, c.length = rk ∧ vecBounded c = true) →
      emitCabCSSWAR (B96 ^ (rk - 1)) m (splitSignPack cm) mult n0 (cols.map splitSignPack) st =
      emitCabCS m cm mult n0 cols st
  | _, [], _, _ => rfl
  | n0, cn :: rest, st, hcols => by
      have hh := hcols cn (by simp)
      simp only [List.map_cons, emitCabCSSWAR, emitCabCS, dotSWAR_eq_dotList hcm hh.1 hrk hbcm hh.2]
      exact emitCabCSSWAR_eq hrk m hcm hbcm mult (n0 + 1) rest _ (fun c h => hcols c (by simp [h]))

lemma emitCabColsSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (mult : Int)
    {colsA colsB : List (List Int)}
    (hA : ∀ c ∈ colsA, c.length = rk ∧ vecBounded c = true)
    (hB : ∀ c ∈ colsB, c.length = rk ∧ vecBounded c = true) (st : Acc) :
    emitCabColsSWAR rk mult colsA colsB st = emitCabCols mult colsA colsB st := by
  have hAloop : ∀ (m0 : Nat) (cA : List (List Int)) (s : Acc),
      (∀ c ∈ cA, c.length = rk ∧ vecBounded c = true) →
      emitCabALoopSWAR (B96 ^ (rk - 1)) (colsB.map splitSignPack) mult m0 (cA.map splitSignPack) s =
      emitCabALoop colsB mult m0 cA s := by
    intro m0 cA; induction cA generalizing m0 with
    | nil => intro _ _; rfl
    | cons cm rest ih =>
        intro s hcA
        have hh := hcA cm (by simp)
        have htl : ∀ c ∈ rest, c.length = rk ∧ vecBounded c = true := fun c h => hcA c (by simp [h])
        simp only [List.map_cons, emitCabALoopSWAR, emitCabALoop,
          dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2 hh.2,
          emitCabCCSWAR_eq hrk m0 hh.1 hh.2 mult (m0 + 1) rest _ htl,
          emitCabCSSWAR_eq hrk m0 hh.1 hh.2 mult 1 colsB _ hB]
        exact ih (m0 + 1) _ htl
  have hBloop : ∀ (m0 : Nat) (cB : List (List Int)) (s : Acc),
      (∀ c ∈ cB, c.length = rk ∧ vecBounded c = true) →
      emitCabBLoopSWAR (B96 ^ (rk - 1)) mult m0 (cB.map splitSignPack) s =
      emitCabBLoop mult m0 cB s := by
    intro m0 cB; induction cB generalizing m0 with
    | nil => intro _ _; rfl
    | cons cm rest ih =>
        intro s hcB
        have hh := hcB cm (by simp)
        have htl : ∀ c ∈ rest, c.length = rk ∧ vecBounded c = true := fun c h => hcB c (by simp [h])
        simp only [List.map_cons, emitCabBLoopSWAR, emitCabBLoop,
          dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2 hh.2,
          emitCabSSSWAR_eq hrk m0 hh.1 hh.2 mult (m0 + 1) rest _ htl]
        exact ih (m0 + 1) _ htl
  unfold emitCabColsSWAR emitCabCols; dsimp only
  rw [hAloop 1 colsA st hA, hBloop 1 colsB _ hB]

lemma emitMatPSchurColsSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (k : Nat) (mult : Int)
    {cols : List (Nat × List Int × List Int)}
    (hcols : ∀ c ∈ cols, c.2.1.length = rk ∧ c.2.2.length = rk ∧ vecBounded c.2.1 = true ∧ vecBounded c.2.2 = true)
    (st : Acc) :
    emitMatPSchurColsSWAR rk k mult cols st = emitMatPSchurCols k mult cols st := by
  have hinner : ∀ (fp : Nat) (cp dp : List Int),
      cp.length = rk → dp.length = rk → vecBounded cp = true → vecBounded dp = true →
      ∀ (rest : List (Nat × List Int × List Int)) (s : Acc),
        (∀ c ∈ rest, c.2.1.length = rk ∧ c.2.2.length = rk ∧ vecBounded c.2.1 = true ∧ vecBounded c.2.2 = true) →
        emitMatPSchurInnerSWAR (B96 ^ (rk - 1)) k fp (splitSignPack cp) (splitSignPack dp) mult
          (rest.map (fun (fq, cq, dq) => (fq, splitSignPack cq, splitSignPack dq))) s =
        emitMatPSchurInner k fp cp dp mult rest s := by
    intro fp cp dp hcp hdp hbcp hbdp rest
    induction rest with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
        rcases hd with ⟨fq, cq, dq⟩
        intro s hr
        have hh := hr (fq, cq, dq) (by simp)
        simp only [List.map_cons, emitMatPSchurInnerSWAR, emitMatPSchurInner,
          dotSWAR_eq_dotList hcp hh.1 hrk hbcp hh.2.2.1,
          dotSWAR_eq_dotList hdp hh.2.1 hrk hbdp hh.2.2.2,
          dotSWAR_eq_dotList hcp hh.2.1 hrk hbcp hh.2.2.2,
          dotSWAR_eq_dotList hh.1 hdp hrk hh.2.2.1 hbdp]
        exact ih _ (fun c h => hr c (by simp [h]))
  unfold emitMatPSchurColsSWAR
  induction cols generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨fp, cp, dp⟩
      have hh := hcols (fp, cp, dp) (by simp)
      have htl : ∀ c ∈ tl, c.2.1.length = rk ∧ c.2.2.length = rk ∧ vecBounded c.2.1 = true ∧ vecBounded c.2.2 = true :=
        fun c h => hcols c (by simp [h])
      simp only [List.map_cons, emitMatPSchurColsSWARLoop, emitMatPSchurCols,
        dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2.2.1 hh.2.2.1,
        dotSWAR_eq_dotList hh.2.1 hh.2.1 hrk hh.2.2.2 hh.2.2.2,
        dotSWAR_eq_dotList hh.1 hh.2.1 hrk hh.2.2.1 hh.2.2.2,
        hinner fp cp dp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 tl _ htl]
      exact ih htl _

lemma emitMatPBoundColsSWAR_eq {rk : Nat} (hrk : rk ≤ 1000) (K : Nat) (mult : Int)
    {cols : List (Nat × List Int)}
    (hcols : ∀ c ∈ cols, c.2.length = rk ∧ vecBounded c.2 = true) (st : Acc) :
    emitMatPBoundColsSWAR rk K mult cols st = emitMatPBoundCols K mult cols st := by
  have hinner : ∀ (fp : Nat) (cp : List Int),
      cp.length = rk → vecBounded cp = true →
      ∀ (rest : List (Nat × List Int)) (s : Acc),
        (∀ c ∈ rest, c.2.length = rk ∧ vecBounded c.2 = true) →
        emitMatPBoundInnerSWAR (B96 ^ (rk - 1)) K fp (splitSignPack cp) mult
          (rest.map (fun (fq, cq) => (fq, splitSignPack cq))) s =
        emitMatPBoundInner K fp cp mult rest s := by
    intro fp cp hcp hbcp rest
    induction rest with
    | nil => intro _ _; rfl
    | cons hd tl ih =>
        rcases hd with ⟨fq, cq⟩
        intro s hr
        have hh := hr (fq, cq) (by simp)
        simp only [List.map_cons, emitMatPBoundInnerSWAR, emitMatPBoundInner,
          dotSWAR_eq_dotList hcp hh.1 hrk hbcp hh.2]
        exact ih _ (fun c h => hr c (by simp [h]))
  unfold emitMatPBoundColsSWAR
  induction cols generalizing st with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨fp, cp⟩
      have hh := hcols (fp, cp) (by simp)
      have htl : ∀ c ∈ tl, c.2.length = rk ∧ vecBounded c.2 = true := fun c h => hcols c (by simp [h])
      simp only [List.map_cons, emitMatPBoundColsSWARLoop, emitMatPBoundCols,
        dotSWAR_eq_dotList hh.1 hh.1 hrk hh.2 hh.2,
        hinner fp cp hh.1 hh.2 tl _ htl]
      exact ih htl _

private lemma unpackSwarPairsGo_length :
    ∀ (k pr nr pi ni : Nat) (acc : List (Int × Int)),
      (unpackSwarPairsGo k pr nr pi ni acc).length = k + acc.length
  | 0, _, _, _, _, _ => by simp [unpackSwarPairsGo]
  | k + 1, pr, nr, pi, ni, acc => by
      simp only [unpackSwarPairsGo]; rw [unpackSwarPairsGo_length k]; simp; omega

private lemma unpackSwarPairsGo_getD :
    ∀ (k pr nr pi ni : Nat) (acc : List (Int × Int)) (d : Nat), d < k →
      (unpackSwarPairsGo k pr nr pi ni acc).getD d (0, 0) =
        (((pr / B96 ^ (k - 1 - d) % B96 : Nat) : Int) - ((nr / B96 ^ (k - 1 - d) % B96 : Nat) : Int),
         ((pi / B96 ^ (k - 1 - d) % B96 : Nat) : Int) - ((ni / B96 ^ (k - 1 - d) % B96 : Nat) : Int))
  | 0, _, _, _, _, _, _, hd => by omega
  | k + 1, pr, nr, pi, ni, acc, d, hd => by
      simp only [unpackSwarPairsGo]
      by_cases hlt : d < k
      · rw [unpackSwarPairsGo_getD k _ _ _ _ _ d hlt]
        have hsub : k + 1 - 1 - d = (k - 1 - d) + 1 := by omega
        rw [hsub, pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
            Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      · have heq : d = k := by omega
        subst heq
        have hstep : ∀ (j b1 b2 b3 b4 : Nat) (ys : List (Int × Int)) (idx : Nat),
            (unpackSwarPairsGo j b1 b2 b3 b4 ys).getD (j + idx) (0, 0) = ys.getD idx (0, 0) := by
          intro j; induction j with
          | zero => intro _ _ _ _ ys idx; simp [unpackSwarPairsGo]
          | succ j ihj =>
              intro b1 b2 b3 b4 ys idx; simp only [unpackSwarPairsGo]
              rw [show j + 1 + idx = j + (idx + 1) by omega, ihj]; simp [List.getD_cons_succ]
        have h0 := hstep d (pr / B96) (nr / B96) (pi / B96) (ni / B96)
          ((((pr % B96 : Nat) : Int) - ((nr % B96 : Nat) : Int),
            ((pi % B96 : Nat) : Int) - ((ni % B96 : Nat) : Int)) :: acc) 0
        simpa [List.getD_cons_zero] using h0

lemma unpackSwarPairs_length (n pRe nRe pIm nIm : Nat) :
    (unpackSwarPairs n pRe nRe pIm nIm).length = n := by
  unfold unpackSwarPairs; rw [unpackSwarPairsGo_length]; simp

lemma unpackSwarPairs_getD (n pRe nRe pIm nIm d : Nat) (hd : d < n) :
    (unpackSwarPairs n pRe nRe pIm nIm).getD d (0, 0) =
      (((pRe / B96 ^ (n - 1 - d) % B96 : Nat) : Int) - ((nRe / B96 ^ (n - 1 - d) % B96 : Nat) : Int),
       ((pIm / B96 ^ (n - 1 - d) % B96 : Nat) : Int) - ((nIm / B96 ^ (n - 1 - d) % B96 : Nat) : Int)) :=
  unpackSwarPairsGo_getD n pRe nRe pIm nIm [] d hd

private lemma dotList_drop_eq_sum' (u v : List Int) (d : Nat) {n : Nat}
    (hu : u.length = n) (hv : v.length = n) (hd : d ≤ n) :
    (dotList u (v.drop d) : ℝ) = ∑ j ∈ range (n - d), (u.getD j 0 : ℝ) * (v.getD (j + d) 0 : ℝ) := by
  have hgo : ∀ (a b : List Int) (m : Nat), a.length ≥ m → b.length = m →
      (dotList a b : ℝ) = ∑ j ∈ range m, (a.getD j 0 : ℝ) * (b.getD j 0 : ℝ) := by
    intro a; induction a with
    | nil =>
        intro b m ha hb; cases m with
        | zero => simp [dotList]
        | succ _ => simp at ha
    | cons x xs ih =>
        intro b m ha hb; cases b with
        | nil =>
            cases m with
            | zero => simp [dotList]
            | succ _ => simp at hb
        | cons y ys =>
            cases m with
            | zero => simp at hb
            | succ m' =>
                simp only [List.length_cons, Nat.succ.injEq] at hb
                simp only [dotList, Int.cast_add, Int.cast_mul, sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
                rw [ih ys m' (by simp at ha; omega) hb]; ring
  rw [hgo u (v.drop d) (n - d) (by omega) (by simp [hv])]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < n - d := mem_range.mp hj
  have h1 : (v.drop d).getD j 0 = v.getD (j + d) 0 := by
    have hlt1 : j < (v.drop d).length := by simp [hv]; omega
    have hlt2 : d + j < v.length := by omega
    rw [Nat.add_comm j d]
    simp [List.getD, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
  rw [h1]

private lemma laneProd_diff_eq_real {n d : Nat} {a b : List Int}
    (ha : a.length = n) (hb : b.length = n) (hd : d < n) :
    (((laneProd n posNat posNat a b (n - 1 - d) + laneProd n negNat negNat a b (n - 1 - d) : Nat) : ℝ) -
     ((laneProd n posNat negNat a b (n - 1 - d) + laneProd n negNat posNat a b (n - 1 - d) : Nat) : ℝ)) =
      (dotList a (b.drop d) : ℝ) := by
  rw [dotList_drop_eq_sum' a b d ha hb (by omega)]
  unfold laneProd; push_cast
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  have hsplit : range n = range ((n - d) + d) := by congr 1; omega
  rw [hsplit, sum_range_add]
  have htail : ∑ j ∈ range d,
      ((if (n - d) + j ≤ n - 1 - d ∧ n - 1 - d - ((n - d) + j) < n then
          (posNat (a.getD ((n - d) + j) 0) : ℝ) * posNat (b.getD (n - 1 - (n - 1 - d - ((n - d) + j))) 0) else 0) +
       (if (n - d) + j ≤ n - 1 - d ∧ n - 1 - d - ((n - d) + j) < n then
          (negNat (a.getD ((n - d) + j) 0) : ℝ) * negNat (b.getD (n - 1 - (n - 1 - d - ((n - d) + j))) 0) else 0) -
       ((if (n - d) + j ≤ n - 1 - d ∧ n - 1 - d - ((n - d) + j) < n then
          (posNat (a.getD ((n - d) + j) 0) : ℝ) * negNat (b.getD (n - 1 - (n - 1 - d - ((n - d) + j))) 0) else 0) +
        (if (n - d) + j ≤ n - 1 - d ∧ n - 1 - d - ((n - d) + j) < n then
          (negNat (a.getD ((n - d) + j) 0) : ℝ) * posNat (b.getD (n - 1 - (n - 1 - d - ((n - d) + j))) 0) else 0))) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have hnot : ¬ ((n - d) + j ≤ n - 1 - d ∧ n - 1 - d - ((n - d) + j) < n) := by omega
    simp [hnot]
  rw [htail, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have hcond : j ≤ n - 1 - d ∧ n - 1 - d - j < n := by omega
  have hidx : n - 1 - (n - 1 - d - j) = j + d := by omega
  simp only [hcond, and_self, ↓reduceIte, hidx]
  have ha' : ((posNat (a.getD j 0) : Int) : ℝ) - ((negNat (a.getD j 0) : Int) : ℝ) = (a.getD j 0 : ℝ) := by
    exact_mod_cast posNat_sub_negNat (a.getD j 0)
  have hb' : ((posNat (b.getD (j + d) 0) : Int) : ℝ) - ((negNat (b.getD (j + d) 0) : Int) : ℝ) = (b.getD (j + d) 0 : ℝ) := by
    exact_mod_cast posNat_sub_negNat (b.getD (j + d) 0)
  push_cast at ha' hb'; rw [← ha', ← hb']; ring

private lemma foldl_ac_eq (n : Nat) :
    ∀ (vecs : List (List Int × List Int)) (pRe nRe pIm nIm : Nat),
      (∀ v ∈ vecs, v.1.length = n ∧ v.2.length = n) →
      vecs.foldl (fun (pRe, nRe, pIm, nIm) (rv, iv) =>
        let (rpf, rnf, rpr, rnr) := splitSignPack rv
        let (ipf, inf, ipr, inr) := splitSignPack iv
        (pRe + rpf * rpr + rnf * rnr + ipf * ipr + inf * inr,
         nRe + rpf * rnr + rnf * rpr + ipf * inr + inf * ipr,
         pIm + rpf * ipr + rnf * inr + ipf * rnr + inf * rpr,
         nIm + rpf * inr + rnf * ipr + ipf * rpr + inf * rnr)) (pRe, nRe, pIm, nIm) =
      (pRe + ∑ k ∈ range (2 * n), (vecs.map fun v =>
          laneProd n posNat posNat v.1 v.1 k + laneProd n negNat negNat v.1 v.1 k +
          laneProd n posNat posNat v.2 v.2 k + laneProd n negNat negNat v.2 v.2 k).sum * B96 ^ k,
       nRe + ∑ k ∈ range (2 * n), (vecs.map fun v =>
          laneProd n posNat negNat v.1 v.1 k + laneProd n negNat posNat v.1 v.1 k +
          laneProd n posNat negNat v.2 v.2 k + laneProd n negNat posNat v.2 v.2 k).sum * B96 ^ k,
       pIm + ∑ k ∈ range (2 * n), (vecs.map fun v =>
          laneProd n posNat posNat v.1 v.2 k + laneProd n negNat negNat v.1 v.2 k +
          laneProd n posNat negNat v.2 v.1 k + laneProd n negNat posNat v.2 v.1 k).sum * B96 ^ k,
       nIm + ∑ k ∈ range (2 * n), (vecs.map fun v =>
          laneProd n posNat negNat v.1 v.2 k + laneProd n negNat posNat v.1 v.2 k +
          laneProd n posNat posNat v.2 v.1 k + laneProd n negNat negNat v.2 v.1 k).sum * B96 ^ k)
  | [], _, _, _, _, _ => by simp
  | (rv, iv) :: rest, pRe, nRe, pIm, nIm, hlen => by
      have hv := hlen (rv, iv) (by simp)
      have hrest : ∀ v ∈ rest, v.1.length = n ∧ v.2.length = n := fun v h => hlen v (by simp [h])
      rw [List.foldl_cons]; dsimp only
      rw [splitSignPack_eq rv, splitSignPack_eq iv]; dsimp only
      rw [foldl_ac_eq n rest _ _ _ _ hrest]
      simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
      have h1 := polyFwd_mul_polyRev n posNat posNat hv.1 hv.1
      have h2 := polyFwd_mul_polyRev n negNat negNat hv.1 hv.1
      have h3 := polyFwd_mul_polyRev n posNat posNat hv.2 hv.2
      have h4 := polyFwd_mul_polyRev n negNat negNat hv.2 hv.2
      have h5 := polyFwd_mul_polyRev n posNat negNat hv.1 hv.1
      have h6 := polyFwd_mul_polyRev n negNat posNat hv.1 hv.1
      have h7 := polyFwd_mul_polyRev n posNat negNat hv.2 hv.2
      have h8 := polyFwd_mul_polyRev n negNat posNat hv.2 hv.2
      have h9 := polyFwd_mul_polyRev n posNat posNat hv.1 hv.2
      have h10 := polyFwd_mul_polyRev n negNat negNat hv.1 hv.2
      have h11 := polyFwd_mul_polyRev n posNat negNat hv.2 hv.1
      have h12 := polyFwd_mul_polyRev n negNat posNat hv.2 hv.1
      have h13 := polyFwd_mul_polyRev n posNat negNat hv.1 hv.2
      have h14 := polyFwd_mul_polyRev n negNat posNat hv.1 hv.2
      have h15 := polyFwd_mul_polyRev n posNat posNat hv.2 hv.1
      have h16 := polyFwd_mul_polyRev n negNat negNat hv.2 hv.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1, h2, h3, h4]; simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring
      · rw [h5, h6, h7, h8]; simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring
      · rw [h9, h10, h11, h12]; simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring
      · rw [h13, h14, h15, h16]; simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring

private lemma laneProd_same_le (n : Nat) {a b : List Int}
    (ha : vecBounded a = true) (hb : vecBounded b = true) (k : Nat) :
    laneProd n posNat posNat a b k + laneProd n negNat negNat a b k ≤ n * (B40 * B40) := by
  unfold laneProd; rw [← sum_add_distrib]
  calc ∑ j ∈ range n, _ ≤ ∑ _j ∈ range n, (B40 * B40) := by
        refine sum_le_sum fun j hj => ?_; rw [mem_range] at hj
        split_ifs with h
        · set x := a.getD j 0; set y := b.getD (n - 1 - (k - j)) 0
          have hx := vecBounded_getD ha j; have hy := vecBounded_getD hb (n - 1 - (k - j))
          have hxy : posNat x * posNat y + negNat x * negNat y ≤ x.natAbs * y.natAbs := by
            cases x <;> cases y <;> simp [posNat, negNat]
          exact le_trans hxy (le_of_lt (Nat.mul_lt_mul'' hx hy))
        · simp
    _ = n * (B40 * B40) := by simp

private lemma laneProd_opp_le (n : Nat) {a b : List Int}
    (ha : vecBounded a = true) (hb : vecBounded b = true) (k : Nat) :
    laneProd n posNat negNat a b k + laneProd n negNat posNat a b k ≤ n * (B40 * B40) := by
  unfold laneProd; rw [← sum_add_distrib]
  calc ∑ j ∈ range n, _ ≤ ∑ _j ∈ range n, (B40 * B40) := by
        refine sum_le_sum fun j hj => ?_; rw [mem_range] at hj
        split_ifs with h
        · set x := a.getD j 0; set y := b.getD (n - 1 - (k - j)) 0
          have hx := vecBounded_getD ha j; have hy := vecBounded_getD hb (n - 1 - (k - j))
          have hxy : posNat x * negNat y + negNat x * posNat y ≤ x.natAbs * y.natAbs := by
            cases x <;> cases y <;> simp [posNat, negNat]
          exact le_trans hxy (le_of_lt (Nat.mul_lt_mul'' hx hy))
        · simp
    _ = n * (B40 * B40) := by simp

private lemma list_sum_le_mul_len {α : Type*} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := h a (by simp)
      have h2 := ih (fun x hx => h x (by simp [hx]))
      omega

lemma sumAutocorrSWAR_length (n : Nat) (vecs : List (List Int × List Int)) :
    (sumAutocorrSWAR n vecs).length = n := by
  unfold sumAutocorrSWAR; exact unpackSwarPairs_length n _ _ _ _

lemma sumAutocorrSWAR_getD_real {n : Nat} (hn : n ≤ 250) {vecs : List (List Int × List Int)}
    (hlenV : vecs.length ≤ 100)
    (hvecs : ∀ v ∈ vecs, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true)
    {d : Nat} (hd : d < n) :
    (((sumAutocorrSWAR n vecs).getD d (0, 0)).1 : ℝ) =
      (vecs.map fun v => (((autocorr v.1 v.2).getD d (0, 0)).1 : ℝ)).sum ∧
    (((sumAutocorrSWAR n vecs).getD d (0, 0)).2 : ℝ) =
      (vecs.map fun v => (((autocorr v.1 v.2).getD d (0, 0)).2 : ℝ)).sum := by
  unfold sumAutocorrSWAR
  rw [foldl_ac_eq n vecs 0 0 0 0 (fun v hv => ⟨(hvecs v hv).1, (hvecs v hv).2.1⟩)]
  simp only [Nat.zero_add, unpackSwarPairs_getD n _ _ _ _ d hd]
  have hlt : 100 * (2 * n * (B40 * B40)) < B96 := by rw [B96_eq, B40_eq]; omega
  have hb1 : ∀ k < 2 * n, (vecs.map fun v =>
      laneProd n posNat posNat v.1 v.1 k + laneProd n negNat negNat v.1 v.1 k +
      laneProd n posNat posNat v.2 v.2 k + laneProd n negNat negNat v.2 v.2 k).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len vecs (fun v =>
      laneProd n posNat posNat v.1 v.1 k + laneProd n negNat negNat v.1 v.1 k +
      laneProd n posNat posNat v.2 v.2 k + laneProd n negNat negNat v.2 v.2 k) (2 * n * (B40 * B40)) fun v hv => by
      have h1 := laneProd_same_le n (hvecs v hv).2.2.1 (hvecs v hv).2.2.1 k
      have h2 := laneProd_same_le n (hvecs v hv).2.2.2 (hvecs v hv).2.2.2 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenV)) hlt
  have hb2 : ∀ k < 2 * n, (vecs.map fun v =>
      laneProd n posNat negNat v.1 v.1 k + laneProd n negNat posNat v.1 v.1 k +
      laneProd n posNat negNat v.2 v.2 k + laneProd n negNat posNat v.2 v.2 k).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len vecs (fun v =>
      laneProd n posNat negNat v.1 v.1 k + laneProd n negNat posNat v.1 v.1 k +
      laneProd n posNat negNat v.2 v.2 k + laneProd n negNat posNat v.2 v.2 k) (2 * n * (B40 * B40)) fun v hv => by
      have h1 := laneProd_opp_le n (hvecs v hv).2.2.1 (hvecs v hv).2.2.1 k
      have h2 := laneProd_opp_le n (hvecs v hv).2.2.2 (hvecs v hv).2.2.2 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenV)) hlt
  have hb3 : ∀ k < 2 * n, (vecs.map fun v =>
      laneProd n posNat posNat v.1 v.2 k + laneProd n negNat negNat v.1 v.2 k +
      laneProd n posNat negNat v.2 v.1 k + laneProd n negNat posNat v.2 v.1 k).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len vecs (fun v =>
      laneProd n posNat posNat v.1 v.2 k + laneProd n negNat negNat v.1 v.2 k +
      laneProd n posNat negNat v.2 v.1 k + laneProd n negNat posNat v.2 v.1 k) (2 * n * (B40 * B40)) fun v hv => by
      have h1 := laneProd_same_le n (hvecs v hv).2.2.1 (hvecs v hv).2.2.2 k
      have h2 := laneProd_opp_le n (hvecs v hv).2.2.2 (hvecs v hv).2.2.1 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenV)) hlt
  have hb4 : ∀ k < 2 * n, (vecs.map fun v =>
      laneProd n posNat negNat v.1 v.2 k + laneProd n negNat posNat v.1 v.2 k +
      laneProd n posNat posNat v.2 v.1 k + laneProd n negNat negNat v.2 v.1 k).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len vecs (fun v =>
      laneProd n posNat negNat v.1 v.2 k + laneProd n negNat posNat v.1 v.2 k +
      laneProd n posNat posNat v.2 v.1 k + laneProd n negNat negNat v.2 v.1 k) (2 * n * (B40 * B40)) fun v hv => by
      have h1 := laneProd_opp_le n (hvecs v hv).2.2.1 (hvecs v hv).2.2.2 k
      have h2 := laneProd_same_le n (hvecs v hv).2.2.2 (hvecs v hv).2.2.1 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenV)) hlt
  rw [sum_lanes_div_mod _ (by omega) hb1, sum_lanes_div_mod _ (by omega) hb2,
      sum_lanes_div_mod _ (by omega) hb3, sum_lanes_div_mod _ (by omega) hb4]
  constructor
  · clear hb1 hb2 hb3 hb4 hlt hlenV
    induction vecs with
    | nil => simp
    | cons v rest ih =>
        have hv := hvecs v (by simp)
        have h1 := laneProd_diff_eq_real hv.1 hv.1 hd
        have h2 := laneProd_diff_eq_real hv.2.1 hv.2.1 hd
        have hac := autocorrLoop_getD v.1 v.2 v.1 v.2 d (by omega) (by omega)
        have hih := ih (fun x hx => hvecs x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, Int.cast_sub, Int.cast_natCast, Nat.cast_add, autocorr, hac, Int.cast_add] at hih h1 h2 ⊢
        linarith
  · clear hb1 hb2 hb3 hb4 hlt hlenV
    induction vecs with
    | nil => simp
    | cons v rest ih =>
        have hv := hvecs v (by simp)
        have h1 := laneProd_diff_eq_real hv.1 hv.2.1 hd
        have h2 := laneProd_diff_eq_real hv.2.1 hv.1 hd
        have hac := autocorrLoop_getD v.1 v.2 v.1 v.2 d (by omega) (by omega)
        have hih := ih (fun x hx => hvecs x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, Int.cast_sub, Int.cast_natCast, Nat.cast_add, autocorr, hac, Int.cast_add] at hih h1 h2 ⊢
        linarith

private lemma foldl_cc_eq (n : Nat) :
    ∀ (pairs : List (List Int × List Int × List Int × List Int)) (c1 c2 c3 c4 : Nat),
      (∀ t ∈ pairs, t.1.length = n ∧ t.2.1.length = n ∧ t.2.2.1.length = n ∧ t.2.2.2.length = n) →
      pairs.foldl (fun (c1, c2, c3, c4) (pR, pI, qR, qI) =>
        let (prp, prn, prpr, prnr) := splitSignPack pR
        let (pip, pin, pipr, pinr) := splitSignPack pI
        let (qrp, qrn, qrpr, qrnr) := splitSignPack qR
        let (qip, qin, qipr, qinr) := splitSignPack qI
        (c1 + prp * qrpr + prn * qrnr + qrp * prpr + qrn * prnr + pip * qipr + pin * qinr + qip * pipr + qin * pinr,
         c2 + prp * qrnr + prn * qrpr + qrp * prnr + qrn * prpr + pip * qinr + pin * qipr + qip * pinr + qin * pipr,
         c3 + prp * qipr + prn * qinr + qrp * pipr + qrn * pinr + pip * qrnr + pin * qrpr + qip * prnr + qin * prpr,
         c4 + prp * qinr + prn * qipr + qrp * pinr + qrn * pipr + pip * qrpr + pin * qrnr + qip * prpr + qin * prnr))
        (c1, c2, c3, c4) =
      (c1 + ∑ k ∈ range (2 * n), (pairs.map fun t =>
          (laneProd n posNat posNat t.1 t.2.2.1 k + laneProd n negNat negNat t.1 t.2.2.1 k) +
          (laneProd n posNat posNat t.2.2.1 t.1 k + laneProd n negNat negNat t.2.2.1 t.1 k) +
          (laneProd n posNat posNat t.2.1 t.2.2.2 k + laneProd n negNat negNat t.2.1 t.2.2.2 k) +
          (laneProd n posNat posNat t.2.2.2 t.2.1 k + laneProd n negNat negNat t.2.2.2 t.2.1 k)).sum * B96 ^ k,
       c2 + ∑ k ∈ range (2 * n), (pairs.map fun t =>
          (laneProd n posNat negNat t.1 t.2.2.1 k + laneProd n negNat posNat t.1 t.2.2.1 k) +
          (laneProd n posNat negNat t.2.2.1 t.1 k + laneProd n negNat posNat t.2.2.1 t.1 k) +
          (laneProd n posNat negNat t.2.1 t.2.2.2 k + laneProd n negNat posNat t.2.1 t.2.2.2 k) +
          (laneProd n posNat negNat t.2.2.2 t.2.1 k + laneProd n negNat posNat t.2.2.2 t.2.1 k)).sum * B96 ^ k,
       c3 + ∑ k ∈ range (2 * n), (pairs.map fun t =>
          (laneProd n posNat posNat t.1 t.2.2.2 k + laneProd n negNat negNat t.1 t.2.2.2 k) +
          (laneProd n posNat posNat t.2.2.1 t.2.1 k + laneProd n negNat negNat t.2.2.1 t.2.1 k) +
          (laneProd n posNat negNat t.2.1 t.2.2.1 k + laneProd n negNat posNat t.2.1 t.2.2.1 k) +
          (laneProd n posNat negNat t.2.2.2 t.1 k + laneProd n negNat posNat t.2.2.2 t.1 k)).sum * B96 ^ k,
       c4 + ∑ k ∈ range (2 * n), (pairs.map fun t =>
          (laneProd n posNat negNat t.1 t.2.2.2 k + laneProd n negNat posNat t.1 t.2.2.2 k) +
          (laneProd n posNat negNat t.2.2.1 t.2.1 k + laneProd n negNat posNat t.2.2.1 t.2.1 k) +
          (laneProd n posNat posNat t.2.1 t.2.2.1 k + laneProd n negNat negNat t.2.1 t.2.2.1 k) +
          (laneProd n posNat posNat t.2.2.2 t.1 k + laneProd n negNat negNat t.2.2.2 t.1 k)).sum * B96 ^ k)
  | [], _, _, _, _, _ => by simp
  | (pR, pI, qR, qI) :: rest, c1, c2, c3, c4, hlen => by
      have ht := hlen (pR, pI, qR, qI) (by simp)
      have hrest : ∀ t ∈ rest, t.1.length = n ∧ t.2.1.length = n ∧ t.2.2.1.length = n ∧ t.2.2.2.length = n :=
        fun t h => hlen t (by simp [h])
      rw [List.foldl_cons]; dsimp only
      rw [splitSignPack_eq pR, splitSignPack_eq pI, splitSignPack_eq qR, splitSignPack_eq qI]; dsimp only
      rw [foldl_cc_eq n rest _ _ _ _ hrest]
      simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [polyFwd_mul_polyRev n posNat posNat ht.1 ht.2.2.1, polyFwd_mul_polyRev n negNat negNat ht.1 ht.2.2.1,
            polyFwd_mul_polyRev n posNat posNat ht.2.2.1 ht.1, polyFwd_mul_polyRev n negNat negNat ht.2.2.1 ht.1,
            polyFwd_mul_polyRev n posNat posNat ht.2.1 ht.2.2.2, polyFwd_mul_polyRev n negNat negNat ht.2.1 ht.2.2.2,
            polyFwd_mul_polyRev n posNat posNat ht.2.2.2 ht.2.1, polyFwd_mul_polyRev n negNat negNat ht.2.2.2 ht.2.1]
        simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring
      · rw [polyFwd_mul_polyRev n posNat negNat ht.1 ht.2.2.1, polyFwd_mul_polyRev n negNat posNat ht.1 ht.2.2.1,
            polyFwd_mul_polyRev n posNat negNat ht.2.2.1 ht.1, polyFwd_mul_polyRev n negNat posNat ht.2.2.1 ht.1,
            polyFwd_mul_polyRev n posNat negNat ht.2.1 ht.2.2.2, polyFwd_mul_polyRev n negNat posNat ht.2.1 ht.2.2.2,
            polyFwd_mul_polyRev n posNat negNat ht.2.2.2 ht.2.1, polyFwd_mul_polyRev n negNat posNat ht.2.2.2 ht.2.1]
        simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring
      · rw [polyFwd_mul_polyRev n posNat posNat ht.1 ht.2.2.2, polyFwd_mul_polyRev n negNat negNat ht.1 ht.2.2.2,
            polyFwd_mul_polyRev n posNat posNat ht.2.2.1 ht.2.1, polyFwd_mul_polyRev n negNat negNat ht.2.2.1 ht.2.1,
            polyFwd_mul_polyRev n posNat negNat ht.2.1 ht.2.2.1, polyFwd_mul_polyRev n negNat posNat ht.2.1 ht.2.2.1,
            polyFwd_mul_polyRev n posNat negNat ht.2.2.2 ht.1, polyFwd_mul_polyRev n negNat posNat ht.2.2.2 ht.1]
        simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring
      · rw [polyFwd_mul_polyRev n posNat negNat ht.1 ht.2.2.2, polyFwd_mul_polyRev n negNat posNat ht.1 ht.2.2.2,
            polyFwd_mul_polyRev n posNat negNat ht.2.2.1 ht.2.1, polyFwd_mul_polyRev n negNat posNat ht.2.2.1 ht.2.1,
            polyFwd_mul_polyRev n posNat posNat ht.2.1 ht.2.2.1, polyFwd_mul_polyRev n negNat negNat ht.2.1 ht.2.2.1,
            polyFwd_mul_polyRev n posNat posNat ht.2.2.2 ht.1, polyFwd_mul_polyRev n negNat negNat ht.2.2.2 ht.1]
        simp only [add_assoc, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun k _ => by ring

lemma sumCrosscorrSWAR_length (n : Nat) (pairs : List (List Int × List Int × List Int × List Int)) :
    (sumCrosscorrSWAR n pairs).length = n := by
  unfold sumCrosscorrSWAR; exact unpackSwarPairs_length n _ _ _ _

lemma sumCrosscorrSWAR_getD_real {n : Nat} (hn : n ≤ 22)
    {pairs : List (List Int × List Int × List Int × List Int)} (hlenP : pairs.length ≤ 100)
    (hpairs : ∀ t ∈ pairs, t.1.length = n ∧ t.2.1.length = n ∧ t.2.2.1.length = n ∧ t.2.2.2.length = n ∧
      vecBounded t.1 = true ∧ vecBounded t.2.1 = true ∧ vecBounded t.2.2.1 = true ∧ vecBounded t.2.2.2 = true)
    {d : Nat} (hd : d < n) :
    (((sumCrosscorrSWAR n pairs).getD d (0, 0)).1 : ℝ) =
      (pairs.map fun t => (((crosscorr t.1 t.2.1 t.2.2.1 t.2.2.2).getD d (0, 0)).1 : ℝ)).sum ∧
    (((sumCrosscorrSWAR n pairs).getD d (0, 0)).2 : ℝ) =
      (pairs.map fun t => (((crosscorr t.1 t.2.1 t.2.2.1 t.2.2.2).getD d (0, 0)).2 : ℝ)).sum := by
  unfold sumCrosscorrSWAR
  rw [foldl_cc_eq n pairs 0 0 0 0 (fun t ht => ⟨(hpairs t ht).1, (hpairs t ht).2.1, (hpairs t ht).2.2.1, (hpairs t ht).2.2.2.1⟩)]
  simp only [Nat.zero_add, unpackSwarPairs_getD n _ _ _ _ d hd]
  have hlt : 100 * (4 * n * (B40 * B40)) < B96 := by rw [B96_eq, B40_eq]; omega
  have hb1 : ∀ k < 2 * n, (pairs.map fun t =>
      (laneProd n posNat posNat t.1 t.2.2.1 k + laneProd n negNat negNat t.1 t.2.2.1 k) +
      (laneProd n posNat posNat t.2.2.1 t.1 k + laneProd n negNat negNat t.2.2.1 t.1 k) +
      (laneProd n posNat posNat t.2.1 t.2.2.2 k + laneProd n negNat negNat t.2.1 t.2.2.2 k) +
      (laneProd n posNat posNat t.2.2.2 t.2.1 k + laneProd n negNat negNat t.2.2.2 t.2.1 k)).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len pairs (fun t =>
      (laneProd n posNat posNat t.1 t.2.2.1 k + laneProd n negNat negNat t.1 t.2.2.1 k) +
      (laneProd n posNat posNat t.2.2.1 t.1 k + laneProd n negNat negNat t.2.2.1 t.1 k) +
      (laneProd n posNat posNat t.2.1 t.2.2.2 k + laneProd n negNat negNat t.2.1 t.2.2.2 k) +
      (laneProd n posNat posNat t.2.2.2 t.2.1 k + laneProd n negNat negNat t.2.2.2 t.2.1 k)) (4 * n * (B40 * B40)) fun t ht => by
      have h := hpairs t ht
      have h1 := laneProd_same_le n h.2.2.2.2.1 h.2.2.2.2.2.2.1 k
      have h2 := laneProd_same_le n h.2.2.2.2.2.2.1 h.2.2.2.2.1 k
      have h3 := laneProd_same_le n h.2.2.2.2.2.1 h.2.2.2.2.2.2.2 k
      have h4 := laneProd_same_le n h.2.2.2.2.2.2.2 h.2.2.2.2.2.1 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenP)) hlt
  have hb2 : ∀ k < 2 * n, (pairs.map fun t =>
      (laneProd n posNat negNat t.1 t.2.2.1 k + laneProd n negNat posNat t.1 t.2.2.1 k) +
      (laneProd n posNat negNat t.2.2.1 t.1 k + laneProd n negNat posNat t.2.2.1 t.1 k) +
      (laneProd n posNat negNat t.2.1 t.2.2.2 k + laneProd n negNat posNat t.2.1 t.2.2.2 k) +
      (laneProd n posNat negNat t.2.2.2 t.2.1 k + laneProd n negNat posNat t.2.2.2 t.2.1 k)).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len pairs (fun t =>
      (laneProd n posNat negNat t.1 t.2.2.1 k + laneProd n negNat posNat t.1 t.2.2.1 k) +
      (laneProd n posNat negNat t.2.2.1 t.1 k + laneProd n negNat posNat t.2.2.1 t.1 k) +
      (laneProd n posNat negNat t.2.1 t.2.2.2 k + laneProd n negNat posNat t.2.1 t.2.2.2 k) +
      (laneProd n posNat negNat t.2.2.2 t.2.1 k + laneProd n negNat posNat t.2.2.2 t.2.1 k)) (4 * n * (B40 * B40)) fun t ht => by
      have h := hpairs t ht
      have h1 := laneProd_opp_le n h.2.2.2.2.1 h.2.2.2.2.2.2.1 k
      have h2 := laneProd_opp_le n h.2.2.2.2.2.2.1 h.2.2.2.2.1 k
      have h3 := laneProd_opp_le n h.2.2.2.2.2.1 h.2.2.2.2.2.2.2 k
      have h4 := laneProd_opp_le n h.2.2.2.2.2.2.2 h.2.2.2.2.2.1 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenP)) hlt
  have hb3 : ∀ k < 2 * n, (pairs.map fun t =>
      (laneProd n posNat posNat t.1 t.2.2.2 k + laneProd n negNat negNat t.1 t.2.2.2 k) +
      (laneProd n posNat posNat t.2.2.1 t.2.1 k + laneProd n negNat negNat t.2.2.1 t.2.1 k) +
      (laneProd n posNat negNat t.2.1 t.2.2.1 k + laneProd n negNat posNat t.2.1 t.2.2.1 k) +
      (laneProd n posNat negNat t.2.2.2 t.1 k + laneProd n negNat posNat t.2.2.2 t.1 k)).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len pairs (fun t =>
      (laneProd n posNat posNat t.1 t.2.2.2 k + laneProd n negNat negNat t.1 t.2.2.2 k) +
      (laneProd n posNat posNat t.2.2.1 t.2.1 k + laneProd n negNat negNat t.2.2.1 t.2.1 k) +
      (laneProd n posNat negNat t.2.1 t.2.2.1 k + laneProd n negNat posNat t.2.1 t.2.2.1 k) +
      (laneProd n posNat negNat t.2.2.2 t.1 k + laneProd n negNat posNat t.2.2.2 t.1 k)) (4 * n * (B40 * B40)) fun t ht => by
      have h := hpairs t ht
      have h1 := laneProd_same_le n h.2.2.2.2.1 h.2.2.2.2.2.2.2 k
      have h2 := laneProd_same_le n h.2.2.2.2.2.2.1 h.2.2.2.2.2.1 k
      have h3 := laneProd_opp_le n h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 k
      have h4 := laneProd_opp_le n h.2.2.2.2.2.2.2 h.2.2.2.2.1 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenP)) hlt
  have hb4 : ∀ k < 2 * n, (pairs.map fun t =>
      (laneProd n posNat negNat t.1 t.2.2.2 k + laneProd n negNat posNat t.1 t.2.2.2 k) +
      (laneProd n posNat negNat t.2.2.1 t.2.1 k + laneProd n negNat posNat t.2.2.1 t.2.1 k) +
      (laneProd n posNat posNat t.2.1 t.2.2.1 k + laneProd n negNat negNat t.2.1 t.2.2.1 k) +
      (laneProd n posNat posNat t.2.2.2 t.1 k + laneProd n negNat negNat t.2.2.2 t.1 k)).sum < B96 := fun k _ => by
    have hle := list_sum_le_mul_len pairs (fun t =>
      (laneProd n posNat negNat t.1 t.2.2.2 k + laneProd n negNat posNat t.1 t.2.2.2 k) +
      (laneProd n posNat negNat t.2.2.1 t.2.1 k + laneProd n negNat posNat t.2.2.1 t.2.1 k) +
      (laneProd n posNat posNat t.2.1 t.2.2.1 k + laneProd n negNat negNat t.2.1 t.2.2.1 k) +
      (laneProd n posNat posNat t.2.2.2 t.1 k + laneProd n negNat negNat t.2.2.2 t.1 k)) (4 * n * (B40 * B40)) fun t ht => by
      have h := hpairs t ht
      have h1 := laneProd_opp_le n h.2.2.2.2.1 h.2.2.2.2.2.2.2 k
      have h2 := laneProd_opp_le n h.2.2.2.2.2.2.1 h.2.2.2.2.2.1 k
      have h3 := laneProd_same_le n h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 k
      have h4 := laneProd_same_le n h.2.2.2.2.2.2.2 h.2.2.2.2.1 k; linarith
    exact lt_of_le_of_lt (le_trans hle (Nat.mul_le_mul_right _ hlenP)) hlt
  rw [sum_lanes_div_mod _ (by omega) hb1, sum_lanes_div_mod _ (by omega) hb2,
      sum_lanes_div_mod _ (by omega) hb3, sum_lanes_div_mod _ (by omega) hb4]
  constructor
  · clear hb1 hb2 hb3 hb4 hlt hlenP
    induction pairs with
    | nil => simp
    | cons t rest ih =>
        have ht := hpairs t (by simp)
        have h1 := laneProd_diff_eq_real ht.1 ht.2.2.1 hd
        have h2 := laneProd_diff_eq_real ht.2.2.1 ht.1 hd
        have h3 := laneProd_diff_eq_real ht.2.1 ht.2.2.2.1 hd
        have h4 := laneProd_diff_eq_real ht.2.2.2.1 ht.2.1 hd
        have hcc := crosscorrLoop_getD t.1 t.2.1 t.2.2.1 t.2.2.2 t.1 t.2.1 t.2.2.1 t.2.2.2 d
          (by omega) (by omega) (by omega) (by omega)
        have hih := ih (fun x hx => hpairs x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, Int.cast_sub, Int.cast_natCast, Nat.cast_add, crosscorr, hcc, Int.cast_add] at hih h1 h2 h3 h4 ⊢
        linarith
  · clear hb1 hb2 hb3 hb4 hlt hlenP
    induction pairs with
    | nil => simp
    | cons t rest ih =>
        have ht := hpairs t (by simp)
        have h1 := laneProd_diff_eq_real ht.1 ht.2.2.2.1 hd
        have h2 := laneProd_diff_eq_real ht.2.2.1 ht.2.1 hd
        have h3 := laneProd_diff_eq_real ht.2.1 ht.2.2.1 hd
        have h4 := laneProd_diff_eq_real ht.2.2.2.1 ht.1 hd
        have hcc := crosscorrLoop_getD t.1 t.2.1 t.2.2.1 t.2.2.2 t.1 t.2.1 t.2.2.1 t.2.2.2 d
          (by omega) (by omega) (by omega) (by omega)
        have hih := ih (fun x hx => hpairs x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, Int.cast_sub, Int.cast_natCast, Nat.cast_add, crosscorr, hcc, Int.cast_add] at hih h1 h2 h3 h4 ⊢
        linarith

lemma mergePairwise_sound (val : Nat → ℝ) :
    ∀ (xs : List Acc), (∀ a ∈ xs, a.WF) →
      (∀ a ∈ mergePairwise xs, a.WF) ∧
      ((mergePairwise xs).map (evalAcc val)).sum = (xs.map (evalAcc val)).sum
  | [], _ => by simp [mergePairwise]
  | [x], h => by simp [mergePairwise, h]
  | x :: y :: rest, h => by
      have hx := h x (by simp); have hy := h y (by simp)
      obtain ⟨hwr, hsr⟩ := mergePairwise_sound val rest (fun a ha => h a (by simp [ha]))
      simp only [mergePairwise, List.map_cons, List.sum_cons]
      refine ⟨fun a ha => ?_, ?_⟩
      · simp only [List.mem_cons] at ha; rcases ha with rfl | ha
        · exact mergeAcc_wf hx hy
        · exact hwr a ha
      · rw [evalAcc_mergeAcc val hx hy, hsr]; ring

lemma mergeAccs_sound (val : Nat → ℝ) (xs : List Acc) (h : ∀ a ∈ xs, a.WF) :
    (mergeAccs xs).WF ∧ evalAcc val (mergeAccs xs) = (xs.map (evalAcc val)).sum := by
  have hloop : ∀ (fuel : Nat) (ys : List Acc), (∀ a ∈ ys, a.WF) →
      (mergeAccLoop fuel ys).WF ∧ evalAcc val (mergeAccLoop fuel ys) = (ys.map (evalAcc val)).sum := by
    intro fuel; induction fuel with
    | zero =>
        intro ys hys
        cases ys with
        | nil => simp [mergeAccLoop, empty_acc_wf, evalAcc, evalTrieGo]
        | cons x rest =>
            have hfold : ∀ (l : List Acc) (acc : Acc), acc.WF → (∀ a ∈ l, a.WF) →
                (l.foldl mergeAcc acc).WF ∧ evalAcc val (l.foldl mergeAcc acc) = evalAcc val acc + (l.map (evalAcc val)).sum := by
              intro l; induction l with
              | nil => intro acc ha _; simp [ha]
              | cons z zs ih =>
                  intro acc ha hl
                  have hz := hl z (by simp)
                  obtain ⟨hwf', he'⟩ := ih (mergeAcc acc z) (mergeAcc_wf ha hz) (fun a h => hl a (by simp [h]))
                  simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                  exact ⟨hwf', by rw [he', evalAcc_mergeAcc val ha hz]; ring⟩
            cases rest with
            | nil => simp [mergeAccLoop, hys x (by simp)]
            | cons y ys' =>
                simp only [mergeAccLoop]
                obtain ⟨hwf', he'⟩ := hfold (y :: ys') x (hys x (by simp)) (fun a ha => hys a (by simp [ha]))
                simp only [List.map_cons, List.sum_cons] at he' ⊢
                exact ⟨hwf', he'⟩
    | succ f ih =>
        intro ys hys
        cases ys with
        | nil => simp [mergeAccLoop, empty_acc_wf, evalAcc, evalTrieGo]
        | cons x rest =>
            cases rest with
            | nil => simp [mergeAccLoop, hys x (by simp)]
            | cons y ys' =>
                simp only [mergeAccLoop]
                obtain ⟨hwP, hsP⟩ := mergePairwise_sound val (x :: y :: ys') hys
                obtain ⟨hwL, hsL⟩ := ih (mergePairwise (x :: y :: ys')) hwP
                exact ⟨hwL, hsL.trans hsP⟩
  exact hloop 16 xs h

lemma mapMerge_sound {α : Type} (val : Nat → ℝ) (f : α → Option Acc) (xs : List α) {st : Acc}
    (hf : ∀ x ∈ xs, ∀ a, f x = some a → a.WF ∧ 0 ≤ evalAcc val a)
    (hres : mapMerge f xs = some st) : st.WF ∧ 0 ≤ evalAcc val st := by
  have hgo : ∀ (l : List α) (accs : List Acc),
      (∀ x ∈ l, ∀ a, f x = some a → a.WF ∧ 0 ≤ evalAcc val a) →
      (∀ a ∈ accs, a.WF ∧ 0 ≤ evalAcc val a) →
      mapMergeGo f l accs = some st → st.WF ∧ 0 ≤ evalAcc val st := by
    intro l; induction l with
    | nil =>
        intro accs _ haccs h
        simp only [mapMergeGo, Option.some.injEq] at h; subst h
        obtain ⟨hwf, he⟩ := mergeAccs_sound val accs (fun a ha => (haccs a ha).1)
        refine ⟨hwf, ?_⟩; rw [he]
        exact List.sum_nonneg fun r hr => by
          simp only [List.mem_map] at hr; rcases hr with ⟨a, ha, rfl⟩; exact (haccs a ha).2
    | cons x rest ih =>
        intro accs hl haccs h
        simp only [mapMergeGo] at h
        cases hfx : f x with
        | none => rw [hfx] at h; cases h
        | some a =>
            rw [hfx] at h
            have ha := hl x (by simp) a hfx
            exact ih (a :: accs) (fun y hy => hl y (by simp [hy]))
              (fun b hb => by simp only [List.mem_cons] at hb; rcases hb with rfl | hb; exact ha; exact haccs b hb) h
  exact hgo xs [] hf (by simp) hres

lemma foldOpt_sound {α : Type} (val : Nat → ℝ) (f : Acc → α → Option Acc) :
    ∀ (xs : List α) (st st' : Acc), st.WF →
      (∀ s x s', s.WF → x ∈ xs → f s x = some s' → s'.WF ∧ evalAcc val s ≤ evalAcc val s') →
      foldOpt f xs st = some st' → st'.WF ∧ evalAcc val st ≤ evalAcc val st'
  | [], st, st', hwf, _, h => by simp only [foldOpt, Option.some.injEq] at h; subst h; exact ⟨hwf, le_refl _⟩
  | x :: rest, st, st', hwf, hf, h => by
      simp only [foldOpt] at h
      cases hfx : f st x with
      | none => rw [hfx] at h; cases h
      | some st1 =>
          rw [hfx] at h
          obtain ⟨hw1, he1⟩ := hf st x st1 hwf (by simp) hfx
          obtain ⟨hw2, he2⟩ := foldOpt_sound val f rest st1 st' hw1 (fun s y s' hs hy => hf s y s' hs (by simp [hy])) h
          exact ⟨hw2, le_trans he1 he2⟩

lemma wToepSWAR_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100) {blk n : Nat} (hblk : blk ≤ 2)
    {wTerms : List (Nat × Nat × Int)} {mult : Int} (hwNN : 0 ≤ (mult : ℝ) * evalWTerms D wTerms)
    (hbd : if blk == 1 then n ≤ 208 else n ≤ 209)
    (hwValid : (∀ w ∈ wTerms, w.1 = 0 ∧ w.2.1 = 0) ∨
      ((if blk == 1 then n ≤ 21 else n ≤ 22) ∧ ∀ w ∈ wTerms, smallFac w.1 = true ∧ smallFac w.2.1 = true))
    {vecs : List (List Int × List Int)} (hlenV : vecs.length ≤ 50)
    (hvecs : ∀ v ∈ vecs, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) :
    let st := emitToepWeighted (.empty, 0) blk (sumAutocorrSWAR n vecs) wTerms mult
    st.WF ∧ 0 ≤ evalAcc (varVal D) st := by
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
  refine mul_nonneg hwNN (List.sum_nonneg fun r hr => ?_)
  simp only [List.mem_map] at hr; rcases hr with ⟨v, hvmem, rfl⟩
  have hv := hvecs v hvmem
  rw [autocorr_sum_eq_integral D blk hv.1 hv.2.1]
  exact intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
    mul_nonneg (blkWeight_nonneg hΩ blk hx) (by positivity)

private lemma list_map_sum_eq_finset {α : Type*} (xs : List α) (f : α → ℝ) (dflt : α) :
    (xs.map f).sum = ∑ t ∈ range xs.length, f (xs.getD t dflt) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ',
        List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private lemma zipPairLists_spec :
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

private lemma transposeModeCons_spec (K n : Nat) :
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

private lemma transposeModes_spec (m n : Nat) :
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


private def sliceMode (t : Nat) (z : List (Nat × List (List Int × List Int))) :
    List (Nat × List Int × List Int) :=
  z.map fun (bp, vp) => let v := vp.getD t ([], []); (bp, v.1, v.2)

private lemma emitMatToepInner_eval_sum (D : NormDensity) {blk n bp : Nat} (hblk : blk ≤ 2)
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

private lemma emitMatToepOne_eval_sum (D : NormDensity) {blk n : Nat} (hblk : blk ≤ 2)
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


private lemma emitMatToepFastInner_eval_sum (D : NormDensity) {blk n K bp : Nat} (hblk : blk ≤ 2)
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


private lemma getD_mem_of_lt {α : Type*} {xs : List α} {t : Nat} (ht : t < xs.length) (dflt : α) :
    xs.getD t dflt ∈ xs := by
  have : xs.getD t dflt = xs[t] := by simp [List.getD, List.getElem?_eq_getElem ht]
  rw [this]; exact List.getElem_mem ht

private lemma emitMatToepFastLoop_eval_sum (D : NormDensity) {blk n K : Nat} (hblk : blk ≤ 2)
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

lemma emitMatToepFastLoop_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100) {blk n K : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (hK : K ≤ 100) {mult : Int} (hmult : 0 ≤ mult)
    {z : List (Nat × List (List Int × List Int))}
    (hz : ∀ t ∈ z, smallFac t.1 = true ∧ t.2.length = K ∧
      ∀ v ∈ t.2, v.1.length = n ∧ v.2.length = n ∧ vecBounded v.1 = true ∧ vecBounded v.2 = true) :
    let st := emitMatToepFastLoop blk n mult z (.empty, 0)
    st.WF ∧ 0 ≤ evalAcc (varVal D) st := by
  obtain ⟨hwf, he⟩ := emitMatToepFastLoop_eval_sum D hblk hn hK mult z (.empty, 0) empty_acc_wf hz
  refine ⟨hwf, ?_⟩
  have hz0 : evalAcc (varVal D) (.empty, 0) = 0 := by simp [evalAcc, evalTrieGo]
  rw [he, hz0, zero_add]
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
  exact intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
    mul_nonneg (blkWeight_nonneg hΩ blk hx) (by positivity)

private lemma allColsSameLen_spec (rk : Nat) (cols : List (Nat × Nat × List Int))
    (h : allColsSameLen rk cols = true) : ∀ c ∈ cols, c.2.2.length = rk := by
  unfold allColsSameLen at h; rw [List.all_eq_true] at h
  exact fun c hc => beq_iff_eq.mp (h c hc)

private lemma runCertFast_st0_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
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
    st4.WF ∧ 0 ≤ evalAcc (varVal D) st4 := by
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
  obtain ⟨hw1, he1⟩ := foldOpt_sound (varVal D) _ c.scalars st0 st1 hw0
    (fun s t s' hs _ hstep => stepScalar_sound hΩ hs t hstep) h1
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


private lemma bscale2_nonneg : (0 : Int) ≤ BSCALE2 := by decide
private lemma blkMult_nonneg (blk : Nat) : (0 : Int) ≤ blkMult blk := by
  cases blk with
  | zero => simp [blkMult]
  | succ b => cases b <;> simp [blkMult]
private lemma m200s2_nonneg : (0 : Int) ≤ M200S2 := by decide
private lemma m100s2_nonneg : (0 : Int) ≤ M100S2 := by decide
private lemma m2s2_nonneg : (0 : Int) ≤ M2S2 := by decide
private lemma m200_nonneg : (0 : Int) ≤ M200 := by decide

private lemma runCertFast_wToep_qstep {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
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
          else none) = some q') : QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q' := by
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
        | nil => simp only [Option.some.injEq] at h; subst h; exact ⟨hq, le_refl _⟩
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
              exact ⟨hq', by linarith⟩

private lemma sumAutocorrPacked_eq (n : Nat) (vp : List (List Int × List Int)) :
    sumAutocorrPacked n (vp.map fun (r, i) => (splitSignPack r, splitSignPack i)) = sumAutocorrSWAR n vp := by
  unfold sumAutocorrPacked sumAutocorrSWAR
  congr 1; rw [List.foldl_map]

private lemma sumCrosscorrPacked_go_eq :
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

private lemma sumCrosscorrPacked_eq (n : Nat) (vp vq : List (List Int × List Int)) :
    sumCrosscorrPacked n
      (vp.map fun (r, i) => (splitSignPack r, splitSignPack i))
      (vq.map fun (r, i) => (splitSignPack r, splitSignPack i)) =
    sumCrosscorrSWAR n (zipPairLists vp vq) := by
  unfold sumCrosscorrPacked sumCrosscorrSWAR
  rw [sumCrosscorrPacked_go_eq]

private lemma accumMatInnerP_eq_eval (D : NormDensity) {blk n bp : Nat} (hblk : blk ≤ 2)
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

private lemma accumMatLoopP_eq_eval (D : NormDensity) {blk n : Nat} (hblk : blk ≤ 2)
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

private lemma accumMatLoop_eq_eval (D : NormDensity) {blk n : Nat} (hblk : blk ≤ 2)
    (hn : if blk == 1 then n ≤ 21 else n ≤ 22) (mult : Int)
    (cols : List (Nat × List (List Int × List Int))) (q : QTrie2) (st : Acc)
    (hq : QTrie2.WF q) (hst : st.WF) (hsm : ∀ t ∈ cols, smallFac t.1 = true) :
    QTrie2.WF (accumMatLoop blk n mult cols q) ∧
    (emitMatToepFastLoop blk n mult cols st).WF ∧
    evalQTrie2 D (accumMatLoop blk n mult cols q) - evalQTrie2 D q =
      evalAcc (varVal D) (emitMatToepFastLoop blk n mult cols st) - evalAcc (varVal D) st :=
  accumMatLoopP_eq_eval D hblk hn mult cols q st hq hst hsm

private lemma runCertFast_matToep_qstep {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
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
    else none) = some q') : QTrie2.WF q' ∧ evalQTrie2 D q ≤ evalQTrie2 D q' := by
  by_cases htop : (blk ≤ 2 && basis.all smallFac) = true
  · simp only [htop, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at htop
    cases facs with
    | nil => simp only [Option.some.injEq] at h; subst h; exact ⟨hq, le_refl _⟩
    | cons f0 rest =>
        cases f0 with
        | nil => simp only [Option.some.injEq] at h; subst h; exact ⟨hq, le_refl _⟩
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
              exact ⟨hq', by linarith⟩
            · simp only [hcond, ↓reduceIte] at h; cases h
  · simp only [htop, ↓reduceIte] at h; cases h

private lemma foldChunkGo_sound {α : Type} (val : Nat → ℝ) (f : Acc → α → Option Acc)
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

private lemma mapMergeChunk_sound {α : Type} (val : Nat → ℝ) (f : Acc → α → Option Acc) (xs : List α)
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val st ≤ evalAcc val a)
    {res : Acc} (h : mapMergeChunk f xs = some res) : res.WF ∧ 0 ≤ evalAcc val res :=
  foldChunkGo_sound val f hf xs 16 (.empty, 0) [] res empty_acc_wf
    (by simp [evalAcc, evalTrieGo]) (fun _ ha => by cases ha) h

private lemma foldChunkGramGo_sound (val : Nat → ℝ) (f : Acc → List (Nat × Nat × List Int) → Option Acc)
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

private lemma mapMergeGram_sound (val : Nat → ℝ) (f : Acc → List (Nat × Nat × List Int) → Option Acc)
    (xs : List (List (Nat × Nat × List Int)))
    (hf : ∀ x st a, st.WF → f st x = some a → a.WF ∧ evalAcc val st ≤ evalAcc val a)
    {res : Acc} (h : mapMergeGram f xs = some res) : res.WF ∧ 0 ≤ evalAcc val res :=
  foldChunkGramGo_sound val f hf xs 16 (.empty, 0) [] res empty_acc_wf
    (by simp [evalAcc, evalTrieGo]) (fun _ ha => by cases ha) h

private lemma emitGramColsSWARRows_eval (D : NormDensity) {rk : Nat} (hrk : rk ≤ 1000) (mult : Int) :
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

private lemma runCertFast_gram_step {D : NormDensity} {cols : List (Nat × Nat × List Int)} {st a : Acc}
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

private lemma runCertFast_wGram_step {D : NormDensity} {bb : Box15} (hbb : bb.holdsB D)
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

private lemma runCertFast_ps_step {D : NormDensity} {k : Nat} {cols : List (Nat × List Int × List Int)} {a : Acc}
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

lemma runCertFast_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {st : Acc} (hrun : runCertFast bb c = some st) :
    st.WF ∧ 0 ≤ evalAcc (varVal D) st := by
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
  obtain ⟨hwqW, heqW⟩ := foldOptQTrie_sound D _ (fun ⟨blk, wp, vecs⟩ q q' hq ha =>
    runCertFast_wToep_qstep hΩ hbb hq ha) c.wToep (.empty, .empty) qW qTrie2_empty_wf hW
  obtain ⟨hwqM, heqM⟩ := foldOptQTrie_sound D _ (fun ⟨blk, basis, facs⟩ q q' hq ha =>
    runCertFast_matToep_qstep hΩ hq ha) c.matToep qW (q0, q2) hwqW hM
  obtain ⟨hwQ0, heQ0⟩ := emitQTrieGo_sound D (by omega : 0 ≤ 2) 4 0 1 q0 hwqM.1
  obtain ⟨hwQ2, heQ2⟩ := emitQTrieGo_sound D (by omega : 2 ≤ 2) 4 0 1 q2 hwqM.2
  set stWM := mergeAcc (emitQTrieGo 0 0 1 q0) (emitQTrieGo 2 0 1 q2)
  have hwWM : stWM.WF := mergeAcc_wf hwQ0 hwQ2
  have heWM : 0 ≤ evalAcc (varVal D) stWM := by
    dsimp only [stWM]; rw [evalAcc_mergeAcc (varVal D) hwQ0 hwQ2, heQ0, heQ2]
    have h00 := evalQTrie2_empty D
    unfold evalQTrie2 at heqW heqM h00; linarith
  obtain ⟨hwG, heG⟩ := mapMergeGram_sound (varVal D) _ c.gramCols (fun cols st a hst ha =>
    runCertFast_gram_step hst ha) hG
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
        exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo], hrun⟩
    | some p =>
        rcases p with ⟨colsA, colsB⟩; rw [hcab] at hrun; dsimp only at hrun
        split_ifs at hrun with hkc
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkc
          cases colsA with
          | nil =>
              dsimp only [bind, Option.bind] at hrun
              exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo], hrun⟩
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
  have hPB : ∃ stPB : Acc, stPB.WF ∧ 0 ≤ evalAcc (varVal D) stPB ∧
      some (mergeAccs [s4, stWM, stG, stWG, stC, stPS, stPB]) = some st := by
    cases hpb : c.matPBound with
    | none =>
        rw [hpb] at hrun; dsimp only [bind, Option.bind] at hrun
        exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo], hrun⟩
    | some p =>
        rcases p with ⟨K, cols⟩; rw [hpb] at hrun; dsimp only at hrun
        split_ifs at hrun with hK
        · cases cols with
          | nil =>
              dsimp only [bind, Option.bind] at hrun
              exact ⟨(Trie.empty, 0), empty_acc_wf, by simp [evalAcc, evalTrieGo], hrun⟩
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
                  exact mul_nonneg (mul_nonneg (by exact_mod_cast m2s2_nonneg) (parseval_scaled_nonneg hΩ K))
                    (sum_nonneg fun _ _ => sq_nonneg _)
              · simp [bind, Option.bind] at hrun
        · simp [bind, Option.bind] at hrun
  rcases hPB with ⟨stPB, hwPB, hePB, hfin⟩
  simp only [Option.some.injEq] at hfin; subst hfin
  obtain ⟨hwf, he⟩ := mergeAccs_sound (varVal D) [s4, stWM, stG, stWG, stC, stPS, stPB] (by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨hwf, ?_⟩; rw [he]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith

lemma checkCertFastL1_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {eps : List (Nat × Nat)} (hchk : checkCertFastL1 bb c eps = true) : False := by
  unfold checkCertFastL1 at hchk
  cases hrun : runCertFast bb c with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      cases hep : runEndpoints eps with
      | none => rw [hrun, hep] at hchk; cases hchk
      | some stEp =>
          rw [hrun, hep] at hchk
          obtain ⟨hwReg, hgeReg⟩ := runCertFast_sound hΩ hbb hrun
          obtain ⟨hwEp, hgeEp⟩ := runEndpoints_sound hΩ hep
          have hscWF : (scaleAcc BSCALE2 st).WF := scaleAcc_wf BSCALE2 hwReg
          have hscGe : 0 ≤ evalAcc (varVal D) (scaleAcc BSCALE2 st) := by
            rw [evalAcc_scaleAcc (varVal D) BSCALE2 st]
            exact mul_nonneg (by exact_mod_cast bscale2_nonneg) hgeReg
          have htot := evalAcc_mergeAcc (varVal D) hscWF hwEp
          have hlt := checkNegSumL1_sound (varVal D) _ (abs_varVal_le_one D) hchk
          linarith

lemma checkPartEq_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {neg : Acc} (hnegWF : neg.WF)
    (hchk : checkPartEq bb c neg = true) : evalAcc (varVal D) neg ≤ 0 := by
  unfold checkPartEq at hchk
  cases hrun : runCertFast bb c with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      rw [hrun] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨hstWF, hge⟩ := runCertFast_sound hΩ hbb hrun
      have hm := evalAcc_mergeAcc (varVal D) hstWF hnegWF
      have hzero : evalAcc (varVal D) (mergeAcc st neg) = 0 := by
        unfold evalAcc mergeAcc
        rw [evalTrieGo_isZero (varVal D) 0 1 _ hchk.1, hchk.2]; simp
      linarith

lemma checkPartEqP_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {negP : PairsAcc}
    (hchk : checkPartEqP bb c negP = true) : evalPairsAcc (varVal D) negP ≤ 0 := by
  unfold checkPartEqP at hchk
  cases hrun : runCertFast bb c with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      rw [hrun] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨_, hge⟩ := runCertFast_sound hΩ hbb hrun
      have hp := eqNegPairs_sound (varVal D) st.1.toPairs negP.1 hchk.1
      rw [evalPairs_toPairs] at hp
      have hc : (st.2 : ℝ) + (negP.2 : ℝ) = 0 := by exact_mod_cast hchk.2
      unfold evalAcc at hge; unfold evalPairsAcc; linarith

lemma checkPartEqB_sound {D : NormDensity} (hΩ : D.Ω ≤ 144 / 100)
    {bb : Box15} (hbb : bb.holdsB D)
    {c : M345Cert} {negB : BucketsAcc}
    (hchk : checkPartEqB bb c negB = true) : evalBucketsAcc (varVal D) negB ≤ 0 := by
  unfold checkPartEqB at hchk
  cases hrun : runCertFast bb c with
  | none => rw [hrun] at hchk; cases hchk
  | some st =>
      rw [hrun] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      obtain ⟨_, hge⟩ := runCertFast_sound hΩ hbb hrun
      have hb := eqNegBuckets_sound (varVal D) st.1.toBuckets16 negB.1 hchk.1
      rw [evalBuckets_toBuckets16] at hb
      have hc : (st.2 : ℝ) + (negB.2 : ℝ) = 0 := by exact_mod_cast hchk.2
      unfold evalAcc at hge; unfold evalBucketsAcc; linarith

end C1aLower.A1.M345

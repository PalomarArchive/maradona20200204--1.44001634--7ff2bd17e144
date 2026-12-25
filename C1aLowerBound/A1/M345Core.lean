/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

/-!
# Pure-`Int` 10-Level 4-Way Trie (`Trie`) & `Box15` for `M345 V4` (`C1a ≥ 144/100`)

Zero Mathlib, zero `Array` indexing, zero `Rat`.
Every variable in `M345 V4 + P2` (`K ≤ 21, Kf ≤ 208`) has a unique canonical 20-bit key (`< 4^10 = 1,048,576`):
- `[1 .. 87152]`: degree 1..2 monomial `tri f3 f4` (`f3 ≤ f4 ∈ 0..416`)
- `[88001 .. 88208]`: `|f_k|^4` (`k ∈ 1..208`)
- `[89000 .. 89039]`: Period-2 half-frequency variable `(t ∈ 0..3, idx ∈ 0..9)` (`89000 + 10*t + idx`)
- `[91849 .. 130677]`: `|f_k|^4 * f1 * f2` (`k ∈ 1..21`, `f1 ≤ f2` small codes `0..42`)
- `[140000 .. 1034915]`: degree 3..4 monomial `140000 + 946 * tri (sc a) (sc b) + tri (sc c) (sc d)` (`0..42`)
-/

@[expose] public section

namespace C1aLower.A1.M345

def BSCALE : Int := 10000
def BSCALE2 : Int := 100000000

/-- Path-compressed 10-level 4-way sparse quad trie (`4^10 = 1,048,576` slots). -/
inductive Trie where
  | empty : Trie
  | leaf (rem : Nat) (v : Int) : Trie
  | node (c0 c1 c2 c3 : Trie) : Trie
  deriving Repr

def Trie.setChild (digit : Nat) (child : Trie) : Trie → Trie
  | .node c0 c1 c2 c3 =>
      match digit with
      | 0 => .node child c1 c2 c3
      | 1 => .node c0 child c2 c3
      | 2 => .node c0 c1 child c3
      | _ => .node c0 c1 c2 child
  | _ =>
      match digit with
      | 0 => .node child .empty .empty .empty
      | 1 => .node .empty child .empty .empty
      | 2 => .node .empty .empty child .empty
      | _ => .node .empty .empty .empty child

def Trie.add : Nat → Nat → Int → Trie → Trie
  | _, idx, v, .empty => .leaf idx v
  | 0, idx, v, .leaf _ u => .leaf idx (u + v)
  | d + 1, idx, v, .leaf r u =>
      if Nat.beq idx r then .leaf r (u + v)
      else
        let q1 := r / 4; let b1 := r % 4
        let q2 := idx / 4; let b2 := idx % 4
        if Nat.beq b1 b2 then
          Trie.setChild b1 (Trie.add d q2 v (.leaf q1 u)) .empty
        else
          Trie.setChild b2 (.leaf q2 v) (Trie.setChild b1 (.leaf q1 u) .empty)
  | 0, _, _, t => t
  | d + 1, idx, v, .node c0 c1 c2 c3 =>
      let q := idx / 4
      match idx % 4 with
      | 0 => .node (Trie.add d q v c0) c1 c2 c3
      | 1 => .node c0 (Trie.add d q v c1) c2 c3
      | 2 => .node c0 c1 (Trie.add d q v c2) c3
      | _ => .node c0 c1 c2 (Trie.add d q v c3)

def Trie.merge : Nat → Trie → Trie → Trie
  | _, .empty, t => t
  | _, t, .empty => t
  | d, .leaf r u, t => Trie.add d r u t
  | d, t, .leaf r u => Trie.add d r u t
  | d + 1, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
      .node (Trie.merge d a0 b0) (Trie.merge d a1 b1) (Trie.merge d a2 b2) (Trie.merge d a3 b3)
  | 0, t1, _ => t1

def Trie.neg : Trie → Trie
  | .empty => .empty
  | .leaf r v => .leaf r (-v)
  | .node c0 c1 c2 c3 => .node c0.neg c1.neg c2.neg c3.neg

def Trie.scale (s : Int) : Trie → Trie
  | .empty => .empty
  | .leaf r v => .leaf r (s * v)
  | .node c0 c1 c2 c3 => .node (c0.scale s) (c1.scale s) (c2.scale s) (c3.scale s)

def Trie.absSum : Trie → Int
  | .empty => 0
  | .leaf _ v => (v.natAbs : Int)
  | .node c0 c1 c2 c3 => c0.absSum + c1.absSum + c2.absSum + c3.absSum

def finishDfs : Nat → Nat → Nat → Nat
  | 0, dfs, _ => dfs
  | d + 1, dfs, rem => finishDfs d (dfs * 4 + rem % 4) (rem / 4)

/-- Emit non-zero `(dfsIdx, key, val)` leaves of `Trie` in strictly increasing `dfsIdx` order (`O(10)` stack depth!). -/
def Trie.toPairsGo (d dfs key sh : Nat) : Trie → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | .empty, acc => acc
  | .leaf rem v, acc =>
      if v == 0 then acc else (finishDfs d dfs rem, key + rem * sh, v) :: acc
  | .node c0 c1 c2 c3, acc =>
      let sh4 := sh * 4; let d4 := dfs * 4; let d' := d - 1
      let acc := Trie.toPairsGo d' (d4 + 3) (key + 3 * sh) sh4 c3 acc
      let acc := Trie.toPairsGo d' (d4 + 2) (key + 2 * sh) sh4 c2 acc
      let acc := Trie.toPairsGo d' (d4 + 1) (key + sh) sh4 c1 acc
      Trie.toPairsGo d' d4 key sh4 c0 acc

def Trie.toPairs (t : Trie) : List (Nat × Nat × Int) :=
  Trie.toPairsGo 10 0 0 1 t []

abbrev Acc := Trie × Int

@[inline] def addConst (st : Acc) (v : Int) : Acc :=
  (st.1, st.2 + v)

@[inline] def addKey (st : Acc) (key : Nat) (v : Int) : Acc :=
  if v == 0 then st else (Trie.add 10 (key % 1048576) v st.1, st.2)

@[inline] def mergeAcc (a b : Acc) : Acc :=
  (Trie.merge 10 a.1 b.1, a.2 + b.2)

@[inline] def negAcc (a : Acc) : Acc :=
  (a.1.neg, -a.2)

@[inline] def scaleAcc (s : Int) (a : Acc) : Acc :=
  (a.1.scale s, s * a.2)

@[inline] def fc (isB : Bool) (k : Nat) : Nat :=
  if k == 0 then 0 else if isB then 208 + k else k

@[inline] def sc (c : Nat) : Nat :=
  if c ≤ 21 then c else c - 187

@[inline] def unsc (s : Nat) : Nat :=
  if s ≤ 21 then s else s + 187

@[inline] def tri (a b : Nat) : Nat :=
  b * (b + 1) / 2 + a

@[inline] def sort2 (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

def sort4 (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let (a, b) := sort2 a b
  let (c, d) := sort2 c d
  let (a, c) := sort2 a c
  let (b, d) := sort2 b d
  let (b, c) := sort2 b c
  (a, b, c, d)

def addMono (st : Acc) (f1 f2 f3 f4 : Nat) (v : Int) : Acc :=
  if v == 0 then st
  else
    let (a, b, c, d) := sort4 f1 f2 f3 f4
    if d == 0 then addConst st v
    else if a == 0 && b == 0 then
      addKey st (tri c d) v
    else
      let key := 140000 + 946 * tri (sc a) (sc b) + tri (sc c) (sc d)
      addKey st key v

def addVMono (st : Acc) (k f1 f2 : Nat) (v : Int) : Acc :=
  if v == 0 then st
  else
    let (a, b) := sort2 f1 f2
    if a == 0 && b == 0 then
      addKey st (88000 + k) v
    else
      let key := 90000 + (k * 43 + sc a) * 43 + sc b
      addKey st key v

@[inline] def halfKey (t idx : Nat) : Nat :=
  89000 + 10 * t + idx

@[inline] def addHalf (st : Acc) (t idx : Nat) (v : Int) : Acc :=
  addKey st (halfKey t idx) v

/-- Exact integer 15D box bounds `lo_r ≤ 10000 * b_r ≤ hi_r` for `r = 1..15`. -/
structure Box15 where
  lo1 : Int
  hi1 : Int
  lo2 : Int
  hi2 : Int
  lo3 : Int
  hi3 : Int
  lo4 : Int
  hi4 : Int
  lo5 : Int
  hi5 : Int
  lo6 : Int
  hi6 : Int
  lo7 : Int
  hi7 : Int
  lo8 : Int
  hi8 : Int
  lo9 : Int
  hi9 : Int
  lo10 : Int
  hi10 : Int
  lo11 : Int
  hi11 : Int
  lo12 : Int
  hi12 : Int
  lo13 : Int
  hi13 : Int
  lo14 : Int
  hi14 : Int
  lo15 : Int
  hi15 : Int
  deriving Repr

def Box15.rootB : Box15 :=
  ⟨0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000,
   -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000,
   -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩

def Box15.get (b : Box15) : Nat → Int × Int
  | 1 => (b.lo1, b.hi1) | 2 => (b.lo2, b.hi2) | 3 => (b.lo3, b.hi3)
  | 4 => (b.lo4, b.hi4) | 5 => (b.lo5, b.hi5) | 6 => (b.lo6, b.hi6)
  | 7 => (b.lo7, b.hi7) | 8 => (b.lo8, b.hi8) | 9 => (b.lo9, b.hi9)
  | 10 => (b.lo10, b.hi10) | 11 => (b.lo11, b.hi11) | 12 => (b.lo12, b.hi12)
  | 13 => (b.lo13, b.hi13) | 14 => (b.lo14, b.hi14) | 15 => (b.lo15, b.hi15)
  | _ => (-10000, 10000)

def Box15.tightHi (b : Box15) (r : Nat) (c : Int) : Box15 :=
  match r with
  | 1 => { b with hi1 := min b.hi1 c } | 2 => { b with hi2 := min b.hi2 c }
  | 3 => { b with hi3 := min b.hi3 c } | 4 => { b with hi4 := min b.hi4 c }
  | 5 => { b with hi5 := min b.hi5 c } | 6 => { b with hi6 := min b.hi6 c }
  | 7 => { b with hi7 := min b.hi7 c } | 8 => { b with hi8 := min b.hi8 c }
  | 9 => { b with hi9 := min b.hi9 c } | 10 => { b with hi10 := min b.hi10 c }
  | 11 => { b with hi11 := min b.hi11 c } | 12 => { b with hi12 := min b.hi12 c }
  | 13 => { b with hi13 := min b.hi13 c } | 14 => { b with hi14 := min b.hi14 c }
  | 15 => { b with hi15 := min b.hi15 c } | _ => b

def Box15.tightLo (b : Box15) (r : Nat) (c : Int) : Box15 :=
  match r with
  | 1 => { b with lo1 := max b.lo1 c } | 2 => { b with lo2 := max b.lo2 c }
  | 3 => { b with lo3 := max b.lo3 c } | 4 => { b with lo4 := max b.lo4 c }
  | 5 => { b with lo5 := max b.lo5 c } | 6 => { b with lo6 := max b.lo6 c }
  | 7 => { b with lo7 := max b.lo7 c } | 8 => { b with lo8 := max b.lo8 c }
  | 9 => { b with lo9 := max b.lo9 c } | 10 => { b with lo10 := max b.lo10 c }
  | 11 => { b with lo11 := max b.lo11 c } | 12 => { b with lo12 := max b.lo12 c }
  | 13 => { b with lo13 := max b.lo13 c } | 14 => { b with lo14 := max b.lo14 c }
  | 15 => { b with lo15 := max b.lo15 c } | _ => b

def checkNegSumL1 (st : Acc) : Bool :=
  decide (st.2 + st.1.absSum < 0)

def dotList : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def autocorrLoop (r0 i0 : List Int) : List Int → List Int → List (Int × Int)
  | r :: rs, i :: is =>
      (dotList r0 (r :: rs) + dotList i0 (i :: is),
       dotList r0 (i :: is) - dotList i0 (r :: rs)) :: autocorrLoop r0 i0 rs is
  | _, _ => []

def autocorr (reV imV : List Int) : List (Int × Int) :=
  autocorrLoop reV imV reV imV

def crosscorrLoop (pr0 pi0 qr0 qi0 : List Int) :
    List Int → List Int → List Int → List Int → List (Int × Int)
  | pr :: prs, pi :: pis, qr :: qrs, qi :: qis =>
      (dotList pr0 (qr :: qrs) + dotList qr0 (pr :: prs) +
       dotList pi0 (qi :: qis) + dotList qi0 (pi :: pis),
       dotList pr0 (qi :: qis) + dotList qr0 (pi :: pis) -
       dotList pi0 (qr :: qrs) - dotList qi0 (pr :: prs)) ::
      crosscorrLoop pr0 pi0 qr0 qi0 prs pis qrs qis
  | _, _, _, _ => []

def crosscorr (pRe pIm qReV qImV : List Int) : List (Int × Int) :=
  crosscorrLoop pRe pIm qReV qImV pRe pIm qReV qImV

end C1aLower.A1.M345

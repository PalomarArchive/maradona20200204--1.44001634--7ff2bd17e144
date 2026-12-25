/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

/-!
# Period-2 Pure-`Int` Data & Certificates (`M345Period2Data`)

Zero Mathlib, zero `Array`, zero `Rat`.
Contains all exact integer constants, 29-tap half-step window (`data/window.json`) with
pure-`Int` Bernstein certification (`checkWindowTaps`), Machin `π` rational enclosure
(`checkMachinBounds`), exact pure-`Int` `sampling.taps(d)` generator, `pair` basis,
rounded `sinc` / `seamKernel3` / `seamKernel5` tables, and seam tail checks.
-/

@[expose] public section

namespace C1aLower.A1.M345

def LSCALE : Int := 10000000000000000
def WSCALE : Int := 100000000000000
def PI_NUM : Int := 314159265358979323846
def PI_DEN : Int := 100000000000000000000
def SQRT3_NUM : Int := 1732050807568
def SQRT3_DEN : Int := 1000000000000
def M144_NUM : Int := 144
def M144_DEN : Int := 100

/-- Exact Python 3 round-half-to-even of `p / q` (assuming `q > 0`). -/
def roundDiv (p q : Int) : Int :=
  let k := p.ediv q
  let r := p.emod q
  let r2 := 2 * r
  if r2 < q then k
  else if q < r2 then k + 1
  else if k.emod 2 == 0 then k else k + 1

/-- Pure-`Nat` Pascal row `[C(n, 0), ..., C(n, n)]` (`O(n^2)`, trivial to relate to `Nat.choose`). -/
def pascalNext (r : List Nat) : List Nat :=
  let rec go : List Nat → List Nat → List Nat
    | x :: xs, y :: ys => (x + y) :: go xs ys
    | _, _ => []
  go (0 :: r) (r ++ [0])

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => pascalNext (pascalRow n)

def listGetNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetNat xs n

def natChoose (n k : Nat) : Nat :=
  listGetNat (pascalRow n) k

/-- Exact 29 integer taps from `data/window.json` (scale `WSCALE = 10^14`, index `i` ↔ `k = i - 14`). -/
def windowTaps29 : List Int :=
  [ 3953120, -63525110, 524916405, -2962009930, 12798518836,
    -45053136394, 134351137717, -348812018242, 805295222160, -1683821043726,
    3248728785305, -5921667916299, 10604703697190, -20462923255789, 64443927969477,
    61376505673744, -17667463426126, 8285402772106, -4173645933311, 2055995305292,
    -950611808544, 401941083775, -152038478627, 50271715717, -14121153400,
    3238222742, -569514330, 68485501, -4239259 ]

def p2PolyAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: p2PolyAdd xs ys
  | xs, [] => xs
  | [], ys => ys

def p2PolySub : List Int → List Int → List Int
  | x :: xs, y :: ys => (x - y) :: p2PolySub xs ys
  | xs, [] => xs
  | [], y :: ys => (-y) :: p2PolySub [] ys

def p2PolyScale (s : Int) : List Int → List Int
  | [] => []
  | x :: xs => (s * x) :: p2PolyScale s xs

def p2PolyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => p2PolyAdd (p2PolyScale x ys) (0 :: p2PolyMul xs ys)

/-- Chebyshev step: `next(x, y) = 2 * t * y - x`. -/
def chebNext (x y : List Int) : List Int :=
  p2PolySub (0 :: p2PolyScale 2 y) x

def listGetInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetInt xs n

/-- Build Chebyshev polynomial `C(y)` (`odd = false`) or `S(y)` (`odd = true`) from `windowTaps29`. -/
def windowChebLoop (odd : Bool) : Nat → List Int → List Int → List Int → List Int
  | 0, _, _, acc => acc
  | k + 1, x, y, acc =>
      let j := 14 - k
      let tapPos := listGetInt windowTaps29 (14 + j)
      let tapNeg := if j == 0 then 0 else listGetInt windowTaps29 (14 - j)
      let coeff := if odd then tapPos - tapNeg else tapPos + tapNeg
      if odd then
        let x' := y
        let y' := chebNext x y
        let acc' := if j == 0 then acc else p2PolyAdd acc (p2PolyScale coeff x')
        windowChebLoop odd k x' y' acc'
      else
        let acc' := p2PolyAdd acc (p2PolyScale coeff x)
        let x' := y
        let y' := chebNext x y
        windowChebLoop odd k x' y' acc'

def windowChebEven : List Int :=
  windowChebLoop false 15 [1] [0, 1] []

def windowChebOdd : List Int :=
  windowChebLoop true 14 [0] [1] []

/-- `2 * C(y)^2 - WSCALE^2 * (1 + y)`. -/
def windowErrEven : List Int :=
  let sq := p2PolyScale 2 (p2PolyMul windowChebEven windowChebEven)
  let d2 := WSCALE * WSCALE
  p2PolySub sq [d2, d2]

/-- `2 * (1 + y) * S(y)^2 - WSCALE^2`. -/
def windowErrOdd : List Int :=
  let sq := p2PolyMul windowChebOdd windowChebOdd
  let prod := p2PolyMul [2, 2] sq
  let d2 := WSCALE * WSCALE
  p2PolySub prod [d2]

/-- Pure-`Int` scaled Bernstein coefficient `B_i = ∑_{j=0}^i C(n - j, i - j) * p_j`. -/
def bernsteinCoeffLoop (n i : Nat) : Nat → List Int → Int
  | _, [] => 0
  | j, c :: cs =>
      if j ≤ i then
        (natChoose (n - j) (i - j) : Int) * c + bernsteinCoeffLoop n i (j + 1) cs
      else 0

def bernsteinCoeff (p : List Int) (n i : Nat) : Int :=
  bernsteinCoeffLoop n i 0 p

/-- Pure-`Int` check that `loNum / den ≤ p(y) ≤ hiNum / den` for all `y ∈ [0, 1]` via Bernstein basis. -/
def checkBernsteinBounds (p : List Int) (loNum hiNum den : Int) : Bool :=
  let n := p.length - 1
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
        let i := k
        let bi := bernsteinCoeff p n i
        let ci : Int := (natChoose n i : Int)
        decide (loNum * ci ≤ den * bi) && decide (den * bi ≤ hiNum * ci) && go k
  go (n + 1)

def checkWindowTaps : Bool :=
  let errLim : Int := WSCALE * WSCALE / 1000000000
  (windowTaps29.length == 29) &&
  checkBernsteinBounds windowChebEven WSCALE (6 * WSCALE) 3 &&
  checkBernsteinBounds windowChebOdd WSCALE (6 * WSCALE) 3 &&
  checkBernsteinBounds windowErrEven (-errLim) errLim 1 &&
  checkBernsteinBounds windowErrOdd (-errLim) errLim 1

theorem checkWindowTaps_eq_true : checkWindowTaps = true := by
  decide +kernel

/-- Exact `(num, den, oddProd)` for `∑_{i=0}^{n-1} (-1)^i / ((2i+1) * q^{2i+1})`, `n ≥ 1`. -/
def atanRatAux (q : Int) : Nat → Int × Int × Int
  | 0 => (0, 1, 1)
  | 1 => (1, q, 1)
  | j + 2 =>
      let (p, d, op) := atanRatAux q (j + 1)
      let odd : Int := 2 * ((j + 1 : Nat) : Int) + 1
      let f : Int := odd * q * q
      let sgn : Int := if (j + 1) % 2 == 0 then 1 else -1
      (p * f + sgn * op, d * f, op * odd)

def atanRat (q : Int) (n : Nat) : Int × Int :=
  let (p, d, _) := atanRatAux q n
  (p, d)

def checkMachinBounds : Bool :=
  let (p5_20, d5_20) := atanRat 5 20
  let (p5_21, d5_21) := atanRat 5 21
  let (p239_20, d239_20) := atanRat 239 20
  let (p239_21, d239_21) := atanRat 239 21
  -- Lower: PI_NUM / PI_DEN < 16 * (p5_20 / d5_20) - 4 * (p239_21 / d239_21)
  let loNum := 16 * p5_20 * d239_21 - 4 * p239_21 * d5_20
  let loDen := d5_20 * d239_21
  -- Upper: 16 * (p5_21 / d5_21) - 4 * (p239_20 / d239_20) < (PI_NUM + 1) / PI_DEN
  let hiNum := 16 * p5_21 * d239_20 - 4 * p239_20 * d5_21
  let hiDen := d5_21 * d239_20
  decide (PI_NUM * loDen < loNum * PI_DEN) &&
  decide (hiNum * PI_DEN < (PI_NUM + 1) * hiDen)

theorem checkMachinBounds_eq_true : checkMachinBounds = true := by
  decide +kernel

/-- `4^i * binom(1/2, i) ∈ ℤ`. -/
def binomHalfNum : Nat → Int
  | 0 => 1
  | i + 1 =>
      let c : Int := (natChoose (2 * (i + 1)) (i + 1) / (2 * i + 1) : Int)
      if i % 2 == 0 then c else -c

/-- `4^i * binom(-1/2, i) = (-1)^i * C(2i, i) ∈ ℤ`. -/
def binomNegHalfNum (i : Nat) : Int :=
  let c : Int := (natChoose (2 * i) i : Int)
  if i % 2 == 0 then c else -c

def prependZeros : Nat → List Int → List Int
  | 0, xs => xs
  | n + 1, xs => 0 :: prependZeros n xs

/-- Multiply Laurent polynomial by `(e^{iθ} - 1 + e^{-iθ})`. -/
def laurentStep (u : List Int) : List Int :=
  p2PolyAdd (p2PolySub u (0 :: u)) (0 :: 0 :: u)

/-- Common denominator for `sampling.taps(d)`: `2 * SQRT3_NUM * SQRT3_DEN * 12^d`. -/
def samplingDen (d : Nat) : Int :=
  2 * SQRT3_NUM * SQRT3_DEN * ((12 : Int) ^ d)

/-- Pure-`Int` loop computing numerators of `sampling.taps(d)` over `samplingDen d`. -/
def samplingTapsLoop (d : Nat) : Nat → List Int → List Int → List Int
  | 0, _, acc => acc
  | rem + 1, u, acc =>
      let i := d - rem
      let pow12 : Int := (12 : Int) ^ rem
      let cA : Int := SQRT3_NUM * SQRT3_NUM * binomHalfNum i * pow12
      let acc1 := p2PolyAdd acc (prependZeros rem (p2PolyScale cA u))
      let acc2 :=
        if rem == 0 then acc1
        else
          let cB : Int := SQRT3_DEN * SQRT3_DEN * binomNegHalfNum i * pow12
          let uScaled := p2PolyScale cB u
          let accPos := p2PolyAdd acc1 (prependZeros (rem + 1) uScaled)
          p2PolySub accPos (prependZeros (rem - 1) uScaled)
      samplingTapsLoop d rem (laurentStep u) acc2

/-- Exact numerators of `sampling.taps(d)` (length `2*d + 1`, index `idx` ↔ `k = idx - d`). -/
def samplingTapsNum (d : Nat) : List Int :=
  samplingTapsLoop d (d + 1) [1] (prependZeros (2 * d + 1) [])

/-- Error bound numerator/denominator for `sampling.taps(d)`: `2/3^d + 3/10^12`. -/
def samplingEpsNum (d : Nat) : Int :=
  2 * SQRT3_DEN + 3 * ((3 : Int) ^ d)

def samplingEpsDen (d : Nat) : Int :=
  ((3 : Int) ^ d) * SQRT3_DEN

/-- Integer allowance `round(L * eps * (2 + eps)) + 2000` for `sampling.taps(d)` (`mtest.py` line 52). -/
def samplingAllowance (d : Nat) : Int :=
  let eN := samplingEpsNum d
  let eD := samplingEpsDen d
  roundDiv (LSCALE * eN * (2 * eD + eN)) (eD * eD) + 2000

/-- Integer allowance `round(L * (2/10^9) * (2 + 2/10^9)) + 2000` for `windowTaps29` (`mtest.py` line 52). -/
def windowAllowance : Int :=
  let eN : Int := 2
  let eD : Int := 1000000000
  roundDiv (LSCALE * eN * (2 * eD + eN)) (eD * eD) + 2000

/-- Insert `(idx, val)` into an association list summing duplicate keys. -/
def addAssoc : Nat → Int → List (Nat × Int) → List (Nat × Int)
  | k, v, [] => [(k, v)]
  | k, v, (k', v') :: rest =>
      if k == k' then (k', v' + v) :: rest
      else (k', v') :: addAssoc k v rest

/-- Group shifted taps `k ↦ v` into `(aList, bList)` keyed by `|j + k|` (`mtest.py` lines 41-44). -/
def groupSamplingABLoop (j d : Nat) : Nat → List Int → List (Nat × Int) × List (Nat × Int) →
    List (Nat × Int) × List (Nat × Int)
  | _, [], acc => acc
  | idx, v :: vs, (aAcc, bAcc) =>
      let m : Int := (j : Int) + (idx : Int) - (d : Int)
      let kAbs : Nat := m.natAbs
      let aAcc' := addAssoc kAbs v aAcc
      let bAcc' :=
        if m == 0 then bAcc
        else addAssoc kAbs (if 0 < m then v else -v) bAcc
      groupSamplingABLoop j d (idx + 1) vs (aAcc', bAcc')

def groupSamplingAB (j d : Nat) (tapsNum : List Int) : List (Nat × Int) × List (Nat × Int) :=
  groupSamplingABLoop j d 0 tapsNum ([], [])

/-- Pairwise rounded products `(k1, k2, round(L * v * w / den^2))` (`mtest.py` lines 45-49). -/
def prodRoundTerms (den : Int) (xs ys : List (Nat × Int)) : List (Nat × Nat × Int) :=
  let den2 := den * den
  xs.flatMap fun (k1, v) =>
    ys.map fun (k2, w) => (k1, k2, roundDiv (LSCALE * v * w) den2)

/-- Paired reverse-index basis (`paired.py`). -/
def pair (i n : Nat) : List (Nat × Int × Int) :=
  let j := n - i
  if i == j then [(i, 1, 0)]
  else if i < j then [(i, 1, 0), (j, 1, 0)]
  else [(i, 0, 1), (j, 0, -1)]

/-- Exact rational `(num, den)` (`den > 0`) for `mtest.py`'s `sinc(m)` using `PI_NUM / PI_DEN`. -/
def sincRat (m : Int) : Int × Int :=
  if m == 0 then (1, 1)
  else
    let k := m.natAbs
    if k % 2 == 0 then (0, 1)
    else
      let sgn : Int := if k % 4 == 1 then 1 else -1
      (2 * PI_DEN * sgn, (k : Int) * PI_NUM)

/-- `round(10^16 * (144/100) * sinc(m))` (`mtest.py` line 74). -/
def sincM (m : Int) : Int :=
  let (num, den) := sincRat m
  roundDiv (LSCALE * M144_NUM * num) (M144_DEN * den)

/-- `round(10^16 * ((144/100) * sinc(m))^2)` (`mtest.py` line 78). -/
def sincMSq (m : Int) : Int :=
  let (num, den) := sincRat m
  roundDiv (LSCALE * M144_NUM * M144_NUM * num * num) (M144_DEN * M144_DEN * den * den)

/-- `round(-2 * 10^16 * (144/100) * sinc(m))` (`mtest.py` line 79). -/
def sincM2Neg (m : Int) : Int :=
  let (num, den) := sincRat m
  roundDiv (-2 * LSCALE * M144_NUM * num) (M144_DEN * den)

/-- Exact rounded seam kernel for `4 cos^3(πt)` at index `m` (`mtest.py` lines 54-56). -/
def seamKernel3 (m : Nat) : Int :=
  let m2 : Int := 4 * (m : Int) * (m : Int)
  let prod : Int := (1 - m2) * (9 - m2)
  let sgn : Int := if m % 2 == 0 then 1 else -1
  let num : Int := LSCALE * 48 * sgn * PI_DEN
  if 0 < prod then roundDiv num (PI_NUM * prod)
  else roundDiv (-num) (PI_NUM * (-prod))

/-- Exact rounded seam kernel for `16 cos^5(πt)` at index `m` (`mtest.py` lines 54-56). -/
def seamKernel5 (m : Nat) : Int :=
  let m2 : Int := 4 * (m : Int) * (m : Int)
  let prod : Int := (1 - m2) * (9 - m2) * (25 - m2)
  let sgn : Int := if m % 2 == 0 then 1 else -1
  let num : Int := LSCALE * 3840 * sgn * PI_DEN
  if 0 < prod then roundDiv num (PI_NUM * prod)
  else roundDiv (-num) (PI_NUM * (-prod))

/-- Integer allowance `floor(10^8 * 288^4 / F^4)` at scale `10^16` (`mtest.py` line 66). -/
def seamAllowance (F : Nat) : Int :=
  (100000000 * (288 : Int) ^ 4) / ((F : Int) ^ 4)

def checkSeamTailOne (F : Nat) : Bool :=
  let e := seamAllowance F - 2000
  decide (0 < e) &&
  decide (16 * LSCALE * LSCALE < 7 * ((F - 9 : Int) ^ 7) * e * e)

def checkSeamTailBounds : Bool :=
  checkSeamTailOne 112 &&
  checkSeamTailOne 120 &&
  checkSeamTailOne 144 &&
  checkSeamTailOne 176 &&
  checkSeamTailOne 208

theorem checkSeamTailBounds_eq_true : checkSeamTailBounds = true := by
  decide +kernel

end C1aLower.A1.M345

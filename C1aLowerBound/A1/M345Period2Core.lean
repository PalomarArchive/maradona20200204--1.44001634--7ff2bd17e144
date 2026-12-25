/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Period2ScalarTbl
public import C1aLowerBound.A1.M345Period2Tables

/-!
# Pure-`Int` Period-2 Half-Frequency Checker (`M345Period2Core`)

Zero Mathlib, zero `Array`, zero `Rat`.
Exact mirror of `arc145_palomar1440/mtest.py` at scale `200 * LSCALE = 200 * 10^16`
(matching `Close` scale `scaleAcc BSCALE2 regular + endpoints`)!
-/

@[expose] public section

namespace C1aLower.A1.M345

/-- Packed Period-2 certificate for a leaf with `K ∈ 15..21`, `F ∈ {112,120,144,176,208}`. -/
structure P2Cert where
  K         : Nat
  F         : Nat
  nnWeights : List Nat
  gram2     : List (List Int × List Int)
  gramR     : List (List Int)
  gramCos   : List (List Int)
  gramAuto  : List (List Int)
  deriving Repr

/-- Emit `w * Y_m` into `Acc`, where `t ∈ {0:A, 1:C, 2:S, 3:V}` and `|m| ≤ 2*F` (odd `|m| < 20`). -/
def emitFieldUnit (t : Nat) (m : Int) (w : Int) (st : Acc) : Acc :=
  if w == 0 then st
  else if m < 0 then
    let w' := if t == 2 then -w else w
    let am := (-m).toNat
    if am % 2 == 1 then addHalf st t ((am - 1) / 2) w'
    else
      let j := am / 2
      if j == 0 then (if t == 2 then st else addConst st w')
      else if t == 3 then addVMono st j 0 0 w'
      else if t == 2 then addMono st 0 0 (fc false j) (fc true j) (2 * w')
      else if t == 0 then
        addMono (addMono st 0 0 (fc false j) (fc false j) w') 0 0 (fc true j) (fc true j) w'
      else
        addMono (addMono st 0 0 (fc false j) (fc false j) w') 0 0 (fc true j) (fc true j) (-w')
  else
    let am := m.toNat
    if am % 2 == 1 then addHalf st t ((am - 1) / 2) w
    else
      let j := am / 2
      if j == 0 then (if t == 2 then st else addConst st w)
      else if t == 3 then addVMono st j 0 0 w
      else if t == 2 then addMono st 0 0 (fc false j) (fc true j) (2 * w)
      else if t == 0 then
        addMono (addMono st 0 0 (fc false j) (fc false j) w) 0 0 (fc true j) (fc true j) w
      else
        addMono (addMono st 0 0 (fc false j) (fc false j) w) 0 0 (fc true j) (fc true j) (-w)

def emptyBucketsAcc : BucketsAcc :=
  ([[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []], 0)

def emitP2SamplingOne (K j : Nat) (wAp wAm wCp wCm wSp wSm : Nat) : List BucketsAcc :=
  let wSum : Int := (wAp : Int) + wAm + wCp + wCm + wSp + wSm
  if wSum == 0 then []
  else
    let wA : Int := (wAp : Int) - wAm
    let wC : Int := (wCp : Int) - wCm
    let wS : Int := (wSp : Int) - wSm
    let d : Nat := if j + 14 ≤ K then 14 else K - j
    let err : Int := samplingAllowanceFast d
    let st0 := addConst (.empty, 0) (200 * wSum * err)
    let mOdd : Int := (2 * j + 1 : Nat)
    let st0 := emitFieldUnit 0 mOdd (-200 * wA * LSCALE) st0
    let st0 := emitFieldUnit 1 mOdd (-200 * wC * LSCALE) st0
    let st0 := emitFieldUnit 2 mOdd (-200 * wS * LSCALE) st0
    let b0 : BucketsAcc := (st0.1.toBuckets16, st0.2)
    match p2SamplingTbl j d with
    | some (aa, bb, ab) =>
        let bs := [b0]
        let bs := if wA + wC == 0 then bs else scaleBucketsAcc (200 * (wA + wC)) aa :: bs
        let bs := if wA - wC == 0 then bs else scaleBucketsAcc (200 * (wA - wC)) bb :: bs
        if wS == 0 then bs else scaleBucketsAcc (400 * wS) ab :: bs
    | none =>
        let (tapsNum, den) := if d == 14 then (windowTaps29, WSCALE) else (samplingTapsNum d, samplingDen d)
        let (aList, bList) := groupSamplingAB j d tapsNum
        let stAA := if wA + wC == 0 then (.empty, 0) else emitProdMat false false (200 * (wA + wC)) den aList aList
        let stBB := if wA - wC == 0 then (.empty, 0) else emitProdMat true true (200 * (wA - wC)) den bList bList
        let stAB := if wS == 0 then (.empty, 0) else emitProdMat false true (400 * wS) den aList bList
        let m := mergeAccs [st0, stAA, stBB, stAB]
        [(m.1.toBuckets16, m.2)]

def emitP2SamplingLoop (K : Nat) : Nat → List Nat → List BucketsAcc → Option (List Nat × BucketsAcc)
  | 0, ws, bs => some (ws, mergeBucketsLoop 10 bs)
  | rem + 1, wAp :: wAm :: wCp :: wCm :: wSp :: wSm :: rest, bs =>
      let j := 9 - rem
      emitP2SamplingLoop K rem rest (emitP2SamplingOne K j wAp wAm wCp wCm wSp wSm ++ bs)
  | _, _, _ => none

/-- Accumulate seam-window odd terms + even-frequency multipliers for one `(ws, j, t)` pair. -/
def emitP2SeamRow (is5 : Bool) (F j t : Nat) (wPos wNeg : Nat)
    (st : Acc) (evenW : List (Nat × Int)) : Acc × List (Nat × Int) :=
  let wSum : Int := (wPos : Int) + wNeg
  if wSum == 0 then (st, evenW)
  else
    let wNet : Int := (wPos : Int) - wNeg
    let st := addConst st (200 * wSum * seamAllowance F)
    if wNet == 0 then (st, evenW)
    else
      let wL := 200 * wNet * LSCALE
      let st :=
        if is5 then
          let st := emitFieldUnit t ((2 * j : Int) - 1) (10 * wL) st
          let st := emitFieldUnit t ((2 * j : Int) + 1) (10 * wL) st
          let st := emitFieldUnit t ((2 * j : Int) - 3) (5 * wL) st
          let st := emitFieldUnit t ((2 * j : Int) + 3) (5 * wL) st
          let st := emitFieldUnit t ((2 * j : Int) - 5) wL st
          emitFieldUnit t ((2 * j : Int) + 5) wL st
        else
          let st := emitFieldUnit t ((2 * j : Int) - 1) (3 * wL) st
          let st := emitFieldUnit t ((2 * j : Int) + 1) (3 * wL) st
          let st := emitFieldUnit t ((2 * j : Int) - 3) wL st
          emitFieldUnit t ((2 * j : Int) + 3) wL st
      (st, (j, wNet) :: evenW)

def emitP2SeamGroup (is5 : Bool) (F : Nat) : Nat → List Nat → Acc →
    List (Nat × Int) → List (Nat × Int) → List (Nat × Int) →
    Option (List Nat × Acc × List (Nat × Int) × List (Nat × Int) × List (Nat × Int))
  | 0, ws, st, eA, eC, eS => some (ws, st, eA, eC, eS)
  | rem + 1, ws, st, eA, eC, eS =>
      let j := (if is5 then 7 else 8) - rem
      if j == 0 then
        match ws with
        | wAp :: wAm :: wCp :: wCm :: rest =>
            let (st, eA) := emitP2SeamRow is5 F 0 0 wAp wAm st eA
            let (st, eC) := emitP2SeamRow is5 F 0 1 wCp wCm st eC
            emitP2SeamGroup is5 F rem rest st eA eC eS
        | _ => none
      else
        match ws with
        | wAp :: wAm :: wCp :: wCm :: wSp :: wSm :: rest =>
            let (st, eA) := emitP2SeamRow is5 F j 0 wAp wAm st eA
            let (st, eC) := emitP2SeamRow is5 F j 1 wCp wCm st eC
            let (st, eS) := emitP2SeamRow is5 F j 2 wSp wSm st eS
            emitP2SeamGroup is5 F rem rest st eA eC eS
        | _ => none

def sumSeamEvenCoeff (kern : Nat → Int) (t k : Nat) : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (j, wNet) :: rest, acc =>
      let term :=
        if k == 0 then
          if t == 2 then 0 else -2 * kern j
        else
          let d1 := if k ≥ j then k - j else j - k
          let d2 := k + j
          if t == 2 then -2 * (kern d1 - kern d2)
          else -2 * (kern d1 + kern d2)
      sumSeamEvenCoeff kern t k rest (acc + wNet * term)

def emitP2SeamEvenLoop (kern : Nat → Int) (t : Nat) (eList : List (Nat × Int)) :
    Nat → Acc → Acc
  | 0, st =>
      let c := sumSeamEvenCoeff kern t 0 eList 0
      if c == 0 then st else emitFieldUnit t 0 (200 * c) st
  | k + 1, st =>
      let c := sumSeamEvenCoeff kern t (k + 1) eList 0
      let st' := if c == 0 then st else emitFieldUnit t (2 * ((k + 1 : Nat) : Int)) (200 * c) st
      emitP2SeamEvenLoop kern t eList k st'

def emitP2Bessel (wB : Nat) (st : Acc) : Acc :=
  if wB == 0 then st
  else
    let st := addConst st (200 * (wB : Int) * (144 * 100000000000000))
    let rec go : Nat → Acc → Acc
      | 0, s => s
      | k + 1, s => go k (addHalf s 3 k (-400 * (wB : Int) * LSCALE))
    go 10 st

def emitP2Gram2Loop : Nat → List (List Int × List Int) → Acc → Option Acc
  | 10, [], st => some st
  | idx, (r0, r1) :: rest, st =>
      if idx < 10 && r0.length == r1.length then
        let g00 := dotList r0 r0
        let g01 := 2 * dotList r0 r1
        let g11 := dotList r1 r1
        let st := if g00 == 0 then st else addConst st (200 * LSCALE * g00)
        let st := if g01 == 0 then st else addHalf st 0 idx (200 * LSCALE * g01)
        let st := if g11 == 0 then st else addHalf st 3 idx (200 * LSCALE * g11)
        emitP2Gram2Loop (idx + 1) rest st
      else none
  | _, _, _ => none

/-- Emit one lag `(m : Int)` of `R` (`kind = 0`), `2 cos(πt) R` (`kind = 1`), or `R * R̃` (`kind = 2`). -/
def emitP2ToepLag (kind : Nat) (m : Int) (wRe wIm : Int) (st : Acc) : Acc :=
  if wRe == 0 && wIm == 0 then st
  else if kind == 0 then
    let st := if wRe == 0 then st else
      emitFieldUnit 1 m (-200 * wRe * LSCALE) (addConst st (200 * wRe * sincMFast m))
    if wIm == 0 then st else emitFieldUnit 2 m (-200 * wIm * LSCALE) st
  else if kind == 1 then
    let st := if wRe == 0 then st else
      let c := sincMFast (m + 1) + sincMFast (m - 1)
      let st := addConst st (200 * wRe * c)
      let st := emitFieldUnit 1 (m + 1) (-200 * wRe * LSCALE) st
      emitFieldUnit 1 (m - 1) (-200 * wRe * LSCALE) st
    if wIm == 0 then st else
      let st := emitFieldUnit 2 (m + 1) (-200 * wIm * LSCALE) st
      emitFieldUnit 2 (m - 1) (-200 * wIm * LSCALE) st
  else
    if wRe == 0 then st
    else
      let st := addConst st (200 * wRe * sincMSqFast m)
      let st := emitFieldUnit 1 m (200 * wRe * sincM2NegFast m) st
      emitFieldUnit 3 m (200 * wRe * LSCALE) st

def accumPairLags (g : Int) (n i j : Nat) (lags : List (Int × Int × Int)) :
    List (Int × Int × Int) :=
  (pair i (n - 1)).foldl (fun acc (r, x, y) =>
    (pair j (n - 1)).foldl (fun acc (s, a, b) =>
      let d : Int := (s : Int) - (r : Int)
      let cRe := g * (x * a + y * b)
      let cIm := g * (x * b - y * a)
      if cRe == 0 && cIm == 0 then acc else (d, cRe, cIm) :: acc) acc) lags

def addLagAssoc : Int → Int → Int → List (Int × Int × Int) → List (Int × Int × Int)
  | d, r, i, [] => [(d, r, i)]
  | d, r, i, (d', r', i') :: rest =>
      if d == d' then (d', r' + r, i' + i) :: rest
      else (d', r', i') :: addLagAssoc d r i rest

def collapseLags : List (Int × Int × Int) → List (Int × Int × Int) → List (Int × Int × Int)
  | [], acc => acc
  | (d, r, i) :: rest, acc => collapseLags rest (addLagAssoc d r i acc)

def emitP2ToepBlock (kind n : Nat) (rows : List (List Int)) (st : Acc) : Option Acc :=
  if rows.length != n then none
  else
    match rows with
    | [] => none
    | r0 :: _ =>
        let rk := r0.length
        if !rows.all (fun r => r.length == rk) then none
        else if rk == 0 then some st
        else
          let rec outer : Nat → List (List Int) → Int → List (Int × Int × Int) → Int × List (Int × Int × Int)
            | _, [], diagSum, lags => (diagSum, lags)
            | i, ri :: rest, diagSum, lags =>
                let gii := dotList ri ri
                let diagSum' := diagSum + gii
                let lags' := if gii == 0 then lags else accumPairLags gii n i i lags
                let rec inner : Nat → List (List Int) → List (Int × Int × Int) → List (Int × Int × Int)
                  | _, [], ls => ls
                  | j, rj :: rs, ls =>
                      let gij := 2 * dotList ri rj
                      let ls' := if gij == 0 then ls else accumPairLags gij n i j ls
                      inner (j + 1) rs ls'
                outer (i + 1) rest diagSum' (inner (i + 1) rest lags')
          let (diagSum, rawLags) := outer 0 rows 0 []
          let lags := collapseLags rawLags []
          let st := if diagSum == 0 then st else addConst st (200 * diagSum * 1000000)
          some (lags.foldl (fun s (d, wRe, wIm) => emitP2ToepLag kind d wRe wIm s) st)

def validP2F (F : Nat) : Bool :=
  F == 112 || F == 120 || F == 144 || F == 176 || F == 208

/-- Single-pass combined even seam loop for `(A3,C3,S3,A5,C5,S5)`: 3 `addMono`s/k instead of 10! -/
def emitP2SeamEvenAll (eA3 eC3 eS3 eA5 eC5 eS5 : List (Nat × Int)) : Nat → Acc → Acc
  | 0, st =>
      let cA := sumSeamEvenCoeff seamKernel3Fast 0 0 eA3 0 + sumSeamEvenCoeff seamKernel5Fast 0 0 eA5 0
      let cC := sumSeamEvenCoeff seamKernel3Fast 1 0 eC3 0 + sumSeamEvenCoeff seamKernel5Fast 1 0 eC5 0
      let c0 := 200 * (cA + cC)
      if c0 == 0 then st else addConst st c0
  | k + 1, st =>
      let kk := k + 1
      let cA := sumSeamEvenCoeff seamKernel3Fast 0 kk eA3 0 + sumSeamEvenCoeff seamKernel5Fast 0 kk eA5 0
      let cC := sumSeamEvenCoeff seamKernel3Fast 1 kk eC3 0 + sumSeamEvenCoeff seamKernel5Fast 1 kk eC5 0
      let cS := sumSeamEvenCoeff seamKernel3Fast 2 kk eS3 0 + sumSeamEvenCoeff seamKernel5Fast 2 kk eS5 0
      let wa := 200 * (cA + cC)
      let wb := 200 * (cA - cC)
      let ws := 400 * cS
      let ak := fc false kk; let bk := fc true kk
      let st := if wa == 0 then st else addMono st 0 0 ak ak wa
      let st := if wb == 0 then st else addMono st 0 0 bk bk wb
      let st := if ws == 0 then st else addMono st 0 0 ak bk ws
      emitP2SeamEvenAll eA3 eC3 eS3 eA5 eC5 eS5 k st

def runP2Buckets (p : P2Cert) : Option BucketsAcc := do
  if !(15 ≤ p.K && p.K ≤ 21 && validP2F p.F && p.nnWeights.length == 159) then none
  let (ws1, bSamp) ← emitP2SamplingLoop p.K 10 p.nnWeights []
  let (ws2, stSeam3Odd, eA3, eC3, eS3) ← emitP2SeamGroup false p.F 9 ws1 (.empty, 0) [] [] []
  let (ws3, stSeam5Odd, eA5, eC5, eS5) ← emitP2SeamGroup true p.F 8 ws2 (.empty, 0) [] [] []
  let stSeamEven := emitP2SeamEvenAll eA3 eC3 eS3 eA5 eC5 eS5 p.F (.empty, 0)
  let stBessel ← match ws3 with
    | [wB] => some (emitP2Bessel wB (.empty, 0))
    | _ => none
  let stG2 ← emitP2Gram2Loop 0 p.gram2 (.empty, 0)
  let stR ← emitP2ToepBlock 0 20 p.gramR (.empty, 0)
  let stCos ← emitP2ToepBlock 1 19 p.gramCos (.empty, 0)
  let stAuto ← emitP2ToepBlock 2 20 p.gramAuto (.empty, 0)
  let stRest := mergeAccs [stSeam3Odd, stSeam5Odd, stSeamEven, stBessel, stG2, stR, stCos, stAuto]
  some (mergeBucketsAcc bSamp (stRest.1.toBuckets16, stRest.2))

def B140 : Nat := 0x100000000000000000000000000000000000
def H140 : Nat := 0x80000000000000000000000000000000000

def unpackPairsChunk180 : Nat → Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | 0, _, acc => acc
  | k + 1, x, acc =>
      let key := x % B20
      let x1 := x / B20
      let dfs := x1 % B20
      let x2 := x1 / B20
      let v : Int := ((x2 % B140 : Nat) : Int) - (H140 : Int)
      unpackPairsChunk180 k (x2 / B140) ((dfs, key, v) :: acc)

def unpackPairsList180 : List Nat → Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], _, acc => acc
  | x :: xs, n, acc =>
      if n == 0 then acc
      else if n ≤ 16 then unpackPairsChunk180 n x acc
      else unpackPairsList180 xs (n - 16) (unpackPairsChunk180 16 x acc)

def unpackBuckets180 (raw : Int × List (Nat × List Nat)) : BucketsAcc :=
  (raw.2.map (fun (n, cs) => unpackPairsList180 cs n []), raw.1)

/-- Standalone shard checker for a leaf's Period-2 block (`stP2 + negB == 0`, ZERO Mathlib!). -/
def checkP2EqB (p : P2Cert) (negB : BucketsAcc) : Bool :=
  match runP2Buckets p with
  | some b => eqNegBuckets b.1 negB.1 && decide (b.2 + negB.2 == 0)
  | none => false

/-- Close check combining regular buckets, endpoints, and optional pre-checked Period-2 neg (`ZERO Mathlib!`). -/
def checkPartCloseL1BP2Neg (bb : Box15) (c : M345Cert) (eps : List (Nat × Nat))
    (p2Neg : Option BucketsAcc) (negs : List BucketsAcc) : Bool :=
  match runCertFast bb c, runEndpoints eps with
  | some st, some stEp =>
      let negTot := mergeBucketsLoop 10 negs
      let stB : BucketsAcc := (st.1.toBuckets16, st.2)
      let scSt : BucketsAcc := (stB.1.map (scalePairs BSCALE2), BSCALE2 * stB.2)
      let scNeg : BucketsAcc := (negTot.1.map (scalePairs (-BSCALE2)), (-BSCALE2) * negTot.2)
      let scReg := mergeBucketsAcc scSt scNeg
      let epB : BucketsAcc := (stEp.1.toBuckets16, stEp.2)
      let tot0 := mergeBucketsAcc scReg epB
      let tot := match p2Neg with
        | none => tot0
        | some p2N => mergeBucketsAcc tot0 (p2N.1.map negPairs, -p2N.2)
      decide (tot.2 + absSumBuckets tot.1 < 0)
  | _, _ => false

end C1aLower.A1.M345

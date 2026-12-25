/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.M345Pack
public import C1aLowerBound.A1.M345Period2Data

@[expose] public section

namespace C1aLower.A1.M345

def B60 : Nat := 0x1000000000000000
def H60 : Nat := 0x800000000000000

def unpackPairsChunk100 : Nat → Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | 0, _, acc => acc
  | k + 1, x, acc =>
      let key := x % B20
      let x1 := x / B20
      let dfs := x1 % B20
      let x2 := x1 / B20
      let v : Int := ((x2 % B60 : Nat) : Int) - (H60 : Int)
      unpackPairsChunk100 k (x2 / B60) ((dfs, key, v) :: acc)

def unpackPairsList100 : List Nat → Nat → List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [], _, acc => acc
  | x :: xs, n, acc =>
      if n == 0 then acc
      else if n ≤ 24 then unpackPairsChunk100 n x acc
      else unpackPairsList100 xs (n - 24) (unpackPairsChunk100 24 x acc)

def unpackBuckets100 (raw : Int × List (Nat × List Nat)) : BucketsAcc :=
  (raw.2.map (fun (n, cs) => unpackPairsList100 cs n []), raw.1)

def scaleBucketsAcc (s : Int) (b : BucketsAcc) : BucketsAcc :=
  (b.1.map (scalePairs s), s * b.2)

def emitProdRow (isB1 isB2 : Bool) (mult den2 : Int) (k1 : Nat) (v : Int) :
    List (Nat × Int) → Acc → Acc
  | [], st => st
  | (k2, w) :: ys, st =>
      let c := roundDiv (LSCALE * v * w) den2
      let st' := if c == 0 then st else addMono st 0 0 (fc isB1 k1) (fc isB2 k2) (mult * c)
      emitProdRow isB1 isB2 mult den2 k1 v ys st'

def emitProdRows (isB1 isB2 : Bool) (mult den2 : Int) (ys : List (Nat × Int)) :
    List (Nat × Int) → List Acc → List Acc
  | [], accs => accs
  | (k1, v) :: xs, accs =>
      emitProdRows isB1 isB2 mult den2 ys xs (emitProdRow isB1 isB2 mult den2 k1 v ys (.empty, 0) :: accs)

def emitProdMat (isB1 isB2 : Bool) (mult den : Int) (xs ys : List (Nat × Int)) : Acc :=
  mergeAccs (emitProdRows isB1 isB2 mult (den * den) ys xs [])

def checkProdBucketsEq (isB1 isB2 : Bool) (den : Int) (xs ys : List (Nat × Int))
    (b : BucketsAcc) : Bool :=
  let a := emitProdMat isB1 isB2 1 den xs ys
  eqNegBuckets a.1.toBuckets16 (b.1.map negPairs) && decide (a.2 == b.2)

def checkSamplingPairEq (j d : Nat) (aa bb ab : BucketsAcc) : Bool :=
  let (tapsNum, den) := if d == 14 then (windowTaps29, WSCALE) else (samplingTapsNum d, samplingDen d)
  let (aList, bList) := groupSamplingAB j d tapsNum
  checkProdBucketsEq false false den aList aList aa &&
  checkProdBucketsEq true true den bList bList bb &&
  checkProdBucketsEq false true den aList bList ab

end C1aLower.A1.M345

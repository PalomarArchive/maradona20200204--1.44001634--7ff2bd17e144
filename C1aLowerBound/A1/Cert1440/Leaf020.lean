/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf020_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf020

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 350, -10000, 10000, -10000, 10000, -10000, 10000, 100, 10000⟩
def eps : List (Nat × Nat) := [(0, 26691541778772608), (1, 1336087300), (2, 623710411), (3, 466465198), (4, 3158608692119023), (5, 1521227636), (6, 623967890), (7, 453903775)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf020_P2B.neg)) [unpackBuckets160 Leaf020_P0.neg, unpackBuckets160 Leaf020_P1.neg, unpackBuckets160 Leaf020_P2.neg, unpackBuckets160 Leaf020_P3.neg, unpackBuckets160 Leaf020_P4.neg, unpackBuckets160 Leaf020_P5.neg, unpackBuckets160 Leaf020_P6.neg, unpackBuckets160 Leaf020_P7.neg, unpackBuckets160 Leaf020_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf020

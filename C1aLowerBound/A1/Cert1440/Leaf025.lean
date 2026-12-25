/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf025_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf025

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -400, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 18901799128660456), (1, 489730663), (2, 229500704), (3, 172995358), (9, 914711510), (10, 293325100), (4, 19407883761319476), (5, 493936254), (6, 211352968), (7, 156960067)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf025_P2B.neg)) [unpackBuckets160 Leaf025_P0.neg, unpackBuckets160 Leaf025_P1.neg, unpackBuckets160 Leaf025_P2.neg, unpackBuckets160 Leaf025_P3.neg, unpackBuckets160 Leaf025_P4.neg, unpackBuckets160 Leaf025_P5.neg, unpackBuckets160 Leaf025_P6.neg, unpackBuckets160 Leaf025_P7.neg, unpackBuckets160 Leaf025_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf025

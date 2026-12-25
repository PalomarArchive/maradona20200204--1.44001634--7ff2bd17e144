/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf012_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf012

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, -600, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 750⟩
def eps : List (Nat × Nat) := [(0, 94688706674829040), (1, 7864184741), (2, 3622699982), (3, 2706574762), (9, 21726492138), (10, 5186841171), (4, 189969560476), (5, 7471163939), (6, 3286073891), (7, 2441889692)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf012_P2B.neg)) [unpackBuckets160 Leaf012_P0.neg, unpackBuckets160 Leaf012_P1.neg, unpackBuckets160 Leaf012_P2.neg, unpackBuckets160 Leaf012_P3.neg, unpackBuckets160 Leaf012_P4.neg, unpackBuckets160 Leaf012_P5.neg, unpackBuckets160 Leaf012_P6.neg, unpackBuckets160 Leaf012_P7.neg, unpackBuckets160 Leaf012_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf012

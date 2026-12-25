/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf016_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf016

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 1050, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 309408846508826752), (1, 18701102945), (2, 8530551893), (3, 6356683771), (9, 2388813433949726), (10, 18421381845), (4, 108605738895), (5, 14826899526), (6, 6959850477), (7, 5276946122)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf016_P2B.neg)) [unpackBuckets160 Leaf016_P0.neg, unpackBuckets160 Leaf016_P1.neg, unpackBuckets160 Leaf016_P2.neg, unpackBuckets160 Leaf016_P3.neg, unpackBuckets160 Leaf016_P4.neg, unpackBuckets160 Leaf016_P5.neg, unpackBuckets160 Leaf016_P6.neg, unpackBuckets160 Leaf016_P7.neg, unpackBuckets160 Leaf016_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf016
